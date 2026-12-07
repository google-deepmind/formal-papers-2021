module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davood Bakhshesh, Michael A. Henning,
   Dinabandhu Pradhan, "On the coalition number of trees", arXiv:2111.08945 (v3),
   https://arxiv.org/abs/2111.08945. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_08945.Defs

import Mathlib.Tactic.FinCases

/-!
# Small-Order Path Coalition Partitions and Coloring Builders

Formalizes the shared path-coloring verification infrastructure together with Proposition 3,
Corollary 4, and Propositions 4–6 (`\label{prop1}`–
`\label{prop3}`) of `arXiv:2111.08945v3` under standard Lean axioms:

1. **Path-coloring builders**: fiber partition construction (`definesCPGraph_of_surj`,
   `definesCPGraph_of_nat_color`), decidable prefix/suffix checkers, and witness/alternation
   lemmas for certifying $\mathrm{CG}(P_k, \pi) \cong H$.
2. **Small paths ($k \le 3$) and isolated-vertex obstruction**: realizability of $K_1$ on $P_1$,
   $\overline{K_2}$ on $P_2$, and $K_1 \cup K_2$ on $P_3$, together with non-realizability for
   the remaining combinations.
3. **Paths of order $k \ge 4$ and $k \ge 5$**: explicit coalition partitions defining $K_2$,
   $P_3$, and $C_4$ for all $k \ge 4$, and $F_1$ (`panGraph 3`) for all $k \ge 5$.

## Main declarations

- **Builders**: `instDecidableRelSum`, `definesCPGraph_of_surj`, `definesCPGraph_of_nat_color`,
  `prefDomCheckBool`, `suffDomCheckBool`, `edgeCoverCheckBool`,
  `step_dom_of_prefix_suffix_bool`, `step_dom_of_prefix_suffix_alt`.
- **Small paths**: `definesCPGraph_one_top_fin_one`,
  `not_definesCPGraph_top_fin_one_of_two_le`, `definesCPGraph_two_bot_fin_two`,
  `definesCPGraph_three_k1_union_k2`, `not_definesCPGraph_bot_fin_two_of_four_le`,
  `not_definesCPGraph_k1_union_k2_of_four_le`, `not_definesCPGraph_of_le_three`.
- **$k \ge 4, 5$ constructions (`\label{prop1}`–`\label{prop3}`)**:
  `definesCPGraph_top_fin_two_of_four_le`, `definesCPGraph_pathGraph_three_of_four_le`,
  `definesCPGraph_cycleGraph_four_of_four_le`, `definesCPGraph_panGraph_three_of_five_le`.

## Source correspondence

Corresponds to `coalition-31-October-2022-R2.tex`, Section 4:
- `\label{lem33}`: `definesCPGraph_one_top_fin_one`,
  `not_definesCPGraph_top_fin_one_of_two_le`, `definesCPGraph_two_bot_fin_two`,
  `definesCPGraph_three_k1_union_k2`, `not_definesCPGraph_bot_fin_two_of_four_le`,
  `not_definesCPGraph_k1_union_k2_of_four_le`.
- `\label{cor1}`: `not_definesCPGraph_of_le_three`.
- `\label{prop1}`: `definesCPGraph_top_fin_two_of_four_le`.
- `\label{prop2}`: `definesCPGraph_pathGraph_three_of_four_le`,
  `definesCPGraph_cycleGraph_four_of_four_le`.
- `\label{prop3}`: `definesCPGraph_panGraph_three_of_five_le`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2111_08945

open SimpleGraph

/-! ### 1. Path-Coloring Verification Builders -/

section Builders

/-- `DecidableRel` instance for disjoint sums of decidable simple graphs. -/
scoped instance instDecidableRelSum {α β : Type*} (G : SimpleGraph α) (H : SimpleGraph β)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : DecidableRel (G ⊕g H).Adj
  | .inl u, .inl v => decidable_of_iff (G.Adj u v) (by simp)
  | .inr u, .inr v => decidable_of_iff (H.Adj u v) (by simp)
  | .inl _, .inr _ => isFalse (SimpleGraph.not_adj_sum_inl_inr _ _)
  | .inr _, .inl _ => isFalse fun h ↦ SimpleGraph.not_adj_sum_inl_inr _ _ h.symm

private def fiber {V : Type*} [Fintype V] {m : ℕ} (f : V → Fin m) (j : Fin m) :
    Finset V :=
  Finset.univ.filter fun x ↦ f x = j

private lemma mem_fiber {V : Type*} [Fintype V] {m : ℕ}
    {f : V → Fin m} {j : Fin m} {x : V} : x ∈ fiber f j ↔ f x = j := by
  simp [fiber]

private lemma coe_fiber {V : Type*} [Fintype V] {m : ℕ}
    (f : V → Fin m) (j : Fin m) :
    ((fiber f j : Finset V) : Set V) = {x : V | f x = j} := by
  ext x; simp [fiber]

private lemma fiber_nonempty {V : Type*} [Fintype V] {m : ℕ}
    {f : V → Fin m} (hf : Function.Surjective f) (j : Fin m) :
    (fiber f j).Nonempty := by
  obtain ⟨x, hx⟩ := hf j; exact ⟨x, mem_fiber.mpr hx⟩

private lemma fiber_injective {V : Type*} [Fintype V] {m : ℕ}
    {f : V → Fin m} (hf : Function.Surjective f) : Function.Injective (fiber f) := by
  intro i j hij; obtain ⟨x, hx⟩ := hf i
  have hx' : x ∈ fiber f j := hij ▸ mem_fiber.mpr hx
  exact hx.symm.trans (mem_fiber.mp hx')

private def finpartitionOfSurj {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (f : V → Fin m) (hf : Function.Surjective f) :
    Finpartition (Finset.univ : Finset V) :=
  Finpartition.ofExistsUnique (Finset.univ.image (fiber f)) (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ ⟨fiber f (f a),
      ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), mem_fiber.mpr rfl⟩,
      fun t ⟨ht, hat⟩ ↦ by
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht; rw [mem_fiber.mp hat]⟩)
    (fun hemp ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hemp
      exact (fiber_nonempty hf j).ne_empty hj)

private noncomputable def equivPartsOfSurj {V : Type*} [Fintype V] [DecidableEq V] {m : ℕ}
    (f : V → Fin m) (hf : Function.Surjective f) :
    Fin m ≃ (finpartitionOfSurj f hf).parts :=
  Equiv.ofBijective (fun j ↦ ⟨fiber f j, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun _ _ h ↦ fiber_injective hf (congrArg Subtype.val h),
     fun ⟨_, hp⟩ ↦ by obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hp; exact ⟨j, rfl⟩⟩

/-- Certifies `DefinesCPGraph k G` from a surjective coloring `f : Fin k → Fin m` whose color
fibers match `G` under `e : Fin m ≃ V`. -/
lemma definesCPGraph_of_surj {k m : ℕ} {V : Type*} {G : SimpleGraph V}
    (f : Fin k → Fin m) (hf : Function.Surjective f) (e : Fin m ≃ V)
    (hdom : ∀ j : Fin m,
      (pathGraph k).IsDominatingSet ((Finset.univ.filter fun x ↦ f x = j : Finset (Fin k)) :
        Set (Fin k)) →
      (Finset.univ.filter fun x ↦ f x = j).card = 1)
    (hcoal : ∀ j : Fin m,
      ¬ (pathGraph k).IsDominatingSet ((Finset.univ.filter fun x ↦ f x = j : Finset (Fin k)) :
        Set (Fin k)) →
      ∃ j' : Fin m, G.Adj (e j) (e j'))
    (hadj : ∀ i j : Fin m,
      (pathGraph k).IsCoalition
        ((Finset.univ.filter fun x ↦ f x = i : Finset (Fin k)) : Set (Fin k))
        ((Finset.univ.filter fun x ↦ f x = j : Finset (Fin k)) : Set (Fin k)) ↔
        G.Adj (e i) (e j)) :
    DefinesCPGraph k G := by
  let π := finpartitionOfSurj f hf
  let ep := equivPartsOfSurj f hf
  refine ⟨π, ⟨?_, ?_⟩, ⟨?_⟩⟩
  · intro A hA hnA; obtain ⟨j, hj⟩ := ep.surjective ⟨A, hA⟩
    have hAeq : A = (ep j).1 := (congrArg Subtype.val hj).symm; subst hAeq
    obtain ⟨j', hjj'⟩ := hcoal j hnA
    exact ⟨(ep j').1, (ep j').2, (hadj j j').mpr hjj'⟩
  · intro A hA hdomA; obtain ⟨j, hj⟩ := ep.surjective ⟨A, hA⟩
    have hAeq : A = (ep j).1 := (congrArg Subtype.val hj).symm; subst hAeq
    exact hdom j hdomA
  · refine { toEquiv := ep.symm.trans e, map_rel_iff' := fun {A B} ↦ ?_ }
    obtain ⟨i, rfl⟩ := ep.surjective A; obtain ⟨j, rfl⟩ := ep.surjective B
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply, SimpleGraph.coalitionGraph_adj_iff]
    exact (hadj i j).symm

private lemma isDominatingSet_pathGraph_color_iff {k : ℕ} (color : ℕ → ℕ) (i j : ℕ) :
    (pathGraph k).IsDominatingSet {x : Fin k | color x.val = i ∨ color x.val = j} ↔
      ∀ n < k, color n ≠ i → color n ≠ j →
        (0 < n ∧ (color (n - 1) = i ∨ color (n - 1) = j)) ∨
        (n + 1 < k ∧ (color (n + 1) = i ∨ color (n + 1) = j)) := by
  refine ⟨fun hdom n hn hni hnj ↦ ?_, fun hstep u hu ↦ ?_⟩
  · obtain ⟨v, hv, hadj⟩ := hdom ⟨n, hn⟩ (by simp [hni, hnj])
    rw [Set.mem_ofPred_eq] at hv
    rcases pathGraph_adj.mp hadj with h1 | h2
    · dsimp only at h1; exact Or.inr ⟨by omega, by rwa [← h1.symm]⟩
    · dsimp only at h2; exact Or.inl ⟨by omega, by rwa [← (by omega : v.val = n - 1)]⟩
  · rw [Set.mem_ofPred_eq, not_or] at hu
    rcases hstep u.val u.isLt hu.1 hu.2 with ⟨h0, hmem⟩ | ⟨h1, hmem⟩
    · refine ⟨⟨u.val - 1, by omega⟩, hmem, pathGraph_adj.mpr (Or.inr (by dsimp; omega))⟩
    · exact ⟨⟨u.val + 1, h1⟩, hmem, pathGraph_adj.mpr (Or.inl rfl)⟩

private lemma not_dom_of_witness {k : ℕ} (color : ℕ → ℕ) (i w : ℕ) (hw : w < k)
    (h0 : ∀ c, color w = c → c ≠ i)
    (hprev : ∀ _ : 0 < w, ∀ c, color (w - 1) = c → c ≠ i)
    (hnext : ∀ _ : w + 1 < k, ∀ c, color (w + 1) = c → c ≠ i) :
    ¬ (pathGraph k).IsDominatingSet {x : Fin k | color x.val = i} := by
  intro hdom
  obtain ⟨v, hv, hadj⟩ := hdom ⟨w, hw⟩ (by simp [h0 _ rfl])
  rw [Set.mem_ofPred_eq] at hv
  rcases pathGraph_adj.mp hadj with h1 | h2
  · dsimp only at h1; exact absurd hv (by rw [← h1]; exact fun h ↦ hnext (by omega) i h rfl)
  · dsimp only at h2
    have hv' : v.val = w - 1 := by omega
    exact absurd hv (by rw [hv']; exact fun h ↦ hprev (by omega) i h rfl)

private lemma not_step_dom_iff_of_witness {k a b : ℕ} {P : Prop} (color : ℕ → ℕ)
    (hP : ¬ P) (w : ℕ) (hw : w < k)
    (h0 : ∀ c, color w = c → c ≠ a ∧ c ≠ b)
    (hprev : ∀ _ : 0 < w, ∀ c, color (w - 1) = c → c ≠ a ∧ c ≠ b)
    (hnext : ∀ _ : w + 1 < k, ∀ c, color (w + 1) = c → c ≠ a ∧ c ≠ b) :
    (∀ n < k, color n ≠ a → color n ≠ b →
      (0 < n ∧ (color (n - 1) = a ∨ color (n - 1) = b)) ∨
      (n + 1 < k ∧ (color (n + 1) = a ∨ color (n + 1) = b))) ↔ P := by
  refine iff_of_false (fun hall ↦ ?_) hP
  rcases hall w hw (h0 _ rfl).1 (h0 _ rfl).2 with ⟨hpos, hmem⟩ | ⟨hlt, hmem⟩
  · rcases hmem with hmem | hmem
    · exact (hprev hpos _ rfl).1 hmem
    · exact (hprev hpos _ rfl).2 hmem
  · rcases hmem with hmem | hmem
    · exact (hnext hlt _ rfl).1 hmem
    · exact (hnext hlt _ rfl).2 hmem

private lemma step_dom_iff_of_adj {k m : ℕ} {V : Type*} {G : SimpleGraph V}
    {e : Fin m ≃ V} (color : ℕ → ℕ) {i j : Fin m} (hG : G.Adj (e i) (e j))
    (hstep : ∀ n < k, color n ≠ i.val → color n ≠ j.val →
      (0 < n ∧ (color (n - 1) = i.val ∨ color (n - 1) = j.val)) ∨
      (n + 1 < k ∧ (color (n + 1) = i.val ∨ color (n + 1) = j.val))) :
    (∀ n < k, color n ≠ i.val → color n ≠ j.val →
      (0 < n ∧ (color (n - 1) = i.val ∨ color (n - 1) = j.val)) ∨
      (n + 1 < k ∧ (color (n + 1) = i.val ∨ color (n + 1) = j.val))) ↔ G.Adj (e i) (e j) :=
  iff_of_true hstep hG

/-- Boolean checker certifying that every prefix vertex `< B` is dominated inside the prefix
(optionally using `rightCol` as the color at index `B`) for every `adj`-edge pair `(i, j)`. -/
@[expose] def prefDomCheckBool (B m : ℕ) (adj : Fin m → Fin m → Bool) (pref : Fin B → ℕ)
    (rightCol : Option ℕ := none) : Bool :=
  (List.finRange m).all fun i ↦ (List.finRange m).all fun j ↦
    !(adj i j) || (List.finRange B).all fun n ↦
      pref n == i.val || pref n == j.val ||
      (if _h1 : 0 < n.val then
        pref ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ == i.val ||
        pref ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ == j.val
       else false) ||
      (if h2 : n.val + 1 < B then
        pref ⟨n.val + 1, h2⟩ == i.val || pref ⟨n.val + 1, h2⟩ == j.val
       else match rightCol with
         | some r => n.val + 1 == B && (r == i.val || r == j.val)
         | none => false)

/-- Boolean checker certifying that every suffix vertex `< S` is dominated inside the suffix
(optionally using `leftCol` as the color immediately before index `k - S`) for every
`adj`-edge pair `(i, j)`. -/
@[expose] def suffDomCheckBool (S m : ℕ) (adj : Fin m → Fin m → Bool) (suff : Fin S → ℕ)
    (leftCol : Option ℕ := none) : Bool :=
  (List.finRange m).all fun i ↦ (List.finRange m).all fun j ↦
    !(adj i j) || (List.finRange S).all fun s ↦
      suff s == i.val || suff s == j.val ||
      (if _h1 : 0 < s.val then
        suff ⟨s.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩ == i.val ||
        suff ⟨s.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩ == j.val
       else match leftCol with
         | some l => s.val == 0 && (l == i.val || l == j.val)
         | none => false) ||
      (if h2 : s.val + 1 < S then
        suff ⟨s.val + 1, h2⟩ == i.val || suff ⟨s.val + 1, h2⟩ == j.val
       else false)

/-- Boolean checker certifying that every `adj`-edge `(i, j)` uses at least one of the two
alternating colors `c₁, c₂`. -/
@[expose] def edgeCoverCheckBool (m c₁ c₂ : ℕ) (adj : Fin m → Fin m → Bool) : Bool :=
  (List.finRange m).all fun i ↦ (List.finRange m).all fun j ↦
    !(adj i j) || i.val == c₁ || i.val == c₂ || j.val == c₁ || j.val == c₂

private lemma prefDomCheckBool_spec {B m : ℕ} {adj : Fin m → Fin m → Bool}
    {pref : Fin B → ℕ} {rightCol : Option ℕ}
    (hok : prefDomCheckBool B m adj pref rightCol = true)
    {i j : Fin m} (hij : adj i j = true) (n : Fin B)
    (hni : pref n ≠ i.val) (hnj : pref n ≠ j.val) :
    (0 < n.val ∧ (pref ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ = i.val ∨
      pref ⟨n.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) n.isLt⟩ = j.val)) ∨
    (∃ h2 : n.val + 1 < B, pref ⟨n.val + 1, h2⟩ = i.val ∨ pref ⟨n.val + 1, h2⟩ = j.val) ∨
    (n.val + 1 = B ∧ ∃ r, rightCol = some r ∧ (r = i.val ∨ r = j.val)) := by
  rw [prefDomCheckBool, List.all_eq_true] at hok
  have h1 := List.all_eq_true.mp (hok i (List.mem_finRange i)) j (List.mem_finRange j)
  rw [hij, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
  have h2 := h1 n (List.mem_finRange n)
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h2
  rcases h2 with ((h2 | h2) | hleft) | hright
  · exact absurd (beq_iff_eq.mp h2) hni
  · exact absurd (beq_iff_eq.mp h2) hnj
  · split_ifs at hleft with hp
    simp only [Bool.or_eq_true, beq_iff_eq] at hleft
    exact Or.inl ⟨hp, hleft⟩
  · split_ifs at hright with hn
    · simp only [Bool.or_eq_true, beq_iff_eq] at hright
      exact Or.inr (Or.inl ⟨hn, hright⟩)
    · cases rightCol with
      | none => exact absurd hright Bool.false_ne_true
      | some r =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hright
        exact Or.inr (Or.inr ⟨hright.1, r, rfl, hright.2⟩)

private lemma suffDomCheckBool_spec {S m : ℕ} {adj : Fin m → Fin m → Bool}
    {suff : Fin S → ℕ} {leftCol : Option ℕ}
    (hok : suffDomCheckBool S m adj suff leftCol = true)
    {i j : Fin m} (hij : adj i j = true) (s : Fin S)
    (hsi : suff s ≠ i.val) (hsj : suff s ≠ j.val) :
    (0 < s.val ∧ (suff ⟨s.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩ = i.val ∨
      suff ⟨s.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩ = j.val)) ∨
    (s.val = 0 ∧ ∃ l, leftCol = some l ∧ (l = i.val ∨ l = j.val)) ∨
    (∃ h2 : s.val + 1 < S, suff ⟨s.val + 1, h2⟩ = i.val ∨ suff ⟨s.val + 1, h2⟩ = j.val) := by
  rw [suffDomCheckBool, List.all_eq_true] at hok
  have h1 := List.all_eq_true.mp (hok i (List.mem_finRange i)) j (List.mem_finRange j)
  rw [hij, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
  have h2 := h1 s (List.mem_finRange s)
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at h2
  rcases h2 with ((h2 | h2) | hleft) | hright
  · exact absurd (beq_iff_eq.mp h2) hsi
  · exact absurd (beq_iff_eq.mp h2) hsj
  · split_ifs at hleft with hp
    · simp only [Bool.or_eq_true, beq_iff_eq] at hleft
      exact Or.inl ⟨hp, hleft⟩
    · cases leftCol with
      | none => exact absurd hleft Bool.false_ne_true
      | some l =>
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hleft
        exact Or.inr (Or.inl ⟨hleft.1, l, rfl, hleft.2⟩)
  · split_ifs at hright with hn
    simp only [Bool.or_eq_true, beq_iff_eq] at hright
    exact Or.inr (Or.inr ⟨hn, hright⟩)

private lemma edgeCoverCheckBool_spec {m c₁ c₂ : ℕ} {adj : Fin m → Fin m → Bool}
    (hok : edgeCoverCheckBool m c₁ c₂ adj = true) {i j : Fin m} (hij : adj i j = true) :
    i.val = c₁ ∨ i.val = c₂ ∨ j.val = c₁ ∨ j.val = c₂ := by
  rw [edgeCoverCheckBool, List.all_eq_true] at hok
  have h := List.all_eq_true.mp (hok i (List.mem_finRange i)) j (List.mem_finRange j)
  rw [hij, Bool.not_true, Bool.false_or] at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h; tauto

/-- Proves the two-color domination step condition from decidable prefix/suffix checkers
(`prefDomCheckBool`, `suffDomCheckBool`, `edgeCoverCheckBool`) together with a middle-interval
adjacent-pair invariant. -/
lemma step_dom_of_prefix_suffix_bool {k m B S c₁ c₂ : ℕ} {V : Type*}
    {H : SimpleGraph V} [DecidableRel H.Adj] {e : Fin m ≃ V} (color : ℕ → ℕ)
    (prefColor : Fin B → ℕ) (suffColor : Fin S → ℕ)
    (rightCol leftCol : Option ℕ)
    (hk : B + S ≤ k)
    (hpref_eq : ∀ n : Fin B, color n.val = prefColor n)
    (hpref_ok : prefDomCheckBool B m (fun i j ↦ decide (H.Adj (e i) (e j)))
      prefColor rightCol = true)
    (hright_ok : ∀ r, rightCol = some r → B < k ∧ color B = r)
    (hsuff_eq : ∀ s : Fin S, color (k - S + s.val) = suffColor s)
    (hsuff_ok : suffDomCheckBool S m (fun i j ↦ decide (H.Adj (e i) (e j)))
      suffColor leftCol = true)
    (hleft_ok : ∀ l, leftCol = some l → 0 < k - S ∧ color (k - S - 1) = l)
    (hedge_ok : edgeCoverCheckBool m c₁ c₂ (fun i j ↦ decide (H.Adj (e i) (e j))) = true)
    (hmid : ∀ n : ℕ, B ≤ n → n + S < k →
      (color n = c₁ ∧ ((0 < n ∧ color (n - 1) = c₂) ∨ (n + 1 < k ∧ color (n + 1) = c₂))) ∨
      (color n = c₂ ∧ ((0 < n ∧ color (n - 1) = c₁) ∨ (n + 1 < k ∧ color (n + 1) = c₁))))
    {i j : Fin m} (hG : H.Adj (e i) (e j)) :
    (∀ n < k, color n ≠ i.val → color n ≠ j.val →
      (0 < n ∧ (color (n - 1) = i.val ∨ color (n - 1) = j.val)) ∨
      (n + 1 < k ∧ (color (n + 1) = i.val ∨ color (n + 1) = j.val))) ↔ H.Adj (e i) (e j) := by
  have hadj : decide (H.Adj (e i) (e j)) = true := decide_eq_true hG
  refine iff_of_true (fun n hn hni hnj ↦ ?_) hG
  by_cases hnB : n < B
  · have hni' : prefColor ⟨n, hnB⟩ ≠ i.val := by rwa [← hpref_eq ⟨n, hnB⟩]
    have hnj' : prefColor ⟨n, hnB⟩ ≠ j.val := by rwa [← hpref_eq ⟨n, hnB⟩]
    rcases prefDomCheckBool_spec hpref_ok hadj ⟨n, hnB⟩ hni' hnj' with
      ⟨h1, h2⟩ | ⟨h2, h3⟩ | ⟨hB, r, hr, hreq⟩
    · dsimp only at h2
      have hnp : (⟨n - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hnB⟩ : Fin B).val = n - 1 := rfl
      rw [← hpref_eq ⟨n - 1, _⟩, hnp] at h2; exact Or.inl ⟨h1, h2⟩
    · dsimp only at h3
      have hnp : (⟨n + 1, h2⟩ : Fin B).val = n + 1 := rfl
      rw [← hpref_eq ⟨n + 1, h2⟩, hnp] at h3; exact Or.inr ⟨by omega, h3⟩
    · obtain ⟨hBk, hcr⟩ := hright_ok r hr
      exact Or.inr ⟨by omega, by rw [hB, hcr]; exact hreq⟩
  · by_cases hnS : n + S < k
    · rcases hmid n (by omega) hnS with ⟨hc0, hnbr⟩ | ⟨hc0, hnbr⟩ <;>
        rcases edgeCoverCheckBool_spec hedge_ok hadj with hi | hi | hj | hj
      · exact absurd (hc0.trans hi.symm) hni
      · exact hnbr.imp (fun ⟨h0, h1⟩ ↦ ⟨h0, Or.inl (h1.trans hi.symm)⟩)
          (fun ⟨h0, h1⟩ ↦ ⟨h0, Or.inl (h1.trans hi.symm)⟩)
      · exact absurd (hc0.trans hj.symm) hnj
      · exact hnbr.imp (fun ⟨h0, h1⟩ ↦ ⟨h0, Or.inr (h1.trans hj.symm)⟩)
          (fun ⟨h0, h1⟩ ↦ ⟨h0, Or.inr (h1.trans hj.symm)⟩)
      · exact hnbr.imp (fun ⟨h0, h1⟩ ↦ ⟨h0, Or.inl (h1.trans hi.symm)⟩)
          (fun ⟨h0, h1⟩ ↦ ⟨h0, Or.inl (h1.trans hi.symm)⟩)
      · exact absurd (hc0.trans hi.symm) hni
      · exact hnbr.imp (fun ⟨h0, h1⟩ ↦ ⟨h0, Or.inr (h1.trans hj.symm)⟩)
          (fun ⟨h0, h1⟩ ↦ ⟨h0, Or.inr (h1.trans hj.symm)⟩)
      · exact absurd (hc0.trans hj.symm) hnj
    · have hs : n - (k - S) < S := by omega
      have hreq : k - S + (n - (k - S)) = n := by omega
      have hni' : suffColor ⟨n - (k - S), hs⟩ ≠ i.val := by
        rw [← hsuff_eq ⟨n - (k - S), hs⟩]; dsimp only; rwa [hreq]
      have hnj' : suffColor ⟨n - (k - S), hs⟩ ≠ j.val := by
        rw [← hsuff_eq ⟨n - (k - S), hs⟩]; dsimp only; rwa [hreq]
      rcases suffDomCheckBool_spec hsuff_ok hadj ⟨n - (k - S), hs⟩ hni' hnj' with
        ⟨h1, h2⟩ | ⟨hs0, l, hl, hleq⟩ | ⟨h2, h3⟩
      · dsimp only at h1 h2; rw [← hsuff_eq ⟨n - (k - S) - 1, _⟩] at h2
        have hreq1 : k - S + (n - (k - S) - 1) = n - 1 := by omega
        dsimp only at h2; rw [hreq1] at h2; exact Or.inl ⟨by omega, h2⟩
      · obtain ⟨hkS, hcl⟩ := hleft_ok l hl
        have hn_eq : n = k - S := by dsimp at hs0; omega
        exact Or.inl ⟨by rw [hn_eq]; exact hkS, by rw [hn_eq, hcl]; exact hleq⟩
      · dsimp only at h2 h3; rw [← hsuff_eq ⟨n - (k - S) + 1, h2⟩] at h3
        have hreq2 : k - S + (n - (k - S) + 1) = n + 1 := by omega
        dsimp only at h3; rw [hreq2] at h3; exact Or.inr ⟨by omega, h3⟩

/-- Specialization of `step_dom_of_prefix_suffix_bool` when the middle region `[B - 1, k - S)`
alternates strictly between `c₁` and `c₂` via `(n + shift) % 2 = 0`. -/
lemma step_dom_of_prefix_suffix_alt {k m B S c₁ c₂ shift : ℕ} {V : Type*}
    {H : SimpleGraph V} [DecidableRel H.Adj] {e : Fin m ≃ V} (color : ℕ → ℕ)
    (prefColor : Fin B → ℕ) (suffColor : Fin S → ℕ)
    (rightCol leftCol : Option ℕ)
    (hk : B + S ≤ k) (hB : 1 ≤ B)
    (hpref_eq : ∀ n : Fin B, color n.val = prefColor n)
    (hpref_ok : prefDomCheckBool B m (fun i j ↦ decide (H.Adj (e i) (e j)))
      prefColor rightCol = true)
    (hright_ok : ∀ r, rightCol = some r → B < k ∧ color B = r)
    (hsuff_eq : ∀ s : Fin S, color (k - S + s.val) = suffColor s)
    (hsuff_ok : suffDomCheckBool S m (fun i j ↦ decide (H.Adj (e i) (e j)))
      suffColor leftCol = true)
    (hleft_ok : ∀ l, leftCol = some l → 0 < k - S ∧ color (k - S - 1) = l)
    (hedge_ok : edgeCoverCheckBool m c₁ c₂ (fun i j ↦ decide (H.Adj (e i) (e j))) = true)
    (hmid : ∀ m : ℕ, B - 1 ≤ m → m + S < k →
      color m = if (m + shift) % 2 = 0 then c₁ else c₂)
    {i j : Fin m} (hG : H.Adj (e i) (e j)) :
    (∀ n < k, color n ≠ i.val → color n ≠ j.val →
      (0 < n ∧ (color (n - 1) = i.val ∨ color (n - 1) = j.val)) ∨
      (n + 1 < k ∧ (color (n + 1) = i.val ∨ color (n + 1) = j.val))) ↔ H.Adj (e i) (e j) := by
  refine step_dom_of_prefix_suffix_bool color prefColor suffColor rightCol leftCol hk
    hpref_eq hpref_ok hright_ok hsuff_eq hsuff_ok hleft_ok hedge_ok (fun n hnB hnS ↦ ?_) hG
  rw [hmid n (by omega) hnS, hmid (n - 1) (by omega) (by omega)]
  have h1 : n - 1 + shift + 1 = n + shift := by omega
  rcases Nat.mod_two_eq_zero_or_one (n - 1 + shift) with hm | hm
  · have hm2 : (n + shift) % 2 = 1 := by rw [← h1, Nat.add_mod, hm]
    simp only [hm2, Nat.one_ne_zero, ↓reduceIte, hm]
    exact Or.inr ⟨trivial, Or.inl ⟨by omega, trivial⟩⟩
  · have hm2 : (n + shift) % 2 = 0 := by rw [← h1, Nat.add_mod, hm]
    simp only [hm2, ↓reduceIte, hm, Nat.one_ne_zero]
    exact Or.inl ⟨trivial, Or.inl ⟨by omega, trivial⟩⟩

private lemma fin2_elim {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ i : Fin 2, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1

private lemma fin3_elim {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

private lemma fin4_elim {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i
  | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2 | ⟨3, _⟩ => h3

private lemma fin2_pairs {P : Fin 2 → Fin 2 → Prop} (h01 : P 0 1) :
    ∀ i j : Fin 2, i < j → P i j := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; have hij' : i < j := hij
  match i, j with
  | 0, 1 => exact h01 | 0, 0 | 1, 0 | 1, 1 => omega | _ + 2, _ => omega | _, _ + 2 => omega

private lemma fin3_pairs {P : Fin 3 → Fin 3 → Prop} (h01 : P 0 1) (h02 : P 0 2) (h12 : P 1 2) :
    ∀ i j : Fin 3, i < j → P i j := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; have hij' : i < j := hij
  match i, j with
  | 0, 1 => exact h01 | 0, 2 => exact h02 | 1, 2 => exact h12
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 => omega | _ + 3, _ => omega | _, _ + 3 => omega

private lemma fin4_pairs {P : Fin 4 → Fin 4 → Prop}
    (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3) (h12 : P 1 2) (h13 : P 1 3) (h23 : P 2 3) :
    ∀ i j : Fin 4, i < j → P i j := by
  intro ⟨i, hi⟩ ⟨j, hj⟩ hij; have hij' : i < j := hij
  match i, j with
  | 0, 1 => exact h01 | 0, 2 => exact h02 | 0, 3 => exact h03
  | 1, 2 => exact h12 | 1, 3 => exact h13 | 2, 3 => exact h23
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | 3, 0 | 3, 1 | 3, 2 | 3, 3 => omega
  | _ + 4, _ => omega | _, _ + 4 => omega

/-- Certifies `DefinesCPGraph k H` from an arithmetic coloring function `color : ℕ → ℕ` using
explicit range, surjectivity, non-domination, no-isolate, and ordered-pair coalition proofs. -/
lemma definesCPGraph_of_nat_color (k m : ℕ) {V : Type*} (H : SimpleGraph V)
    (e : Fin m ≃ V) (color : ℕ → ℕ)
    (hcol : ∀ n < k, color n < m)
    (hsurj : ∀ j : Fin m, ∃ n < k, color n = j.val)
    (hnd : ∀ i : Fin m, ¬ (pathGraph k).IsDominatingSet {x : Fin k | color x.val = i.val})
    (hnoiso : ∀ i : Fin m, ∃ j : Fin m, H.Adj (e i) (e j))
    (hadj : ∀ i j : Fin m, i < j →
      ((∀ n < k, color n ≠ i.val → color n ≠ j.val →
        (0 < n ∧ (color (n - 1) = i.val ∨ color (n - 1) = j.val)) ∨
        (n + 1 < k ∧ (color (n + 1) = i.val ∨ color (n + 1) = j.val))) ↔ H.Adj (e i) (e j))) :
    DefinesCPGraph k H := by
  let f : Fin k → Fin m := fun x ↦ ⟨color x.val, hcol x.val x.isLt⟩
  have hf : Function.Surjective f := fun j ↦ by
    obtain ⟨n, hn, hcn⟩ := hsurj j; exact ⟨⟨n, hn⟩, Fin.ext hcn⟩
  have hfib (i : Fin m) : ((fiber f i : Finset (Fin k)) : Set (Fin k)) =
      {x : Fin k | color x.val = i.val} := by rw [coe_fiber]; ext x; simp [f, Fin.ext_iff]
  have hlt_coal {i j : Fin m} (hij : i < j) :
      (pathGraph k).IsCoalition (fiber f i : Set (Fin k)) (fiber f j : Set (Fin k)) ↔
        H.Adj (e i) (e j) := by
    rw [hfib i, hfib j, SimpleGraph.isCoalition_iff]
    have hdisj : Disjoint {x : Fin k | color x.val = i.val} {x : Fin k | color x.val = j.val} :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ Fin.ne_of_lt hij (Fin.ext (h1.symm.trans h2))
    have hunion : ({x : Fin k | color x.val = i.val} ∪ {x : Fin k | color x.val = j.val}) =
        {x : Fin k | color x.val = i.val ∨ color x.val = j.val} := rfl
    rw [hunion, isDominatingSet_pathGraph_color_iff]
    exact ⟨fun ⟨_, _, _, hdom⟩ ↦ (hadj i j hij).mp hdom,
      fun h ↦ ⟨hdisj, hnd i, hnd j, (hadj i j hij).mpr h⟩⟩
  refine definesCPGraph_of_surj f hf e
    (fun j hdom ↦ absurd (hfib j ▸ hdom) (hnd j)) (fun j _ ↦ hnoiso j) (fun i j ↦ ?_)
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hlt_coal hij
  · exact iff_of_false (fun h ↦ h.ne rfl) (H.loopless.irrefl _)
  · exact ⟨fun h ↦ (hlt_coal hji).mp h.symm |>.symm, fun h ↦ ((hlt_coal hji).mpr h.symm).symm⟩

end Builders

/-! ### 2. Small Paths and Non-Definability -/

section SmallPaths

/-- The path $P_1$ defines the complete graph $K_1$. -/
theorem definesCPGraph_one_top_fin_one : DefinesCPGraph 1 (⊤ : SimpleGraph (Fin 1)) :=
  definesCPGraph_of_surj (fun _ : Fin 1 ↦ (0 : Fin 1)) (by decide) (Equiv.refl (Fin 1))
    (by decide) (by decide) (by decide)

/-- For $k \ge 2$, the path $P_k$ does not define $K_1$. -/
theorem not_definesCPGraph_top_fin_one_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    ¬ DefinesCPGraph k (⊤ : SimpleGraph (Fin 1)) := by
  rintro ⟨π, hπ, ⟨e⟩⟩
  have h1 : Fintype.card π.parts = 1 := by simpa using Fintype.card_congr e.toEquiv
  have h2 : 2 ≤ π.parts.card :=
    SimpleGraph.two_le_card_parts_of_isCoalitionPartition (by simpa using hk) hπ
  rw [Fintype.card_coe] at h1; omega

/-- The path $P_2$ defines the empty $2$-vertex graph $\overline{K_2}$. -/
theorem definesCPGraph_two_bot_fin_two : DefinesCPGraph 2 (⊥ : SimpleGraph (Fin 2)) :=
  definesCPGraph_of_surj (id : Fin 2 → Fin 2) (by decide) (Equiv.refl (Fin 2))
    (by decide) (by decide) (by decide)

/-- The path $P_3$ defines $K_1 \cup K_2$. -/
theorem definesCPGraph_three_k1_union_k2 :
    DefinesCPGraph 3 ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))) :=
  definesCPGraph_of_surj (id : Fin 3 → Fin 3) (by decide)
    (Equiv.mk (fun | 0 => .inr 0 | 1 => .inl 0 | 2 => .inr 1)
      (fun | .inl _ => 1 | .inr 0 => 0 | .inr 1 => 2) (by decide) (by decide))
    (by decide) (by decide) (by decide)

private lemma not_isDominatingSet_singleton_pathGraph {k : ℕ} (hk : 4 ≤ k) (u : Fin k) :
    ¬ (pathGraph k).IsDominatingSet ({u} : Set (Fin k)) := by
  intro hdom
  by_cases hu : u.val ≤ 1
  · obtain ⟨v, hv, hadj⟩ := hdom ⟨3, by omega⟩ (by simp [Fin.ext_iff]; omega)
    rw [Set.mem_singleton_iff.mp hv, pathGraph_adj] at hadj; dsimp only at hadj; omega
  · obtain ⟨v, hv, hadj⟩ := hdom ⟨0, by omega⟩ (by simp [Fin.ext_iff]; omega)
    rw [Set.mem_singleton_iff.mp hv, pathGraph_adj] at hadj; dsimp only at hadj; omega

private lemma not_definesCPGraph_of_exists_isolated {k : ℕ} (hk : 4 ≤ k) {V : Type*}
    {G : SimpleGraph V} (v₀ : V) (hiso : ∀ w : V, ¬ G.Adj v₀ w) :
    ¬ DefinesCPGraph k G := by
  rintro ⟨π, hπ, ⟨e⟩⟩
  let A : π.parts := e.symm v₀
  have hdom : (pathGraph k).IsDominatingSet (A.1 : Set (Fin k)) := by
    by_contra hnd
    obtain ⟨B, hB, hcoal⟩ := hπ.1 A.1 A.2 hnd
    have hadj : G.Adj (e A) (e ⟨B, hB⟩) := e.map_rel_iff.mpr hcoal
    exact hiso (e ⟨B, hB⟩) ((e.apply_symm_apply v₀) ▸ hadj)
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hπ.2 A.1 A.2 hdom)
  exact not_isDominatingSet_singleton_pathGraph hk u (by simpa [hu] using hdom)

/-- For $k \ge 4$, the path $P_k$ does not define $\overline{K_2}$. -/
theorem not_definesCPGraph_bot_fin_two_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    ¬ DefinesCPGraph k (⊥ : SimpleGraph (Fin 2)) :=
  not_definesCPGraph_of_exists_isolated hk 0 fun _ h ↦ h

/-- For $k \ge 4$, the path $P_k$ does not define $K_1 \cup K_2$. -/
theorem not_definesCPGraph_k1_union_k2_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    ¬ DefinesCPGraph k ((⊤ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))) :=
  not_definesCPGraph_of_exists_isolated hk (.inl 0) fun w h ↦ by
    rcases w with w | w
    · exact h (Subsingleton.elim 0 w)
    · exact SimpleGraph.not_adj_sum_inl_inr _ _ h

/-- For $1 \le k \le 3$, none of the last $14$ graphs in `cpGraphFamily` (`i.val ≥ 4`) is
defined by $P_k$. -/
theorem not_definesCPGraph_of_le_three {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) {i : Fin 18}
    (hi : 4 ≤ i.val) : ¬ DefinesCPGraph k (cpGraphFamily i).2 := by
  rintro ⟨π, _, ⟨e⟩⟩
  have hcard : Fintype.card (cpGraphFamily i).1 = π.parts.card := by
    simpa using (Fintype.card_congr e.toEquiv).symm
  have hle : π.parts.card ≤ k := by simpa using π.card_parts_le_card
  have hge4 : ∀ j : Fin 18, 6 ≤ j.val → 4 ≤ Fintype.card (cpGraphFamily j).1 := by decide
  have h3 : ∀ j : Fin 18, j.val = 4 ∨ j.val = 5 → Fintype.card (cpGraphFamily j).1 = 3 := by
    decide
  by_cases hi6 : 6 ≤ i.val
  · have := hge4 i hi6; omega
  · have hc3 := h3 i (by omega)
    have hk3' : k = 3 := by omega
    subst hk3'
    have hnoiso3 : ∀ {G : SimpleGraph (Fin 3)}, (∀ v : Fin 3, ∃ w : Fin 3, G.Adj v w) →
        ∀ (π' : Finpartition (Finset.univ : Finset (Fin 3)))
          (e' : (pathGraph 3).coalitionGraph π' ≃g G), False := fun hnoiso' π' e' ↦ by
      obtain ⟨A₀, hA₀, h1⟩ := π'.exists_mem (Finset.mem_univ (1 : Fin 3))
      have hdom : (pathGraph 3).IsDominatingSet (A₀ : Set (Fin 3)) := fun u hu ↦ by
        fin_cases u
        · exact ⟨1, h1, by decide⟩
        · exact absurd h1 hu
        · exact ⟨1, h1, by decide⟩
      obtain ⟨w, hw⟩ := hnoiso' (e' ⟨A₀, hA₀⟩)
      have hadj : ((pathGraph 3).coalitionGraph π').Adj ⟨A₀, hA₀⟩ (e'.symm w) :=
        e'.map_rel_iff.mp (by simpa using hw)
      exact hadj.not_isDominatingSet_left hdom
    rcases (by omega : i.val = 4 ∨ i.val = 5) with hi4 | hi5
    · have hi4' : i = ⟨4, by decide⟩ := Fin.ext hi4; subst hi4'
      exact hnoiso3 (G := pathGraph 3) (by decide) π e
    · have hi5' : i = ⟨5, by decide⟩ := Fin.ext hi5; subst hi5'
      exact hnoiso3 (G := (⊤ : SimpleGraph (Fin 3))) (by decide) π e

end SmallPaths

/-! ### 3. Paths of Order at Least Four and Five -/

section OrderFourFive

private def k2Color (k n : ℕ) : ℕ := if n < k / 2 then 0 else 1

/-- For $k \ge 4$, the path $P_k$ defines $K_2$. -/
theorem definesCPGraph_top_fin_two_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    DefinesCPGraph k (⊤ : SimpleGraph (Fin 2)) := by
  refine definesCPGraph_of_nat_color k 2 (⊤ : SimpleGraph (Fin 2)) (Equiv.refl (Fin 2))
    (k2Color k) (fun n _ ↦ by dsimp only [k2Color]; split_ifs <;> omega)
    (fin2_elim ⟨0, by omega, by dsimp [k2Color]; split_ifs <;> omega⟩
      ⟨k - 1, by omega, by dsimp [k2Color]; split_ifs <;> omega⟩)
    (fin2_elim
      (not_dom_of_witness _ _ (k - 1) (by omega)
        (fun c hc ↦ by dsimp [k2Color] at hc; split_ifs at hc <;> omega)
        (fun _ c hc ↦ by dsimp [k2Color] at hc; split_ifs at hc <;> omega)
        (fun hlt _ _ ↦ absurd hlt (by omega)))
      (not_dom_of_witness _ _ 0 (by omega)
        (fun c hc ↦ by dsimp [k2Color] at hc; split_ifs at hc <;> omega)
        (fun hlt _ _ ↦ absurd hlt (by omega))
        (fun _ c hc ↦ by dsimp [k2Color] at hc; split_ifs at hc <;> omega)))
    (by decide)
    (fin2_pairs (step_dom_iff_of_adj (k2Color k) (by decide) fun n hn hni hnj ↦ by
      by_cases hlt : n < k / 2
      · have : k2Color k n = 0 := by simp [k2Color, hlt]
        exact absurd this hni
      · have : k2Color k n = 1 := by simp [k2Color, hlt]
        exact absurd this hnj))

private def p3Color (n : ℕ) : ℕ := if n ≤ 1 then 0 else if n % 2 = 0 then 1 else 2

/-- For $k \ge 4$, the path $P_k$ defines $P_3$. -/
theorem definesCPGraph_pathGraph_three_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    DefinesCPGraph k (pathGraph 3) := by
  have hcol : ∀ n < k, p3Color n < 3 := fun n _ ↦ by dsimp [p3Color]; split_ifs <;> omega
  have hstep : ∀ (j : ℕ), (j = 1 ∨ j = 2) → ∀ n < k, p3Color n ≠ 0 → p3Color n ≠ j →
      (0 < n ∧ (p3Color (n - 1) = 0 ∨ p3Color (n - 1) = j)) ∨
      (n + 1 < k ∧ (p3Color (n + 1) = 0 ∨ p3Color (n + 1) = j)) := fun j hj n hn h0 hnj ↦ by
    have hn2 : 2 ≤ n := by
      by_contra hlt; have : p3Color n = 0 := by simp [p3Color, (by omega : n ≤ 1)]
      exact h0 this
    refine Or.inl ⟨by omega, ?_⟩
    by_cases hn2eq : n = 2
    · subst hn2eq; exact Or.inl (by decide)
    · rcases hj with rfl | rfl <;> (dsimp only [p3Color] at hnj ⊢; split_ifs at hnj ⊢ <;> omega)
  refine definesCPGraph_of_nat_color k 3 (pathGraph 3) (Equiv.swap (0 : Fin 3) 1) p3Color hcol
    (fin3_elim ⟨0, by omega, rfl⟩ ⟨2, by omega, rfl⟩ ⟨3, by omega, rfl⟩)
    (fin3_elim
      (not_dom_of_witness _ _ 3 (by omega) (fun _ h ↦ by rw [← h]; decide)
        (fun _ _ h ↦ by rw [← h]; decide) (fun _ _ h ↦ by rw [← h]; decide))
      (not_dom_of_witness _ _ 0 (by omega) (fun _ h ↦ by rw [← h]; decide)
        (fun h _ _ ↦ absurd h (by omega)) (fun _ _ h ↦ by rw [← h]; decide))
      (not_dom_of_witness _ _ 0 (by omega) (fun _ h ↦ by rw [← h]; decide)
        (fun h _ _ ↦ absurd h (by omega)) (fun _ _ h ↦ by rw [← h]; decide)))
    (by decide)
    (fin3_pairs
      (step_dom_iff_of_adj p3Color (by decide) (hstep 1 (Or.inl rfl)))
      (step_dom_iff_of_adj p3Color (by decide) (hstep 2 (Or.inr rfl)))
      (not_step_dom_iff_of_witness p3Color (by decide) 0 (by omega)
        (fun _ h ↦ by rw [← h]; decide) (fun h _ _ ↦ absurd h (by omega))
        (fun _ _ h ↦ by rw [← h]; decide)))

private def c4Color (n : ℕ) : ℕ :=
  match n with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | n + 4 => if (n + 4) % 2 = 0 then 2 else 3

/-- For $k \ge 4$, the path $P_k$ defines $C_4$. -/
theorem definesCPGraph_cycleGraph_four_of_four_le {k : ℕ} (hk : 4 ≤ k) :
    DefinesCPGraph k (cycleGraph 4) := by
  let pref : Fin 4 → ℕ := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 3
  let adjMat : Fin 4 → Fin 4 → Bool :=
    fun i j ↦ decide ((cycleGraph 4).Adj (Equiv.swap (1 : Fin 4) 2 i) (Equiv.swap (1 : Fin 4) 2 j))
  have hadj_pos {i j : Fin 4}
      (hG : (cycleGraph 4).Adj (Equiv.swap (1 : Fin 4) 2 i) (Equiv.swap (1 : Fin 4) 2 j)) :=
    step_dom_of_prefix_suffix_alt (B := 4) (S := 0) (c₁ := 2) (c₂ := 3) (shift := 0) c4Color
      pref Fin.elim0 none none (by omega) (by omega)
      (fun ⟨n, hn⟩ ↦ by
        rcases n with _ | _ | _ | _ | _
        · rfl
        · rfl
        · rfl
        · rfl
        · exfalso; omega)
      (by decide : prefDomCheckBool 4 4 adjMat pref none = true)
      (fun _ hr ↦ by cases hr)
      (fun s ↦ Fin.elim0 s) (by decide : suffDomCheckBool 0 4 adjMat Fin.elim0 none = true)
      (fun _ hl ↦ by cases hl)
      (by decide : edgeCoverCheckBool 4 2 3 adjMat = true)
      (fun m hm _ ↦ by
        obtain ⟨d, rfl⟩ : ∃ d, m = d + 3 := ⟨m - 3, by omega⟩
        rcases d with _ | d <;> rfl)
      hG
  refine definesCPGraph_of_nat_color k 4 (cycleGraph 4) (Equiv.swap (1 : Fin 4) 2) c4Color
    (fun n _ ↦ by rcases n with _ | _ | _ | _ | n <;> dsimp [c4Color] <;>
      first | omega | (split_ifs <;> omega))
    (fin4_elim ⟨0, by omega, rfl⟩ ⟨1, by omega, rfl⟩ ⟨2, by omega, rfl⟩ ⟨3, by omega, rfl⟩)
    (fin4_elim
      (not_dom_of_witness _ _ 3 (by omega) (fun _ h ↦ by rw [← h]; decide)
        (fun _ _ h ↦ by rw [← h]; decide) (fun _ _ h ↦ by rw [← h]; decide))
      (not_dom_of_witness _ _ 3 (by omega) (fun _ h ↦ by rw [← h]; decide)
        (fun _ _ h ↦ by rw [← h]; decide) (fun _ _ h ↦ by rw [← h]; decide))
      (not_dom_of_witness _ _ 0 (by omega) (fun _ h ↦ by rw [← h]; decide)
        (fun h _ _ ↦ absurd h (by omega)) (fun _ _ h ↦ by rw [← h]; decide))
      (not_dom_of_witness _ _ 0 (by omega) (fun _ h ↦ by rw [← h]; decide)
        (fun h _ _ ↦ absurd h (by omega)) (fun _ _ h ↦ by rw [← h]; decide)))
    (by decide)
    (fin4_pairs
      (not_step_dom_iff_of_witness c4Color (by decide) 3 (by omega)
        (fun _ h ↦ by rw [← h]; decide) (fun _ _ h ↦ by rw [← h]; decide)
        (fun _ _ h ↦ by rw [← h]; decide))
      (hadj_pos (by decide)) (hadj_pos (by decide)) (hadj_pos (by decide)) (hadj_pos (by decide))
      (not_step_dom_iff_of_witness c4Color (by decide) 0 (by omega)
        (fun _ h ↦ by rw [← h]; decide) (fun h _ _ ↦ absurd h (by omega))
        (fun _ _ h ↦ by rw [← h]; decide)))

private def panThreeEquiv : Fin 4 ≃ Option (Fin 3) :=
  Equiv.mk (fun | 0 => some 0 | 1 => some 1 | 2 => none | 3 => some 2)
    (fun | none => 2 | some 0 => 0 | some 1 => 1 | some 2 => 3) (by decide) (by decide)

private def pan3EvenColor (k n : ℕ) : ℕ :=
  if n = k - 3 then 2 else if n = 2 then 3 else if n = k - 2 then 3
  else if n = 1 then 1 else if n = 0 then 0 else if n = k - 1 then 0
  else if n % 2 = 1 then 0 else 1

private lemma definesCPGraph_panGraph_three_even {k : ℕ} (hk : 8 ≤ k) (hpar : k % 2 = 0) :
    DefinesCPGraph k (panGraph 3) := by
  let pref : Fin 4 → ℕ := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 0
  let suff : Fin 4 → ℕ := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 0
  let adjMat : Fin 4 → Fin 4 → Bool :=
    fun i j ↦ decide ((panGraph 3).Adj (panThreeEquiv i) (panThreeEquiv j))
  have hmid : ∀ m : ℕ, 3 ≤ m → m + 4 < k →
      pan3EvenColor k m = if (m + 1) % 2 = 0 then 0 else 1 := fun m hm3 hm4 ↦ by
    dsimp only [pan3EvenColor]; split_ifs <;> omega
  have hc_end1 : pan3EvenColor k (k - 1) = 0 := by dsimp [pan3EvenColor]; split_ifs <;> omega
  have hc_end2 : pan3EvenColor k (k - 2) = 3 := by dsimp [pan3EvenColor]; split_ifs <;> omega
  have hc_end3 : pan3EvenColor k (k - 3) = 2 := by dsimp [pan3EvenColor]; split_ifs <;> omega
  have hc_end4 : pan3EvenColor k (k - 4) = 1 := by dsimp [pan3EvenColor]; split_ifs <;> omega
  have hc_end5 : pan3EvenColor k (k - 5) = 0 := by
    have : (k - 5 + 1) % 2 = 0 := by omega
    rw [hmid (k - 5) (by omega) (by omega), this]; rfl
  have hadj_pos {i j : Fin 4} (hG : (panGraph 3).Adj (panThreeEquiv i) (panThreeEquiv j)) :=
    step_dom_of_prefix_suffix_alt (B := 4) (S := 4) (c₁ := 0) (c₂ := 1) (shift := 1)
      (pan3EvenColor k) pref suff (some 1) (some 0) (by omega) (by omega)
      (fun ⟨n, hn⟩ ↦ by
        rcases n with _ | _ | _ | _ | _ <;>
          first | exfalso; omega | (dsimp [pan3EvenColor, pref]; split_ifs <;> omega))
      (by decide : prefDomCheckBool 4 4 adjMat pref (some 1) = true)
      (fun r hr ↦ ⟨by omega, by
        cases hr; dsimp [pan3EvenColor]; split_ifs <;> omega⟩)
      (fun ⟨s, hs⟩ ↦ by
        rcases s with _ | _ | _ | _ | _ <;>
          first | exfalso; omega | (dsimp [pan3EvenColor, suff]; split_ifs <;> omega))
      (by decide : suffDomCheckBool 4 4 adjMat suff (some 0) = true)
      (fun l hl ↦ ⟨by omega, by
        cases hl; rw [show k - 4 - 1 = k - 5 by omega]; exact hc_end5⟩)
      (by decide : edgeCoverCheckBool 4 0 1 adjMat = true) hmid hG
  refine definesCPGraph_of_nat_color k 4 (panGraph 3) panThreeEquiv (pan3EvenColor k)
    (fun n _ ↦ by dsimp [pan3EvenColor]; split_ifs <;> omega)
    (fin4_elim ⟨0, by omega, by dsimp [pan3EvenColor]; split_ifs <;> omega⟩
      ⟨1, by omega, by dsimp [pan3EvenColor]; split_ifs <;> omega⟩
      ⟨k - 3, by omega, hc_end3⟩ ⟨2, by omega, by dsimp [pan3EvenColor]; split_ifs <;> omega⟩)
    (fin4_elim
      (not_dom_of_witness _ _ (k - 3) (by omega) (fun _ h ↦ by omega)
        (fun _ _ h ↦ by rw [show k - 3 - 1 = k - 4 by omega] at h; omega)
        (fun _ _ h ↦ by rw [show k - 3 + 1 = k - 2 by omega] at h; omega))
      (not_dom_of_witness _ _ (k - 2) (by omega) (fun _ h ↦ by omega)
        (fun _ _ h ↦ by rw [show k - 2 - 1 = k - 3 by omega] at h; omega)
        (fun _ _ h ↦ by rw [show k - 2 + 1 = k - 1 by omega] at h; omega))
      (not_dom_of_witness _ _ 0 (by omega)
        (fun _ h ↦ by dsimp [pan3EvenColor] at h; split_ifs at h <;> omega)
        (fun h _ _ ↦ absurd h (by omega))
        (fun _ _ h ↦ by dsimp [pan3EvenColor] at h; split_ifs at h <;> omega))
      (not_dom_of_witness _ _ (k - 4) (by omega) (fun _ h ↦ by omega)
        (fun _ _ h ↦ by rw [show k - 4 - 1 = k - 5 by omega] at h; omega)
        (fun _ _ h ↦ by rw [show k - 4 + 1 = k - 3 by omega] at h; omega)))
    (by decide)
    (fin4_pairs (hadj_pos (by decide)) (hadj_pos (by decide)) (hadj_pos (by decide))
      (not_step_dom_iff_of_witness (pan3EvenColor k) (by decide) (k - 1) (by omega)
        (fun _ h ↦ by omega)
        (fun _ _ h ↦ by rw [show k - 1 - 1 = k - 2 by omega] at h; omega)
        (fun hlt _ _ ↦ absurd hlt (by omega)))
      (hadj_pos (by decide))
      (not_step_dom_iff_of_witness (pan3EvenColor k) (by decide) 0 (by omega)
        (fun _ h ↦ by dsimp [pan3EvenColor] at h; split_ifs at h <;> omega)
        (fun h _ _ ↦ absurd h (by omega))
        (fun _ _ h ↦ by dsimp [pan3EvenColor] at h; split_ifs at h <;> omega)))

private def pan3OddColor (k n : ℕ) : ℕ :=
  if n = k - 3 then 2 else if n = k - 2 then 3 else if n = k - 1 then 0
  else if n % 2 = 0 then 0 else 1

private lemma definesCPGraph_panGraph_three_odd {k : ℕ} (hk : 7 ≤ k) (hpar : k % 2 = 1) :
    DefinesCPGraph k (panGraph 3) := by
  let pref : Fin 2 → ℕ := fun | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 1
  let suff : Fin 4 → ℕ := fun | ⟨0, _⟩ => 1 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 3 | ⟨3, _⟩ => 0
  let adjMat : Fin 4 → Fin 4 → Bool :=
    fun i j ↦ decide ((panGraph 3).Adj (panThreeEquiv i) (panThreeEquiv j))
  have hmid : ∀ m : ℕ, 1 ≤ m → m + 4 < k →
      pan3OddColor k m = if (m + 0) % 2 = 0 then 0 else 1 := fun m hm1 hm4 ↦ by
    dsimp only [pan3OddColor]; split_ifs <;> omega
  have hc_end1 : pan3OddColor k (k - 1) = 0 := by dsimp [pan3OddColor]; split_ifs <;> omega
  have hc_end2 : pan3OddColor k (k - 2) = 3 := by dsimp [pan3OddColor]; split_ifs <;> omega
  have hc_end3 : pan3OddColor k (k - 3) = 2 := by dsimp [pan3OddColor]; split_ifs <;> omega
  have hc_end4 : pan3OddColor k (k - 4) = 1 := by dsimp [pan3OddColor]; split_ifs <;> omega
  have hc_end5 : pan3OddColor k (k - 5) = 0 := by
    have : (k - 5 + 0) % 2 = 0 := by omega
    rw [hmid (k - 5) (by omega) (by omega), this]; rfl
  have hadj_pos {i j : Fin 4} (hG : (panGraph 3).Adj (panThreeEquiv i) (panThreeEquiv j)) :=
    step_dom_of_prefix_suffix_alt (B := 2) (S := 4) (c₁ := 0) (c₂ := 1) (shift := 0)
      (pan3OddColor k) pref suff (some 0) (some 0) (by omega) (by omega)
      (fun ⟨n, hn⟩ ↦ by
        rcases n with _ | _ | _ <;>
          first | exfalso; omega | (dsimp [pan3OddColor, pref]; split_ifs <;> omega))
      (by decide : prefDomCheckBool 2 4 adjMat pref (some 0) = true)
      (fun r hr ↦ ⟨by omega, by
        cases hr; dsimp [pan3OddColor]; split_ifs <;> omega⟩)
      (fun ⟨s, hs⟩ ↦ by
        rcases s with _ | _ | _ | _ | _ <;>
          first | exfalso; omega | (dsimp [pan3OddColor, suff]; split_ifs <;> omega))
      (by decide : suffDomCheckBool 4 4 adjMat suff (some 0) = true)
      (fun l hl ↦ ⟨by omega, by
        cases hl; rw [show k - 4 - 1 = k - 5 by omega]; exact hc_end5⟩)
      (by decide : edgeCoverCheckBool 4 0 1 adjMat = true) hmid hG
  refine definesCPGraph_of_nat_color k 4 (panGraph 3) panThreeEquiv (pan3OddColor k)
    (fun n _ ↦ by dsimp [pan3OddColor]; split_ifs <;> omega)
    (fin4_elim ⟨0, by omega, by dsimp [pan3OddColor]; split_ifs <;> omega⟩
      ⟨1, by omega, by dsimp [pan3OddColor]; split_ifs <;> omega⟩
      ⟨k - 3, by omega, hc_end3⟩ ⟨k - 2, by omega, hc_end2⟩)
    (fin4_elim
      (not_dom_of_witness _ _ (k - 3) (by omega) (fun _ h ↦ by omega)
        (fun _ _ h ↦ by rw [show k - 3 - 1 = k - 4 by omega] at h; omega)
        (fun _ _ h ↦ by rw [show k - 3 + 1 = k - 2 by omega] at h; omega))
      (not_dom_of_witness _ _ (k - 2) (by omega) (fun _ h ↦ by omega)
        (fun _ _ h ↦ by rw [show k - 2 - 1 = k - 3 by omega] at h; omega)
        (fun _ _ h ↦ by rw [show k - 2 + 1 = k - 1 by omega] at h; omega))
      (not_dom_of_witness _ _ 0 (by omega)
        (fun _ h ↦ by dsimp [pan3OddColor] at h; split_ifs at h <;> omega)
        (fun h _ _ ↦ absurd h (by omega))
        (fun _ _ h ↦ by dsimp [pan3OddColor] at h; split_ifs at h <;> omega))
      (not_dom_of_witness _ _ 0 (by omega)
        (fun _ h ↦ by dsimp [pan3OddColor] at h; split_ifs at h <;> omega)
        (fun h _ _ ↦ absurd h (by omega))
        (fun _ _ h ↦ by dsimp [pan3OddColor] at h; split_ifs at h <;> omega)))
    (by decide)
    (fin4_pairs (hadj_pos (by decide)) (hadj_pos (by decide)) (hadj_pos (by decide))
      (not_step_dom_iff_of_witness (pan3OddColor k) (by decide) (k - 1) (by omega)
        (fun _ h ↦ by omega)
        (fun _ _ h ↦ by rw [show k - 1 - 1 = k - 2 by omega] at h; omega)
        (fun hlt _ _ ↦ absurd hlt (by omega)))
      (hadj_pos (by decide))
      (not_step_dom_iff_of_witness (pan3OddColor k) (by decide) 0 (by omega)
        (fun _ h ↦ by dsimp [pan3OddColor] at h; split_ifs at h <;> omega)
        (fun h _ _ ↦ absurd h (by omega))
        (fun _ _ h ↦ by dsimp [pan3OddColor] at h; split_ifs at h <;> omega)))

/-- For $k \ge 5$, the path $P_k$ defines $F_1$ (`panGraph 3`). -/
theorem definesCPGraph_panGraph_three_of_five_le {k : ℕ} (hk : 5 ≤ k) :
    DefinesCPGraph k (panGraph 3) := by
  by_cases hk5 : k = 5
  · subst hk5
    refine definesCPGraph_of_surj
      (fun x : Fin 5 ↦ if x.val = 2 then 2 else if x.val = 3 then 3
        else if x.val = 4 ∨ x.val % 2 = 0 then 0 else 1)
      (by decide) panThreeEquiv (by decide) (by decide) (by decide)
  by_cases hk6 : k = 6
  · subst hk6
    refine definesCPGraph_of_surj
      (fun x : Fin 6 ↦ if x.val = 0 ∨ x.val = 4 then 0 else if x.val = 2 ∨ x.val = 5 then 1
        else if x.val = 3 then 2 else 3)
      (by decide) panThreeEquiv (by decide) (by decide) (by decide)
  by_cases hpar : k % 2 = 0
  · exact definesCPGraph_panGraph_three_even (by omega) hpar
  · exact definesCPGraph_panGraph_three_odd (by omega) (by omega)

end OrderFourFive

end Papers.arxiv_2111_08945
