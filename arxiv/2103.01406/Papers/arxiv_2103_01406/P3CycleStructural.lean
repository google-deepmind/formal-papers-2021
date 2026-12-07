module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe, "The
   Secure Domination Number of Cartesian Products of Small Graphs with Paths and Cycles",
   arXiv:2103.01406, https://arxiv.org/abs/2103.01406. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01406.P3CycleLemmas

/-!
# Structural Exclusions for $P_3 \mathbin{\square} C_k$: `m_3 = 0`, `011`, and `m_0 ≥ 2`

Proofs of the core Section 7 structural lemmas for $P_3 \mathbin{\square} C_k$ (`3 ≤ k`,
$k \equiv 1 \pmod{3}$, $|S| = k + 1$, $\gamma_s(P_3 \mathbin{\square} C_{k - 3}) = k - 1$):
absence of type-`3` copies (`\label{lem-P3Cnm3}`), forbidden `011` windows (`\label{lem-P3Cn011}`),
and the lower bound $m_0 \ge 2$ on empty copies (`\label{lem-P3Cnm02}`, in both the sharp
$k \ge 14$ / $k \ge 15$ form and the $k \ge 29$ form stated in the paper), formalized in Lean with
standard Lean axioms.

## Main declarations

- `typeCount_three_eq_zero_of_card_eq_succ` (`\label{lem-P3Cnm3}`): $m_3 = 0$.
- `not_pattern_zero_one_one` (`\label{lem-P3Cn011}`): forbidden `011` pattern.
- `two_le_typeCount_zero_of_fourteen_le`, `two_le_typeCount_zero_of_fifteen_le`,
  `two_le_typeCount_zero_of_twenty_nine_le` (`\label{lem-P3Cnm02}`): $m_0 \ge 2$.

## Source correspondence

- Section 7 (`P_3 \Box C_n`): `\label{lem-P3Cnm3}`, `\label{lem-P3Cn011}`,
  `\label{fig-P3Cn011}`, `\label{lem-P3Cnm02}` (`sdresultsels.tex`, lines 580–612).

## Formalization notes

- **`\label{lem-P3Cnm3}` ($k - l$ range)**: In `arXiv:2103.01406v2` (line 582), the proof cites
  `\label{lem-smoothing}` while writing $|S| \ge \gamma_s(P_3 \mathbin{\square} P_{k - l}) + l$
  and $k - l \in \{4, 7\}$ (the non-trivial equality locus for $P_3 \mathbin{\square} C_{k - l}$,
  whereas $P_3 \mathbin{\square} P_m$ achieves $m + 1$ for $m \le 7$ and $m = 9$, and under the
  paper's unshifted `\label{thm-P3Pn}` for $m \le 8$ and $m = 10$). Using `cycle_trim_to_path` and
  the verified formula for $\gamma_s(P_3 \mathbin{\square} P_m)$,
  `typeCount_three_eq_zero_of_card_eq_succ` holds unconditionally for all $k \ge 3$ with
  $k \equiv 1 \pmod{3}$ and $\gamma_s(P_3 \mathbin{\square} C_{k - 3}) = k - 1$.
- **`\label{lem-P3Cnm02}` (internal reference and sharp bound)**: In `arXiv:2103.01406v2`
  (line 611), the proof cites `\label{lem-P3Cnm02}` in place of `\label{lem-P3Cn1s}` and
  deduces $k \le 14$ when $m_0 = 1$ (in fact $k \le 13$). We prove the sharp bound for all
  $k \ge 14$ (`two_le_typeCount_zero_of_fourteen_le`) and $k \ge 15$
  (`two_le_typeCount_zero_of_fifteen_le`, matching the paper's bound $k \le 14$) as well as the
  stated $k \ge 29$ version (`two_le_typeCount_zero_of_twenty_nine_le`).
-/

public section

namespace Papers.arxiv_2103_01406

open SimpleGraph

section StructuralSection7

private lemma not_window_k13_l4_bool :
    ([1, 2, 4] : List (Fin 8)).all (fun m₁ ↦
      (List.finRange 8).all fun x ↦ (List.finRange 8).all fun y ↦
        !(fastWindowInterior [x, 2, 0, 7, m₁, 0, 2, y]) &&
        !(fastWindowInterior [x, 2, 0, m₁, 7, 0, 2, y])) = true := by
  decide

private lemma validPathCols_no_ends_seven_bool :
    ([4, 5, 6, 7, 9] : List ℕ).all (fun m ↦
      (validPathCols m).all fun T ↦ T.headD 0 != 7 && T.getLastD 0 != 7) = true := by
  decide

private lemma exists_gap_containing_type_three {k : ℕ} (hk : 13 ≤ k)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1) (hm0 : 2 ≤ typeCount S 0)
    (c₀ : Fin k) (hc₀ : colType S c₀ = 3) :
    ∃ s d : ℕ, ∃ (_ : 1 ≤ d) (_ : d + 3 ≤ k),
      let S' := S.map (cylColRot k s).toEquiv.toEmbedding
      colType S' ⟨0, by omega⟩ = 0 ∧
      colType S' ⟨d + 1, by omega⟩ = 0 ∧
      (∀ j : Fin d, 1 ≤ colType S' ⟨j.val + 1, by omega⟩) ∧
      ∃ j₀ : Fin d, colType S' ⟨j₀.val + 1, by omega⟩ = 3 := by
  have hm0_pos : 0 < typeCount S 0 := by omega
  rw [typeCount_def] at hm0_pos
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hm0_pos
  have hz₀_0 : colType S z₀ = 0 := (Finset.mem_filter.mp hz₀).2
  let S₀ := S.map (cylColRot k z₀.val).toEquiv.toEmbedding
  have hS₀ := isSecure_map_cylColRot (s := z₀.val) hS
  have hcard₀ : S₀.card = k + 1 := (Finset.card_map _).trans hcard
  have hm0₀ : 2 ≤ typeCount S₀ 0 := (typeCount_map_cylColRot (by omega) z₀.val S 0).symm ▸ hm0
  have h0_zero : colType S₀ ⟨0, by omega⟩ = 0 := by
    rw [colType_map_cylColRot (by omega)]
    exact (congrArg (colType S) (Fin.ext (by simp [Nat.mod_eq_of_lt z₀.isLt]))).trans hz₀_0
  let c₁ : Fin k := ⟨(c₀.val + (k - z₀.val)) % k, Nat.mod_lt _ (by omega)⟩
  have hc₁ : colType S₀ c₁ = 3 := by
    rw [colType_map_cylColRot (by omega)]
    convert hc₀ using 2; ext; dsimp [c₁]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show z₀.val + (c₀.val + (k - z₀.val)) = c₀.val + 1 * k by have := z₀.isLt; omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c₀.isLt]
  have hc₁_pos : 0 < c₁.val := by
    by_contra h0
    have hc0' : c₁ = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hc0', h0_zero] at hc₁; omega
  let f : ℕ → ℕ := fun i ↦ if hi : i < k then colType S₀ ⟨i, hi⟩ else 0
  let zs : List ℕ := (List.range k).filter fun i ↦ decide (f i = 0)
  have hzs_mem : ∀ x, x ∈ zs ↔ x < k ∧ f x = 0 := fun x ↦ by
    simp [zs, List.mem_filter, List.mem_range]
  have hzs_head_mem : 0 ∈ zs := (hzs_mem 0).mpr ⟨by omega, by simp [f, h0_zero]⟩
  have hzs_ne : zs ≠ [] := List.ne_nil_of_mem hzs_head_mem
  have hzs_sort : zs.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  have hzs_head0 : zs.head hzs_ne = 0 := by
    have aux : ∀ (l : List ℕ) (hl : l ≠ []), l.Pairwise (· < ·) → 0 ∈ l → l.head hl = 0 := by
      rintro (_ | ⟨h, t⟩) hl hs h0
      · exact absurd rfl hl
      · rcases List.mem_cons.mp h0 with rfl | ht
        · rfl
        · have := (List.pairwise_cons.mp hs).1 0 ht; omega
    exact aux zs hzs_ne hzs_sort hzs_head_mem
  have hzs_len : zs.length = typeCount S₀ 0 := by
    rw [typeCount_def, ← List.toFinset_card_of_nodup hzs_sort.nodup]
    refine Finset.card_bij (fun x hx ↦ ⟨x, (hzs_mem x).mp (List.mem_toFinset.mp hx) |>.1⟩)
      ?_ ?_ ?_
    · intro x hx; rw [List.mem_toFinset, hzs_mem] at hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [f, hx.1] using hx.2⟩
    · intro a _ b _ h; exact congrArg Fin.val h
    · intro i hi
      refine ⟨i.val, List.mem_toFinset.mpr ((hzs_mem i.val).mpr ⟨i.isLt, ?_⟩), rfl⟩
      simpa [f, i.isLt] using (Finset.mem_filter.mp hi).2
  let pairs := zs.zip (zs.tail ++ [k])
  have hfind : ∃ p ∈ pairs, p.1 < c₁.val ∧ c₁.val < p.2 := by
    have hc₁_not : c₁.val ∉ zs := fun h ↦ by
      have hf := ((hzs_mem c₁.val).mp h).2; simp [f, c₁.isLt, hc₁] at hf
    clear hS hS₀
    have aux : ∀ (m : List ℕ) (hm : m ≠ []), (∀ x ∈ m, x < k) → m.Pairwise (· < ·) →
        m.head hm < c₁.val → c₁.val < k → c₁.val ∉ m →
        ∃ p ∈ m.zip (m.tail ++ [k]), p.1 < c₁.val ∧ c₁.val < p.2 := by
      intro m hm hlt hsort hhead hc1k hnot
      induction m with
      | nil => exact absurd rfl hm
      | cons a t ih =>
        cases t with
        | nil =>
          simp only [List.tail_cons, List.nil_append, List.zip_cons_cons, List.zip_nil_right,
            List.mem_singleton, List.head_cons] at hhead ⊢
          exact ⟨(a, k), rfl, hhead, hc1k⟩
        | cons b t' =>
          obtain ⟨_, htail⟩ := List.pairwise_cons.mp hsort
          simp only [List.head_cons] at hhead
          by_cases hcb : c₁.val < b
          · exact ⟨(a, b), by simp, hhead, hcb⟩
          · have hne : c₁.val ≠ b := fun h ↦ hnot (by simp [h])
            have hbc : b < c₁.val := by omega
            obtain ⟨p, hp, h1, h2⟩ := ih (List.cons_ne_nil _ _)
              (fun x hx ↦ hlt x (by simp [hx])) htail hbc (fun h ↦ hnot (by simp [h]))
            exact ⟨p, by simp only [List.tail_cons, List.cons_append, List.zip_cons_cons,
              List.mem_cons]; exact Or.inr (by simpa using hp), h1, h2⟩
    exact aux zs hzs_ne (fun x hx ↦ (hzs_mem x).mp hx |>.1) hzs_sort
      (by rw [hzs_head0]; exact hc₁_pos) c₁.isLt hc₁_not
  obtain ⟨p, hp, hpc1, hc1p⟩ := hfind
  obtain ⟨hp12, hp2k, hnot⟩ := list_zip_mem_bounds k zs
    (fun x hx ↦ (hzs_mem x).mp hx |>.1) hzs_sort p hp
  have hp1_lt : p.1 < k := ((hzs_mem p.1).mp (List.of_mem_zip hp).1).1
  have hle_len : p.2 - p.1 ≤ k - 2 := by
    by_contra hgt
    have hge : p.2 - p.1 ≥ k - 1 := by omega
    have hnot_eq : p.2 - p.1 ≠ k := fun heq ↦ by
      have hlen1 : zs.length = 1 := by
        have aux : ∀ (l : List ℕ) (hl : l ≠ []), l.head hl = 0 → l.Pairwise (· < ·) →
            (∀ x ∈ l, x < k) →
            ∀ q ∈ l.zip (l.tail ++ [k]), q.2 - q.1 = k → l.length = 1 := by
          rintro (_ | ⟨a, _ | ⟨b, t'⟩⟩) hl h0 hs hlt q hq hsub
          · exact absurd rfl hl
          · simp
          · simp only [List.head_cons] at h0; subst h0
            simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.mem_cons] at hq
            rcases hq with rfl | hq
            · have := hlt b (by simp); omega
            · have hq1 := (List.of_mem_zip hq).1
              have h0q1 := (List.pairwise_cons.mp hs).1 q.1 hq1
              have hq2 := (List.of_mem_zip hq).2
              have hq2k : q.2 ≤ k := by
                rcases List.mem_append.mp hq2 with h2 | h2
                · exact (hlt q.2 (by simp [h2])).le
                · rw [List.mem_singleton.mp h2]
              omega
        exact aux zs hzs_ne hzs_head0 hzs_sort (fun x hx ↦ (hzs_mem x).mp hx |>.1) p hp heq
      omega
    have hp_sub : p.2 - p.1 = k - 1 := by omega
    have h00 : (p.1 = 0 ∧ p.2 = k - 1) ∨ (p.1 = 1 ∧ p.2 = k) := by omega
    have hadj00 : ∃ i : Fin k,
        colType S₀ i = 0 ∧ colType S₀ ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 0 := by
      rcases h00 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · have hp2_mem : k - 1 ∈ zs := by
          have := (List.of_mem_zip hp).2
          rw [hp2, List.mem_append, List.mem_singleton] at this
          exact this.elim List.mem_of_mem_tail (fun h ↦ by omega)
        have hf := ((hzs_mem (k - 1)).mp hp2_mem).2
        refine ⟨⟨k - 1, by omega⟩, by simpa [f, show k - 1 < k by omega] using hf, ?_⟩
        exact (congrArg (colType S₀) (Fin.ext (by
          dsimp; rw [show k - 1 + 1 = k by omega, Nat.mod_self]))).trans h0_zero
      · have hp1_mem : 1 ∈ zs := hp1 ▸ (List.of_mem_zip hp).1
        have hf := ((hzs_mem 1).mp hp1_mem).2
        have hcol1 : colType S₀ ⟨1, by omega⟩ = 0 := by simpa [f, show 1 < k by omega] using hf
        refine ⟨⟨0, by omega⟩, h0_zero, ?_⟩
        exact (congrArg (colType S₀) (Fin.ext (by
          dsimp; rw [Nat.mod_eq_of_lt (by omega)]))).trans hcol1
    obtain ⟨i0, hi0, hi1⟩ := hadj00
    let S₁ := S₀.map (cylColRot k i0.val).toEquiv.toEmbedding
    have hS₁ := isSecure_map_cylColRot (s := i0.val) hS₀
    have hcard₁ : S₁.card = k + 1 := (Finset.card_map _).trans hcard₀
    have hm0₁ : typeCount S₁ 0 = typeCount S₀ 0 := typeCount_map_cylColRot (by omega) i0.val S₀ 0
    have h0' : colType S₁ ⟨0, by omega⟩ = 0 := by
      rw [colType_map_cylColRot (by omega)]
      exact (congrArg (colType S₀) (Fin.ext (by simp [Nat.mod_eq_of_lt i0.isLt]))).trans hi0
    have h1' : colType S₁ ⟨1, by omega⟩ = 0 := by
      rw [colType_map_cylColRot (by omega)]
      exact (congrArg (colType S₀) (Fin.ext (by simp))).trans hi1
    have h_dom3 : ∀ c₃ c_nbr : Fin k, colType S₁ c₃ = 0 →
        (∀ r : Fin 3, ∀ rw_ : Fin 3, ∀ cw : Fin k,
          (pathGraph 3 □ cycleGraph k).Adj (r, c₃) (rw_, cw) → (rw_, cw) ∈ S₁ →
          cw = c_nbr) → colType S₁ c_nbr = 3 := by
      intro c₃ c_nbr hc3 hforce
      rw [colType_def, Finset.card_eq_three]
      refine ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩
      ext r; simp only [mem_colFinset, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun _ ↦ by fin_cases r <;> simp, fun _ ↦ ?_⟩
      have hr0 : (r, c₃) ∉ S₁ := (colType_eq_zero_iff S₁ c₃).mp hc3 r
      obtain ⟨⟨rw_, cw⟩, hwS, hadj⟩ := hS₁.isDominatingSet (r, c₃) hr0
      have hcw := hforce r rw_ cw hadj hwS
      have hrw : r = rw_ := by
        rcases boxProd_adj.mp hadj with ⟨_, heq⟩ | ⟨_, hrw⟩
        · have heq' : cw = c₃ := heq.symm
          exact absurd (heq' ▸ hwS) ((colType_eq_zero_iff S₁ c₃).mp hc3 rw_)
        · exact hrw
      rw [hrw, ← hcw]
      exact hwS
    have hm3_2 : colType S₁ ⟨2, by omega⟩ = 3 := by
      refine h_dom3 ⟨1, by omega⟩ ⟨2, by omega⟩ h1' fun r rw_ cw hadj hwS ↦ ?_
      have := cw.isLt
      rcases boxProd_adj.mp hadj with ⟨_, hcw⟩ | ⟨hcw, _⟩
      · have hcw' : cw = ⟨1, by omega⟩ := hcw.symm
        exact absurd (hcw' ▸ hwS) ((colType_eq_zero_iff S₁ ⟨1, by omega⟩).mp h1' rw_)
      · rw [cycleGraph_adj_val_iff (by omega)] at hcw; dsimp at hcw
        rcases hcw with h | h | ⟨h, _⟩ | ⟨h, _⟩
        · exact Fin.ext h.symm
        · exact absurd ((Fin.ext (by dsimp; omega) : cw = (⟨0, by omega⟩ : Fin k)) ▸ hwS)
            ((colType_eq_zero_iff S₁ ⟨0, by omega⟩).mp h0' rw_)
        · omega
        · omega
    have hm3_last : colType S₁ ⟨k - 1, by omega⟩ = 3 := by
      refine h_dom3 ⟨0, by omega⟩ ⟨k - 1, by omega⟩ h0' fun r rw_ cw hadj hwS ↦ ?_
      have := cw.isLt
      rcases boxProd_adj.mp hadj with ⟨_, hcw⟩ | ⟨hcw, _⟩
      · have hcw' : cw = ⟨0, by omega⟩ := hcw.symm
        exact absurd (hcw' ▸ hwS) ((colType_eq_zero_iff S₁ ⟨0, by omega⟩).mp h0' rw_)
      · rw [cycleGraph_adj_val_iff (by omega)] at hcw; dsimp at hcw
        rcases hcw with h | h | ⟨_, _⟩ | ⟨h, _⟩
        · exact absurd ((Fin.ext h.symm : cw = (⟨1, by omega⟩ : Fin k)) ▸ hwS)
            ((colType_eq_zero_iff S₁ ⟨1, by omega⟩).mp h1' rw_)
        · omega
        · omega
        · exact Fin.ext h
    have hm3_ge2 := two_le_typeCount_of_ne (i := ⟨2, by omega⟩) (j := ⟨k - 1, by omega⟩)
      (by simp [Fin.ext_iff]; omega) hm3_2 hm3_last
    have hbal := balance_fin3 S₁
    have hlen_zs : zs.length ≤ 2 := by
      have hmin_0 : ∀ x ∈ zs, x = 0 ∨ x = k - 1 ∨ (p.1 = 1 ∧ x = 1) := by
        intro x hx
        have hxk := (hzs_mem x).mp hx |>.1
        by_contra hnotx
        have hx_in : p.1 < x ∧ x < p.2 := by
          rcases h00 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩ <;> omega
        exact hnot x hx_in.1 hx_in.2 hx
      rcases h00 with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · have h1_not : 1 ∉ zs := fun h ↦ hnot 1 (by omega) (by omega) h
        have hsub : zs.toFinset ⊆ ({0, k - 1} : Finset ℕ) := by
          intro x hx; simp only [List.mem_toFinset] at hx
          rcases hmin_0 x hx with rfl | rfl | ⟨_, rfl⟩
          · simp
          · simp
          · exact absurd hx h1_not
        rw [← List.toFinset_card_of_nodup hzs_sort.nodup]
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
      · have hkm1_not : k - 1 ∉ zs := fun h ↦ hnot (k - 1) (by omega) (by omega) h
        have hsub : zs.toFinset ⊆ ({0, 1} : Finset ℕ) := by
          intro x hx; simp only [List.mem_toFinset] at hx
          rcases hmin_0 x hx with rfl | rfl | ⟨_, rfl⟩
          · simp
          · exact absurd hx hkm1_not
          · simp
        rw [← List.toFinset_card_of_nodup hzs_sort.nodup]
        exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  refine ⟨z₀.val + p.1, p.2 - p.1 - 1, by omega, by omega, ?_, ?_, ?_, ?_⟩
  · rw [colType_map_cylColRot (by omega)]
    have h0' := ((hzs_mem p.1).mp (List.of_mem_zip hp).1).2
    have heq := colType_map_cylColRot (by omega) z₀.val S ⟨p.1, hp1_lt⟩
    simp only [f, hp1_lt, dite_true] at h0'
    exact heq.symm.trans h0'
  · rw [colType_map_cylColRot (by omega)]
    have hmod : (z₀.val + p.1 + (p.2 - p.1 - 1 + 1)) % k = (z₀.val + p.2 % k) % k := by
      rw [show z₀.val + p.1 + (p.2 - p.1 - 1 + 1) = z₀.val + p.2 by omega, Nat.add_mod,
        Nat.mod_eq_of_lt z₀.isLt]
    have hp2_0 : colType S₀ ⟨p.2 % k, Nat.mod_lt _ (by omega)⟩ = 0 := by
      by_cases hp2_eq : p.2 = k
      · exact (congrArg (colType S₀) (Fin.ext (by simp [hp2_eq]))).trans h0_zero
      · have hp2_mem : p.2 ∈ zs := by
          have := (List.of_mem_zip hp).2
          rw [List.mem_append, List.mem_singleton] at this
          exact this.elim List.mem_of_mem_tail (fun h ↦ absurd h hp2_eq)
        have hlt2 := ((hzs_mem p.2).mp hp2_mem).1
        have hf2 := ((hzs_mem p.2).mp hp2_mem).2
        have hcol2 : colType S₀ ⟨p.2, hlt2⟩ = 0 := by simpa [f, hlt2] using hf2
        exact (congrArg (colType S₀) (Fin.ext (by simp [Nat.mod_eq_of_lt hlt2]))).trans hcol2
    have heq := colType_map_cylColRot (by omega) z₀.val S ⟨p.2 % k, Nat.mod_lt _ (by omega)⟩
    exact (congrArg (colType S) (Fin.ext hmod)).trans (heq.symm.trans hp2_0)
  · intro j
    rw [colType_map_cylColRot (by omega)]
    have hj_lt : p.1 + 1 + j.val < p.2 := by have := j.isLt; omega
    have hj_k : p.1 + 1 + j.val < k := lt_of_lt_of_le hj_lt hp2k
    have hnotj : ¬ f (p.1 + 1 + j.val) = 0 := fun h0 ↦
      hnot (p.1 + 1 + j.val) (by omega) hj_lt ((hzs_mem _).mpr ⟨hj_k, h0⟩)
    have heq := colType_map_cylColRot (by omega) z₀.val S ⟨p.1 + 1 + j.val, hj_k⟩
    have hmod : (z₀.val + p.1 + (j.val + 1)) % k = (z₀.val + (p.1 + 1 + j.val)) % k := by
      congr 1; omega
    rw [show (⟨(z₀.val + p.1 + (j.val + 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
        ⟨(z₀.val + (p.1 + 1 + j.val)) % k, Nat.mod_lt _ (by omega)⟩ from Fin.ext hmod, ← heq]
    simp only [f, hj_k, dite_true] at hnotj
    change 1 ≤ colType S₀ ⟨p.1 + 1 + j.val, hj_k⟩
    omega
  · refine ⟨⟨c₁.val - p.1 - 1, by omega⟩, ?_⟩
    rw [colType_map_cylColRot (by omega)]
    have heq := colType_map_cylColRot (by omega) z₀.val S c₁
    have hmod : (z₀.val + p.1 + (c₁.val - p.1 - 1 + 1)) % k = (z₀.val + c₁.val) % k := by
      congr 1; omega
    rw [show (⟨(z₀.val + p.1 + (c₁.val - p.1 - 1 + 1)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) =
        ⟨(z₀.val + c₁.val) % k, Nat.mod_lt _ (by omega)⟩ from Fin.ext hmod, ← heq]
    exact hc₁

private lemma headD_ofFn_eq {m : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 8) :
    (List.ofFn f).headD 0 = f ⟨0, by omega⟩ := by
  cases m with
  | zero => omega
  | succ m' => simp [List.ofFn_succ]

private lemma getLastD_ofFn_eq {m : ℕ} (hm : 1 ≤ m) (f : Fin m → Fin 8) :
    (List.ofFn f).getLastD 0 = f ⟨m - 1, by omega⟩ := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.length_ofFn,
    List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true (by omega : m - 1 < m))]
  rfl

private lemma ends_of_nine {m : ℕ} (hm : m = 9) {T : Finset (Fin 3 × Fin m)}
    (hT : IsSecureDominatingSet (pathGraph 3 □ pathGraph m) (T : Set (Fin 3 × Fin m)))
    (hcard : T.card = m + 1) :
    colMask T ⟨0, by omega⟩ = 2 ∧ colMask T ⟨8, by omega⟩ = 2 := by
  subst hm
  obtain ⟨h0, h8⟩ := colFinset_ends_of_card_eq_succ_seven_or_nine (Or.inr rfl) hT hcard
  exact ⟨colMask_eq_iff_colFinset.mpr (by rw [h0]; decide),
    colMask_eq_iff_colFinset.mpr (by rw [h8]; decide)⟩

/-- Lemma `\label{lem-P3Cnm3}`: if `S` is a secure dominating set of $P_3 \mathbin{\square} C_k$
(`3 ≤ k`, $k \equiv 1 \pmod{3}$) with $|S| = k + 1$ and
$\gamma_s(P_3 \mathbin{\square} C_{k - 3}) = k - 1$, then $m_3 = 0$. -/
theorem typeCount_three_eq_zero_of_card_eq_succ {k : ℕ} (hk : 3 ≤ k) (hmod : k % 3 = 1)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (hprev : secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1) :
    typeCount S 3 = 0 := by
  have hk13 : 13 ≤ k := by
    by_contra hlt
    rcases (show k = 4 ∨ k = 7 ∨ k = 10 by omega) with rfl | rfl | rfl
    · have := gamma_p3_c1_le_two
      change secureDominationNumber (pathGraph 3 □ cycleGraph 1) = 3 at hprev; omega
    · have := (secureDominationNumber_boxProd_cycleGraph_le_pathGraph (pathGraph 3) 4).trans
        (secureDominationNumber_p3_le_succ_of_small (by omega) (Or.inl (by omega)))
      change secureDominationNumber (pathGraph 3 □ cycleGraph 4) = 6 at hprev; omega
    · have := (secureDominationNumber_boxProd_cycleGraph_le_pathGraph (pathGraph 3) 7).trans
        (secureDominationNumber_p3_le_succ_of_small (by omega) (Or.inl (by omega)))
      change secureDominationNumber (pathGraph 3 □ cycleGraph 7) = 9 at hprev; omega
  by_contra hm3_pos
  have hm3_ge1 : 1 ≤ typeCount S 3 := Nat.pos_of_ne_zero hm3_pos
  have hbal := balance_fin3 S
  by_cases hm0_0 : typeCount S 0 = 0
  · omega
  · by_cases hm0_1 : typeCount S 0 = 1
    · have hm3_1 : typeCount S 3 = 1 := by omega
      have hm2_0 : typeCount S 2 = 0 := by omega
      rw [typeCount_def] at hm0_1 hm3_1
      obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hm0_1
      obtain ⟨c₃, hc₃⟩ := Finset.card_eq_one.mp hm3_1
      have hz₀_mem : z₀ ∈ Finset.univ.filter (fun i : Fin k ↦ colType S i = 0) := by
        rw [hz₀]; exact Finset.mem_singleton_self z₀
      have hz₀_0 : colType S z₀ = 0 := (Finset.mem_filter.mp hz₀_mem).2
      have hc₃_mem : c₃ ∈ Finset.univ.filter (fun i : Fin k ↦ colType S i = 3) := by
        rw [hc₃]; exact Finset.mem_singleton_self c₃
      have hc₃_3 : colType S c₃ = 3 := (Finset.mem_filter.mp hc₃_mem).2
      let S₀ := S.map (cylColRot k z₀.val).toEquiv.toEmbedding
      have hS₀ := isSecure_map_cylColRot (s := z₀.val) hS
      have htype_rot : ∀ i : Fin k, i.val ≠ 0 → colType S₀ i ≠ 0 := fun i hi0 hi_eq0 ↦ by
        rw [colType_map_cylColRot (by omega)] at hi_eq0
        have hi_mem : (⟨(z₀.val + i.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∈
            Finset.univ.filter (fun x : Fin k ↦ colType S x = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_eq0⟩
        rw [hz₀, Finset.mem_singleton, Fin.ext_iff] at hi_mem
        dsimp only at hi_mem
        have := z₀.isLt; have := i.isLt
        by_cases hlt : z₀.val + i.val < k
        · rw [Nat.mod_eq_of_lt hlt] at hi_mem; omega
        · rw [show z₀.val + i.val = (z₀.val + i.val - k) + 1 * k by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hi_mem
          omega
      let c' : Fin k := ⟨(c₃.val + (k - z₀.val)) % k, Nat.mod_lt _ (by omega)⟩
      have hc'_3 : colType S₀ c' = 3 := by
        rw [colType_map_cylColRot (by omega)]
        convert hc₃_3 using 2; ext; dsimp [c']; have := c₃.isLt; have := z₀.isLt
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
          show z₀.val + (c₃.val + (k - z₀.val)) = c₃.val + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c₃.isLt]
      have h0_S₀ : colType S₀ ⟨0, by omega⟩ = 0 := by
        rw [colType_map_cylColRot (by omega)]
        exact (congrArg (colType S) (Fin.ext (by simp [Nat.mod_eq_of_lt z₀.isLt]))).trans hz₀_0
      have hc'_ne0 : c'.val ≠ 0 := fun h ↦ by
        have : c' = ⟨0, by omega⟩ := Fin.ext h
        rw [this, h0_S₀] at hc'_3; omega
      have hall1 : ∀ j : Fin k, j.val ≠ 0 → j ≠ c' → colType S₀ j = 1 := fun j hj0 hjc ↦ by
        have hne0 := htype_rot j hj0
        have hne2 : colType S₀ j ≠ 2 := fun h2 ↦ by
          have := le_typeCount_of_mem h2
          rw [typeCount_map_cylColRot (by omega)] at this; omega
        have hne3 : colType S₀ j ≠ 3 := fun h3 ↦ by
          rw [colType_map_cylColRot (by omega)] at h3
          have hmem : (⟨(z₀.val + j.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∈
              Finset.univ.filter (fun x : Fin k ↦ colType S x = 3) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h3⟩
          rw [hc₃, Finset.mem_singleton, Fin.ext_iff] at hmem
          dsimp only at hmem
          apply hjc; ext; dsimp [c']; have := c₃.isLt; have := z₀.isLt; have := j.isLt
          by_cases hlt1 : z₀.val + j.val < k <;> by_cases hlt2 : c₃.val + (k - z₀.val) < k
          · rw [Nat.mod_eq_of_lt hlt1] at hmem; rw [Nat.mod_eq_of_lt hlt2]; omega
          · rw [Nat.mod_eq_of_lt hlt1] at hmem
            rw [show c₃.val + (k - z₀.val) = (c₃.val + (k - z₀.val) - k) + 1 * k by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
          · rw [show z₀.val + j.val = (z₀.val + j.val - k) + 1 * k by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmem
            rw [Nat.mod_eq_of_lt hlt2]; omega
          · rw [show z₀.val + j.val = (z₀.val + j.val - k) + 1 * k by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmem
            rw [show c₃.val + (k - z₀.val) = (c₃.val + (k - z₀.val) - k) + 1 * k by omega,
              Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
        have hle3 : colType S₀ j ≤ 3 := by simpa using colType_le_card S₀ j
        omega
      by_cases hge5 : 5 ≤ c'.val
      · refine not_pattern_zero_four_one (by omega) (k - 2) hS₀ ?_ ?_ ?_ ?_ ?_
        · convert h0_S₀ using 2; ext; dsimp only
          rw [show k - 2 + 2 = 0 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hall1 ⟨1, by omega⟩ (by dsimp; omega) fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          using 2; ext; dsimp only
          rw [show k - 2 + 3 = 1 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hall1 ⟨2, by omega⟩ (by dsimp; omega) fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          using 2; ext; dsimp only
          rw [show k - 2 + 4 = 2 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hall1 ⟨3, by omega⟩ (by dsimp; omega) fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          using 2; ext; dsimp only
          rw [show k - 2 + 5 = 3 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hall1 ⟨4, by omega⟩ (by dsimp; omega) fun h ↦ by
            have := congrArg Fin.val h; dsimp at this; omega
          using 2; ext; dsimp only
          rw [show k - 2 + 6 = 4 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
      · let S₁ := (S₀.map (cylColRev k).toEquiv.toEmbedding).map
          (cylColRot k (k - 1 - 0)).toEquiv.toEmbedding
        have hS₁ := isSecure_map_cylColRot (s := k - 1 - 0) (isSecure_map_cylColRev hS₀)
        have h0_S₁ : colType S₁ ⟨0, by omega⟩ = 0 := by
          rw [colType_cylColRevRot (by omega) 0 (by omega)]; convert h0_S₀ using 2; ext; simp
        have hall1_S₁ : ∀ (i : ℕ) (hi1 : 1 ≤ i) (hi4 : i ≤ 4),
            colType S₁ ⟨i, by omega⟩ = 1 :=
          fun i hi1 hi4 ↦ by
            rw [colType_cylColRevRot (by omega) 0 (by omega)]
            refine hall1 _ (by
              dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]; omega) fun h ↦ by
              have := congrArg Fin.val h; dsimp only at this
              rw [zero_add, Nat.mod_eq_of_lt (by omega)] at this; omega
        refine not_pattern_zero_four_one (by omega) (k - 2) hS₁ ?_ ?_ ?_ ?_ ?_
        · convert h0_S₁ using 2; ext; dsimp only
          rw [show k - 2 + 2 = 0 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hall1_S₁ 1 (by omega) (by omega) using 2; ext; dsimp only
          rw [show k - 2 + 3 = 1 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hall1_S₁ 2 (by omega) (by omega) using 2; ext; dsimp only
          rw [show k - 2 + 4 = 2 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hall1_S₁ 3 (by omega) (by omega) using 2; ext; dsimp only
          rw [show k - 2 + 5 = 3 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hall1_S₁ 4 (by omega) (by omega) using 2; ext; dsimp only
          rw [show k - 2 + 6 = 4 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
    · have hm0_ge2 : 2 ≤ typeCount S 0 := by omega
      rw [typeCount_def] at hm3_pos
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm3_pos)
      have hc₀_3 : colType S c₀ = 3 := (Finset.mem_filter.mp hc₀).2
      obtain ⟨s, d, hd1, hdk, h0, hd0, hnz, j₀, hj₀⟩ :=
        exists_gap_containing_type_three hk13 hS hcard hm0_ge2 c₀ hc₀_3
      let S' := S.map (cylColRot k s).toEquiv.toEmbedding
      have hS' := isSecure_map_cylColRot (s := s) hS
      have hcard' : S'.card = k + 1 := (Finset.card_map _).trans hcard
      let l := d + 2
      have hl3 : 3 ≤ l := by omega
      have hlk : l < k := by omega
      obtain ⟨T, hTsec, hTcard, hTmask⟩ :=
        cycle_trim_to_path (by omega) (l := l) (by omega) hlk hS' h0 hd0
      have hTcard_S' : T.card + ∑ j : Fin l, colType S' ⟨j.val, by omega⟩ = S'.card := hTcard
      let g : Fin d → ℕ := fun j ↦ colType S' ⟨j.val + 1, by omega⟩
      have hsum_l : (∑ j : Fin l, colType S' ⟨j.val, by omega⟩) = ∑ j : Fin d, g j := by
        change (∑ j : Fin (d + 2), colType S' ⟨j.val, by omega⟩) = ∑ j : Fin d, g j
        rw [Fin.sum_univ_succ]
        have h0_eq : colType S' ⟨(0 : Fin (d + 2)).val, by omega⟩ = 0 := h0
        rw [h0_eq, zero_add, Fin.sum_univ_castSucc]
        have hlast_eq : colType S' ⟨(Fin.last d).succ.val, by omega⟩ = 0 := by
          simpa [S', Fin.val_last] using hd0
        rw [hlast_eq, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [g]
      have hsum_er : (∑ j : Fin d, g j) = 3 + ∑ j ∈ Finset.univ.erase j₀, g j := by
        rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ j₀)]
        dsimp only [g, S']
        rw [hj₀]
      have her_ge : d - 1 ≤ ∑ j ∈ Finset.univ.erase j₀, g j := by
        have hle : ∑ _j ∈ Finset.univ.erase j₀, 1 ≤ ∑ j ∈ Finset.univ.erase j₀, g j :=
          Finset.sum_le_sum fun j _ ↦ hnz j
        simpa [Finset.card_erase_of_mem (Finset.mem_univ j₀)] using hle
      have hTge := succ_le_secureDominationNumber_pathGraph_three_boxProd_pathGraph
        (n := k - l) (by omega)
      have hTle := secureDominationNumber_le_of_isSecureDominatingSet hTsec
      have hTcard_sum : T.card + (3 + ∑ j ∈ Finset.univ.erase j₀, g j) = k + 1 := by
        rw [← hsum_er, ← hsum_l, hTcard_S', hcard']
      have hTcard' : T.card = k - l + 1 := by omega
      have her_eq : ∑ j ∈ Finset.univ.erase j₀, g j = d - 1 := by omega
      have hg1 : ∀ j : Fin d, j ≠ j₀ → g j = 1 := fun j hne ↦ by
        have hj_mem : j ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ j⟩
        have hsplit : g j + ∑ i ∈ (Finset.univ.erase j₀).erase j, g i = d - 1 := by
          rw [← her_eq]; exact Finset.add_sum_erase (Finset.univ.erase j₀) g hj_mem
        have hge_rem : (Finset.univ.erase j₀).card - 1 ≤
            ∑ i ∈ (Finset.univ.erase j₀).erase j, g i := by
          have h1 : ∑ _i ∈ (Finset.univ.erase j₀).erase j, 1 ≤
              ∑ i ∈ (Finset.univ.erase j₀).erase j, g i :=
            Finset.sum_le_sum fun i _ ↦ hnz i
          simpa [Finset.card_erase_of_mem hj_mem] using h1
        have hcard_er : (Finset.univ.erase j₀).card = d - 1 := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ j₀)]
        have hj_ge : 1 ≤ g j := hnz j
        omega
      let m := k - l
      have hm_le : secureDominationNumber (pathGraph 3 □ pathGraph m) ≤ m + 1 :=
        hTle.trans (by change T.card = m + 1 at hTcard'; exact hTcard'.le)
      have hm_valid : m ≤ 7 ∨ m = 9 := by
        by_cases hm1 : m = 1
        · exact Or.inl (by omega)
        · have hpath := secureDominationNumber_pathGraph_three_boxProd_pathGraph (n := m) (by omega)
          split_ifs at hpath with hsmall
          · exact hsmall
          · omega
      have hnot_left4 : ¬ 4 ≤ j₀.val := fun hge4 ↦ by
        refine not_pattern_zero_four_one (by omega) (k - 2) hS' ?_ ?_ ?_ ?_ ?_
        · convert h0 using 2; ext; dsimp only
          rw [show k - 2 + 2 = 0 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hg1 ⟨0, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            using 2
          ext; dsimp only
          rw [show k - 2 + 3 = 1 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hg1 ⟨1, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            using 2
          ext; dsimp only
          rw [show k - 2 + 4 = 2 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hg1 ⟨2, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            using 2
          ext; dsimp only
          rw [show k - 2 + 5 = 3 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hg1 ⟨3, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            using 2
          ext; dsimp only
          rw [show k - 2 + 6 = 4 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
      let S'' := (S'.map (cylColRev k).toEquiv.toEmbedding).map
        (cylColRot k (k - 1 - (d + 1))).toEquiv.toEmbedding
      have hS'' := isSecure_map_cylColRot (s := k - 1 - (d + 1)) (isSecure_map_cylColRev hS')
      have hS''_0 : colType S'' ⟨0, by omega⟩ = 0 := by
        rw [colType_cylColRevRot (by omega) (d + 1) (by omega)]
        convert hd0 using 2; ext; dsimp only
        rw [Nat.sub_zero, show d + 1 + k = d + 1 + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have hnot_right4 : ¬ 4 ≤ d - 1 - j₀.val := fun hge4 ↦ by
        have hs''_1 : ∀ (t : ℕ) (ht1 : 1 ≤ t) (ht4 : t ≤ 4),
            colType S'' ⟨t, by omega⟩ = 1 := fun t ht1 ht4 ↦ by
          rw [colType_cylColRevRot (by omega) (d + 1) (by omega)]
          have hdt : d - t < d := by omega
          have hj_ne : (⟨d - t, hdt⟩ : Fin d) ≠ j₀ := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          convert hg1 ⟨d - t, hdt⟩ hj_ne using 2
          ext; dsimp only
          rw [show d + 1 + (k - t) = (d - t + 1) + 1 * k by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        refine not_pattern_zero_four_one (by omega) (k - 2) hS'' ?_ ?_ ?_ ?_ ?_
        · convert hS''_0 using 2; ext; dsimp only
          rw [show k - 2 + 2 = 0 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hs''_1 1 (by omega) (by omega) using 2; ext; dsimp only
          rw [show k - 2 + 3 = 1 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hs''_1 2 (by omega) (by omega) using 2; ext; dsimp only
          rw [show k - 2 + 4 = 2 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hs''_1 3 (by omega) (by omega) using 2; ext; dsimp only
          rw [show k - 2 + 5 = 3 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hs''_1 4 (by omega) (by omega) using 2; ext; dsimp only
          rw [show k - 2 + 6 = 4 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
      have hd_le7 : d ≤ 7 := by omega
      have hm_ge4 : 4 ≤ m := by omega
      have hm_mem_list : m ∈ ([4, 5, 6, 7, 9] : List ℕ) := by
        rcases hm_valid with hm7 | hm9
        · rcases (show m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with h | h | h | h <;>
            simp [h]
        · simp [hm9]
      have hT_mem := mem_validPathCols_of_card_eq_succ (by omega) (by omega) hTsec hTcard'
      have hends := List.all_eq_true.mp
        (List.all_eq_true.mp validPathCols_no_ends_seven_bool m hm_mem_list)
        (List.ofFn (colMask T)) hT_mem
      have hhead_ne7 : colMask S' ⟨l, by omega⟩ ≠ 7 := by
        have h1 := ((Bool.and_eq_true _ _).mp hends).1
        rw [headD_ofFn_eq (by omega), hTmask ⟨0, by omega⟩] at h1
        simpa using h1
      have hlast_ne7 : colMask S' ⟨k - 1, by omega⟩ ≠ 7 := by
        have h2 := ((Bool.and_eq_true _ _).mp hends).2
        rw [getLastD_ofFn_eq (by omega), hTmask ⟨m - 1, by omega⟩] at h2
        have heq : (⟨l + (m - 1), by omega⟩ : Fin k) = ⟨k - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq] at h2
        simpa using h2
      have hnot_left2 : ¬ 2 ≤ j₀.val := fun hge2 ↦ by
        refine not_pattern_ne7_zero_one_one (by omega) (k - 2) hS' ?_ ?_ ?_ ?_
        · convert hlast_ne7 using 2; ext; dsimp only
          rw [show k - 2 + 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        · convert h0 using 2; ext; dsimp only
          rw [show k - 2 + 2 = 0 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hg1 ⟨0, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            using 2
          ext; dsimp only
          rw [show k - 2 + 3 = 1 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hg1 ⟨1, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            using 2
          ext; dsimp only
          rw [show k - 2 + 4 = 2 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
      have hnot_right2 : ¬ 2 ≤ d - 1 - j₀.val := fun hge2 ↦ by
        have hS''_last : colMask S'' ⟨k - 1, by omega⟩ ≠ 7 := by
          rw [colMask_cylColRevRot (by omega) (d + 1) (by omega)]
          exact fun h7 ↦ hhead_ne7 ((congrArg (colMask S') (Fin.ext (by
            dsimp only
            rw [show d + 1 + (k - (k - 1)) = l by omega, Nat.mod_eq_of_lt (by omega)]))).symm.trans
            h7)
        have hs''_1 : ∀ (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2),
            colType S'' ⟨t, by omega⟩ = 1 := fun t ht1 ht2 ↦ by
          rw [colType_cylColRevRot (by omega) (d + 1) (by omega)]
          have hdt : d - t < d := by omega
          have hj_ne : (⟨d - t, hdt⟩ : Fin d) ≠ j₀ := fun h ↦ by
            have := congrArg Fin.val h; dsimp only at this; omega
          convert hg1 ⟨d - t, hdt⟩ hj_ne using 2
          ext; dsimp only
          rw [show d + 1 + (k - t) = (d - t + 1) + 1 * k by omega,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        refine not_pattern_ne7_zero_one_one (by omega) (k - 2) hS'' ?_ ?_ ?_ ?_
        · convert hS''_last using 2; ext; dsimp only
          rw [show k - 2 + 1 = k - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        · convert hS''_0 using 2; ext; dsimp only
          rw [show k - 2 + 2 = 0 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hs''_1 1 (by omega) (by omega) using 2; ext; dsimp only
          rw [show k - 2 + 3 = 1 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
        · convert hs''_1 2 (by omega) (by omega) using 2; ext; dsimp only
          rw [show k - 2 + 4 = 2 + 1 * k by omega, Nat.add_mul_mod_self_right,
            Nat.mod_eq_of_lt (by omega)]
      have hd_le3 : d ≤ 3 := by omega
      have hm_eq9 : m = 9 := by omega
      have hk_eq13 : k = 13 := by omega
      have hl_eq4 : l = 4 := by omega
      have hd_eq2 : d = 2 := by omega
      subst hk_eq13
      obtain ⟨hT0m, hT8m⟩ := ends_of_nine hm_eq9 hTsec hTcard'
      have hmask4 : colMask S' ⟨4, by omega⟩ = 2 := by
        have h0' := hTmask ⟨0, by omega⟩
        rw [hT0m] at h0'
        convert h0'.symm using 2; exact Fin.ext (by dsimp; omega)
      have hmask12 : colMask S' ⟨12, by omega⟩ = 2 := by
        have h8' := hTmask ⟨8, by omega⟩
        rw [hT8m] at h8'
        convert h8'.symm using 2; exact Fin.ext (by dsimp; omega)
      have h0_mask : colMask S' ⟨0, by omega⟩ = 0 := colMask_eq_zero_iff.mpr h0
      have h3_mask : colMask S' ⟨3, by omega⟩ = 0 := colMask_eq_zero_iff.mpr (by
        convert hd0 using 2; exact Fin.ext (by dsimp; omega))
      have hwin := fastWindowInterior_of_isSecure (m := 8) (by omega) (by omega) 11 hS'
      have hwin_eq : (List.ofFn fun i : Fin 8 ↦
          colMask S' ⟨(11 + i.val) % 13, Nat.mod_lt _ (by omega)⟩) =
          [colMask S' ⟨11, by omega⟩, colMask S' ⟨12, by omega⟩,
           colMask S' ⟨0, by omega⟩, colMask S' ⟨1, by omega⟩,
           colMask S' ⟨2, by omega⟩, colMask S' ⟨3, by omega⟩,
           colMask S' ⟨4, by omega⟩, colMask S' ⟨5, by omega⟩] := by
        simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
      rw [hwin_eq, hmask12, h0_mask, h3_mask, hmask4] at hwin
      have hj₀_cases : j₀.val = 0 ∨ j₀.val = 1 := by omega
      rcases hj₀_cases with hj0 | hj1
      · have hm1_7 : colMask S' ⟨1, by omega⟩ = 7 := colMask_eq_seven_iff.mpr
          ((congrArg (colType S') (Fin.ext (by dsimp; omega))).trans hj₀)
        have hm2_1 : colMask S' ⟨2, by omega⟩ ∈ ([1, 2, 4] : List (Fin 8)) := mem_t1_list
          (colMask_mem_type1_iff.mpr ((congrArg (colType S') (Fin.ext rfl)).trans
            (hg1 ⟨1, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))))
        have hf := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
          not_window_k13_l4_bool _ hm2_1) (colMask S' ⟨11, by omega⟩) (List.mem_finRange _))
          (colMask S' ⟨5, by omega⟩) (List.mem_finRange _)
        have hbad : !fastWindowInterior [colMask S' ⟨11, by omega⟩, 2, 0, 7,
            colMask S' ⟨2, by omega⟩, 0, 2, colMask S' ⟨5, by omega⟩] = true :=
          ((Bool.and_eq_true _ _).mp hf).1
        rw [hm1_7] at hwin
        rw [hwin] at hbad
        exact Bool.noConfusion hbad
      · have hm2_7 : colMask S' ⟨2, by omega⟩ = 7 := colMask_eq_seven_iff.mpr
          ((congrArg (colType S') (Fin.ext (by dsimp; omega))).trans hj₀)
        have hm1_1 : colMask S' ⟨1, by omega⟩ ∈ ([1, 2, 4] : List (Fin 8)) := mem_t1_list
          (colMask_mem_type1_iff.mpr ((congrArg (colType S') (Fin.ext rfl)).trans
            (hg1 ⟨0, by omega⟩ (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega))))
        have hf := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
          not_window_k13_l4_bool _ hm1_1) (colMask S' ⟨11, by omega⟩) (List.mem_finRange _))
          (colMask S' ⟨5, by omega⟩) (List.mem_finRange _)
        have hbad : !fastWindowInterior [colMask S' ⟨11, by omega⟩, 2, 0,
            colMask S' ⟨1, by omega⟩, 7, 0, 2, colMask S' ⟨5, by omega⟩] = true :=
          ((Bool.and_eq_true _ _).mp hf).2
        rw [hm2_7] at hwin
        rw [hwin] at hbad
        exact Bool.noConfusion hbad

/-- Lemma `\label{lem-P3Cn011}`: if `S` is a secure dominating set of $P_3 \mathbin{\square} C_k$
(`3 ≤ k`, $k \equiv 1 \pmod{3}$) with $|S| = k + 1$ and
$\gamma_s(P_3 \mathbin{\square} C_{k - 3}) = k - 1$, then `S` does not contain the pattern
`011`. -/
theorem not_pattern_zero_one_one {k : ℕ} (hk : 3 ≤ k) (hmod : k % 3 = 1) (s : ℕ)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (hprev : secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1)
    (h0 : colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 0)
    (h1 : colType S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (h2 : colType S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ = 1) : False := by
  have hk10 : 10 ≤ k := by
    by_contra hlt
    rcases (show k = 4 ∨ k = 7 by omega) with rfl | rfl
    · have := gamma_p3_c1_le_two
      change secureDominationNumber (pathGraph 3 □ cycleGraph 1) = 3 at hprev; omega
    · have := (secureDominationNumber_boxProd_cycleGraph_le_pathGraph (pathGraph 3) 4).trans
        (secureDominationNumber_p3_le_succ_of_small (by omega) (Or.inl (by omega)))
      change secureDominationNumber (pathGraph 3 □ cycleGraph 4) = 6 at hprev; omega
  have hm3 := typeCount_three_eq_zero_of_card_eq_succ hk hmod hS hcard hprev
  have hne7 : colMask S ⟨(s + (k - 2) + 1) % k, Nat.mod_lt _ (by omega)⟩ ≠ 7 := fun h7 ↦ by
    have h3 : colType S ⟨(s + (k - 2) + 1) % k, Nat.mod_lt _ (by omega)⟩ = 3 :=
      colMask_eq_seven_iff.mp h7
    have := le_typeCount_of_mem h3
    omega
  refine not_pattern_ne7_zero_one_one (by omega) (s + (k - 2)) hS hne7 ?_ ?_ ?_
  · convert h0 using 2; ext; dsimp
    rw [show s + (k - 2) + 2 = s + 1 * k by omega, Nat.add_mul_mod_self_right]
  · convert h1 using 2; ext; dsimp
    rw [show s + (k - 2) + 3 = s + 1 + 1 * k by omega, Nat.add_mul_mod_self_right]
  · convert h2 using 2; ext; dsimp
    rw [show s + (k - 2) + 4 = s + 2 + 1 * k by omega, Nat.add_mul_mod_self_right]

/-- Sharp form of Lemma `\label{lem-P3Cnm02}`: if $k \ge 14$, $k \equiv 1 \pmod{3}$, $|S| = k + 1$,
and $\gamma_s(P_3 \mathbin{\square} C_{k - 3}) = k - 1$, then $m_0 \ge 2$. -/
theorem two_le_typeCount_zero_of_fourteen_le {k : ℕ} (hk : 14 ≤ k) (hmod : k % 3 = 1)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (hprev : secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1) :
    2 ≤ typeCount S 0 := by
  have hm3 := typeCount_three_eq_zero_of_card_eq_succ (by omega) hmod hS hcard hprev
  have hbal := balance_fin3 S
  by_contra hm0_lt2
  rcases (show typeCount S 0 = 0 ∨ typeCount S 0 = 1 by omega) with hm0_0 | hm0_1
  · have hm2_1 : typeCount S 2 = 1 := by omega
    rw [typeCount_def] at hm2_1
    obtain ⟨c₂, hc₂⟩ := Finset.card_eq_one.mp hm2_1
    refine not_pattern_nine_type_one (by omega) hmod (c₂.val + 1) hS hcard hprev fun j ↦ ?_
    let c : Fin k := ⟨(c₂.val + 1 + j.val) % k, Nat.mod_lt _ (by omega)⟩
    have hc_ne0 : colType S c ≠ 0 := fun h0 ↦ by
      have := le_typeCount_of_mem h0; omega
    have hc_ne3 : colType S c ≠ 3 := fun h3 ↦ by
      have := le_typeCount_of_mem h3; omega
    have hc_ne2 : colType S c ≠ 2 := fun h2 ↦ by
      have hmem := (hc₂ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩ : c ∈ ({c₂} : Finset _))
      rw [Finset.mem_singleton, Fin.ext_iff] at hmem
      have := c₂.isLt; have := j.isLt; dsimp [c] at hmem
      by_cases hlt : c₂.val + 1 + j.val < k
      · rw [Nat.mod_eq_of_lt hlt] at hmem; omega
      · rw [show c₂.val + 1 + j.val = (c₂.val + 1 + j.val - k) + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hmem
        omega
    have hle3 : colType S c ≤ 3 := by simpa using colType_le_card S c
    change colType S c = 1; omega
  · have hm2_2 : typeCount S 2 = 2 := by omega
    rw [typeCount_def] at hm0_1
    obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hm0_1
    have hz₀_mem : z₀ ∈ Finset.univ.filter (fun i : Fin k ↦ colType S i = 0) := by
      rw [hz₀]; exact Finset.mem_singleton_self z₀
    have hz₀_0 : colType S z₀ = 0 := (Finset.mem_filter.mp hz₀_mem).2
    let S₀ := S.map (cylColRot k z₀.val).toEquiv.toEmbedding
    have hS₀ := isSecure_map_cylColRot (s := z₀.val) hS
    have hcard₀ : S₀.card = k + 1 := (Finset.card_map _).trans hcard
    have hm3₀ : typeCount S₀ 3 = 0 := (typeCount_map_cylColRot (by omega) z₀.val S 3).trans hm3
    have hm2₀ : typeCount S₀ 2 = 2 := (typeCount_map_cylColRot (by omega) z₀.val S 2).trans hm2_2
    have h0_S₀ : colType S₀ ⟨0, by omega⟩ = 0 := by
      rw [colType_map_cylColRot (by omega)]
      exact (congrArg (colType S) (Fin.ext (by simp [Nat.mod_eq_of_lt z₀.isLt]))).trans hz₀_0
    have hne0_S₀ : ∀ i : Fin k, i.val ≠ 0 → colType S₀ i ≠ 0 := fun i hi0 hi_eq0 ↦ by
      rw [colType_map_cylColRot (by omega)] at hi_eq0
      have hi_mem : (⟨(z₀.val + i.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) ∈
          Finset.univ.filter (fun x : Fin k ↦ colType S x = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_eq0⟩
      rw [hz₀, Finset.mem_singleton, Fin.ext_iff] at hi_mem
      dsimp only at hi_mem
      have := z₀.isLt; have := i.isLt
      by_cases hlt : z₀.val + i.val < k
      · rw [Nat.mod_eq_of_lt hlt] at hi_mem; omega
      · rw [show z₀.val + i.val = (z₀.val + i.val - k) + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)] at hi_mem
        omega
    have hne3_S₀ : ∀ i : Fin k, colType S₀ i ≠ 3 := fun i h3 ↦ by
      have := le_typeCount_of_mem h3; omega
    have hor12 : colType S₀ ⟨1, by omega⟩ = 2 ∨ colType S₀ ⟨2, by omega⟩ = 2 := by
      have h1_le : colType S₀ ⟨1, by omega⟩ ≤ 3 := by simpa using colType_le_card S₀ ⟨1, by omega⟩
      have h2_le : colType S₀ ⟨2, by omega⟩ ≤ 3 := by simpa using colType_le_card S₀ ⟨2, by omega⟩
      have h1_ne0 := hne0_S₀ ⟨1, by omega⟩ (by dsimp; omega)
      have h2_ne0 := hne0_S₀ ⟨2, by omega⟩ (by dsimp; omega)
      have h1_ne3 := hne3_S₀ ⟨1, by omega⟩
      have h2_ne3 := hne3_S₀ ⟨2, by omega⟩
      by_contra hnone
      have h1_eq : colType S₀ ⟨1, by omega⟩ = 1 := by omega
      have h2_eq : colType S₀ ⟨2, by omega⟩ = 1 := by omega
      refine not_pattern_zero_one_one (by omega) hmod 0 hS₀ hcard₀ hprev ?_ ?_ ?_
      · convert h0_S₀ using 2; ext; simp
      · convert h1_eq using 2; ext; dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      · convert h2_eq using 2; ext; dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    let S₁ := (S₀.map (cylColRev k).toEquiv.toEmbedding).map
      (cylColRot k (k - 1 - 0)).toEquiv.toEmbedding
    have hS₁ := isSecure_map_cylColRot (s := k - 1 - 0) (isSecure_map_cylColRev hS₀)
    have hcard₁ : S₁.card = k + 1 := (Finset.card_map _).trans ((Finset.card_map _).trans hcard₀)
    have hor_last : colType S₀ ⟨k - 1, by omega⟩ = 2 ∨ colType S₀ ⟨k - 2, by omega⟩ = 2 := by
      have hm1_le : colType S₀ ⟨k - 1, by omega⟩ ≤ 3 := by
        simpa using colType_le_card S₀ ⟨k - 1, by omega⟩
      have hm2_le : colType S₀ ⟨k - 2, by omega⟩ ≤ 3 := by
        simpa using colType_le_card S₀ ⟨k - 2, by omega⟩
      have hm1_ne0 := hne0_S₀ ⟨k - 1, by omega⟩ (by dsimp; omega)
      have hm2_ne0 := hne0_S₀ ⟨k - 2, by omega⟩ (by dsimp; omega)
      have hm1_ne3 := hne3_S₀ ⟨k - 1, by omega⟩
      have hm2_ne3 := hne3_S₀ ⟨k - 2, by omega⟩
      by_contra hnone
      have hm1_eq : colType S₀ ⟨k - 1, by omega⟩ = 1 := by omega
      have hm2_eq : colType S₀ ⟨k - 2, by omega⟩ = 1 := by omega
      have hs1_0 : colType S₁ ⟨0, by omega⟩ = 0 := by
        rw [colType_cylColRevRot (by omega) 0 (by omega)]
        exact (congrArg (colType S₀) (Fin.ext (by simp))).trans h0_S₀
      have hs1_1 : colType S₁ ⟨1, by omega⟩ = 1 := by
        rw [colType_cylColRevRot (by omega) 0 (by omega)]
        exact (congrArg (colType S₀) (Fin.ext (by
          dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]))).trans hm1_eq
      have hs1_2 : colType S₁ ⟨2, by omega⟩ = 1 := by
        rw [colType_cylColRevRot (by omega) 0 (by omega)]
        exact (congrArg (colType S₀) (Fin.ext (by
          dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]))).trans hm2_eq
      refine not_pattern_zero_one_one (by omega) hmod 0 hS₁ hcard₁ hprev ?_ ?_ ?_
      · convert hs1_0 using 2; ext; simp
      · convert hs1_1 using 2; ext; dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
      · convert hs1_2 using 2; ext; dsimp only; rw [zero_add, Nat.mod_eq_of_lt (by omega)]
    obtain ⟨c₁, hc1_bnd, hc1_2⟩ : ∃ c₁ : Fin k, (c₁.val = 1 ∨ c₁.val = 2) ∧ colType S₀ c₁ = 2 := by
      rcases hor12 with h | h
      · exact ⟨⟨1, by omega⟩, Or.inl rfl, h⟩
      · exact ⟨⟨2, by omega⟩, Or.inr rfl, h⟩
    obtain ⟨c₂, hc2_bnd, hc2_2⟩ :
        ∃ c₂ : Fin k, (c₂.val = k - 1 ∨ c₂.val = k - 2) ∧ colType S₀ c₂ = 2 := by
      rcases hor_last with h | h
      · exact ⟨⟨k - 1, by omega⟩, Or.inl rfl, h⟩
      · exact ⟨⟨k - 2, by omega⟩, Or.inr rfl, h⟩
    have hc12_ne : c₁ ≠ c₂ := fun h ↦ by
      have := congrArg Fin.val h; omega
    have htype2_pair : Finset.univ.filter (fun i : Fin k ↦ colType S₀ i = 2) = {c₁, c₂} := by
      refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) (by
        rw [Finset.card_pair hc12_ne, ← typeCount_def]; exact hm2₀.ge)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hnotx
      have hx_ne1 : x ≠ c₁ := fun h ↦ hnotx (Or.inl h)
      have hx_ne2 : x ≠ c₂ := fun h ↦ hnotx (Or.inr h)
      have hx_2 : colType S₀ x = 2 := (Finset.mem_filter.mp hx).2
      have hsub3 : {x, c₁, c₂} ⊆ Finset.univ.filter (fun i : Fin k ↦ colType S₀ i = 2) := by
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy
        · exact hx
        · rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1_2⟩
          · rw [Finset.mem_singleton.mp hy]
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc2_2⟩
      have hcard3 : ({x, c₁, c₂} : Finset (Fin k)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hx_ne1, hx_ne2]), Finset.card_pair hc12_ne]
      have hle := Finset.card_le_card hsub3
      rw [hcard3, ← typeCount_def] at hle
      omega
    refine not_pattern_nine_type_one (by omega) hmod (c₁.val + 1) hS₀ hcard₀ hprev fun j ↦ ?_
    let c : Fin k := ⟨(c₁.val + 1 + j.val) % k, Nat.mod_lt _ (by omega)⟩
    have hc_val : c.val = c₁.val + 1 + j.val := by
      have := j.isLt; exact Nat.mod_eq_of_lt (by omega)
    have hc_ne0 : colType S₀ c ≠ 0 := hne0_S₀ c (by omega)
    have hc_ne3 : colType S₀ c ≠ 3 := hne3_S₀ c
    have hc_ne2 : colType S₀ c ≠ 2 := fun h2 ↦ by
      have hmem : c ∈ ({c₁, c₂} : Finset (Fin k)) := by
        rw [← htype2_pair]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      rcases Finset.mem_insert.mp hmem with h | h
      · have := congrArg Fin.val h; omega
      · have := congrArg Fin.val (Finset.mem_singleton.mp h); have := j.isLt; omega
    have hle3 : colType S₀ c ≤ 3 := by simpa using colType_le_card S₀ c
    change colType S₀ c = 1; omega

/-- Lemma `\label{lem-P3Cnm02}` for $k \ge 15$ (matching the paper's bound $k \le 14$ when
$m_0 = 1$). -/
theorem two_le_typeCount_zero_of_fifteen_le {k : ℕ} (hk : 15 ≤ k) (hmod : k % 3 = 1)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (hprev : secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1) :
    2 ≤ typeCount S 0 :=
  two_le_typeCount_zero_of_fourteen_le (by omega) hmod hS hcard hprev

/-- Lemma `\label{lem-P3Cnm02}` for $k \ge 29$ (as stated in `arXiv:2103.01406v2`). -/
theorem two_le_typeCount_zero_of_twenty_nine_le {k : ℕ} (hk : 29 ≤ k) (hmod : k % 3 = 1)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (hcard : S.card = k + 1)
    (hprev : secureDominationNumber (pathGraph 3 □ cycleGraph (k - 3)) = k - 1) :
    2 ≤ typeCount S 0 :=
  two_le_typeCount_zero_of_fourteen_le (by omega) hmod hS hcard hprev

end StructuralSection7

end Papers.arxiv_2103_01406
