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

public import Mathlib.Algebra.Group.Even
public import Papers.arxiv_2103_01406.P2Path

/-!
# Pre-Parity Structure for $P_2 \mathbin{\square} C_n$ and $M_{2n}$

Boundary cases at $n = 3$, unified cyclic symmetry and trimming machinery, neighbour-distinctness,
block density, forbidden cyclic patterns (`202` and `010`), and modulo-`4` constraints for
$P_2 \mathbin{\square} C_n$ and $M_{2n}$, formalized in Lean with standard Lean axioms.

## Main declarations

- **Boundary cases at $n = 3$**:
  `secureDominationNumber_pathGraph_two_boxProd_cycleGraph_three`,
  `secureDominationNumber_mobiusLadder_three`.
- **Neighbour-distinctness, block density, and forbidden cyclic patterns**:
  `colFinset_ne_succ_of_card_eq`, `mobius_colFinset_ne_succ_of_card_eq`,
  `block_sum_lt_and_mod_four_of_card_eq`, `mobius_block_sum_lt_and_mod_four_of_card_eq`,
  `colType_neighbours_eq_zero_and_mod_four_of_colType_two`,
  `mobius_colType_neighbours_eq_zero_and_mod_four_of_colType_two`,
  `not_pattern_202_and_010_of_card_eq`, `mobius_not_pattern_202_and_010_of_card_eq`,
  `mod_four_eq_zero_of_card_eq_cycleGraph`, `mod_four_eq_zero_of_card_eq_mobiusLadder`.

## Source correspondence

- Section 5 ($P_2 \mathbin{\square} C_n$): unlabelled neighbour-distinctness lemma (line 315),
  `\label{lem-P2Cncl}`, `\label{lem-P2Cn020}`, `\label{lem-P2Cnpatterns}`,
  `\label{lem-P2Cn0mod4}`.
- Subsection 5.1 ($M_{2n}$): transfer of pre-parity lemmas to $M_{2n}$ (line 393) and
  $\gamma_s(M_6) = 3$.

## Formalization notes

- At $n = 3$ (`arXiv:2103.01406v2`, `\label{thm-P2Cn}`, line 381), the prism graph
  $P_2 \mathbin{\square} C_3$ satisfies $\gamma_s(P_2 \mathbin{\square} C_3) = 2$ (witnessed by
  $S = \{(0, 0), (1, 0)\}$) rather than $\lceil (3 \cdot 3 + 1) / 4 \rceil = 3$: in $C_3$, the two
  empty copies share a common neighbour in $S$, so the edge-deletion step of the unlabelled
  neighbour-distinctness lemma (line 315) requires $n \ge 4$. We prove $\gamma_s = 2$ at $n = 3$
  (`secureDominationNumber_pathGraph_two_boxProd_cycleGraph_three`), the sharp formula for $n \ge 4$
  (`secureDominationNumber_pathGraph_two_boxProd_cycleGraph`), and the combined piecewise formula
  for $n \ge 3$ (`secureDominationNumber_pathGraph_two_boxProd_cycleGraph_of_three_le`).
- In the concluding remark of Section 5 (`arXiv:2103.01406v2`, line 389), Winter's four-term
  expression is printed with ceiling brackets rather than floor brackets; the floor version
  $\lfloor (n+7)/8 \rfloor + \lfloor (n+4)/8 \rfloor + \lfloor (n+2)/4 \rfloor +
  \lfloor (n+1)/4 \rfloor$ coincides with the formula of `\label{thm-P2Cn}`
  (`winter_floor_formula_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2103_01406

open SimpleGraph

/-! ### 1. Boundary Cases at $n = 3$: $P_2 \mathbin{\square} C_3$ and $M_6$ -/

lemma adj_p2_path_iff {k : ℕ} (r₁ r₂ : Fin 2) (c₁ c₂ : Fin k) :
    (pathGraph 2 □ pathGraph k).Adj (r₁, c₁) (r₂, c₂) ↔
      (r₂ = r₁.rev ∧ c₂ = c₁) ∨ (r₂ = r₁ ∧ (c₁.val + 1 = c₂.val ∨ c₂.val + 1 = c₁.val)) := by
  have := r₁.isLt; have := r₂.isLt
  rw [boxProd_adj, pathGraph_adj, pathGraph_adj]; simp only [Fin.ext_iff, Fin.val_rev]; omega

lemma colType_le_two {k : ℕ} (S : Finset (Fin 2 × Fin k)) (i : Fin k) :
    colType S i ≤ 2 := by simpa using colType_le_card S i

private lemma colType_eq_two_iff {k : ℕ} (S : Finset (Fin 2 × Fin k)) (i : Fin k) :
    colType S i = 2 ↔ ∀ r : Fin 2, (r, i) ∈ S := by
  rw [colType_def]; refine ⟨fun h r ↦ ?_, fun h ↦ ?_⟩
  · have heq : colFinset S i = Finset.univ := Finset.eq_univ_of_card _ (by simpa using h)
    exact (mem_colFinset S i r).mp (heq ▸ Finset.mem_univ r)
  · simp [Finset.eq_univ_iff_forall.mpr fun r ↦ (mem_colFinset S i r).mpr (h r)]

lemma exists_row_of_colType_eq_one {k : ℕ} {S : Finset (Fin 2 × Fin k)} {i : Fin k}
    (hi : colType S i = 1) : ∃ r : Fin 2, (r, i) ∈ S ∧ (r.rev, i) ∉ S := by
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hi
  refine ⟨r, (mem_colFinset S i r).mp (hr ▸ Finset.mem_singleton_self r), fun hrev ↦ ?_⟩
  have hm := hr ▸ (mem_colFinset S i r.rev).mpr hrev
  rw [Finset.mem_singleton, Fin.ext_iff, Fin.val_rev] at hm; have := r.isLt; omega

lemma notMem_rev_of_colType_eq_one {k : ℕ} {S : Finset (Fin 2 × Fin k)} {i : Fin k}
    {r : Fin 2} (hi : colType S i = 1) (hr : (r, i) ∈ S) : (r.rev, i) ∉ S := by
  obtain ⟨u, _, hurev⟩ := exists_row_of_colType_eq_one hi
  by_cases hru : r = u
  · exact hru ▸ hurev
  · have : r = u.rev := by
      have := r.isLt; have := u.isLt
      ext; simp only [Fin.val_rev]; simp only [Fin.ext_iff] at hru; omega
    exact absurd (this ▸ hr) hurev

lemma exists_guard_after_move {V : Type*} {G : SimpleGraph V} {S : Finset V}
    {v w z : V} (hdom : G.IsDominatingSet (((S : Set V) \ {w}) ∪ {v}))
    (hzS : z ∉ S) (hzv : z ≠ v) (hnadj : ¬ G.Adj z v) :
    ∃ u ∈ S, u ≠ w ∧ G.Adj z u := by
  obtain ⟨u, (⟨huS, huw⟩ | huv), hzu⟩ := hdom z fun h ↦
      h.elim (fun h' ↦ hzS h'.1) (fun h' ↦ hzv (Set.mem_singleton_iff.mp h'))
  · exact ⟨u, huS, Set.mem_singleton_iff.not.mp huw, hzu⟩
  · exact absurd (Set.mem_singleton_iff.mp huv ▸ hzu) hnadj

/-- Boundary case at $n = 3$: the prism graph $P_2 \mathbin{\square} C_3$ has secure domination
number $2$ (witnessed by placing guards on both vertices of a single $P_2$ copy). -/
theorem secureDominationNumber_pathGraph_two_boxProd_cycleGraph_three :
    secureDominationNumber (pathGraph 2 □ cycleGraph 3) = 2 := by
  refine le_antisymm ?_ ?_
  · let S : Finset (Fin 2 × Fin 3) := {(0, 0), (1, 0)}
    have hsec : IsSecureDominatingSet (pathGraph 2 □ cycleGraph 3)
        (S : Set (Fin 2 × Fin 3)) := by
      refine isSecureDominatingSet_of_local fun ⟨r, c⟩ hv ↦ ?_
      have hadj_c0 : (cycleGraph 3).Adj c 0 := by
        fin_cases c <;> [exact absurd (by fin_cases r <;> simp_all [S]) hv; decide; decide]
      refine ⟨(r, 0), by fin_cases r <;> simp [S], Or.inr ⟨hadj_c0, rfl⟩,
        fun ⟨rz, cz⟩ hzS hzv hzw ↦ ?_⟩
      rcases boxProd_adj.mp hzw with ⟨_, hcz_eq⟩ | ⟨_, hrz_eq⟩
      · dsimp only at hcz_eq; subst hcz_eq; exact absurd (by fin_cases rz <;> simp [S]) hzS
      · dsimp only at hrz_eq; subst hrz_eq
        refine Or.inl (Or.inr ⟨?_, rfl⟩)
        fin_cases c <;> fin_cases cz <;> dsimp only <;>
          first | decide | exact absurd rfl hzv
    have hcard : S.card = 2 := by decide
    exact (secureDominationNumber_le_of_isSecureDominatingSet hsec).trans_eq hcard
  · obtain ⟨S, hS, hcard⟩ := exists_isSecureDominatingSet_card_eq (pathGraph 2 □ cycleGraph 3)
    have h1 : 1 ≤ S.card := hcard ▸ one_le_secureDominationNumber_of_nonempty _
    by_contra hlt
    obtain ⟨⟨r, c⟩, hS_eq⟩ := Finset.card_eq_one.mp (show S.card = 1 by omega)
    let c' : Fin 3 := ⟨(c.val + 1) % 3, by omega⟩
    have hnotMem : (r.rev, c') ∉ (S : Set (Fin 2 × Fin 3)) := by
      rw [hS_eq]; simp only [Finset.coe_singleton, Set.mem_singleton_iff, Prod.mk.injEq,
        Fin.ext_iff, Fin.val_rev]
      have := r.isLt; omega
    obtain ⟨u, huS, hadj⟩ := hS.isDominatingSet (r.rev, c') hnotMem
    rw [hS_eq, Finset.coe_singleton, Set.mem_singleton_iff] at huS; subst huS
    rcases boxProd_adj.mp hadj with ⟨_, hc_eq⟩ | ⟨_, hr_eq⟩
    · have := c.isLt; simp only [c', Fin.ext_iff] at hc_eq; omega
    · have := r.isLt; simp only [Fin.ext_iff, Fin.val_rev] at hr_eq; omega

/-! ### 2. Unified Cyclic Framework for $P_2 \mathbin{\square} C_k$ and $M_{2k}$ -/

/-- Predicate identifying the two cyclic $2$-row families
$P_2 \mathbin{\square} C_k$ and $M_{2k}$. -/
def IsP2CyclicGraph (k : ℕ) (G : SimpleGraph (Fin 2 × Fin k)) : Prop :=
  G = pathGraph 2 □ cycleGraph k ∨ G = mobiusLadder k

lemma gamma_p2_path_eq {m : ℕ} (hm : 1 ≤ m) :
    secureDominationNumber (pathGraph 2 □ pathGraph m) = (3 * m + 4) / 4 := by
  by_cases hm2 : 2 ≤ m
  · rw [secureDominationNumber_pathGraph_two_boxProd_pathGraph hm2, ceil_three_mul_add_one_div_four]
  · obtain rfl : m = 1 := by omega
    exact secureDominationNumber_pathGraph_two_boxProd_pathGraph_one

lemma adj_eq_boxProd_path_of_interior {k : ℕ} (hk : 3 ≤ k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G) {x y : Fin 2 × Fin k}
    (hx1 : 1 ≤ x.2.val) (hx2 : x.2.val ≤ k - 2) :
    G.Adj x y ↔ (pathGraph 2 □ pathGraph k).Adj x y := by
  rcases hG with rfl | rfl
  · have := x.2.isLt; have := y.2.isLt
    rw [boxProd_adj, boxProd_adj]
    refine or_congr_right (and_congr_left fun _ ↦ ?_)
    rw [cycleGraph_adj_val_iff hk, pathGraph_adj]; omega
  · rw [mobiusLadder_adj]
    exact ⟨fun h ↦ h.elim id fun ⟨_, _, htw⟩ ↦ by omega, Or.inl⟩

lemma not_pattern_101101_cyclic {k c : ℕ} (hc : c + 5 < k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G)
    {S : Finset (Fin 2 × Fin k)} (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k))) :
    ¬ (colType S ⟨c, by omega⟩ = 1 ∧ colType S ⟨c + 1, by omega⟩ = 0 ∧
        colType S ⟨c + 2, by omega⟩ = 1 ∧ colType S ⟨c + 3, by omega⟩ = 1 ∧
        colType S ⟨c + 4, by omega⟩ = 0 ∧ colType S ⟨c + 5, by omega⟩ = 1) := by
  rcases hG with rfl | rfl
  · exact not_pattern_101101_cycleGraph_two hc hS
  · exact not_pattern_101101_mobiusLadder hc hS

private lemma colType_map_mobiusShiftIso_symm' {k : ℕ} (hk : 2 ≤ k)
    (S : Finset (Fin 2 × Fin k)) (j : Fin k) :
    colType (S.map (mobiusShiftIso k).symm.toEquiv.toEmbedding) j =
      colType S ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := by
  have hj := j.isLt; by_cases hlt : j.val + 1 < k
  · rw [colType_def, colType_def]; congr 1; ext r; simp only [mem_colFinset, Finset.mem_map]
    refine ⟨fun ⟨x, hxS, hx⟩ ↦ ?_,
      fun hr ↦ ⟨(r, ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩), hr, ?_⟩⟩
    · have hx' : x = mobiusShiftIso k (r, j) := (mobiusShiftIso k).symm.toEquiv.eq_symm_apply.mpr hx
      rw [mobiusShiftIso_apply_of_lt hk r j hlt] at hx'
      simpa [Nat.mod_eq_of_lt hlt, ← hx'] using hxS
    · apply (mobiusShiftIso k).injective; change mobiusShiftIso k ((mobiusShiftIso k).symm _) = _
      rw [RelIso.apply_symm_apply, mobiusShiftIso_apply_of_lt hk r j hlt]
      ext <;> [rfl; (dsimp only; rw [Nat.mod_eq_of_lt hlt])]
  · have hj_last : j.val + 1 = k := by omega
    rw [colType_def, colType_def]
    refine Finset.card_bij (fun r _ ↦ r.rev) (fun r hr ↦ ?_)
      (fun _ _ _ _ h ↦ Fin.rev_inj.mp h) (fun r hr ↦ ⟨r.rev, ?_, Fin.rev_rev r⟩)
    · rw [mem_colFinset, Finset.mem_map] at hr; obtain ⟨x, hxS, hx⟩ := hr
      have hx' : x = mobiusShiftIso k (r, j) := (mobiusShiftIso k).symm.toEquiv.eq_symm_apply.mpr hx
      rw [mobiusShiftIso_apply_of_last hk r j hj_last] at hx'; rw [mem_colFinset]
      simpa [hj_last, Nat.mod_self, ← hx'] using hxS
    · rw [mem_colFinset] at hr ⊢
      refine Finset.mem_map.mpr ⟨(r, ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩), hr, ?_⟩
      apply (mobiusShiftIso k).injective; change mobiusShiftIso k ((mobiusShiftIso k).symm _) = _
      rw [RelIso.apply_symm_apply, mobiusShiftIso_apply_of_last hk r.rev j hj_last, Fin.rev_rev]
      ext <;> [rfl; (dsimp only; rw [hj_last, Nat.mod_self])]

lemma exists_cyclic_shift {k : ℕ} (hk : 2 ≤ k) {G : SimpleGraph (Fin 2 × Fin k)}
    (hG : IsP2CyclicGraph k G) (s : ℕ) {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k))) :
    ∃ S' : Finset (Fin 2 × Fin k),
      IsSecureDominatingSet G (S' : Set (Fin 2 × Fin k)) ∧ S'.card = S.card ∧
      ∀ j : Fin k, colType S' j = colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩ := by
  rcases hG with rfl | rfl
  · have hk0 : 0 < k := by omega
    let rot := boxProdCongr (Iso.refl : pathGraph 2 ≃g pathGraph 2) (cycleRotIso k s).symm
    let S' : Finset (Fin 2 × Fin k) := S.map rot.toEquiv.toEmbedding
    have hrot_symm : ∀ (r : Fin 2) (j : Fin k),
        rot.symm (r, j) = (r, ⟨(s + j.val) % k, Nat.mod_lt _ hk0⟩) := fun r j ↦ by
      ext <;> [rfl; (change (cycleRotIso k s j).val = _; rw [cycleRotIso_val hk0 s j, add_comm])]
    refine ⟨S', by simpa [S', Finset.coe_map] using
        (Iso.isSecureDominatingSet_image_iff rot (S : Set (Fin 2 × Fin k))).mpr hS,
      Finset.card_map _, fun j ↦ ?_⟩
    rw [colType_def, colType_def]; congr 1; ext r; simp only [mem_colFinset, S', Finset.mem_map]
    refine ⟨fun ⟨x, hxS, hx⟩ ↦ ?_, fun hr ↦ ⟨rot.symm (r, j), by rwa [hrot_symm], by simp⟩⟩
    have hx' : x = rot.symm (r, j) := rot.toEquiv.eq_symm_apply.mpr hx
    rwa [← hrot_symm, ← hx']
  · induction s with
    | zero => exact ⟨S, hS, rfl, fun j ↦ by congr 1; ext; simp [Nat.mod_eq_of_lt j.isLt]⟩
    | succ s ih =>
      obtain ⟨S₁, hS₁, hcard₁, hcol₁⟩ := ih
      let S₂ := S₁.map (mobiusShiftIso k).symm.toEquiv.toEmbedding
      refine ⟨S₂, by simpa [S₂, Finset.coe_map] using (Iso.isSecureDominatingSet_image_iff
          (mobiusShiftIso k).symm (S₁ : Set (Fin 2 × Fin k))).mpr hS₁,
        by rw [Finset.card_map, hcard₁], fun j ↦ ?_⟩
      rw [colType_map_mobiusShiftIso_symm' hk S₁ j, hcol₁]; congr 1; ext; dsimp only
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s + (j.val + 1) = s + 1 + j.val by omega]

lemma shiftModEquiv_left_inv {k : ℕ} (hk : 0 < k) (s : ℕ) (a : Fin k) :
    (⟨(((s + a.val) % k) + (k - s % k)) % k, Nat.mod_lt _ hk⟩ : Fin k) = a := by
  ext; dsimp only; have hsm := Nat.mod_lt s hk; have hkdiv := (Nat.div_add_mod' s k).symm
  rw [Nat.mod_add_mod, show s + a.val + (k - s % k) = a.val + (s / k + 1) * k by
      rw [show s + a.val + (k - s % k) = a.val + (s / k * k + k) by omega]; congr 1; ring,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]

lemma shiftModEquiv_right_inv {k : ℕ} (hk : 0 < k) (s : ℕ) (i : Fin k) :
    (⟨(s + ((i.val + (k - s % k)) % k)) % k, Nat.mod_lt _ hk⟩ : Fin k) = i := by
  ext; dsimp only; have hsm := Nat.mod_lt s hk; have hkdiv := (Nat.div_add_mod' s k).symm
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
    show s + (i.val + (k - s % k)) = i.val + (s / k + 1) * k by
      rw [show s + (i.val + (k - s % k)) = i.val + (s / k * k + k) by omega]; congr 1; ring,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

lemma typeCount_eq_of_colType_shift {k s : ℕ} (hk : 0 < k)
    {S S' : Finset (Fin 2 × Fin k)}
    (hcol : ∀ j : Fin k, colType S' j = colType S ⟨(s + j.val) % k, Nat.mod_lt _ hk⟩) (t : ℕ) :
    typeCount S' t = typeCount S t := by
  rw [typeCount_def, typeCount_def]
  refine Finset.card_bij (fun j _ ↦ ⟨(s + j.val) % k, Nat.mod_lt _ hk⟩)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcol j).symm.trans
      (Finset.mem_filter.mp hj).2⟩)
    (fun a _ b _ h ↦ by
      have ha := shiftModEquiv_left_inv hk s a
      have hb := shiftModEquiv_left_inv hk s b
      have hval : (s + a.val) % k = (s + b.val) % k := congrArg Fin.val h
      rw [← ha, ← hb]; congr 1; simp [hval])
    (fun i hi ↦ ⟨⟨(i.val + (k - s % k)) % k, Nat.mod_lt _ hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hcol _).trans ((shiftModEquiv_right_inv hk s i).symm ▸ (Finset.mem_filter.mp hi).2)⟩,
      shiftModEquiv_right_inv hk s i⟩)

lemma cyclic_trim_block {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) (hlk : l ≤ k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G) (s : ℕ)
    {S : Finset (Fin 2 × Fin k)} (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k)))
    (hs0 : colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 0)
    (hsl0 : colType S ⟨(s + l - 1) % k, Nat.mod_lt _ (by omega)⟩ = 0) :
    secureDominationNumber (pathGraph 2 □ pathGraph (k - l)) +
      ∑ j : Fin l, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩ ≤ S.card := by
  rcases hG with rfl | rfl
  · exact cycle_trim_block (by omega) hl hlk s hS hs0 hsl0
  · exact mobius_trim_block hk hl hlk s hS hs0 hsl0

/-- Base case $n = 3$ for the Möbius ladder: $\gamma_s(M_6) = 3$. -/
theorem secureDominationNumber_mobiusLadder_three :
    secureDominationNumber (mobiusLadder 3) = 3 := by
  refine le_antisymm ((secureDominationNumber_mobiusLadder_le 3).trans_eq
    (by rw [ite_eq_right_iff.mpr (by decide), ceil_three_mul_add_one_div_four])) ?_
  obtain ⟨S, hS, hcard⟩ := exists_isSecureDominatingSet_card_eq (mobiusLadder 3)
  rw [← hcard]; by_contra hlt
  have hbal := balance_fin2 S
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < typeCount S 0 by rw [typeCount_def] at *; omega)
  obtain ⟨S', hS', _, hcol'⟩ := exists_cyclic_shift (by omega) (Or.inr rfl) i.val hS
  have hc0 : colType S' 0 = 0 := by
    rw [hcol']; simpa [Nat.mod_eq_of_lt i.isLt] using (Finset.mem_filter.mp hi).2
  have hcard2 : S'.card = 2 := by
    have htrim := mobius_trim_block (l := 1) (by omega) (by omega) (by omega) 0 hS' hc0 hc0
    rw [gamma_p2_path_eq (by omega : 1 ≤ 3 - 1), Fin.sum_univ_one] at htrim
    dsimp at htrim; rw [hc0] at htrim; omega
  have hno_pair0 : ∀ {T : Finset (Fin 2 × Fin 3)},
      IsSecureDominatingSet (mobiusLadder 3) (T : Set (Fin 2 × Fin 3)) →
      colType T 0 = 0 → colType T 1 = 0 → False := fun {T} hT hz0 hz1 ↦ by
    have h0e := (colType_eq_zero_iff T 0).mp hz0
    have h1e := (colType_eq_zero_iff T 1).mp hz1
    obtain ⟨⟨rw, cw⟩, hwS, hvw, hdom_m⟩ :=
      (isSecureDominatingSet_iff_forall_notMem _ _).mp hT (0, 1) (h1e 0)
    rw [adj_eq_boxProd_path_of_interior (by omega) (Or.inr rfl) (by decide) (by decide),
      adj_p2_path_iff] at hvw
    have hw_eq : rw = 0 ∧ cw = 2 := by
      rcases hvw with ⟨_, rfl⟩ | ⟨rfl, hcw | hcw⟩
      · exact absurd hwS (h1e _)
      · exact ⟨rfl, Fin.ext (by have := cw.isLt; dsimp at hcw ⊢; omega)⟩
      · rw [(Fin.ext (by dsimp at hcw ⊢; omega) : cw = 0)] at hwS; exact absurd hwS (h0e _)
    rcases hw_eq with ⟨rfl, rfl⟩
    obtain ⟨⟨rz, cz⟩, hzS, hzne, hza⟩ :=
      exists_guard_after_move hdom_m (h0e 1) (by decide) (by decide)
    fin_cases cz
    · exact h0e rz hzS
    · exact h1e rz hzS
    · fin_cases rz
      · exact hzne rfl
      · exact absurd hza (by decide)
  have hsum := sum_colType_eq_card S'
  rw [Fin.sum_univ_three, hc0, zero_add, hcard2] at hsum
  have hc1_ne0 : colType S' 1 ≠ 0 := hno_pair0 hS' hc0
  have hc2_ne0 : colType S' 2 ≠ 0 := fun hc2 ↦ by
    obtain ⟨S'', hS'', _, hcol''⟩ := exists_cyclic_shift (by omega) (Or.inr rfl) 2 hS'
    exact hno_pair0 hS'' (by rw [hcol'']; exact hc2) (by rw [hcol'']; exact hc0)
  have hc1 : colType S' 1 = 1 := by omega
  have hc2 : colType S' 2 = 1 := by omega
  have h0_emp := (colType_eq_zero_iff S' 0).mp hc0
  obtain ⟨r, _, hr1_not⟩ := exists_row_of_colType_eq_one hc1
  obtain ⟨⟨ru, cu⟩, huS, hadj0⟩ := hS'.isDominatingSet (r.rev, 0) (h0_emp r.rev)
  have hr2 : (r, (2 : Fin 3)) ∈ S' := by
    fin_cases cu
    · exact absurd huS (h0_emp _)
    · have hru : ru = r.rev := by
        fin_cases r <;> fin_cases ru <;> first | rfl | exact absurd hadj0 (by decide)
      subst hru; exact absurd huS hr1_not
    · have hru : ru = r := by
        fin_cases r <;> fin_cases ru <;> first | rfl | exact absurd hadj0 (by decide)
      rwa [← hru]
  have hr2_rev_not : (r.rev, (2 : Fin 3)) ∉ S' := notMem_rev_of_colType_eq_one hc2 hr2
  obtain ⟨⟨rw, cw⟩, hwS, hvw, hdom_m⟩ :=
    (isSecureDominatingSet_iff_forall_notMem _ _).mp hS' (r.rev, 1) hr1_not
  rw [adj_eq_boxProd_path_of_interior (by omega) (Or.inr rfl) (by dsimp; omega) (by dsimp; omega),
    adj_p2_path_iff] at hvw
  have hw_eq : rw = r ∧ cw = 1 := by
    rcases hvw with ⟨hrw, rfl⟩ | ⟨rfl, hcw | hcw⟩
    · rw [Fin.rev_rev] at hrw; exact ⟨hrw, rfl⟩
    · rw [(Fin.ext (by have := cw.isLt; dsimp at hcw ⊢; omega) : cw = 2)] at hwS
      exact absurd hwS hr2_rev_not
    · rw [(Fin.ext (by dsimp at hcw ⊢; omega) : cw = 0)] at hwS; exact absurd hwS (h0_emp _)
  obtain ⟨hrw, rfl⟩ := hw_eq; rw [hrw] at hdom_m
  obtain ⟨⟨rz, cz⟩, hzS, hzne, hza⟩ := exists_guard_after_move hdom_m (h0_emp r)
    (by simp [Fin.ext_iff])
    (by fin_cases r <;> decide)
  fin_cases cz
  · exact h0_emp rz hzS
  · have hrz : rz = r := by
      fin_cases r <;> fin_cases rz <;> first | rfl | exact absurd hza (by decide)
    exact hzne (Prod.ext hrz rfl)
  · have hrz : rz = r.rev := by
      fin_cases r <;> fin_cases rz <;> first | rfl | exact absurd hza (by decide)
    rw [hrz] at hzS; exact hr2_rev_not hzS

/-! ### 3. Shared Pre-Parity Structural Lemmas (`4 ≤ k`, `S.card = ⌈(3k - 3)/4⌉₊`) -/

/-- No two cyclically adjacent copies in $P_2 \mathbin{\square} C_k$ (`4 ≤ k`) can have the same
`S`-slice when $|S| = \lceil (3k - 3) / 4 \rceil$. -/
theorem colFinset_ne_succ_of_card_eq {k : ℕ} (hk : 4 ≤ k) {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ cycleGraph k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) (i : Fin k) :
    colFinset S i ≠ colFinset S ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ := fun hsame ↦ by
  have hle := cycle_cut_same_col hk hS i hsame
  rw [gamma_p2_path_eq (by omega), hcard, ceil_three_mul_sub_three_div_four (by omega)] at hle
  omega

/-- No two adjacent copies in $M_{2k}$ (`4 ≤ k`) can have matching `S`-slices (respecting the
twist between column `k - 1` and column `0`) when $|S| = \lceil (3k - 3) / 4 \rceil$. -/
theorem mobius_colFinset_ne_succ_of_card_eq {k : ℕ} (hk : 4 ≤ k) {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (mobiusLadder k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) :
    (∀ (i : Fin k) (hi : i.val + 1 < k), colFinset S i ≠ colFinset S ⟨i.val + 1, hi⟩) ∧
      ¬ (∀ r : Fin 2, (r, ⟨0, by omega⟩) ∈ S ↔ (r.rev, ⟨k - 1, by omega⟩) ∈ S) := by
  have htw : ∀ {S' : Finset (Fin 2 × Fin k)},
      IsSecureDominatingSet (mobiusLadder k) (S' : Set (Fin 2 × Fin k)) →
      S'.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊ →
      ¬ (∀ r : Fin 2, (r, ⟨0, by omega⟩) ∈ S' ↔ (r.rev, ⟨k - 1, by omega⟩) ∈ S') :=
    fun hS' hcard' htwist ↦ by
      have hle := mobius_cut_twist hk hS' htwist
      rw [gamma_p2_path_eq (by omega), hcard', ceil_three_mul_sub_three_div_four (by omega)] at hle
      omega
  refine ⟨fun i hi hsame ↦ ?_, htw hS hcard⟩
  have hiter : ∀ (m : ℕ) (hm : m < k),
      ∃ S' : Finset (Fin 2 × Fin k),
        IsSecureDominatingSet (mobiusLadder k) (S' : Set (Fin 2 × Fin k)) ∧ S'.card = S.card ∧
        ∀ (r : Fin 2) (c : Fin k),
          (r, c) ∈ S' ↔
            if hlt : c.val + m < k then (r, ⟨c.val + m, hlt⟩) ∈ S
            else (r.rev, ⟨c.val + m - k, by have := c.isLt; omega⟩) ∈ S := by
    intro m; induction m with
    | zero => exact fun _ ↦ ⟨S, hS, rfl, fun _ c ↦ by simp [c.isLt]⟩
    | succ m ihm =>
      intro hm1
      obtain ⟨S₁, hS₁, hc₁, hmem₁⟩ := ihm (by omega)
      let S₂ := S₁.map (mobiusShiftIso k).symm.toEquiv.toEmbedding
      have hmem₂ : ∀ (r : Fin 2) (c : Fin k),
          (r, c) ∈ S₂ ↔ mobiusShiftIso k (r, c) ∈ S₁ := fun r c ↦ by
        simp only [S₂, Finset.mem_map]
        refine ⟨fun ⟨x, hxS, hx⟩ ↦ ?_, fun h ↦ ⟨mobiusShiftIso k (r, c), h, by simp⟩⟩
        have hx' : x = mobiusShiftIso k (r, c) :=
          (mobiusShiftIso k).symm.toEquiv.eq_symm_apply.mpr hx
        rwa [← hx']
      refine ⟨S₂, by simpa [S₂, Finset.coe_map] using (Iso.isSecureDominatingSet_image_iff
          (mobiusShiftIso k).symm (S₁ : Set (Fin 2 × Fin k))).mpr hS₁,
        (Finset.card_map _).trans hc₁, fun r c ↦ ?_⟩
      rw [hmem₂]; have := c.isLt
      by_cases hc_lt : c.val + 1 < k
      · rw [mobiusShiftIso_apply_of_lt (by omega) r c hc_lt, hmem₁]; dsimp only
        by_cases hlt2 : c.val + 1 + m < k
        · have hlt2' : c.val + (m + 1) < k := by omega
          simp only [hlt2, hlt2', dite_true]
          exact ⟨fun h ↦ by convert h using 2; ext; dsimp; omega,
            fun h ↦ by convert h using 2; ext; dsimp; omega⟩
        · have hlt2' : ¬ c.val + (m + 1) < k := by omega
          simp only [hlt2, hlt2', dite_false]
          exact ⟨fun h ↦ by convert h using 2; ext; dsimp; omega,
            fun h ↦ by convert h using 2; ext; dsimp; omega⟩
      · have hc_last : c.val + 1 = k := by omega
        rw [mobiusShiftIso_apply_of_last (by omega) r c hc_last, hmem₁]; dsimp only
        have hm_lt : 0 + m < k := by omega
        have hnot : ¬ c.val + (m + 1) < k := by omega
        simp only [hm_lt, dite_true, hnot, dite_false]
        exact ⟨fun h ↦ by convert h using 2; ext; dsimp; omega,
          fun h ↦ by convert h using 2; ext; dsimp; omega⟩
  obtain ⟨S', hS', hc', hmem'⟩ := hiter (i.val + 1) hi
  refine htw hS' (hc'.trans hcard) fun r ↦ ?_
  rw [hmem', hmem']
  have hlast_nlt : ¬ (k - 1) + (i.val + 1) < k := by omega
  simp only [zero_add, hi, hlast_nlt, dite_true, dite_false, Fin.rev_rev]
  have hlast_idx : (⟨(k - 1) + (i.val + 1) - k, by omega⟩ : Fin k) = i :=
    Fin.ext (by dsimp; omega)
  rw [hlast_idx, ← mem_colFinset S ⟨i.val + 1, hi⟩ r, ← hsame, mem_colFinset]

lemma cyclic_colFinset_ne_succ {k : ℕ} (hk : 4 ≤ k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G)
    {S : Finset (Fin 2 × Fin k)} (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) (i : Fin k) (hi : i.val + 1 < k) :
    colFinset S i ≠ colFinset S ⟨i.val + 1, hi⟩ := by
  rcases hG with rfl | rfl
  · have h := colFinset_ne_succ_of_card_eq hk hS hcard i
    simpa [Nat.mod_eq_of_lt hi] using h
  · exact (mobius_colFinset_ne_succ_of_card_eq hk hS hcard).1 i hi

lemma not_adj_colType_zero_zero {k : ℕ} (hk : 4 ≤ k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G)
    {S : Finset (Fin 2 × Fin k)} (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) (s : ℕ) :
    ¬ (colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧
        colType S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ = 0) := by
  rintro ⟨hz0, hz1⟩
  obtain ⟨S', hS', hc', hcol'⟩ := exists_cyclic_shift (by omega) hG s hS
  have h0' : colType S' ⟨0, by omega⟩ = 0 := by rw [hcol', add_zero]; exact hz0
  have h1' : colType S' ⟨1, by omega⟩ = 0 := by rw [hcol']; exact hz1
  have h0_eq : colFinset S' ⟨0, by omega⟩ = ∅ := Finset.card_eq_zero.mp h0'
  have h1_eq : colFinset S' ⟨1, by omega⟩ = ∅ := Finset.card_eq_zero.mp h1'
  exact cyclic_colFinset_ne_succ hk hG hS' (hc'.trans hcard) ⟨0, by omega⟩ (by dsimp; omega)
    (h0_eq.trans h1_eq.symm)

lemma block_sum_lt_and_mod_four_nat {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) (hlk : l < k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G) (s : ℕ)
    {S : Finset (Fin 2 × Fin k)} (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊)
    (hs0 : colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 0)
    (hsl0 : colType S ⟨(s + l - 1) % k, Nat.mod_lt _ (by omega)⟩ = 0) :
    4 * (∑ j : Fin l, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩) < 3 * l ∧
      (4 * (∑ j : Fin l, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩) + 1 = 3 * l →
        k % 4 = 0) := by
  have htrim := cyclic_trim_block hk hl (by omega) hG s hS hs0 hsl0
  rw [gamma_p2_path_eq (by omega), hcard, ceil_three_mul_sub_three_div_four (by omega)] at htrim
  set c := ∑ j : Fin l, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩
  obtain ⟨m, hm⟩ : ∃ m, k = m + l := ⟨k - l, by omega⟩
  have h4 : (3 * m + 4) / 4 + c ≤ 3 * (m + l) / 4 := by
    simpa [show k - l = m by omega, hm] using htrim
  refine ⟨by omega, fun _ ↦ ?_⟩
  have hdiv : 3 * (m + l) ≤ 4 * (3 * (m + l) / 4) := by omega
  rw [hm]; omega

/-- Density bound for a block (or consecutive blocks) of length `l < k` in
$P_2 \mathbin{\square} C_k$ when $|S| = \lceil (3k - 3) / 4 \rceil$: its vertex count `c` in `S`
satisfies $c < 3l / 4$, and $c = (3l - 1) / 4$ implies $k \equiv 0 \pmod{4}$. -/
theorem block_sum_lt_and_mod_four_of_card_eq {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l) (hlk : l < k)
    (s : ℕ) {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ cycleGraph k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊)
    (hs0 : colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 0)
    (hsl0 : colType S ⟨(s + l - 1) % k, Nat.mod_lt _ (by omega)⟩ = 0) :
    ((∑ j : Fin l, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩ : ℕ) : ℚ) <
      3 * (l : ℚ) / 4 ∧
    (((∑ j : Fin l, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩ : ℕ) : ℚ) =
      (3 * (l : ℚ) - 1) / 4 → k % 4 = 0) := by
  obtain ⟨h1, h2⟩ := block_sum_lt_and_mod_four_nat hk hl hlk (Or.inl rfl) s hS hcard hs0 hsl0
  set c := ∑ j : Fin l, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩
  refine ⟨?_, fun heq ↦ h2 ?_⟩
  · have hq : (4 : ℚ) * (c : ℚ) < 3 * (l : ℚ) := by exact_mod_cast h1
    linarith
  · have hq : (4 : ℚ) * (c : ℚ) + 1 = 3 * (l : ℚ) := by linarith
    exact_mod_cast hq

/-- Density bound for a block (or consecutive blocks) of length `l < k` in $M_{2k}$ when
$|S| = \lceil (3k - 3) / 4 \rceil$. -/
theorem mobius_block_sum_lt_and_mod_four_of_card_eq {k l : ℕ} (hk : 2 ≤ k) (hl : 1 ≤ l)
    (hlk : l < k) (s : ℕ) {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (mobiusLadder k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊)
    (hs0 : colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 0)
    (hsl0 : colType S ⟨(s + l - 1) % k, Nat.mod_lt _ (by omega)⟩ = 0) :
    ((∑ j : Fin l, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩ : ℕ) : ℚ) <
      3 * (l : ℚ) / 4 ∧
    (((∑ j : Fin l, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩ : ℕ) : ℚ) =
      (3 * (l : ℚ) - 1) / 4 → k % 4 = 0) := by
  obtain ⟨h1, h2⟩ := block_sum_lt_and_mod_four_nat hk hl hlk (Or.inr rfl) s hS hcard hs0 hsl0
  set c := ∑ j : Fin l, colType S ⟨(s + j.val) % k, Nat.mod_lt _ (by omega)⟩
  refine ⟨?_, fun heq ↦ h2 ?_⟩
  · have hq : (4 : ℚ) * (c : ℚ) < 3 * (l : ℚ) := by exact_mod_cast h1
    linarith
  · have hq : (4 : ℚ) * (c : ℚ) + 1 = 3 * (l : ℚ) := by linarith
    exact_mod_cast hq

lemma cyclic_020_of_colType_two {k : ℕ} (hk : 4 ≤ k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G)
    {S : Finset (Fin 2 × Fin k)} (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) (i : Fin k) (hi2 : colType S i = 2) :
    colType S ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧
      colType S ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧ k % 4 = 0 := by
  have hm2_pos : 0 < typeCount S 2 :=
    Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi2⟩⟩
  have hm0_ge2 : 2 ≤ typeCount S 0 := by
    have h := typeCount_zero_eq_ceil_div_four_add_typeCount_two (by omega) hcard
    rw [ceil_div_four] at h; omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < typeCount S 0 by rw [typeCount_def] at *; omega)
  have hz0 : colType S z = 0 := (Finset.mem_filter.mp hz).2
  obtain ⟨S', hS', hc', hcol'⟩ := exists_cyclic_shift (by omega) hG z.val hS
  have hcard' : S'.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊ := hc'.trans hcard
  have h0' : colType S' ⟨0, by omega⟩ = 0 := by
    rw [hcol', add_zero]; simpa [Nat.mod_eq_of_lt z.isLt] using hz0
  have hm0'_ge2 : 2 ≤ typeCount S' 0 := by
    rwa [typeCount_eq_of_colType_shift (by omega) hcol' 0]
  obtain ⟨j, hj_def⟩ : ∃ j : Fin k, ⟨(i.val + (k - z.val)) % k, Nat.mod_lt _ (by omega)⟩ = j :=
    ⟨_, rfl⟩
  have hj_lt : j.val < k := j.isLt
  have hj_idx : (⟨(z.val + j.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i := by
    rw [← hj_def]; ext; dsimp; have := z.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show z.val + (i.val + (k - z.val)) = i.val + 1 * k by omega,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hj2 : colType S' j = 2 := by rw [hcol', hj_idx]; exact hi2
  have hj_pos : 1 ≤ j.val := by
    by_contra h; have : j = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [this, h0'] at hj2; omega
  let L := (Finset.range j.val).filter fun a ↦
    if h : a < k then colType S' ⟨a, h⟩ = 0 else False
  have hL_ne : L.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hj_pos, by simp [show 0 < k by omega, h0']⟩⟩
  let R := (Finset.Icc (j.val + 1) k).filter fun b ↦
    colType S' ⟨b % k, Nat.mod_lt _ (by omega)⟩ = 0
  have hR_ne : R.Nonempty := ⟨k, Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, by simpa [Nat.mod_self] using h0'⟩⟩
  obtain ⟨a, ha_def⟩ : ∃ a, L.max' hL_ne = a := ⟨_, rfl⟩
  obtain ⟨b, hb_def⟩ : ∃ b, R.min' hR_ne = b := ⟨_, rfl⟩
  have ha_mem : a ∈ L := ha_def ▸ L.max'_mem hL_ne
  have hb_mem : b ∈ R := hb_def ▸ R.min'_mem hR_ne
  have ha_lt : a < j.val := Finset.mem_range.mp (Finset.mem_filter.mp ha_mem).1
  have ha0 : colType S' ⟨a, by omega⟩ = 0 := by
    have hmem := (Finset.mem_filter.mp ha_mem).2
    simpa [show a < k by omega] using hmem
  obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hb_mem).1
  have hb0 : colType S' ⟨b % k, Nat.mod_lt _ (by omega)⟩ = 0 := (Finset.mem_filter.mp hb_mem).2
  have hinner_pos : ∀ t (_ : a < t) (_ : t < b),
      1 ≤ colType S' ⟨t, by omega⟩ := fun t hta htb ↦ by
    by_contra h0t
    have ht0 : colType S' ⟨t, by omega⟩ = 0 := by omega
    by_cases htj : t < j.val
    · have hle_a := ha_def ▸ L.le_max' t (Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr htj, by simp [show t < k by omega, ht0]⟩)
      omega
    · have hne_j : t ≠ j.val := fun heq ↦ by
        rw [(Fin.ext heq : (⟨t, by omega⟩ : Fin k) = j)] at ht0; omega
      have htb_mod : colType S' ⟨t % k, Nat.mod_lt _ (by omega)⟩ = 0 := by
        simpa [Nat.mod_eq_of_lt (by omega : t < k)] using ht0
      have hle_b := hb_def ▸ R.min'_le t (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, htb_mod⟩)
      omega
  let l := b - a + 1
  have hl_lt_k : l < k := by
    by_contra hge
    rcases (show (a = 0 ∧ b = k) ∨ (a = 0 ∧ b = k - 1) ∨ (a = 1 ∧ b = k) by dsimp [l] at hge; omega)
      with ⟨ha_z, hb_k⟩ | ⟨ha_z, hb_k1⟩ | ⟨ha_1, hb_k⟩
    · have hsub : (Finset.univ.filter fun x : Fin k ↦ colType S' x = 0) ⊆ {⟨0, by omega⟩} := by
        intro x hx; have hx0 := (Finset.mem_filter.mp hx).2; have := x.isLt
        by_cases hx_z : x.val = 0
        · exact Finset.mem_singleton.mpr (Fin.ext hx_z)
        · have hpos_x : 1 ≤ colType S' x := hinner_pos x.val (by omega) (by omega)
          omega
      have hle1 : typeCount S' 0 ≤ 1 := by
        rw [typeCount_def]; exact (Finset.card_le_card hsub).trans (by simp)
      omega
    · rw [hb_k1] at hb0
      exact not_adj_colType_zero_zero hk hG hS' hcard' (k - 1)
        ⟨by simpa [Nat.mod_eq_of_lt (by omega : k - 1 < k)] using hb0,
         by simpa [show k - 1 + 1 = k by omega] using h0'⟩
    · have ha1 : colType S' ⟨1 % k, Nat.mod_lt _ (by omega)⟩ = 0 := by
        convert ha0 using 2; ext; dsimp; rw [Nat.mod_eq_of_lt (by omega : 1 < k), ha_1]
      exact not_adj_colType_zero_zero hk hG hS' hcard' 0 ⟨by simpa using h0', ha1⟩
  have hblk_ge : l - 1 ≤ ∑ u : Fin l, colType S' ⟨(a + u.val) % k, Nat.mod_lt _ (by omega)⟩ := by
    let uj : Fin l := ⟨j.val - a, by dsimp [l]; omega⟩
    let f : Fin l → ℕ := fun u ↦ if u.val = 0 ∨ u.val = l - 1 then 0 else if u = uj then 2 else 1
    have hle : ∀ u : Fin l, f u ≤ colType S' ⟨(a + u.val) % k, Nat.mod_lt _ (by omega)⟩ :=
      fun u ↦ by
        have := u.isLt; dsimp [f]; split_ifs with hend huj
        · omega
        · subst huj
          have heq : (⟨(a + uj.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = j := by
            ext; dsimp [uj]; rw [show a + (j.val - a) = j.val by omega, Nat.mod_eq_of_lt hj_lt]
          rw [heq, hj2]
        · have hlt_k : a + u.val < k := by dsimp [l] at *; omega
          simpa [Nat.mod_eq_of_lt hlt_k] using
            hinner_pos (a + u.val) (by omega) (by dsimp [l] at *; omega)
    refine le_trans ?_ (Finset.sum_le_sum fun u _ ↦ hle u)
    let g : Fin l → ℕ := fun u ↦ if u.val = 0 ∨ u.val = l - 1 then 0 else 1
    have hfg : ∑ u : Fin l, f u = ∑ u : Fin l, g u + 1 := by
      have hdiff : ∀ u : Fin l, f u = g u + if u = uj then 1 else 0 := fun u ↦ by
        by_cases h2 : u = uj
        · subst h2; have h1 : ¬ (uj.val = 0 ∨ uj.val = l - 1) := by dsimp [uj, l]; omega
          dsimp [f, g]; split_ifs <;> omega
        · dsimp [f, g]; split_ifs <;> omega
      simp [hdiff, Finset.sum_add_distrib]
    have hg : ∑ u : Fin l, g u = l - 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun x ↦ if x = 0 ∨ x = l - 1 then 0 else 1) l]
      have hsum0 : ∀ m, ∑ x ∈ Finset.range (m + 1), (if x = 0 then 0 else 1) = m := fun m ↦ by
        induction m with
        | zero => decide
        | succ m ih => rw [Finset.sum_range_succ, ih]; simp
      obtain ⟨m, hm⟩ : ∃ m, l = m + 2 := ⟨l - 2, by dsimp [l]; omega⟩
      rw [hm, show m + 2 - 1 = m + 1 by omega, Finset.sum_range_succ,
        ite_eq_left_iff.mpr fun h ↦ absurd (Or.inr rfl) h, add_zero]
      refine (Finset.sum_congr rfl fun x hx ↦ ?_).trans (by simpa using hsum0 m)
      rw [Finset.mem_range] at hx; split_ifs <;> omega
    omega
  have ha0_mod : colType S' ⟨a % k, Nat.mod_lt _ (by omega)⟩ = 0 := by
    simpa [Nat.mod_eq_of_lt (by omega : a < k)] using ha0
  have hb0_mod : colType S' ⟨(a + l - 1) % k, Nat.mod_lt _ (by omega)⟩ = 0 := by
    simpa [show a + l - 1 = b by dsimp [l]; omega] using hb0
  obtain ⟨hlt_cl, hmod_cl⟩ :=
    block_sum_lt_and_mod_four_nat (by omega) (by dsimp [l]; omega) hl_lt_k hG a hS' hcard'
      ha0_mod hb0_mod
  have hl3 : l = 3 := by dsimp [l] at *; omega
  have ha_eq : a = j.val - 1 := by dsimp [l] at hl3; omega
  have hb_eq : b = j.val + 1 := by dsimp [l] at hl3; omega
  have hsum_eq2 : ∑ u : Fin l, colType S' ⟨(a + u.val) % k, Nat.mod_lt _ (by omega)⟩ = 2 := by
    omega
  have hk_mod4 : k % 4 = 0 := hmod_cl (by omega)
  have hprev_S : colType S ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩ = 0 := by
    have ha0_S : colType S ⟨(z.val + a % k) % k, Nat.mod_lt _ (by omega)⟩ = 0 :=
      (hcol' ⟨a % k, Nat.mod_lt _ (by omega)⟩).symm.trans ha0_mod
    convert ha0_S using 2; ext; dsimp only
    have := z.isLt; have := i.isLt
    have hj_val : j.val = (i.val + (k - z.val)) % k := (congrArg Fin.val hj_def).symm
    rw [ha_eq, Nat.mod_eq_of_lt (by omega : j.val - 1 < k)]
    by_cases hiz : z.val ≤ i.val
    · have hjv : j.val = i.val - z.val := by
        rw [hj_val, show i.val + (k - z.val) = (i.val - z.val) + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hjv, show z.val + (i.val - z.val - 1) = i.val - 1 by omega,
        show i.val + (k - 1) = (i.val - 1) + 1 * k by omega, Nat.add_mul_mod_self_right]
    · have hjv : j.val = i.val + (k - z.val) := by rw [hj_val, Nat.mod_eq_of_lt (by omega)]
      rw [hjv, show z.val + (i.val + (k - z.val) - 1) = i.val + (k - 1) by omega]
  have hnext_S : colType S ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 0 := by
    rw [hb_eq] at hb0
    have hb0' : colType S ⟨(z.val + ((j.val + 1) % k)) % k, Nat.mod_lt _ (by omega)⟩ = 0 := by
      rw [← hcol' ⟨(j.val + 1) % k, Nat.mod_lt _ (by omega)⟩]; exact hb0
    convert hb0' using 2; ext; dsimp only
    have hzj : (z.val + j.val) % k = i.val := congrArg Fin.val hj_idx
    calc (i.val + 1) % k = ((z.val + j.val) % k + 1) % k := by rw [hzj]
      _ = (z.val + j.val + 1) % k := Nat.mod_add_mod _ _ _
      _ = (z.val + (j.val + 1)) % k := by rw [add_assoc]
      _ = (z.val % k + (j.val + 1) % k) % k := Nat.add_mod _ _ _
      _ = (z.val + (j.val + 1) % k) % k := by rw [Nat.mod_eq_of_lt z.isLt]
  exact ⟨hprev_S, hnext_S, hk_mod4⟩

/-- In $P_2 \mathbin{\square} C_k$ (`4 ≤ k`) with $|S| = \lceil (3k - 3) / 4 \rceil$, any copy of
type `2` has both cyclic neighbours of type `0` (`020`) and forces $k \equiv 0 \pmod{4}$. -/
theorem colType_neighbours_eq_zero_and_mod_four_of_colType_two {k : ℕ} (hk : 4 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ cycleGraph k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) (i : Fin k) (hi2 : colType S i = 2) :
    colType S ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧
      colType S ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧ k % 4 = 0 :=
  cyclic_020_of_colType_two hk (Or.inl rfl) hS hcard i hi2

/-- In $M_{2k}$ (`4 ≤ k`) with $|S| = \lceil (3k - 3) / 4 \rceil$, any copy of type `2` has both
cyclic neighbours of type `0` (`020`) and forces $k \equiv 0 \pmod{4}$. -/
theorem mobius_colType_neighbours_eq_zero_and_mod_four_of_colType_two {k : ℕ} (hk : 4 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (mobiusLadder k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) (i : Fin k) (hi2 : colType S i = 2) :
    colType S ⟨(i.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧
      colType S ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧ k % 4 = 0 :=
  cyclic_020_of_colType_two hk (Or.inr rfl) hS hcard i hi2

private lemma not_pattern_202_cyclic {k : ℕ} (hk : 4 ≤ k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G)
    {S : Finset (Fin 2 × Fin k)} (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) (s : ℕ) :
    ¬ (colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 2 ∧
        colType S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧
        colType S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ = 2) := by
  rintro ⟨ht0, ht1, ht2⟩
  obtain ⟨S', hS', hc', hcol'⟩ := exists_cyclic_shift (by omega) hG (s + (k - 1)) hS
  have hcard' : S'.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊ := hc'.trans hcard
  have hc1 : colType S' ⟨1, by omega⟩ = 2 := by
    rw [hcol']; convert ht0 using 2; ext; dsimp only
    rw [show s + (k - 1) + 1 = s + 1 * k by omega, Nat.add_mul_mod_self_right]
  have hc2 : colType S' ⟨2, by omega⟩ = 0 := by
    rw [hcol']; convert ht1 using 2; ext; dsimp only
    rw [show s + (k - 1) + 2 = (s + 1) + 1 * k by omega, Nat.add_mul_mod_self_right]
  have hc3 : colType S' ⟨3, by omega⟩ = 2 := by
    rw [hcol']; convert ht2 using 2; ext; dsimp only
    rw [show s + (k - 1) + 3 = (s + 2) + 1 * k by omega, Nat.add_mul_mod_self_right]
  obtain ⟨hc0_raw, _, hk_mod4⟩ := cyclic_020_of_colType_two hk hG hS' hcard' ⟨1, by omega⟩ hc1
  have hc0 : colType S' ⟨0, by omega⟩ = 0 := by
    simpa [show (1 + (k - 1)) % k = 0 by rw [show 1 + (k - 1) = k by omega, Nat.mod_self]]
      using hc0_raw
  by_cases hk4 : k = 4
  · subst hk4
    have hsum := sum_colType_eq_card S'
    rw [Fin.sum_univ_four, hcard', ceil_three_mul_sub_three_div_four (by omega)] at hsum
    change colType S' 0 = 0 at hc0; change colType S' 1 = 2 at hc1
    change colType S' 2 = 0 at hc2; change colType S' 3 = 2 at hc3
    omega
  · have hk8 : 8 ≤ k := by omega
    obtain ⟨_, hc4_raw, _⟩ := cyclic_020_of_colType_two hk hG hS' hcard' ⟨3, by omega⟩ hc3
    have hc4 : colType S' ⟨4, by omega⟩ = 0 := by
      simpa [Nat.mod_eq_of_lt (by omega : 4 < k)] using hc4_raw
    obtain ⟨hlt, _⟩ := block_sum_lt_and_mod_four_nat (by omega) (l := 5) (by omega) (by omega)
      hG 0 hS' hcard' (by simpa using hc0)
      (by simpa [Nat.mod_eq_of_lt (by omega : 4 < k)] using hc4)
    have hsum5 : ∑ j : Fin 5, colType S' ⟨(0 + j.val) % k, Nat.mod_lt _ (by omega)⟩ = 4 := by
      rw [Fin.sum_univ_five]
      simp only [zero_add, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
        Nat.mod_eq_of_lt (by omega : 0 < k), Nat.mod_eq_of_lt (by omega : 1 < k),
        Nat.mod_eq_of_lt (by omega : 2 < k), Nat.mod_eq_of_lt (by omega : 3 < k),
        Nat.mod_eq_of_lt (by omega : 4 < k), hc0, hc1, hc2, hc3, hc4]
    omega

lemma not_pattern_010_cyclic {k : ℕ} (hk : 4 ≤ k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G)
    {S : Finset (Fin 2 × Fin k)} (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) (s : ℕ) :
    ¬ (colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧
        colType S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1 ∧
        colType S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ = 0) := by
  rintro ⟨ht0, ht1, ht2⟩
  obtain ⟨S', hS', hc', hcol'⟩ := exists_cyclic_shift (by omega) hG s hS
  have hcard' : S'.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊ := hc'.trans hcard
  have hc0 : colType S' ⟨0, by omega⟩ = 0 := by rw [hcol', add_zero]; exact ht0
  have hc1 : colType S' ⟨1, by omega⟩ = 1 := by rw [hcol']; exact ht1
  have hc2 : colType S' ⟨2, by omega⟩ = 0 := by rw [hcol']; exact ht2
  have h0_emp := (colType_eq_zero_iff S' ⟨0, by omega⟩).mp hc0
  have h2_emp := (colType_eq_zero_iff S' ⟨2, by omega⟩).mp hc2
  obtain ⟨r, hr1, hr1_rev_not⟩ := exists_row_of_colType_eq_one hc1
  -- Column `2` (`1 ≤ 2 ≤ k - 2`) is interior even at `k = 4`: dominating `(r.rev, 2)` gives
  -- `(r.rev, 3) ∈ S'`.
  have honly_r_rev_2 : ∀ u : Fin 2 × Fin k,
      u ∈ S' → G.Adj (r.rev, ⟨2, by omega⟩) u → u = (r.rev, ⟨3, by omega⟩) := by
    rintro ⟨ru, cu⟩ huS hadj
    rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
      adj_p2_path_iff] at hadj
    rcases hadj with ⟨_, rfl⟩ | ⟨rfl, hcu | hcu⟩
    · exact absurd huS (h2_emp _)
    · exact Prod.ext rfl (Fin.ext (by dsimp at hcu ⊢; omega))
    · rw [(Fin.ext (by dsimp at hcu ⊢; omega) : cu = ⟨1, by omega⟩)] at huS
      exact absurd huS hr1_rev_not
  obtain ⟨u2, hu2S, hadj2⟩ := hS'.isDominatingSet (r.rev, ⟨2, by omega⟩) (h2_emp r.rev)
  have hr_rev_3 : (r.rev, ⟨3, by omega⟩) ∈ S' := honly_r_rev_2 u2 hu2S hadj2 ▸ hu2S
  -- Guarding `(r.rev, 1)` (interior!) forces `w = (r, 1)` to move, leaving `(r, 2)` to be
  -- covered by `(r, 3) ∈ S'`.
  obtain ⟨⟨rw1, cw1⟩, hw1S, hvw1, hdom1⟩ :=
    (isSecureDominatingSet_iff_forall_notMem _ _).mp hS' (r.rev, ⟨1, by omega⟩) hr1_rev_not
  rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
    adj_p2_path_iff] at hvw1
  have hw1_eq : rw1 = r ∧ cw1 = ⟨1, by omega⟩ := by
    rcases hvw1 with ⟨hrw, rfl⟩ | ⟨_, hcw | hcw⟩
    · rw [Fin.rev_rev] at hrw; exact ⟨hrw, rfl⟩
    · rw [(Fin.ext (by dsimp at hcw ⊢; omega) : cw1 = ⟨2, by omega⟩)] at hw1S
      exact absurd hw1S (h2_emp _)
    · rw [(Fin.ext (by dsimp at hcw ⊢; omega) : cw1 = ⟨0, by omega⟩)] at hw1S
      exact absurd hw1S (h0_emp _)
  obtain ⟨hrw1, hcw1⟩ := hw1_eq; subst cw1; rw [hrw1] at hdom1
  obtain ⟨⟨rz1, cz1⟩, hz1S, hz1ne, hz1_adj⟩ := exists_guard_after_move hdom1 (h2_emp r)
    (by simp [Fin.ext_iff]) (by
      rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
        adj_p2_path_iff]; have := r.isLt; simp [Fin.ext_iff, Fin.val_rev]; omega)
  rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
    adj_p2_path_iff] at hz1_adj
  have hr_3 : (r, ⟨3, by omega⟩) ∈ S' := by
    rcases hz1_adj with ⟨_, rfl⟩ | ⟨hrz, hcz | hcz⟩
    · exact absurd hz1S (h2_emp _)
    · rwa [← hrz, ← (Fin.ext (by dsimp at hcz ⊢; omega) : cz1 = ⟨3, by omega⟩)]
    · exact absurd (Prod.ext hrz (Fin.ext (by dsimp at hcz ⊢; omega))) hz1ne
  have hc3 : colType S' ⟨3, by omega⟩ = 2 := by
    rw [colType_eq_two_iff]; intro u; have := r.isLt; have := u.isLt
    rcases (show u.val = r.val ∨ u.val = r.rev.val by simp only [Fin.val_rev]; omega) with
      hu | hu <;> rwa [Fin.ext hu]
  obtain ⟨_, hc4_mod, hk_mod4⟩ := cyclic_020_of_colType_two hk hG hS' hcard' ⟨3, by omega⟩ hc3
  -- Attack `(r.rev, 2)` forces `w = (r.rev, 3)` to move to `(r.rev, 2)`.
  obtain ⟨w_rev, hw_rev_S, hvw_rev, hdom_rev⟩ :=
    (isSecureDominatingSet_iff_forall_notMem _ _).mp hS' (r.rev, ⟨2, by omega⟩) (h2_emp r.rev)
  have hw_rev_eq := honly_r_rev_2 w_rev hw_rev_S hvw_rev; subst hw_rev_eq
  -- Attack `(r, 2)` cannot use `w = (r, 1)` (would leave `(r.rev, 1)` uncovered), so `w = (r, 3)`.
  obtain ⟨⟨rw2, cw2⟩, hw2S, hvw2, hdom2⟩ :=
    (isSecureDominatingSet_iff_forall_notMem _ _).mp hS' (r, ⟨2, by omega⟩) (h2_emp r)
  rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
    adj_p2_path_iff] at hvw2
  have hw2_eq : rw2 = r ∧ cw2 = ⟨3, by omega⟩ := by
    rcases hvw2 with ⟨_, rfl⟩ | ⟨rfl, hcw | hcw⟩
    · exact absurd hw2S (h2_emp _)
    · exact ⟨rfl, Fin.ext (by dsimp at hcw ⊢; omega)⟩
    · exfalso
      have hcw1 : cw2 = ⟨1, by omega⟩ := Fin.ext (by dsimp at hcw ⊢; omega)
      rw [hcw1] at hdom2
      obtain ⟨⟨rz, cz⟩, hzS, hzne, hz_adj⟩ := exists_guard_after_move hdom2 hr1_rev_not
        (by simp [Fin.ext_iff]) (by
          rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
            adj_p2_path_iff]; have := rw2.isLt; simp [Fin.ext_iff, Fin.val_rev]; omega)
      rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
        adj_p2_path_iff] at hz_adj
      rcases hz_adj with ⟨hrz, rfl⟩ | ⟨_, hcz | hcz⟩
      · rw [Fin.rev_rev] at hrz; exact hzne (Prod.ext hrz rfl)
      · rw [(Fin.ext (by dsimp at hcz ⊢; omega) : cz = ⟨2, by omega⟩)] at hzS
        exact h2_emp _ hzS
      · rw [(Fin.ext (by dsimp at hcz ⊢; omega) : cz = ⟨0, by omega⟩)] at hzS
        exact h0_emp _ hzS
  obtain ⟨hrw2, hcw2⟩ := hw2_eq; subst cw2; rw [hrw2] at hdom2
  by_cases hk4 : k = 4
  · subst hk4
    rcases hG with rfl | rfl
    · obtain ⟨⟨rz, cz⟩, hzS, hzne, hz_adj⟩ := exists_guard_after_move hdom_rev (h0_emp r.rev)
        (by simp [Fin.ext_iff]) (by
          rw [boxProd_adj, cycleGraph_adj_val_iff (by omega)]; simp [Fin.ext_iff])
      rcases boxProd_adj.mp hz_adj with ⟨_, hcz⟩ | ⟨hc_adj, hrz⟩
      · dsimp only at hcz; rw [← hcz] at hzS; exact h0_emp _ hzS
      · dsimp only at hc_adj hrz; subst hrz
        have hcz_lt := cz.isLt
        rw [cycleGraph_adj_val_iff (by omega)] at hc_adj
        dsimp at hc_adj
        rcases (show cz.val = 1 ∨ cz.val = 3 by omega) with hczv | hczv
        · rw [(Fin.ext hczv : cz = ⟨1, by omega⟩)] at hzS; exact hr1_rev_not hzS
        · exact hzne (Prod.ext rfl (Fin.ext hczv))
    · obtain ⟨⟨rz, cz⟩, hzS, hzne, hz_adj⟩ := exists_guard_after_move hdom2 (h0_emp r.rev)
        (by simp [Fin.ext_iff]) (by
          simp [mobiusLadder_adj, boxProd_adj, pathGraph_adj, Fin.ext_iff])
      have hr_lt := r.isLt; have hrz_lt := rz.isLt; have hcz_lt := cz.isLt
      rw [mobiusLadder_adj, adj_p2_path_iff] at hz_adj
      rcases hz_adj with (⟨_, hcz_eq⟩ | ⟨hrz_eq, hcz_step⟩) | ⟨_, hne, htw⟩
      · rw [hcz_eq] at hzS; exact h0_emp _ hzS
      · have hcz1 : cz = ⟨1, by omega⟩ := Fin.ext (by dsimp at hcz_step ⊢; omega)
        rw [hrz_eq, hcz1] at hzS; exact hr1_rev_not hzS
      · rcases htw with ⟨_, hcz3⟩ | ⟨h03, _⟩
        · have hrz_r : rz = r := by
            have := r.isLt; have := rz.isLt
            dsimp only at hne; rw [ne_eq, Fin.ext_iff, Fin.val_rev] at hne; ext; omega
          exact hzne (Prod.ext hrz_r (Fin.ext (by dsimp at hcz3 ⊢; omega)))
        · dsimp at h03; omega
  · have hk8 : 8 ≤ k := by omega
    have hc4 : colType S' ⟨4, by omega⟩ = 0 := by
      simpa [Nat.mod_eq_of_lt (by omega : 4 < k)] using hc4_mod
    have h4_emp := (colType_eq_zero_iff S' ⟨4, by omega⟩).mp hc4
    obtain ⟨⟨rz_a, cz_a⟩, hzaS, hzane, hza_adj⟩ := exists_guard_after_move hdom_rev
      (h4_emp r.rev) (by simp [Fin.ext_iff]) (by
        rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
          adj_p2_path_iff]; simp [Fin.ext_iff])
    rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
      adj_p2_path_iff] at hza_adj
    have hr_rev_5 : (r.rev, ⟨5, by omega⟩) ∈ S' := by
      rcases hza_adj with ⟨_, rfl⟩ | ⟨hrz, hcz | hcz⟩
      · exact absurd hzaS (h4_emp _)
      · rwa [← hrz, ← (Fin.ext (by dsimp at hcz ⊢; omega) : cz_a = ⟨5, by omega⟩)]
      · exact absurd (Prod.ext hrz (Fin.ext (by dsimp at hcz ⊢; omega))) hzane
    obtain ⟨⟨rz_b, cz_b⟩, hzbS, hzbne, hzb_adj⟩ := exists_guard_after_move hdom2
      (h4_emp r) (by simp [Fin.ext_iff]) (by
        rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
          adj_p2_path_iff]; simp [Fin.ext_iff])
    rw [adj_eq_boxProd_path_of_interior (by omega) hG (by dsimp; omega) (by dsimp; omega),
      adj_p2_path_iff] at hzb_adj
    have hr_5 : (r, ⟨5, by omega⟩) ∈ S' := by
      rcases hzb_adj with ⟨_, rfl⟩ | ⟨hrz, hcz | hcz⟩
      · exact absurd hzbS (h4_emp _)
      · rwa [← hrz, ← (Fin.ext (by dsimp at hcz ⊢; omega) : cz_b = ⟨5, by omega⟩)]
      · exact absurd (Prod.ext hrz (Fin.ext (by dsimp at hcz ⊢; omega))) hzbne
    have hc5 : colType S' ⟨5, by omega⟩ = 2 := by
      rw [colType_eq_two_iff]; intro u; have := r.isLt; have := u.isLt
      rcases (show u.val = r.val ∨ u.val = r.rev.val by simp only [Fin.val_rev]; omega) with
        hu | hu <;> rwa [Fin.ext hu]
    exact not_pattern_202_cyclic hk hG hS' hcard' 3
      ⟨by simpa [Nat.mod_eq_of_lt (by omega : 3 < k)] using hc3,
       by simpa [Nat.mod_eq_of_lt (by omega : 4 < k)] using hc4,
       by simpa [Nat.mod_eq_of_lt (by omega : 5 < k)] using hc5⟩

/-- Neither `202` nor `010` can occur cyclically in $P_2 \mathbin{\square} C_k$ (`4 ≤ k`) when
$|S| = \lceil (3k - 3) / 4 \rceil$. -/
theorem not_pattern_202_and_010_of_card_eq {k : ℕ} (hk : 4 ≤ k) {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ cycleGraph k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) (s : ℕ) :
    ¬ (colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 2 ∧
        colType S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧
        colType S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ = 2) ∧
    ¬ (colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧
        colType S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1 ∧
        colType S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ = 0) :=
  ⟨not_pattern_202_cyclic hk (Or.inl rfl) hS hcard s,
   not_pattern_010_cyclic hk (Or.inl rfl) hS hcard s⟩

/-- Neither `202` nor `010` can occur cyclically in $M_{2k}$ (`4 ≤ k`) when
$|S| = \lceil (3k - 3) / 4 \rceil$. -/
theorem mobius_not_pattern_202_and_010_of_card_eq {k : ℕ} (hk : 4 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (mobiusLadder k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) (s : ℕ) :
    ¬ (colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 2 ∧
        colType S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧
        colType S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ = 2) ∧
    ¬ (colType S ⟨s % k, Nat.mod_lt _ (by omega)⟩ = 0 ∧
        colType S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1 ∧
        colType S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ = 0) :=
  ⟨not_pattern_202_cyclic hk (Or.inr rfl) hS hcard s,
   not_pattern_010_cyclic hk (Or.inr rfl) hS hcard s⟩

lemma mod_four_eq_zero_cyclic {k : ℕ} (hk : 4 ≤ k)
    {G : SimpleGraph (Fin 2 × Fin k)} (hG : IsP2CyclicGraph k G)
    {S : Finset (Fin 2 × Fin k)} (hS : IsSecureDominatingSet G (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) :
    k % 4 = 0 := by
  by_contra hmod
  have hk5 : 5 ≤ k := by omega
  have hm2_zero : typeCount S 2 = 0 := by
    by_contra hm2_ne
    rw [typeCount_def] at hm2_ne
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hm2_ne)
    exact hmod (cyclic_020_of_colType_two hk hG hS hcard i (Finset.mem_filter.mp hi).2).2.2
  have hcol_le1 : ∀ i : Fin k, colType S i ≤ 1 := fun i ↦ by
    have := colType_le_two S i
    by_contra hgt
    have hi2 : colType S i = 2 := by omega
    have hpos : 0 < typeCount S 2 :=
      Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi2⟩⟩
    omega
  have hcol_eq1_of_ne0 : ∀ i : Fin k, colType S i ≠ 0 → colType S i = 1 := fun i hne ↦ by
    have := hcol_le1 i; omega
  have hm0_eq : typeCount S 0 = (k + 3) / 4 := by
    have h := typeCount_zero_eq_ceil_div_four_add_typeCount_two (by omega) hcard
    rw [ceil_div_four, hm2_zero, add_zero] at h; exact h
  by_cases hk_eq5 : k = 5
  · subst hk_eq5
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < typeCount S 0 by rw [typeCount_def] at *; omega)
    obtain ⟨S', hS', hc', hcol'⟩ := exists_cyclic_shift (by omega) hG i.val hS
    have hcard' : S'.card = ⌈(3 * ((5 : ℕ) : ℚ) - 3) / 4⌉₊ := hc'.trans hcard
    have hc0 : colType S' 0 = 0 := by
      rw [hcol']; simpa [Nat.mod_eq_of_lt i.isLt] using (Finset.mem_filter.mp hi).2
    have hm2'_zero : typeCount S' 2 = 0 :=
      (typeCount_eq_of_colType_shift (by omega) hcol' 2).trans hm2_zero
    have hm0'_eq2 : typeCount S' 0 = 2 :=
      (typeCount_eq_of_colType_shift (by omega) hcol' 0).trans hm0_eq
    have hne2' : ∀ j : Fin 5, colType S' j ≠ 2 := fun j hj2 ↦ by
      have : 0 < typeCount S' 2 :=
        Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj2⟩⟩
      omega
    have h1_ne0 : colType S' 1 ≠ 0 := fun h1 ↦
      not_adj_colType_zero_zero (by omega) hG hS' hcard' 0 ⟨hc0, h1⟩
    have h4_ne0 : colType S' 4 ≠ 0 := fun h4 ↦
      not_adj_colType_zero_zero (by omega) hG hS' hcard' 4 ⟨h4, hc0⟩
    have hc1 : colType S' 1 = 1 := by have := colType_le_two S' 1; have := hne2' 1; omega
    have hc4 : colType S' 4 = 1 := by have := colType_le_two S' 4; have := hne2' 4; omega
    have h2_ne0 : colType S' 2 ≠ 0 := fun h2 ↦
      not_pattern_010_cyclic (by omega) hG hS' hcard' 0 ⟨hc0, hc1, h2⟩
    have h3_ne0 : colType S' 3 ≠ 0 := fun h3 ↦
      not_pattern_010_cyclic (by omega) hG hS' hcard' 3 ⟨h3, hc4, hc0⟩
    have hsub : (Finset.univ.filter fun j : Fin 5 ↦ colType S' j = 0) ⊆ {0} := by
      intro j hj; have hj0 := (Finset.mem_filter.mp hj).2
      fin_cases j
      · simp
      · exact absurd hj0 h1_ne0
      · exact absurd hj0 h2_ne0
      · exact absurd hj0 h3_ne0
      · exact absurd hj0 h4_ne0
    have hle1 : typeCount S' 0 ≤ 1 := by
      rw [typeCount_def]; exact (Finset.card_le_card hsub).trans (by simp)
    omega
  · have hk6 : 6 ≤ k := by omega
    have hthree_ones : ∀ i : Fin k, colType S i = 0 →
        colType S ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1 ∧
        colType S ⟨(i.val + 2) % k, Nat.mod_lt _ (by omega)⟩ = 1 ∧
        colType S ⟨(i.val + 3) % k, Nat.mod_lt _ (by omega)⟩ = 1 := by
      intro i hi0
      have hi_mod : (⟨i.val % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = i :=
        Fin.ext (Nat.mod_eq_of_lt i.isLt)
      have hc1 : colType S ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ = 1 :=
        hcol_eq1_of_ne0 _ fun h1 ↦ not_adj_colType_zero_zero hk hG hS hcard i.val
          ⟨by rwa [hi_mod], h1⟩
      have hc2 : colType S ⟨(i.val + 2) % k, Nat.mod_lt _ (by omega)⟩ = 1 :=
        hcol_eq1_of_ne0 _ fun h2 ↦ not_pattern_010_cyclic hk hG hS hcard i.val
          ⟨by rwa [hi_mod], hc1, h2⟩
      refine ⟨hc1, hc2, hcol_eq1_of_ne0 _ fun h3 ↦ ?_⟩
      obtain ⟨S', hS', hc', hcol'⟩ := exists_cyclic_shift (by omega) hG (i.val + (k - 1)) hS
      have hcard' : S'.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊ := hc'.trans hcard
      have hm2'_zero : typeCount S' 2 = 0 :=
        (typeCount_eq_of_colType_shift (by omega) hcol' 2).trans hm2_zero
      have hne2' : ∀ j : Fin k, colType S' j ≠ 2 := fun j hj2 ↦ by
        have : 0 < typeCount S' 2 :=
          Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj2⟩⟩
        omega
      have ht1' : colType S' ⟨1, by omega⟩ = 0 := by
        rw [hcol']; convert hi0 using 2; ext; dsimp only
        rw [show i.val + (k - 1) + 1 = i.val + 1 * k by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
      have ht2' : colType S' ⟨2, by omega⟩ = 1 := by
        rw [hcol']; convert hc1 using 2; ext; dsimp only
        rw [show i.val + (k - 1) + 2 = (i.val + 1) + 1 * k by omega, Nat.add_mul_mod_self_right]
      have ht3' : colType S' ⟨3, by omega⟩ = 1 := by
        rw [hcol']; convert hc2 using 2; ext; dsimp only
        rw [show i.val + (k - 1) + 3 = (i.val + 2) + 1 * k by omega, Nat.add_mul_mod_self_right]
      have ht4' : colType S' ⟨4, by omega⟩ = 0 := by
        rw [hcol']; convert h3 using 2; ext; dsimp only
        rw [show i.val + (k - 1) + 4 = (i.val + 3) + 1 * k by omega, Nat.add_mul_mod_self_right]
      have ht0' : colType S' ⟨0, by omega⟩ = 1 := by
        have hne0 : colType S' ⟨0, by omega⟩ ≠ 0 := fun hz ↦
          not_adj_colType_zero_zero hk hG hS' hcard' 0
            ⟨by simpa using hz, by simpa [Nat.mod_eq_of_lt (by omega : 1 < k)] using ht1'⟩
        have := colType_le_two S' ⟨0, by omega⟩; have := hne2' ⟨0, by omega⟩; omega
      have ht5' : colType S' ⟨5, by omega⟩ = 1 := by
        have hne0 : colType S' ⟨5, by omega⟩ ≠ 0 := fun hz ↦
          not_adj_colType_zero_zero hk hG hS' hcard' 4
            ⟨by simpa [Nat.mod_eq_of_lt (by omega : 4 < k)] using ht4',
             by simpa [Nat.mod_eq_of_lt (by omega : 5 < k)] using hz⟩
        have := colType_le_two S' ⟨5, by omega⟩; have := hne2' ⟨5, by omega⟩; omega
      exact not_pattern_101101_cyclic (c := 0) (by omega) hG hS'
        ⟨ht0', ht1', ht2', ht3', ht4', ht5'⟩
    let Z := Finset.univ.filter fun i : Fin k ↦ colType S i = 0
    let O := Finset.univ.filter fun i : Fin k ↦ colType S i = 1
    let φ : Fin k × Fin 3 → Fin k := fun p ↦
      ⟨(p.1.val + p.2.val + 1) % k, Nat.mod_lt _ (by omega)⟩
    have hmaps : ∀ p ∈ Z ×ˢ (Finset.univ : Finset (Fin 3)), φ p ∈ O := by
      rintro ⟨i, t⟩ hp
      have hi0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp).1).2
      obtain ⟨h1, h2, h3⟩ := hthree_ones i hi0
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      have := t.isLt
      rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 by omega) with ht | ht | ht
      · simpa [φ, ht] using h1
      · simpa [φ, ht, show i.val + 1 + 1 = i.val + 2 by omega] using h2
      · simpa [φ, ht, show i.val + 2 + 1 = i.val + 3 by omega] using h3
    have hinj : Set.InjOn φ ((Z ×ˢ (Finset.univ : Finset (Fin 3)) : Finset _) : Set _) := by
      rintro ⟨i₁, t₁⟩ hp₁ ⟨i₂, t₂⟩ hp₂ heq
      have hi₁0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
      have hi₂0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2
      have := i₁.isLt; have := i₂.isLt; have := t₁.isLt; have := t₂.isLt
      simp only [φ, Fin.ext_iff] at heq
      have hstep : ∀ (a b : Fin k) (d : ℕ), colType S a = 0 → colType S b = 0 →
          d ≤ 2 → (a.val + 1) % k = (b.val + d + 1) % k → a = b ∧ d = 0 := by
        intro a b d ha0 hb0 hd hmod_eq
        have ha := a.isLt; have hb := b.isLt
        have hab_mod : a.val = (b.val + d) % k := by
          have hadd1 : (a.val % k + 1) % k = ((b.val + d) % k + 1) % k := by
            simpa [Nat.mod_eq_of_lt ha, Nat.mod_add_mod, add_assoc] using hmod_eq
          have hbd := Nat.mod_lt (b.val + d) (by omega : 0 < k)
          by_cases h1 : a.val + 1 < k <;> by_cases h2 : (b.val + d) % k + 1 < k
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hadd1; omega
          · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt h1,
              show (b.val + d) % k + 1 = k by omega, Nat.mod_self] at hadd1; omega
          · rw [Nat.mod_eq_of_lt ha, show a.val + 1 = k by omega, Nat.mod_self,
              Nat.mod_eq_of_lt h2] at hadd1; omega
          · omega
        rcases (show d = 0 ∨ d = 1 ∨ d = 2 by omega) with rfl | rfl | rfl
        · exact ⟨Fin.ext (by simpa [Nat.mod_eq_of_lt hb] using hab_mod), rfl⟩
        · have h1 := (hthree_ones b hb0).1
          have heq1 : (⟨(b.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = a :=
            Fin.ext hab_mod.symm
          rw [heq1, ha0] at h1; omega
        · have h2 := (hthree_ones b hb0).2.1
          have heq2 : (⟨(b.val + 2) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = a :=
            Fin.ext hab_mod.symm
          rw [heq2, ha0] at h2; omega
      by_cases hle : t₁.val ≤ t₂.val
      · have hmod' : (i₁.val + 1) % k = (i₂.val + (t₂.val - t₁.val) + 1) % k := by
          have hcongr : ((i₁.val + t₁.val + 1) % k + (k - t₁.val)) % k =
              ((i₂.val + t₂.val + 1) % k + (k - t₁.val)) % k := by rw [heq]
          rw [Nat.mod_add_mod, Nat.mod_add_mod,
            show i₁.val + t₁.val + 1 + (k - t₁.val) = (i₁.val + 1) + 1 * k by omega,
            show i₂.val + t₂.val + 1 + (k - t₁.val) =
              (i₂.val + (t₂.val - t₁.val) + 1) + 1 * k by omega,
            Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hcongr
          exact hcongr
        obtain ⟨hi_eq, hd0⟩ := hstep i₁ i₂ (t₂.val - t₁.val) hi₁0 hi₂0 (by omega) hmod'
        exact Prod.ext hi_eq (Fin.ext (by dsimp; omega))
      · have hmod' : (i₂.val + 1) % k = (i₁.val + (t₁.val - t₂.val) + 1) % k := by
          have hcongr : ((i₂.val + t₂.val + 1) % k + (k - t₂.val)) % k =
              ((i₁.val + t₁.val + 1) % k + (k - t₂.val)) % k := by rw [heq]
          rw [Nat.mod_add_mod, Nat.mod_add_mod,
            show i₂.val + t₂.val + 1 + (k - t₂.val) = (i₂.val + 1) + 1 * k by omega,
            show i₁.val + t₁.val + 1 + (k - t₂.val) =
              (i₁.val + (t₁.val - t₂.val) + 1) + 1 * k by omega,
            Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right] at hcongr
          exact hcongr
        obtain ⟨hi_eq, hd0⟩ := hstep i₂ i₁ (t₁.val - t₂.val) hi₂0 hi₁0 (by omega) hmod'
        exact Prod.ext hi_eq.symm (Fin.ext (by dsimp; omega))
    have hcard_le : 3 * typeCount S 0 ≤ typeCount S 1 := by
      have hsub : (Z ×ˢ (Finset.univ : Finset (Fin 3))).image φ ⊆ O := by
        intro y hy; obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy; exact hmaps p hp
      have hc := (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hsub)
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hc
      change Z.card * 3 ≤ O.card at hc
      rw [← typeCount_def S 0, ← typeCount_def S 1] at hc; omega
    have hsum := typeCount_sum_fin2 S
    omega

/-- In $P_2 \mathbin{\square} C_k$ (`4 ≤ k`), any secure dominating set of cardinality
$\lceil (3k - 3) / 4 \rceil$ forces $k \equiv 0 \pmod{4}$. -/
theorem mod_four_eq_zero_of_card_eq_cycleGraph {k : ℕ} (hk : 4 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 2 □ cycleGraph k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) :
    k % 4 = 0 :=
  mod_four_eq_zero_cyclic hk (Or.inl rfl) hS hcard

/-- In $M_{2k}$ (`4 ≤ k`), any secure dominating set of cardinality $\lceil (3k - 3) / 4 \rceil$
forces $k \equiv 0 \pmod{4}$. -/
theorem mod_four_eq_zero_of_card_eq_mobiusLadder {k : ℕ} (hk : 4 ≤ k)
    {S : Finset (Fin 2 × Fin k)}
    (hS : IsSecureDominatingSet (mobiusLadder k) (S : Set (Fin 2 × Fin k)))
    (hcard : S.card = ⌈(3 * (k : ℚ) - 3) / 4⌉₊) :
    k % 4 = 0 :=
  mod_four_eq_zero_cyclic hk (Or.inr rfl) hS hcard

end Papers.arxiv_2103_01406
