module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Papers.arxiv_2105_14537.CoronaGraph
public import Papers.arxiv_2105_14537.CoronaDNA

import Mathlib.Tactic

/-!
# Corona Open Edges and Creation, Annihilation, and Number Operators

Formalization of Section 7.1 ((7.4)--(7.8), `fib.tex:2892–2960`) of Shai
Haran, *Meditations on the Farey Fractal* (`arXiv:2105.14537v2`), proved under standard Lean
axioms.

## Main declarations & source correspondence

- `fib.tex:2892–2905` ((7.4)): `IdealSet.coronaAnnihilationOp`, `IdealSet.coronaDOp`.
- `fib.tex:2914–2933` ((7.5)): `IdealSet.openEdges`, `IdealSet.mem_openEdges`,
  `IdealSet.comp_insertMediant`, `IdealSet.mem_openEdges_compVec_iff`, `IdealSet.hOne`,
  `IdealSet.card_openEdges_add_hOne`, `IdealSet.hOne_le_card_Phi`.
- `fib.tex:2934–2942` ((7.6)): `IdealSet.coronaCreationOp`, `IdealSet.coronaDStarOp`.
- `fib.tex:2943–2960` ((7.7)--(7.8)): `IdealSet.coronaNumberOp`,
  `IdealSet.coronaNOp`, `IdealSet.eigenvalueE`, `IdealSet.eigenvalueE_eq`,
  `IdealSet.eigenvalueE_bounds`, `IdealSet.coronaNumberOp_coeff_self`, `IdealSet.CommutesOffDiag`,
  `IdealSet.coronaNOp_eq_diag_iff_commutesOffDiag` (see
  `Papers.arxiv_2105_14537.SmallCoronas` for `m ≤ 6` diagonalization and the `m = 7`
  counterexample).

## Formalization Notes

- **Off-diagonal failure of $N[c] = e_c \cdot [c]$ at $m \ge 7$ in (7.8)
  (`arXiv:2105.14537v2`, `fib.tex:2943–2960`)**: Adding a mediant $w_i = c_i + c_{i+1}$ and
  removing $v \in c^{\max}$ ($v \ne w_i.\mathrm{mother}$) commute on $\mathcal{C}$, but on coronas
  requires $c \cup \{w_i\} \in \mathcal{K}$ iff $c \setminus \{v\} \in \mathcal{K}$ whenever
  $(c \cup \{w_i\}) \setminus \{v\} \in \mathcal{K}_m$. While the $[c]$-coefficient of $N[c]$ is
  always $e_c$ (`IdealSet.coronaNumberOp_coeff_self`) and $N[c] = e_c \cdot [c]$ holds for all
  $m \le 6$, at $m = 7$ the corona $c$ with DNA $((-1), (0, -1, 0))$ and $c'$ with DNA
  $((-1), (0, 1, 0))$ satisfy $[c'](N[c]) = -1$ (both proved in
  `Papers.arxiv_2105_14537.SmallCoronas`).
-/

public section

namespace Papers.arxiv_2105_14537

namespace IdealSet

/-! ### Part 1: Corona Annihilation Operator $d$ ((7.4)) -/

/-- Degree-graded corona annihilation operator $d : \mathbb{Z}\mathcal{K}_m \to
\mathbb{Z}\mathcal{K}_{m-1}$, sending $[c] \mapsto \sum_{v \in \mathrm{cl}(c)} [c \setminus \{v\}]$
((7.4)). -/
@[expose] noncomputable def coronaAnnihilationOp (m : ℕ) :
    FreeAbelianGroup (CoronaDeg m) →+ FreeAbelianGroup (CoronaDeg (m - 1)) :=
  FreeAbelianGroup.lift fun c ↦
    ∑ v ∈ c.1.1.closedMax.attach,
      FreeAbelianGroup.of ⟨⟨c.1.1.eraseMax (c.1.1.closedMax_subset_maxSet v.2),
        closedMax_isCorona v.2⟩, by rw [m_eraseMax, c.2]⟩

@[simp] theorem coronaAnnihilationOp_of (m : ℕ) (c : CoronaDeg m) :
    coronaAnnihilationOp m (FreeAbelianGroup.of c) =
      ∑ v ∈ c.1.1.closedMax.attach,
        FreeAbelianGroup.of ⟨⟨c.1.1.eraseMax (c.1.1.closedMax_subset_maxSet v.2),
          closedMax_isCorona v.2⟩, by rw [m_eraseMax, c.2]⟩ :=
  FreeAbelianGroup.lift_apply_of _ c

/-- Ungraded corona annihilation operator $d : \mathbb{Z}\mathcal{K} \to \mathbb{Z}\mathcal{K}$,
sending $[c] \mapsto \sum_{v \in \mathrm{cl}(c)} [c \setminus \{v\}]$ ((7.4)). -/
@[expose] noncomputable def coronaDOp :
    FreeAbelianGroup Corona →+ FreeAbelianGroup Corona :=
  FreeAbelianGroup.lift fun c ↦
    ∑ v ∈ c.1.closedMax.attach,
      FreeAbelianGroup.of ⟨c.1.eraseMax (c.1.closedMax_subset_maxSet v.2), closedMax_isCorona v.2⟩

@[simp] theorem coronaDOp_of (c : Corona) :
    coronaDOp (FreeAbelianGroup.of c) =
      ∑ v ∈ c.1.closedMax.attach,
        FreeAbelianGroup.of ⟨c.1.eraseMax (c.1.closedMax_subset_maxSet v.2),
          closedMax_isCorona v.2⟩ :=
  FreeAbelianGroup.lift_apply_of _ c

/-! ### Part 2: Open Edges $\mathrm{op}(c)$ and Deficiency $h^1(c)$ ((7.5)) -/

/-- Computable finset of open boundary-edge indices $\mathrm{op}(c) = \{i \in \mathrm{Fin}\,c.m
\mid c \cup \{c_i + c_{i+1}\} \in \mathcal{K}_{m+1}\}$ ((7.5)). -/
@[expose] def openEdges (c : IdealSet) : Finset (Fin c.m) :=
  Finset.univ.filter fun i ↦ isCoronaBoolAux (c.card + 2) (c.insertMediant i)

@[simp] theorem mem_openEdges {c : IdealSet} {i : Fin c.m} :
    i ∈ c.openEdges ↔ (c.insertMediant i).IsCorona := by
  simp only [openEdges, Finset.mem_filter, Finset.mem_univ, true_and]
  have h1 := (c.insertMediant i).m_def; have h2 := c.m_def
  rw [← card_def] at h1 h2; rw [m_insertMediant] at h1
  exact isCoronaBoolAux_eq_true_iff (c.card + 2) (c.insertMediant i) (by omega)

@[simp] theorem openEdges_empty : empty.openEdges = Finset.univ := by
  ext i; simp only [mem_openEdges, Finset.mem_univ, iff_true]
  have hi : i = ⟨0, empty.one_le_m⟩ := Fin.ext (by have hm := m_empty; have := i.2; dsimp; omega)
  rw [hi, empty_insertMediant_zero]; exact isCorona_root

theorem card_openEdges_empty : empty.openEdges.card = 1 := by
  rw [openEdges_empty, Finset.card_univ, Fintype.card_fin, m_empty]

/-- Mediant insertion on an operad composition $c \circ f$ at edge $(r, j)$ inserts the mediant
inside the $r$-th slot $f(r)$ (Proposition 1, (6.2)). -/
theorem comp_insertMediant (c : IdealSet) (f : Fin c.m → IdealSet) (r : Fin c.m)
    (j : Fin (f r).m) :
    (c.comp f).insertMediant (c.compEdgeEquiv f ⟨r, j⟩) =
      c.comp (Function.update f r ((f r).insertMediant j)) := by
  have hmed : ((c.comp f).isFareyEdge_vertex (c.compEdgeEquiv f ⟨r, j⟩)).mediant =
      ((f r).isFareyEdge_vertex j).mediant.act (c.edgeMat r) := by
    rw [← one_act_edgeMat, edgeMat_comp, PosRatPair.act_mul, one_act_edgeMat]
  ext v; simp only [mem_carrier, mem_insertMediant, hmed, mem_comp_iff]
  refine ⟨?_, ?_⟩
  · rintro (rfl | hvc | ⟨i, u, hu, rfl⟩)
    · exact .inr ⟨r, _, by rw [Function.update_self]; exact mem_insertMediant.mpr (.inl rfl), rfl⟩
    · exact .inl hvc
    · by_cases hir : i = r
      · subst hir; exact .inr ⟨i, u, by
          rw [Function.update_self]; exact mem_insertMediant.mpr (.inr hu), rfl⟩
      · exact .inr ⟨i, u, by rwa [Function.update_of_ne hir], rfl⟩
  · rintro (hvc | ⟨i, u, hu, rfl⟩)
    · exact .inr (.inl hvc)
    · by_cases hir : i = r
      · subst hir; rw [Function.update_self, mem_insertMediant] at hu
        exact hu.elim (fun h ↦ .inl (h ▸ rfl)) fun h ↦ .inr (.inr ⟨i, u, h, rfl⟩)
      · rw [Function.update_of_ne hir] at hu; exact .inr (.inr ⟨i, u, hu, rfl⟩)

private lemma toSL2Nat_mediant {u w : FareyVertex} (h : IsFareyEdge u w) :
    h.mediant.toSL2Nat = sl2NatEquivFareyEdge.symm ⟨(u, w), h⟩ := by
  have h1 : PosRatPair.one.act (sl2NatEquivFareyEdge.symm ⟨(u, w), h⟩) = h.mediant := by
    ext <;> apply Int.ofNat_inj.mp <;> simp
  rw [← h1, PosRatPair.toSL2Nat_one_act]

private lemma lowerVertex_mediant {u w : FareyVertex} (h : IsFareyEdge u w) :
    h.mediant.lowerVertex = u := by
  rw [PosRatPair.lowerVertex_def, toSL2Nat_mediant, FareyVertex.zero_act,
    sl2NatEquivFareyEdge.apply_symm_apply]

private lemma upperVertex_mediant {u w : FareyVertex} (h : IsFareyEdge u w) :
    h.mediant.upperVertex = w := by
  rw [PosRatPair.upperVertex_def, toSL2Nat_mediant, FareyVertex.infty_act,
    sl2NatEquivFareyEdge.apply_symm_apply]

private lemma vertex_intIdeal_nonneg {n : ℤ} (hn : 0 ≤ n) (k : Fin ((intIdeal n).m + 1)) :
    ((intIdeal n).vertex k).x = (if k.1 = n.natAbs + 2 then 0 else 1) ∧
      ((intIdeal n).vertex k).y = (if k.1 = n.natAbs + 2 then 1 else k.1) := by
  have hm := m_intIdeal n; have hk := k.2
  have hv : (intIdeal n).vertex k =
      (intIdeal n).vertexList[k.1]'(by rw [length_vertexList]; exact hk) :=
    Option.some.inj (by rw [vertex_def, ← List.getElem?_eq_getElem])
  rw [hv]; simp only [vertexList_intIdeal_nonneg hn]
  rcases eq_or_ne k.1 0 with hk0 | hk0
  · simp [hk0]
  · obtain ⟨t, hkt⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    simp only [hkt, List.getElem_cons_succ]
    by_cases hlast : t = n.natAbs + 1
    · subst hlast; simp
    · rw [List.getElem_append_left (by simp; omega)]; simp; omega

private lemma vertex_intIdeal_nonpos {n : ℤ} (hn : n ≤ 0) (k : Fin ((intIdeal n).m + 1)) :
    ((intIdeal n).vertex k).x = (if k.1 = 0 then 1 else n.natAbs + 2 - k.1) ∧
      ((intIdeal n).vertex k).y = (if k.1 = 0 then 0 else 1) := by
  have hm := m_intIdeal n; have hk := k.2
  have hv : (intIdeal n).vertex k =
      (intIdeal n).vertexList[k.1]'(by rw [length_vertexList]; exact hk) :=
    Option.some.inj (by rw [vertex_def, ← List.getElem?_eq_getElem])
  rw [hv]; simp only [vertexList_intIdeal_nonpos hn]
  rcases eq_or_ne k.1 0 with hk0 | hk0
  · simp [hk0]
  · obtain ⟨t, hkt⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    simp only [hkt, List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte]
    by_cases hlast : t = n.natAbs + 1
    · subst hlast; simp
    · rw [List.getElem_append_left (by simp; omega)]
      simp only [List.getElem_map, List.getElem_reverse, List.length_range, List.getElem_range]
      dsimp; constructor <;> omega

private lemma mediant_intIdeal_nonneg {n : ℤ} (hn : 0 ≤ n) (j : Fin (intIdeal n).m) :
    ((intIdeal n).isFareyEdge_vertex j).mediant.x = (if j.1 = n.natAbs + 1 then 1 else 2) ∧
      ((intIdeal n).isFareyEdge_vertex j).mediant.y =
        (if j.1 = n.natAbs + 1 then n.natAbs + 2 else 2 * j.1 + 1) := by
  have hm := m_intIdeal n; have hj := j.2
  obtain ⟨hLx, hLy⟩ := vertex_intIdeal_nonneg hn j.castSucc
  obtain ⟨hRx, hRy⟩ := vertex_intIdeal_nonneg hn j.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at hLx hLy hRx hRy
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, hLx, hLy, hRx, hRy]
  split_ifs <;> constructor <;> omega

private lemma mediant_intIdeal_nonpos {n : ℤ} (hn : n ≤ 0) (j : Fin (intIdeal n).m) :
    ((intIdeal n).isFareyEdge_vertex j).mediant.x =
        (if j.1 = 0 then n.natAbs + 2 else 2 * (n.natAbs + 1 - j.1) + 1) ∧
      ((intIdeal n).isFareyEdge_vertex j).mediant.y = (if j.1 = 0 then 1 else 2) := by
  have hm := m_intIdeal n; have hj : j.1 < n.natAbs + 2 := hm ▸ j.2
  obtain ⟨hLx, hLy⟩ := vertex_intIdeal_nonpos hn j.castSucc
  obtain ⟨hRx, hRy⟩ := vertex_intIdeal_nonpos hn j.succ
  simp only [Fin.val_castSucc, Fin.val_succ] at hLx hLy hRx hRy
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, hLx, hLy, hRx, hRy]
  by_cases hj0 : j.1 = 0 <;> simp [hj0] <;> omega

private lemma insertMediant_intIdeal_extend_pos {n : ℤ} (hn : 0 ≤ n) (j : Fin (intIdeal n).m)
    (hj : j.1 = n.natAbs + 1) : (intIdeal n).insertMediant j = intIdeal (n + 1) := by
  obtain ⟨hmx, hmy⟩ := mediant_intIdeal_nonneg hn j; simp only [hj, ↓reduceIte] at hmx hmy
  ext v; simp only [mem_carrier, mem_insertMediant, mem_intIdeal_nonneg hn,
    mem_intIdeal_nonneg (by omega : 0 ≤ n + 1), show (n + 1).natAbs = n.natAbs + 1 by omega]
  refine ⟨fun h ↦ h.elim (fun hv ↦ ⟨hv ▸ hmx, by rw [hv, hmy]⟩)
    fun ⟨hx, hy⟩ ↦ ⟨hx, by omega⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  by_cases htop : v.y = n.natAbs + 2
  · exact .inl (PosRatPair.ext (hx.trans hmx.symm) (htop.trans hmy.symm))
  · exact .inr ⟨hx, by omega⟩

private lemma insertMediant_intIdeal_extend_neg {n : ℤ} (hn : n ≤ 0) (j : Fin (intIdeal n).m)
    (hj : j.1 = 0) : (intIdeal n).insertMediant j = intIdeal (n - 1) := by
  obtain ⟨hmx, hmy⟩ := mediant_intIdeal_nonpos hn j; simp only [hj, ↓reduceIte] at hmx hmy
  ext v; simp only [mem_carrier, mem_insertMediant, mem_intIdeal_nonpos hn,
    mem_intIdeal_nonpos (by omega : n - 1 ≤ 0), show (n - 1).natAbs = n.natAbs + 1 by omega]
  refine ⟨fun h ↦ h.elim (fun hv ↦ ⟨hv ▸ hmy, by rw [hv, hmx]⟩)
    fun ⟨hy, hx⟩ ↦ ⟨hy, by omega⟩, fun ⟨hy, hx⟩ ↦ ?_⟩
  by_cases htop : v.x = n.natAbs + 2
  · exact .inl (PosRatPair.ext (htop.trans hmx.symm) (hy.trans hmy.symm))
  · exact .inr ⟨hy, by omega⟩

private lemma insertMediant_eq_comp_root (b : IdealSet) (r : Fin b.m) :
    b.insertMediant r = b.comp (Function.update (fun _ ↦ empty) r root) := by
  ext v; simp only [mem_carrier, mem_insertMediant, mem_comp_iff, ← one_act_edgeMat b r]
  refine ⟨fun h ↦ h.elim (fun hv ↦ .inr ⟨r, .one, by simp [mem_root], hv.symm⟩) .inl, ?_⟩
  rintro (hvb | ⟨i, u, hu, rfl⟩)
  · exact .inr hvb
  · by_cases hir : i = r
    · subst hir; rw [Function.update_self, mem_root] at hu; exact .inl (hu ▸ rfl)
    · rw [Function.update_of_ne hir] at hu; exact absurd hu (notMem_empty u)

private lemma comp_congr_eq {c₁ c₂ : IdealSet} (hc : c₁ = c₂) (f₁ : Fin c₁.m → IdealSet)
    (f₂ : Fin c₂.m → IdealSet)
    (hf : ∀ (k : ℕ) (h₁ : k < c₁.m) (h₂ : k < c₂.m), f₁ ⟨k, h₁⟩ = f₂ ⟨k, h₂⟩) :
    c₁.comp f₁ = c₂.comp f₂ := by
  subst hc; congr 1; funext j; exact hf j.1 j.2 j.2

private lemma comp_intIdeal_empty (z : ℤ) (f : Fin empty.m → IdealSet)
    (hf : ∀ (k : ℕ) (h : k < empty.m), f ⟨k, h⟩ = intIdeal z) :
    empty.comp f = intIdeal z := by
  ext v; simp only [mem_carrier, mem_comp_iff]
  refine ⟨?_, ?_⟩
  · rintro (hv | ⟨j, u, hu, rfl⟩)
    · exact absurd hv (notMem_empty v)
    · have hj0 : j = ⟨0, empty.one_le_m⟩ :=
        Fin.ext (by have := m_empty; have := j.2; omega)
      rw [hf j.1 j.2] at hu; rw [hj0, edgeMat_empty, PosRatPair.act_one]; exact hu
  · intro hv
    refine .inr ⟨⟨0, empty.one_le_m⟩, v, ?_, by rw [edgeMat_empty, PosRatPair.act_one]⟩
    rw [hf 0 empty.one_le_m]; exact hv

private lemma isCorona_comp_update_root_compVec (b : IdealSet) (ν : Fin b.m → ℤ) (r : Fin b.m)
    (μ : Fin root.m → ℤ) :
    (b.comp (Function.update (fun i ↦ intIdeal (ν i)) r (root.compVec μ))).IsCorona ↔
      (b.insertMediant r).IsCorona := by
  let g : Fin b.m → IdealSet := Function.update (fun _ ↦ empty) r root
  let ν' : Fin (b.comp g).m → ℤ := fun k ↦
    let p := (b.compEdgeEquiv g).symm k
    if hp : p.1 = r then
      μ (Fin.cast (congrArg IdealSet.m (by dsimp [g]; rw [hp, Function.update_self])) p.2)
    else ν p.1
  have hν'_eq : ∀ (i : Fin b.m) (j : Fin (g i).m),
      ν' (b.compEdgeEquiv g ⟨i, j⟩) =
        if hp : i = r then
          μ (Fin.cast (congrArg IdealSet.m (by dsimp [g]; rw [hp, Function.update_self])) j)
        else ν i := by
    intro i j
    dsimp only [ν']
    rw [Equiv.symm_apply_apply]
  have heq : b.comp (Function.update (fun i ↦ intIdeal (ν i)) r (root.compVec μ)) =
      (b.comp g).compVec ν' := by
    symm; rw [compVec_def, comp_assoc]
    congr 1; funext i; by_cases hir : i = r
    · subst hir
      have hgr : g i = root := by simp [g]
      rw [Function.update_self, compVec_def]
      refine comp_congr_eq hgr _ (fun j ↦ intIdeal (μ j)) fun k h₁ h₂ ↦ ?_
      rw [hν'_eq i ⟨k, h₁⟩, dite_eq_left (rfl : i = i)]
      exact congrArg (fun x ↦ intIdeal (μ x)) (Fin.ext rfl)
    · have hgi : g i = empty := by simp [g, hir]
      rw [Function.update_of_ne hir]
      refine (comp_congr_eq hgi _ (fun _ ↦ intIdeal (ν i)) fun k h₁ h₂ ↦ ?_).trans
        (comp_intIdeal_empty (ν i) (fun _ ↦ intIdeal (ν i)) fun _ _ ↦ rfl)
      simp only [hν'_eq i ⟨k, h₁⟩, dite_eq_right hir]
  rw [heq, isCorona_compVec_iff, ← insertMediant_eq_comp_root]

private lemma root_edgeMat_eq :
    root.edgeMat ⟨0, by have := m_root; omega⟩ = gMinus ∧
      root.edgeMat ⟨1, by have := m_root; omega⟩ = gPlus := by
  have hcast : ∀ {c₁ c₂ : IdealSet} (_ : c₁ = c₂) (k : ℕ) (h₁ : k < c₁.m) (h₂ : k < c₂.m),
      c₁.edgeMat ⟨k, h₁⟩ = c₂.edgeMat ⟨k, h₂⟩ := by rintro _ _ rfl _ _ _; rfl
  have heq := empty_insertMediant_zero.symm
  have hm_ins : (empty.insertMediant ⟨0, empty.one_le_m⟩).m = 2 := by rw [m_insertMediant, m_empty]
  have he0 : empty.edgeMat ⟨0, empty.one_le_m⟩ = 1 := edgeMat_empty
  refine ⟨(hcast heq 0 _ (by omega)).trans ?_, (hcast heq 1 _ (by omega)).trans ?_⟩
  · rw [edgeMat_insertMediant empty ⟨0, empty.one_le_m⟩ ⟨0, by omega⟩,
      dite_eq_right (Nat.not_lt_zero _), dite_eq_left rfl, he0, mul_one]
  · rw [edgeMat_insertMediant empty ⟨0, empty.one_le_m⟩ ⟨1, by omega⟩,
      dite_eq_right (by dsimp; omega), dite_eq_right (by dsimp; omega), dite_eq_left rfl, he0,
      mul_one]

private lemma insertMediant_intIdeal_root_pos {n : ℤ} (hn : 0 < n) (j : Fin (intIdeal n).m)
    (hj : j.1 = 0) :
    (intIdeal n).insertMediant j = root.compVec (fun s ↦ if s.1 = 0 then 0 else n - 1) := by
  obtain ⟨hmx, hmy⟩ := mediant_intIdeal_nonneg hn.le j
  simp only [hj, show ¬ (0 : ℕ) = n.natAbs + 1 by omega, ↓reduceIte, mul_zero, zero_add] at hmx hmy
  obtain ⟨he0, he1⟩ := root_edgeMat_eq; have hm_r := m_root
  have hna : (n - 1).natAbs + 1 = n.natAbs := by omega
  ext v; simp only [mem_carrier, mem_insertMediant, compVec_def, mem_comp_iff, mem_root]
  refine ⟨?_, ?_⟩
  · rintro (rfl | hv)
    · exact .inr ⟨⟨0, by omega⟩, .one, one_mem_intIdeal 0, by
        rw [he0]; ext <;> [rw [hmx]; rw [hmy]] <;> apply Int.ofNat_inj.mp <;> simp⟩
    · obtain ⟨hvx, hvy⟩ := (mem_intIdeal_nonneg hn.le).mp hv; have hvp := v.y_pos
      by_cases hy1 : v.y = 1 <;> [exact .inl (PosRatPair.ext hvx hy1); skip]
      refine .inr ⟨⟨1, by omega⟩, ⟨1, v.y - 1, Nat.one_pos, by omega, Nat.coprime_one_left _⟩,
        (mem_intIdeal_nonneg (by omega)).mpr ⟨rfl, by dsimp; omega⟩, ?_⟩
      rw [he1]; ext
      · apply Int.ofNat_inj.mp; simp [hvx]
      · apply Int.ofNat_inj.mp; simp; omega
  · rintro (rfl | ⟨s, u, hu, rfl⟩)
    · exact .inr (one_mem_intIdeal n)
    · rcases (by have := s.2; omega : s.1 = 0 ∨ s.1 = 1) with hs0 | hs1
      · simp only [hs0, ↓reduceIte, intIdeal_zero, mem_root] at hu; subst hu
        rw [show s = ⟨0, by omega⟩ from Fin.ext hs0, he0]
        exact .inl (by ext <;> [rw [hmx]; rw [hmy]] <;> apply Int.ofNat_inj.mp <;> simp)
      · simp only [hs1, one_ne_zero, ↓reduceIte] at hu
        obtain ⟨hux, huy⟩ := (mem_intIdeal_nonneg (by omega)).mp hu
        rw [show s = ⟨1, by omega⟩ from Fin.ext hs1, he1]
        refine .inr ((mem_intIdeal_nonneg hn.le).mpr ⟨by apply Int.ofNat_inj.mp; simp [hux], ?_⟩)
        have : ((u.act gPlus).y : ℤ) = 1 + u.y := by simp [hux]
        omega

private lemma insertMediant_intIdeal_root_neg {n : ℤ} (hn : n < 0) (j : Fin (intIdeal n).m)
    (hj : j.1 = n.natAbs + 1) :
    (intIdeal n).insertMediant j = root.compVec (fun s ↦ if s.1 = 0 then n + 1 else 0) := by
  obtain ⟨hmx, hmy⟩ := mediant_intIdeal_nonpos hn.le j
  simp only [hj, Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, mul_zero, zero_add] at hmx hmy
  obtain ⟨he0, he1⟩ := root_edgeMat_eq; have hm_r := m_root
  have hna : (n + 1).natAbs + 1 = n.natAbs := by omega
  ext v; simp only [mem_carrier, mem_insertMediant, compVec_def, mem_comp_iff, mem_root]
  refine ⟨?_, ?_⟩
  · rintro (rfl | hv)
    · exact .inr ⟨⟨1, by omega⟩, .one, one_mem_intIdeal 0, by
        rw [he1]; ext <;> [rw [hmx]; rw [hmy]] <;> apply Int.ofNat_inj.mp <;> simp⟩
    · obtain ⟨hvy, hvx⟩ := (mem_intIdeal_nonpos hn.le).mp hv; have hvp := v.x_pos
      by_cases hx1 : v.x = 1 <;> [exact .inl (PosRatPair.ext hx1 hvy); skip]
      refine .inr ⟨⟨0, by omega⟩, ⟨v.x - 1, 1, by omega, Nat.one_pos, Nat.coprime_one_right _⟩,
        (mem_intIdeal_nonpos (by omega)).mpr ⟨rfl, by dsimp; omega⟩, ?_⟩
      rw [he0]; ext
      · apply Int.ofNat_inj.mp; simp; omega
      · apply Int.ofNat_inj.mp; simp [hvy]
  · rintro (rfl | ⟨s, u, hu, rfl⟩)
    · exact .inr (one_mem_intIdeal n)
    · rcases (by have := s.2; omega : s.1 = 0 ∨ s.1 = 1) with hs0 | hs1
      · simp only [hs0, ↓reduceIte] at hu
        obtain ⟨huy, hux⟩ := (mem_intIdeal_nonpos (by omega)).mp hu
        rw [show s = ⟨0, by omega⟩ from Fin.ext hs0, he0]
        refine .inr ((mem_intIdeal_nonpos hn.le).mpr ⟨by apply Int.ofNat_inj.mp; simp [huy], ?_⟩)
        have : ((u.act gMinus).x : ℤ) = u.x + 1 := by simp [huy]
        omega
      · simp only [hs1, one_ne_zero, ↓reduceIte, intIdeal_zero, mem_root] at hu; subst hu
        rw [show s = ⟨1, by omega⟩ from Fin.ext hs1, he1]
        exact .inl (by ext <;> [rw [hmx]; rw [hmy]] <;> apply Int.ofNat_inj.mp <;> simp)

private lemma not_isStarSet_of_comp_triple {b : IdealSet} {f : Fin b.m → IdealSet}
    (r : Fin b.m) (e : Fin (f r).m) (he : e.1 + 1 < (f r).m) {p : PosRatPair}
    (hp : p ∈ f r) (hmid : (f r).vertex e.succ = (p : FareyVertex))
    (hnmax : p.upperChild ∈ f r ∨ p.lowerChild ∈ f r)
    (hnphi : p.upperChild ∉ f r ∨ p.lowerChild ∉ f r)
    (h3x : ((f r).vertex e.castSucc).x + ((f r).vertex ⟨e.1 + 2, by omega⟩).x = 3 * p.x)
    (h3y : ((f r).vertex e.castSucc).y + ((f r).vertex ⟨e.1 + 2, by omega⟩).y = 3 * p.y) :
    ¬ (b.comp f).IsStarSet := by
  intro hd; let d := b.comp f; let u' := p.act (b.edgeMat r)
  have hu'_d : u' ∈ d := mem_comp_iff.mpr (.inr ⟨r, p, hp, rfl⟩)
  have hact : ∀ z : PosRatPair, z.act (b.edgeMat r) ∈ d ↔ z ∈ f r := fun z ↦ by
    have hb := between_edge_of_mem_act b r z; rw [mem_comp_between_edge_iff b f r hb.1 hb.2]
    exact ⟨fun ⟨z', hz', hz'eq⟩ ↦
      (PosRatPair.strictMono_act (b.edgeMat r)).injective hz'eq ▸ hz', fun hz ↦ ⟨z, hz, rfl⟩⟩
  let kL : Fin d.m := b.compEdgeEquiv f ⟨r, e⟩
  let kR : Fin d.m := b.compEdgeEquiv f ⟨r, ⟨e.1 + 1, he⟩⟩
  have hvL : d.vertex kL.castSucc = ((f r).vertex e.castSucc).act (b.edgeMat r) := by
    rw [← zero_act_edgeMat d kL, edgeMat_comp, FareyVertex.act_mul, zero_act_edgeMat]
  have hvM : d.vertex kL.succ = (u' : FareyVertex) := by
    rw [← infty_act_edgeMat d kL, edgeMat_comp, FareyVertex.act_mul, infty_act_edgeMat, hmid,
      PosRatPair.toVertex_act]
  have hvM' : d.vertex kR.castSucc = (u' : FareyVertex) := by
    rw [← zero_act_edgeMat d kR, edgeMat_comp, FareyVertex.act_mul, zero_act_edgeMat,
      show (⟨e.1 + 1, he⟩ : Fin (f r).m).castSucc = e.succ from Fin.ext rfl, hmid,
      PosRatPair.toVertex_act]
  have hkLR : kL.succ = kR.castSucc := d.vertex_injective (hvM.trans hvM'.symm)
  have hvR : d.vertex kR.succ = ((f r).vertex ⟨e.1 + 2, by omega⟩).act (b.edgeMat r) := by
    rw [← infty_act_edgeMat d kR, edgeMat_comp, FareyVertex.act_mul, infty_act_edgeMat]; rfl
  rcases ((isStarSet_iff_mem d).mp hd) kL.succ (Nat.succ_pos _) (hkLR ▸ kR.2) u' hu'_d hvM with
      hmax | hphi | ⟨hx2, _⟩
  · exact hnmax.elim
      (fun h ↦ (mem_maxSet.mp hmax).2.1 ((PosRatPair.upperChild_act p _) ▸ (hact _).mpr h))
      (fun h ↦ (mem_maxSet.mp hmax).2.2 ((PosRatPair.lowerChild_act p _) ▸ (hact _).mpr h))
  · exact hnphi.elim
      (fun h ↦ h ((hact _).mp ((PosRatPair.upperChild_act p _) ▸ (mem_Phi.mp hphi).2.1)))
      (fun h ↦ h ((hact _).mp ((PosRatPair.lowerChild_act p _) ▸ (mem_Phi.mp hphi).2.2)))
  · rw [show (⟨kL.succ.1 - 1, _⟩ : Fin (d.m + 1)) = kL.castSucc from Fin.ext rfl,
      show (⟨kL.succ.1 + 1, _⟩ : Fin (d.m + 1)) = kR.succ from
        Fin.ext (by have := congrArg Fin.val hkLR; dsimp at this ⊢; omega), hvL, hvR] at hx2
    have h3 : ((f r).vertex e.castSucc |>.act (b.edgeMat r)).x +
        ((f r).vertex ⟨e.1 + 2, by omega⟩ |>.act (b.edgeMat r)).x = 3 * u'.x := by
      apply Int.ofNat_inj.mp; push_cast; simp only [FareyVertex.act_x, PosRatPair.act_x, u']
      zify at h3x h3y
      linear_combination h3x * (b.edgeMat r).1.1 0 0 + h3y * (b.edgeMat r).1.1 1 0
    have := u'.x_pos; omega

private lemma not_isStarSet_intIdeal_insertMediant_pos {n : ℤ} (hn : 0 < n)
    (j : Fin (intIdeal n).m) (hj0 : 0 < j.1) (hjm : j.1 < n.natAbs + 1)
    (b : IdealSet) (f : Fin b.m → IdealSet) (r : Fin b.m)
    (hfr : f r = (intIdeal n).insertMediant j) :
    ¬ (b.comp f).IsStarSet := by
  have hm := m_intIdeal n
  have he : IsFareyEdge ⟨1, j.1 - 1, Nat.coprime_one_left _⟩ FareyVertex.infty :=
    isFareyEdge_iff.mpr (by simp)
  have hmed : he.mediant = ⟨1, j.1, Nat.one_pos, hj0, Nat.coprime_one_left _⟩ := by
    apply PosRatPair.ext
    · rfl
    · dsimp [IsFareyEdge.mediant_y]; omega
  have hup := hmed ▸ upperVertex_mediant he; have hlo := hmed ▸ lowerVertex_mediant he
  obtain ⟨hmx, hmy⟩ := mediant_intIdeal_nonneg hn.le j
  simp only [show j.1 ≠ n.natAbs + 1 by omega, ↓reduceIte] at hmx hmy
  obtain ⟨hLx, hLy⟩ := vertex_intIdeal_nonneg hn.le ⟨j.1 - 1, by omega⟩
  simp only [show j.1 - 1 ≠ n.natAbs + 2 by omega, ↓reduceIte] at hLx hLy
  let fr := f r; have hfr' : fr = (intIdeal n).insertMediant j := hfr
  have hm_fr : fr.m = n.natAbs + 3 := by rw [hfr', m_insertMediant, hm]
  apply not_isStarSet_of_comp_triple (b := b) (f := f) r
    (e := ⟨j.1 - 1, by change j.1 - 1 < fr.m; omega⟩)
    (by change j.1 - 1 + 1 < fr.m; omega)
    (p := ⟨1, j.1, Nat.one_pos, hj0, Nat.coprime_one_left _⟩)
  · rw [hfr, mem_insertMediant]
    exact .inr ((mem_intIdeal_nonneg hn.le).mpr ⟨rfl, by dsimp; omega⟩)
  · generalize_proofs h1; revert h1; rw [hfr]; intro h1
    simp only [vertex_insertMediant, Fin.val_succ]; split_ifs <;> try (dsimp at *; omega)
    have hidx : (⟨j.1 - 1 + 1, by omega⟩ : Fin ((intIdeal n).m + 1)) =
        ⟨j.1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hidx]
    obtain ⟨hx, hy⟩ := vertex_intIdeal_nonneg hn.le ⟨j.1, by omega⟩
    ext <;> [simpa [show j.1 ≠ n.natAbs + 2 by omega] using hx;
             simpa [show j.1 ≠ n.natAbs + 2 by omega] using hy]
  · left; rw [hfr, mem_insertMediant]
    exact .inr ((mem_intIdeal_nonneg hn.le).mpr (by
      simp [PosRatPair.upperChild_x, PosRatPair.upperChild_y, hup]; omega))
  · right; rw [hfr, mem_insertMediant]; rintro (heq | hint)
    · have := congrArg PosRatPair.y heq
      simp only [PosRatPair.lowerChild_y, hlo, hmy] at this; omega
    · have := ((mem_intIdeal_nonneg hn.le).mp hint).1
      simp only [PosRatPair.lowerChild_x, hlo] at this; omega
  · generalize_proofs h1 h2; revert h1 h2; rw [hfr]; intro h1 h2
    simp only [vertex_insertMediant, Fin.val_castSucc]; split_ifs <;> (dsimp at *; omega)
  · generalize_proofs h1 h2; revert h1 h2; rw [hfr]; intro h1 h2
    simp only [vertex_insertMediant, Fin.val_castSucc]; split_ifs <;> (dsimp at *; omega)

private lemma not_isCorona_comp_interior_pos (b : IdealSet) (ν : Fin b.m → ℤ) (r : Fin b.m)
    (hn : 0 < ν r) (j : Fin (intIdeal (ν r)).m) (hj0 : 0 < j.1) (hjm : j.1 < (ν r).natAbs + 1) :
    ¬ (b.comp (Function.update (fun i ↦ intIdeal (ν i)) r
        ((intIdeal (ν r)).insertMediant j))).IsCorona :=
  fun hcor ↦ not_isStarSet_intIdeal_insertMediant_pos hn j hj0 hjm b _ r (Function.update_self ..)
    (isCorona_isStarSet hcor)

private lemma not_isStarSet_intIdeal_insertMediant_neg {n : ℤ} (hn : n < 0)
    (j : Fin (intIdeal n).m) (hj0 : 0 < j.1) (hjm : j.1 < n.natAbs + 1)
    (b : IdealSet) (f : Fin b.m → IdealSet) (r : Fin b.m)
    (hfr : f r = (intIdeal n).insertMediant j) :
    ¬ (b.comp f).IsStarSet := by
  have hm := m_intIdeal n
  let s := n.natAbs + 1 - j.1; have hs0 : 0 < s := by omega
  have he : IsFareyEdge FareyVertex.zero ⟨s - 1, 1, Nat.coprime_one_right _⟩ :=
    isFareyEdge_iff.mpr (by simp)
  have hmed : he.mediant = ⟨s, 1, hs0, Nat.one_pos, Nat.coprime_one_right _⟩ := by
    apply PosRatPair.ext
    · dsimp [IsFareyEdge.mediant_x]; omega
    · rfl
  have hlo := hmed ▸ lowerVertex_mediant he; have hup := hmed ▸ upperVertex_mediant he
  obtain ⟨hmx, hmy⟩ := mediant_intIdeal_nonpos hn.le j
  simp only [show j.1 ≠ 0 by omega, ↓reduceIte] at hmx hmy
  obtain ⟨hRx, hRy⟩ := vertex_intIdeal_nonpos hn.le ⟨j.1 + 1 + 2 - 1, by omega⟩
  simp only [show j.1 + 1 + 2 - 1 ≠ 0 by omega, ↓reduceIte] at hRx hRy
  let fr := f r; have hfr' : fr = (intIdeal n).insertMediant j := hfr
  have hm_fr : fr.m = n.natAbs + 3 := by rw [hfr', m_insertMediant, hm]
  apply not_isStarSet_of_comp_triple (b := b) (f := f) r
    (e := ⟨j.1 + 1, by change j.1 + 1 < fr.m; omega⟩)
    (by change j.1 + 1 + 1 < fr.m; omega)
    (p := ⟨s, 1, hs0, Nat.one_pos, Nat.coprime_one_right _⟩)
  · rw [hfr, mem_insertMediant]
    exact .inr ((mem_intIdeal_nonpos hn.le).mpr ⟨rfl, by dsimp [s]; omega⟩)
  · generalize_proofs h1; revert h1; rw [hfr]; intro h1
    simp only [vertex_insertMediant, Fin.val_succ]; split_ifs <;> try (dsimp at *; omega)
    have hidx : (⟨j.1 + 1 + 1 - 1, by omega⟩ : Fin ((intIdeal n).m + 1)) =
        ⟨j.1 + 1, by omega⟩ := Fin.ext (by dsimp)
    rw [hidx]
    obtain ⟨hx, hy⟩ := vertex_intIdeal_nonpos hn.le ⟨j.1 + 1, by omega⟩
    ext
    · simp only [show j.1 + 1 ≠ 0 by omega, ↓reduceIte] at hx; dsimp [s] at hx ⊢; omega
    · simpa [show j.1 + 1 ≠ 0 by omega] using hy
  · right; rw [hfr, mem_insertMediant]
    exact .inr ((mem_intIdeal_nonpos hn.le).mpr (by
      simp [PosRatPair.lowerChild_x, PosRatPair.lowerChild_y, hlo]; omega))
  · left; rw [hfr, mem_insertMediant]; rintro (heq | hint)
    · have := congrArg PosRatPair.x heq
      simp only [PosRatPair.upperChild_x, hup, hmx] at this; dsimp [s] at this; omega
    · have := ((mem_intIdeal_nonpos hn.le).mp hint).1
      simp only [PosRatPair.upperChild_y, hup] at this; omega
  · generalize_proofs h1 h2; revert h1 h2; rw [hfr]; intro h1 h2
    simp only [vertex_insertMediant, Fin.val_castSucc]; split_ifs <;> (dsimp [s] at *; omega)
  · generalize_proofs h1 h2; revert h1 h2; rw [hfr]; intro h1 h2
    simp only [vertex_insertMediant, Fin.val_castSucc]; split_ifs <;> (dsimp at *; omega)

private lemma not_isCorona_comp_interior_neg (b : IdealSet) (ν : Fin b.m → ℤ) (r : Fin b.m)
    (hn : ν r < 0) (j : Fin (intIdeal (ν r)).m) (hj0 : 0 < j.1) (hjm : j.1 < (ν r).natAbs + 1) :
    ¬ (b.comp (Function.update (fun i ↦ intIdeal (ν i)) r
        ((intIdeal (ν r)).insertMediant j))).IsCorona :=
  fun hcor ↦ not_isStarSet_intIdeal_insertMediant_neg hn j hj0 hjm b _ r (Function.update_self ..)
    (isCorona_isStarSet hcor)

/-- Inductive characterization of open edges on $c = b \circ \nu$ ((7.5),
`fib.tex:2925–2933`): on the $r$-th boundary edge of $b = \Phi c$, the fin-tip edge is always open,
the opposite extreme edge is open when $\nu_r = 0$ or $r \in \mathrm{op}(b)$, and all interior fin
edges ($0 < j < |\nu_r| + 1$) are never open. -/
theorem mem_openEdges_compVec_iff {b : IdealSet} (hb : b.IsCorona) (ν : Fin b.m → ℤ)
    (r : Fin b.m) (j : Fin (intIdeal (ν r)).m) :
    (b.compEdgeEquiv (fun i ↦ intIdeal (ν i)) ⟨r, j⟩ : Fin (b.compVec ν).m) ∈
        (b.compVec ν).openEdges ↔
      (ν r = 0) ∨
      (0 < ν r ∧ (j.1 = (ν r).natAbs + 1 ∨ (j.1 = 0 ∧ r ∈ b.openEdges))) ∨
      (ν r < 0 ∧ (j.1 = 0 ∨ (j.1 = (ν r).natAbs + 1 ∧ r ∈ b.openEdges))) := by
  change b.compEdgeEquiv (fun i ↦ intIdeal (ν i)) ⟨r, j⟩ ∈
    (b.comp fun i ↦ intIdeal (ν i)).openEdges ↔ _
  rw [mem_openEdges, comp_insertMediant]
  have hm := m_intIdeal (ν r); have hj := j.2
  have hupd : ∀ m : ℤ, b.comp (Function.update (fun i ↦ intIdeal (ν i)) r (intIdeal m)) =
      b.compVec (Function.update ν r m) := fun m ↦ by
    rw [compVec_def]; congr 1; funext i; by_cases h : i = r <;> simp [h]
  rcases lt_trichotomy (ν r) 0 with hn | hn | hn
  · simp only [show ν r ≠ 0 by omega, show ¬ 0 < ν r by omega, hn, true_and, false_and, false_or]
    by_cases hj0 : j.1 = 0
    · rw [insertMediant_intIdeal_extend_neg hn.le j hj0, hupd, isCorona_compVec_iff]
      simp [hj0, hb]
    · by_cases hjm : j.1 = (ν r).natAbs + 1
      · rw [insertMediant_intIdeal_root_neg hn j hjm, isCorona_comp_update_root_compVec,
          ← mem_openEdges]
        simp [hjm]
      · simp only [hj0, hjm, false_and, or_self, iff_false]
        exact not_isCorona_comp_interior_neg b ν r hn j (by omega) (by omega)
  · simp only [hn, true_or, iff_true]
    have hzero : ∀ {n : ℤ} (_ : n = 0) (k : Fin (intIdeal n).m),
        (intIdeal n).insertMediant k = intIdeal (-1) ∨
          (intIdeal n).insertMediant k = intIdeal 1 := by
      rintro _ rfl k; have hmk := m_intIdeal 0; have hk := k.2
      rcases (by dsimp at hmk; omega : k.1 = 0 ∨ k.1 = 1) with hk0 | hk1
      · exact .inl (insertMediant_intIdeal_extend_neg le_rfl k hk0)
      · exact .inr (insertMediant_intIdeal_extend_pos le_rfl k hk1)
    rcases hzero hn j with h1 | h1 <;> rw [h1, hupd, isCorona_compVec_iff] <;> exact hb
  · simp only [show ν r ≠ 0 by omega, hn, show ¬ ν r < 0 by omega, true_and, false_and, false_or,
      or_false]
    by_cases hjm : j.1 = (ν r).natAbs + 1
    · rw [insertMediant_intIdeal_extend_pos hn.le j hjm, hupd, isCorona_compVec_iff]
      simp [hjm, hb]
    · by_cases hj0 : j.1 = 0
      · rw [insertMediant_intIdeal_root_pos hn j hj0, isCorona_comp_update_root_compVec,
          ← mem_openEdges]
        simp [hj0]
      · simp only [hjm, hj0, false_and, or_self, iff_false]
        exact not_isCorona_comp_interior_pos b ν r hn j (by omega) (by omega)

/-- Exact count of open edges on $b \circ \nu$: each slot contributes $2$ open edges except slots
with $\nu_r \ne 0$ and $r \notin \mathrm{op}(b)$, which contribute $1$ ((7.5)). -/
theorem card_openEdges_compVec {b : IdealSet} (hb : b.IsCorona) (ν : Fin b.m → ℤ) :
    (b.compVec ν).openEdges.card +
      (Finset.univ.filter fun r : Fin b.m ↦ ν r ≠ 0 ∧ r ∉ b.openEdges).card = 2 * b.m := by
  let e : (Σ r : Fin b.m, Fin (intIdeal (ν r)).m) ≃ Fin (b.compVec ν).m :=
    b.compEdgeEquiv (fun i ↦ intIdeal (ν i))
  let S : (r : Fin b.m) → Finset (Fin (intIdeal (ν r)).m) := fun r ↦
    Finset.univ.filter fun j ↦ e ⟨r, j⟩ ∈ (b.compVec ν).openEdges
  have hcard_op : (b.compVec ν).openEdges.card = ∑ r : Fin b.m, (S r).card := by
    have hbij : (b.compVec ν).openEdges.card =
        (Finset.univ.filter fun p : Σ r : Fin b.m, Fin (intIdeal (ν r)).m ↦
          e p ∈ (b.compVec ν).openEdges).card :=
      Finset.card_bij (fun k _ ↦ e.symm k)
        (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hk⟩)
        (fun _ _ _ _ h ↦ e.symm.injective h)
        (fun p hp ↦ ⟨e p, (Finset.mem_filter.mp hp).2, e.symm_apply_apply p⟩)
    rw [hbij, ← Finset.univ_sigma_univ, Finset.filter_sigma, Finset.card_sigma]
  have hslot : ∀ r : Fin b.m,
      (S r).card = if ν r ≠ 0 ∧ r ∉ b.openEdges then 1 else 2 := fun r ↦ by
    have hm := m_intIdeal (ν r)
    let j0 : Fin (intIdeal (ν r)).m := ⟨0, by omega⟩
    let j1 : Fin (intIdeal (ν r)).m := ⟨(ν r).natAbs + 1, by omega⟩
    have hj01 : j0 ≠ j1 := Fin.ne_of_val_ne (by dsimp [j0, j1]; omega)
    have hmem_S : ∀ j, j ∈ S r ↔ (ν r = 0) ∨
        (0 < ν r ∧ (j = j1 ∨ (j = j0 ∧ r ∈ b.openEdges))) ∨
        (ν r < 0 ∧ (j = j0 ∨ (j = j1 ∧ r ∈ b.openEdges))) := fun j ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff, e, j0, j1]
      exact mem_openEdges_compVec_iff hb ν r j
    rcases lt_trichotomy (ν r) 0 with hn | hn | hn
    · by_cases hrop : r ∈ b.openEdges
      · rw [show S r = {j0, j1} by ext j; simp [hmem_S, hn, show ν r ≠ 0 by omega,
          show ¬ 0 < ν r by omega, hrop], Finset.card_pair hj01]; simp [hrop]
      · rw [show S r = {j0} by ext j; simp [hmem_S, hn, show ν r ≠ 0 by omega,
          show ¬ 0 < ν r by omega, hrop], Finset.card_singleton]
        simp [show ν r ≠ 0 by omega, hrop]
    · rw [show S r = {j0, j1} by
        ext j; simp only [hmem_S, hn, true_or, Finset.mem_insert, Finset.mem_singleton, true_iff,
          Fin.ext_iff]; have := j.2; dsimp [j0, j1]; omega, Finset.card_pair hj01]; simp [hn]
    · by_cases hrop : r ∈ b.openEdges
      · rw [show S r = {j1, j0} by ext j; simp [hmem_S, hn, show ν r ≠ 0 by omega,
          show ¬ ν r < 0 by omega, hrop], Finset.card_pair hj01.symm]; simp [hrop]
      · rw [show S r = {j1} by ext j; simp [hmem_S, hn, show ν r ≠ 0 by omega,
          show ¬ ν r < 0 by omega, hrop], Finset.card_singleton]
        simp [show ν r ≠ 0 by omega, hrop]
  rw [hcard_op, Finset.sum_congr rfl fun r _ ↦ hslot r, Finset.card_filter]
  have hsum : (∑ r : Fin b.m, (if ν r ≠ 0 ∧ r ∉ b.openEdges then 1 else 2)) +
      ∑ r : Fin b.m, (if ν r ≠ 0 ∧ r ∉ b.openEdges then 1 else 0) = ∑ _r : Fin b.m, 2 := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> rfl
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Every corona has at least one open boundary edge. -/
theorem one_le_card_openEdges {c : IdealSet} (hc : c.IsCorona) : 1 ≤ c.openEdges.card := by
  rcases Finset.eq_empty_or_nonempty c.carrier with h0 | hne
  · rw [IdealSet.ext (h0.trans rfl : c.carrier = empty.carrier), card_openEdges_empty]
  · obtain ⟨hb, hb_cor⟩ := (isCorona_iff_phiIdeal c).mp hc
    have hcount := card_openEdges_compVec hb_cor (lambda hb)
    have hle : (Finset.univ.filter fun r : Fin (phiIdeal hb).m ↦
        lambda hb r ≠ 0 ∧ r ∉ (phiIdeal hb).openEdges).card ≤ (phiIdeal hb).m :=
      (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, Fintype.card_fin])
    have hm1 := (phiIdeal hb).one_le_m
    rw [← eq_compVec_lambda hb hne] at hcount; omega

/-- Deficiency invariant $h^1(c) = 2 + 2 \#\Phi c - \#\mathrm{op}(c)$ ((7.5)). -/
@[expose] noncomputable def hOne (c : IdealSet) : ℕ := 2 + 2 * c.Phi.card - c.openEdges.card

lemma hOne_def (c : IdealSet) : c.hOne = 2 + 2 * c.Phi.card - c.openEdges.card := rfl

@[simp] theorem hOne_empty : empty.hOne = 1 := by
  rw [hOne_def, Phi_empty, Finset.card_empty, card_openEdges_empty]

/-- Formula for $h^1(b \circ \nu)$ as the number of non-zero slots on non-open edges of $b$
((7.5)). -/
theorem hOne_compVec_eq {b : IdealSet} (hb : b.IsCorona) (ν : Fin b.m → ℤ) :
    (b.compVec ν).hOne =
      (Finset.univ.filter fun r : Fin b.m ↦ ν r ≠ 0 ∧ r ∉ b.openEdges).card := by
  have hcount := card_openEdges_compVec hb ν
  have hbm : 2 * b.m = 2 + 2 * (b.compVec ν).Phi.card := by rw [Phi_compVec, b.m_def]; omega
  rw [hOne_def, ← hbm]; omega

/-- Open-edge count identity ((7.5)):
$\#\mathrm{op}(c) + h^1(c) = 2 + 2 \#\Phi c$ for every corona $c$. -/
theorem card_openEdges_add_hOne {c : IdealSet} (hc : c.IsCorona) :
    c.openEdges.card + c.hOne = 2 + 2 * c.Phi.card := by
  rcases Finset.eq_empty_or_nonempty c.carrier with h0 | hne
  · rw [IdealSet.ext (h0.trans rfl : c.carrier = empty.carrier), card_openEdges_empty, hOne_empty,
      Phi_empty, Finset.card_empty]
  · obtain ⟨hb, hb_cor⟩ := (isCorona_iff_phiIdeal c).mp hc
    have hcount := card_openEdges_compVec hb_cor (lambda hb)
    have hbm : 2 * (phiIdeal hb).m = 2 + 2 * c.Phi.card := by rw [m_phiIdeal]; omega
    have heq := eq_compVec_lambda hb hne
    rwa [← hOne_compVec_eq hb_cor (lambda hb), ← heq, hbm] at hcount

/-- Upper bound $h^1(c) \le \#\Phi c$ for nonempty coronas ((7.5)). -/
theorem hOne_le_card_Phi {c : IdealSet} (hc : c.IsCorona) (hcn : c.carrier.Nonempty) :
    c.hOne ≤ c.Phi.card := by
  obtain ⟨hb, hb_cor⟩ := (isCorona_iff_phiIdeal c).mp hc
  conv_lhs => rw [eq_compVec_lambda hb hcn, hOne_compVec_eq hb_cor (lambda hb)]
  have hle := Finset.card_le_card (show (Finset.univ.filter fun r : Fin (phiIdeal hb).m ↦
      lambda hb r ≠ 0 ∧ r ∉ (phiIdeal hb).openEdges) ⊆ Finset.univ \ (phiIdeal hb).openEdges from
    fun r hr ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2.2⟩)
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hle
  have hm := m_phiIdeal hb; have h1 := one_le_card_openEdges hb_cor; omega

/-! ### Part 3: Creation Operator $d^\star$, Number Operator $N$, and Commutation Criterion -/

/-- Degree-graded corona creation operator $d^\star : \mathbb{Z}\mathcal{K}_m \to
\mathbb{Z}\mathcal{K}_{m+1}$, sending $[c] \mapsto \sum_{i \in \mathrm{op}(c)}
[c \cup \{c_i + c_{i+1}\}]$ ((7.6)). -/
@[expose] noncomputable def coronaCreationOp (m : ℕ) :
    FreeAbelianGroup (CoronaDeg m) →+ FreeAbelianGroup (CoronaDeg (m + 1)) :=
  FreeAbelianGroup.lift fun c ↦
    ∑ i ∈ c.1.1.openEdges.attach,
      FreeAbelianGroup.of ⟨⟨c.1.1.insertMediant i.1, mem_openEdges.mp i.2⟩,
        by rw [m_insertMediant, c.2]⟩

@[simp] theorem coronaCreationOp_of (m : ℕ) (c : CoronaDeg m) :
    coronaCreationOp m (FreeAbelianGroup.of c) =
      ∑ i ∈ c.1.1.openEdges.attach,
        FreeAbelianGroup.of ⟨⟨c.1.1.insertMediant i.1, mem_openEdges.mp i.2⟩,
          by rw [m_insertMediant, c.2]⟩ :=
  FreeAbelianGroup.lift_apply_of _ c

/-- Ungraded corona creation operator $d^\star : \mathbb{Z}\mathcal{K} \to \mathbb{Z}\mathcal{K}$
((7.6)). -/
@[expose] noncomputable def coronaDStarOp :
    FreeAbelianGroup Corona →+ FreeAbelianGroup Corona :=
  FreeAbelianGroup.lift fun c ↦
    ∑ i ∈ c.1.openEdges.attach,
      FreeAbelianGroup.of ⟨c.1.insertMediant i.1, mem_openEdges.mp i.2⟩

@[simp] theorem coronaDStarOp_of (c : Corona) :
    coronaDStarOp (FreeAbelianGroup.of c) =
      ∑ i ∈ c.1.openEdges.attach,
        FreeAbelianGroup.of ⟨c.1.insertMediant i.1, mem_openEdges.mp i.2⟩ :=
  FreeAbelianGroup.lift_apply_of _ c

/-- Degree-graded corona number operator $N = d \circ d^\star - d^\star \circ d :
\mathbb{Z}\mathcal{K}_m \to \mathbb{Z}\mathcal{K}_m$ ((7.7)). -/
@[expose] noncomputable def coronaNumberOp :
    (m : ℕ) → FreeAbelianGroup (CoronaDeg m) →+ FreeAbelianGroup (CoronaDeg m)
  | 0 => 0
  | m + 1 =>
    @HSub.hSub
      (FreeAbelianGroup (CoronaDeg (m + 1)) →+ FreeAbelianGroup (CoronaDeg (m + 1)))
      (FreeAbelianGroup (CoronaDeg (m + 1)) →+ FreeAbelianGroup (CoronaDeg (m + 1)))
      (FreeAbelianGroup (CoronaDeg (m + 1)) →+ FreeAbelianGroup (CoronaDeg (m + 1))) _
      ((coronaAnnihilationOp (m + 2)).comp (coronaCreationOp (m + 1)))
      ((coronaCreationOp m).comp (coronaAnnihilationOp (m + 1)))

/-- Ungraded corona number operator $N = d \circ d^\star - d^\star \circ d :
\mathbb{Z}\mathcal{K} \to \mathbb{Z}\mathcal{K}$ ((7.7)). -/
@[expose] noncomputable def coronaNOp :
    FreeAbelianGroup Corona →+ FreeAbelianGroup Corona :=
  coronaDOp.comp coronaDStarOp - coronaDStarOp.comp coronaDOp

/-- Diagonal coefficient $e_c = \#\mathrm{op}(c) - \#\mathrm{cl}(c)$ of the corona number operator
((7.8)). -/
@[expose] def eigenvalueE (c : IdealSet) : ℤ :=
  (c.openEdges.card : ℤ) - (c.closedMax.card : ℤ)

lemma eigenvalueE_def (c : IdealSet) :
    eigenvalueE c = (c.openEdges.card : ℤ) - (c.closedMax.card : ℤ) := rfl

@[simp] theorem eigenvalueE_empty : eigenvalueE empty = 1 := by
  rw [eigenvalueE_def, card_openEdges_empty, closedMax_empty, Finset.card_empty]; rfl

/-- Expansion $e_c = 1 + \#\Phi c + h^\circ(c) - h^1(c)$ for every corona $c$ ((7.8)). -/
theorem eigenvalueE_eq {c : IdealSet} (hc : c.IsCorona) :
    eigenvalueE c = 1 + (c.Phi.card : ℤ) + (c.hZero : ℤ) - (c.hOne : ℤ) := by
  have h0 := card_closedMax_add_hZero c; have h1 := card_openEdges_add_hOne hc
  rw [eigenvalueE_def]; omega

/-- Bounds $1 \le e_c \le 1 + 2 \#\Phi c$ for every corona $c$ ((7.8)). -/
theorem eigenvalueE_bounds {c : IdealSet} (hc : c.IsCorona) :
    1 ≤ eigenvalueE c ∧ eigenvalueE c ≤ 1 + 2 * (c.Phi.card : ℤ) := by
  rcases Finset.eq_empty_or_nonempty c.carrier with h0 | hne
  · rw [IdealSet.ext (h0.trans rfl : c.carrier = empty.carrier)]; simp
  · have := hZero_le_card_Phi hc hne; have := hOne_le_card_Phi hc hne
    rw [eigenvalueE_eq hc]; omega

/-- When $h^\circ(c) = h^1(c)$ on a nonempty corona, $e_c = 1 + \#\Phi c = \#c^{\max}$
((7.8)). -/
theorem eigenvalueE_of_hZero_eq_hOne {c : IdealSet} (hc : c.IsCorona) (hcn : c.carrier.Nonempty)
    (heq : c.hZero = c.hOne) :
    eigenvalueE c = 1 + (c.Phi.card : ℤ) ∧ eigenvalueE c = (c.maxSet.card : ℤ) := by
  have := eigenvalueE_eq hc; have := card_maxSet_eq_card_Phi_add_one hcn; omega

/-- Graded-to-ungraded inclusion $\mathbb{Z}\mathcal{K}_m \hookrightarrow \mathbb{Z}\mathcal{K}$. -/
@[expose] noncomputable def coronaDegIncl (m : ℕ) :
    FreeAbelianGroup (CoronaDeg m) →+ FreeAbelianGroup Corona :=
  FreeAbelianGroup.map Subtype.val

private noncomputable def projDeg (m : ℕ) :
    FreeAbelianGroup Corona →+ FreeAbelianGroup (CoronaDeg m) :=
  FreeAbelianGroup.lift fun c ↦ if hm : c.1.m = m then FreeAbelianGroup.of ⟨c, hm⟩ else 0

theorem coronaDegIncl_injective (m : ℕ) : Function.Injective (coronaDegIncl m) := by
  refine Function.LeftInverse.injective (g := projDeg m) fun x ↦ ?_
  suffices (projDeg m).comp (coronaDegIncl m) = AddMonoidHom.id _ from DFunLike.congr_fun this x
  ext c; simp [coronaDegIncl, projDeg, c.2]

theorem coronaDegIncl_coronaNumberOp (m : ℕ) (x : FreeAbelianGroup (CoronaDeg m)) :
    coronaDegIncl m (coronaNumberOp m x) = coronaNOp (coronaDegIncl m x) := by
  have hA : ∀ k, (coronaDegIncl (k - 1)).comp (coronaAnnihilationOp k) =
      coronaDOp.comp (coronaDegIncl k) :=
    fun k ↦ by ext c; simp [coronaDegIncl, map_sum]
  have hC : ∀ k, (coronaDegIncl (k + 1)).comp (coronaCreationOp k) =
      coronaDStarOp.comp (coronaDegIncl k) :=
    fun k ↦ by ext c; simp [coronaDegIncl, map_sum]
  suffices (coronaDegIncl m).comp (coronaNumberOp m) = coronaNOp.comp (coronaDegIncl m) from
    DFunLike.congr_fun this x
  cases m with
  | zero => ext c; exfalso; have := c.1.1.one_le_m; have := c.2; omega
  | succ m =>
    ext c; simp only [AddMonoidHom.comp_apply, coronaNumberOp, coronaNOp, AddMonoidHom.sub_apply]
    have hA2 : (coronaDegIncl (m + 1)).comp (coronaAnnihilationOp (m + 2)) =
      coronaDOp.comp (coronaDegIncl (m + 2)) := hA (m + 2)
    have hA1 : (coronaDegIncl m).comp (coronaAnnihilationOp (m + 1)) =
      coronaDOp.comp (coronaDegIncl (m + 1)) := hA (m + 1)
    rw [map_sub, ← AddMonoidHom.comp_apply (coronaDegIncl (m + 1)), hA2, AddMonoidHom.comp_apply,
      ← AddMonoidHom.comp_apply (coronaDegIncl (m + 2)), hC (m + 1), AddMonoidHom.comp_apply,
      ← AddMonoidHom.comp_apply (coronaDegIncl (m + 1)), hC m, AddMonoidHom.comp_apply,
      ← AddMonoidHom.comp_apply (coronaDegIncl m), hA1, AddMonoidHom.comp_apply]

private noncomputable def evalCoeff (c : Corona) : FreeAbelianGroup Corona →+ ℤ :=
  (AddMonoidHom.mk' (fun f : Corona →₀ ℤ ↦ f c) fun _ _ ↦ rfl).comp FreeAbelianGroup.toFinsupp

private lemma evalCoeff_apply (c : Corona) (x : FreeAbelianGroup Corona) :
    evalCoeff c x = FreeAbelianGroup.toFinsupp x c := rfl

private lemma evalCoeff_of (c d : Corona) :
    evalCoeff c (FreeAbelianGroup.of d) = if d = c then 1 else 0 := by
  simp [evalCoeff_apply, FreeAbelianGroup.toFinsupp_of, Finsupp.single_apply]

theorem toFinsupp_coronaDegIncl_apply (m : ℕ) (x : FreeAbelianGroup (CoronaDeg m))
    (c : CoronaDeg m) :
    FreeAbelianGroup.toFinsupp (coronaDegIncl m x) c.1 = FreeAbelianGroup.toFinsupp x c := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | of d =>
    by_cases h : d = c
    · subst h; simp [coronaDegIncl, FreeAbelianGroup.toFinsupp_of]
    · have h1 : d.1 ≠ c.1 := fun heq ↦ h (Subtype.ext heq)
      simp [h, h1, coronaDegIncl, FreeAbelianGroup.toFinsupp_of]
  | neg d ih => simp [ih]
  | add x y ihx ihy => simp [ihx, ihy]

/-- Off-diagonal $\lideal$-set $(c \cup \{c_i + c_{i+1}\}) \setminus \{v\}$ obtained by inserting
the $i$-th mediant and removing an unrelated maximal point $v \ne (c_i + c_{i+1}).\mathrm{mother}$.
-/
@[expose] def swapCoronaSet (d : IdealSet) (i : Fin d.m) (v : PosRatPair)
    (hv : v ∈ d.maxSet) (hne : v ≠ (d.isFareyEdge_vertex i).mediant.mother) : IdealSet where
  carrier := (d.insertMediant i).carrier.erase v
  closed_tree {u w} hw huw := by
    have hv_ins : v ∈ (d.insertMediant i).maxSet := by
      rw [maxSet_insertMediant d i]
      exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hv⟩)
    have hmem : w ∈ (d.insertMediant i).eraseMax hv_ins :=
      (mem_eraseMax hv_ins).mpr ⟨(Finset.mem_erase.mp hw).1, (Finset.mem_erase.mp hw).2⟩
    have hcl := ((d.insertMediant i).eraseMax hv_ins).closed_tree hmem huw
    exact Finset.mem_erase.mpr ((mem_eraseMax hv_ins).mp hcl)

private lemma swapCoronaSet_eq_eraseMax {d : IdealSet} {i : Fin d.m} {v : PosRatPair}
    (hv : v ∈ d.maxSet) (hne : v ≠ (d.isFareyEdge_vertex i).mediant.mother)
    (hv' : v ∈ (d.insertMediant i).maxSet) :
    swapCoronaSet d i v hv hne = (d.insertMediant i).eraseMax hv' :=
  IdealSet.ext <| by ext u; simp [swapCoronaSet, mem_eraseMax]

@[simp] theorem mem_swapCoronaSet {d : IdealSet} {i : Fin d.m} {v : PosRatPair}
    (hv : v ∈ d.maxSet) (hne : v ≠ (d.isFareyEdge_vertex i).mediant.mother) {u : PosRatPair} :
    u ∈ swapCoronaSet d i v hv hne ↔
      u ≠ v ∧ (u = (d.isFareyEdge_vertex i).mediant ∨ u ∈ d) := by
  change u ∈ (d.insertMediant i).carrier.erase v ↔ _
  rw [Finset.mem_erase, mem_carrier, mem_insertMediant]

private lemma swapCoronaSet_ne_self {d : IdealSet} {i : Fin d.m} {v : PosRatPair}
    (hv : v ∈ d.maxSet) (hne : v ≠ (d.isFareyEdge_vertex i).mediant.mother) :
    swapCoronaSet d i v hv hne ≠ d := fun heq ↦
  ((mem_swapCoronaSet hv hne).mp (by rw [heq]; exact maxSet_subset d hv)).1 rfl

private lemma swapCoronaSet_inj {d : IdealSet} {i₁ i₂ : Fin d.m} {v₁ v₂ : PosRatPair}
    (hv₁ : v₁ ∈ d.maxSet) (hne₁ : v₁ ≠ (d.isFareyEdge_vertex i₁).mediant.mother)
    (hv₂ : v₂ ∈ d.maxSet) (hne₂ : v₂ ≠ (d.isFareyEdge_vertex i₂).mediant.mother)
    (heq : swapCoronaSet d i₁ v₁ hv₁ hne₁ = swapCoronaSet d i₂ v₂ hv₂ hne₂) :
    i₁ = i₂ ∧ v₁ = v₂ := by
  have hv : v₁ = v₂ := by_contra fun hne ↦ ((mem_swapCoronaSet hv₁ hne₁).mp
    (by rw [heq]; exact (mem_swapCoronaSet hv₂ hne₂).mpr ⟨hne, .inr (maxSet_subset d hv₁)⟩)).1 rfl
  subst hv
  set w₁ := (d.isFareyEdge_vertex i₁).mediant; set w₂ := (d.isFareyEdge_vertex i₂).mediant
  have hw_eq : w₁ = w₂ := ((mem_swapCoronaSet hv₂ hne₂).mp (by
    rw [← heq]; exact (mem_swapCoronaSet hv₁ hne₁).mpr
      ⟨fun h ↦ mediant_notMem d i₁ (by dsimp [w₁] at h; rw [h]; exact maxSet_subset d hv₁),
        .inl rfl⟩)).2.resolve_right (mediant_notMem d i₁)
  have h1 : i₁.1 < i₂.1 + 1 := d.strictMono_vertex.lt_iff_lt.mp
    ((d.isFareyEdge_vertex i₁).lt_mediant.trans
      (by rw [show ((d.isFareyEdge_vertex i₁).mediant : FareyVertex) = w₂ by
                change (w₁ : FareyVertex) = w₂; rw [hw_eq]]
          exact (d.isFareyEdge_vertex i₂).mediant_lt))
  have h2 : i₂.1 < i₁.1 + 1 := d.strictMono_vertex.lt_iff_lt.mp
    ((d.isFareyEdge_vertex i₂).lt_mediant.trans
      (by rw [show ((d.isFareyEdge_vertex i₂).mediant : FareyVertex) = w₁ by
                change (w₂ : FareyVertex) = w₁; rw [hw_eq]]
          exact (d.isFareyEdge_vertex i₁).mediant_lt))
  exact ⟨Fin.ext (by omega), rfl⟩

private lemma sum_attach_eq_sum_dite {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (s : Finset α) (f : s → M) :
    (∑ a ∈ s.attach, f a) = ∑ a ∈ s, if h : a ∈ s then f ⟨a, h⟩ else 0 := by
  rw [← Finset.sum_attach s (fun a ↦ if h : a ∈ s then f ⟨a, h⟩ else 0)]
  exact Finset.sum_congr rfl fun a _ ↦ by simp [a.2]

theorem mediant_mother_eq_iff_indices (c : IdealSet) (hc : c.carrier.Nonempty)
    {v : PosRatPair} (hv : v ∈ c.maxSet) {k : Fin (c.m + 1)}
    (hk : c.vertex k = (v : FareyVertex)) (i : Fin c.m) :
    (c.isFareyEdge_vertex i).mediant.mother = v ↔ i.1 = k.1 - 1 ∨ i.1 = k.1 := by
  have hm2 : 2 ≤ c.m := nonempty_iff_two_le_m.mp hc
  have hne1 : (c.isFareyEdge_vertex i).mediant ≠ PosRatPair.one := fun h ↦
    mediant_notMem c i (h ▸ one_mem_of_nonempty hc)
  obtain ⟨hk0, hkm, _, _⟩ := (c.mem_maxSet_iff_eq_add_adjacent (maxSet_subset c hv) hk).mp hv
  obtain ⟨hlo, hup⟩ := eraseMax_adjacent_eq_lower_upper hv hk
  rw [← show (c.isFareyEdge_vertex i).mediant ∈
      ({z : PosRatPair | z ≠ .one ∧ z.mother = v} : Set PosRatPair) ↔
      (c.isFareyEdge_vertex i).mediant.mother = v by simp [hne1],
    PosRatPair.setOf_ne_one_and_mother_eq]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro (hup_eq | hlo_eq)
    · right
      have h1 : c.vertex k < ((c.isFareyEdge_vertex i).mediant : FareyVertex) := by
        rw [hk, hup_eq, PosRatPair.toVertex_lt_toVertex]; exact v.lt_upperChild
      have h2 : ((c.isFareyEdge_vertex i).mediant : FareyVertex) <
          c.vertex ⟨k.1 + 1, by omega⟩ := by
        rw [hup_eq, hup, ← PosRatPair.upperVertex_upperChild v]
        have hlt := v.upperChild.isFareyEdge_lower_upper.mediant_lt
        rwa [PosRatPair.mediant_isFareyEdge_lower_upper] at hlt
      have hlt1 := c.strictMono_vertex.lt_iff_lt.mp (h1.trans (c.isFareyEdge_vertex i).mediant_lt)
      have hlt2 := c.strictMono_vertex.lt_iff_lt.mp ((c.isFareyEdge_vertex i).lt_mediant.trans h2)
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt1 hlt2; omega
    · left
      have h1 : c.vertex ⟨k.1 - 1, by omega⟩ <
          ((c.isFareyEdge_vertex i).mediant : FareyVertex) := by
        rw [hlo_eq, hlo, ← PosRatPair.lowerVertex_lowerChild v]
        have hlt := v.lowerChild.isFareyEdge_lower_upper.lt_mediant
        rwa [PosRatPair.mediant_isFareyEdge_lower_upper] at hlt
      have h2 : ((c.isFareyEdge_vertex i).mediant : FareyVertex) < c.vertex k := by
        rw [hk, hlo_eq, PosRatPair.toVertex_lt_toVertex]; exact v.lowerChild_lt
      have hlt1 := c.strictMono_vertex.lt_iff_lt.mp (h1.trans (c.isFareyEdge_vertex i).mediant_lt)
      have hlt2 := c.strictMono_vertex.lt_iff_lt.mp ((c.isFareyEdge_vertex i).lt_mediant.trans h2)
      simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at hlt1 hlt2; omega
  · rintro (hi | hi)
    · right; ext <;> simp only [PosRatPair.lowerChild_x, PosRatPair.lowerChild_y,
        IsFareyEdge.mediant_x, IsFareyEdge.mediant_y,
        show i.castSucc = ⟨k.1 - 1, by omega⟩ from Fin.ext hi,
        show i.succ = k from Fin.ext (by dsimp; omega), hk, hlo,
        PosRatPair.toVertex_x, PosRatPair.toVertex_y, add_comm]
    · left; ext <;> simp only [PosRatPair.upperChild_x, PosRatPair.upperChild_y,
        IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, show i.castSucc = k from Fin.ext hi,
        show i.succ = ⟨k.1 + 1, by omega⟩ from Fin.ext (by dsimp; omega), hk, hup,
        PosRatPair.toVertex_x, PosRatPair.toVertex_y]

private noncomputable def offDiagTerm (d : IdealSet) (i : Fin d.m) (v : PosRatPair) :
    FreeAbelianGroup Corona :=
  if h : v ∈ d.maxSet ∧ v ≠ (d.isFareyEdge_vertex i).mediant.mother then
    if hcor : (swapCoronaSet d i v h.1 h.2).IsCorona then
      FreeAbelianGroup.of ⟨swapCoronaSet d i v h.1 h.2, hcor⟩
    else 0
  else 0

private lemma coronaNOp_of_empty :
    coronaNOp (FreeAbelianGroup.of ⟨empty, isCorona_empty⟩) =
      eigenvalueE empty • FreeAbelianGroup.of ⟨empty, isCorona_empty⟩ := by
  let i0 : Fin empty.m := ⟨0, empty.one_le_m⟩
  have hcl_root : root.closedMax = {PosRatPair.one} := by
    ext v; simp only [mem_closedMax, Finset.mem_singleton]
    refine ⟨fun ⟨hv, _⟩ ↦ mem_root.mp (maxSet_subset root hv), fun h ↦ ?_⟩; subst h
    have hv : PosRatPair.one ∈ root.maxSet := by
      rw [← intIdeal_zero, maxSet_intIdeal_nonneg le_rfl, Finset.mem_singleton]; ext <;> simp
    exact ⟨hv, by rw [show root.eraseMax hv = empty by ext u; simp [mem_eraseMax, mem_root]];
                  exact isCorona_empty⟩
  have h1 : coronaDOp (coronaDStarOp (FreeAbelianGroup.of ⟨empty, isCorona_empty⟩)) =
      FreeAbelianGroup.of ⟨empty, isCorona_empty⟩ := by
    have hop : empty.openEdges = {i0} := Finset.ext fun i ↦ by
      simp only [openEdges_empty, Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Fin.ext (by have hm := m_empty; have := i.2; dsimp [i0]; omega)
    rw [coronaDStarOp_of, sum_attach_eq_sum_dite, Finset.sum_congr hop (fun _ _ ↦ rfl),
      Finset.sum_singleton]
    have hi0 : i0 ∈ empty.openEdges := hop ▸ Finset.mem_singleton_self i0
    simp only [hi0, ↓reduceDIte]
    rw [show (⟨empty.insertMediant i0, mem_openEdges.mp hi0⟩ : Corona) = ⟨root, isCorona_root⟩
      from Subtype.ext empty_insertMediant_zero, coronaDOp_of, sum_attach_eq_sum_dite,
      Finset.sum_congr hcl_root (fun _ _ ↦ rfl), Finset.sum_singleton]
    have h1cl : PosRatPair.one ∈ root.closedMax := hcl_root ▸ Finset.mem_singleton_self _
    simp only [h1cl, ↓reduceDIte]
    have hsub : (⟨root.eraseMax (root.closedMax_subset_maxSet h1cl), closedMax_isCorona h1cl⟩ :
        Corona) = ⟨empty, isCorona_empty⟩ :=
      Subtype.ext (by ext u; simp [mem_eraseMax, mem_root])
    exact congrArg FreeAbelianGroup.of hsub
  have h2 : coronaDOp (FreeAbelianGroup.of ⟨empty, isCorona_empty⟩) = 0 := by
    rw [coronaDOp_of]; exact Finset.sum_eq_zero fun x _ ↦ absurd x.2 (by simp)
  rw [coronaNOp, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h1, h2,
    map_zero, sub_zero, eigenvalueE_empty, one_smul]

private lemma coronaNOp_of_decomp (c : Corona) (hc : c.1.carrier.Nonempty) :
    coronaNOp (FreeAbelianGroup.of c) =
      eigenvalueE c.1 • FreeAbelianGroup.of c +
        ∑ v ∈ c.1.maxSet, ∑ i : Fin c.1.m,
          ((if i ∈ c.1.openEdges then (1 : ℤ) else 0) -
            (if v ∈ c.1.closedMax then (1 : ℤ) else 0)) • offDiagTerm c.1 i v := by
  classical
  set d := c.1
  have hA : coronaDOp (coronaDStarOp (FreeAbelianGroup.of c)) =
      (d.openEdges.card : ℤ) • FreeAbelianGroup.of c +
        ∑ v ∈ d.maxSet, ∑ i : Fin d.m,
          (if i ∈ d.openEdges then (1 : ℤ) else 0) • offDiagTerm d i v := by
    rw [coronaDStarOp_of, map_sum, sum_attach_eq_sum_dite]
    have hsplitA : ∀ (i : Fin d.m) (hi : i ∈ d.openEdges),
        coronaDOp (FreeAbelianGroup.of ⟨d.insertMediant i, mem_openEdges.mp hi⟩) =
          FreeAbelianGroup.of c + ∑ v ∈ d.maxSet, offDiagTerm d i v := fun i hi ↦ by
      simp only [coronaDOp_of, sum_attach_eq_sum_dite]
      set w := (d.isFareyEdge_vertex i).mediant
      have hw_cl : w ∈ (d.insertMediant i).closedMax := mem_closedMax.mpr
        ⟨mediant_mem_maxSet_insertMediant d i, by rw [eraseMax_insertMediant_mediant]; exact c.2⟩
      have hcl_sub : (d.insertMediant i).closedMax ⊆ insert w (d.maxSet.erase w.mother) :=
        (closedMax_subset_maxSet _).trans (maxSet_insertMediant d i).subset
      have hw_not : w ∉ d.maxSet.erase w.mother := fun h ↦
        mediant_notMem d i (maxSet_subset d (Finset.mem_erase.mp h).2)
      rw [Finset.sum_subset hcl_sub (fun v _ hnot ↦ by simp [hnot]), Finset.sum_insert hw_not,
        dite_eq_left hw_cl]
      rw [show FreeAbelianGroup.of ⟨(d.insertMediant i).eraseMax
            ((d.insertMediant i).closedMax_subset_maxSet hw_cl), closedMax_isCorona hw_cl⟩ =
          FreeAbelianGroup.of c from
          congrArg FreeAbelianGroup.of (Subtype.ext (eraseMax_insertMediant_mediant d i) :
            _ = (c : Corona))]
      congr 1; rw [← Finset.filter_ne', Finset.sum_filter]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      by_cases hne : v = w.mother
      · have hfalse : ¬ (v ∈ d.maxSet ∧ v ≠ (d.isFareyEdge_vertex i).mediant.mother) :=
          fun h ↦ h.2 hne
        rw [ite_eq_right (not_not.mpr hne), offDiagTerm, dite_eq_right hfalse]
      · have hcond : v ∈ d.maxSet ∧ v ≠ (d.isFareyEdge_vertex i).mediant.mother := ⟨hv, hne⟩
        have hv_ins : v ∈ (d.insertMediant i).maxSet := by
          rw [maxSet_insertMediant d i]
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hv⟩)
        have hcl_iff : v ∈ (d.insertMediant i).closedMax ↔
            (swapCoronaSet d i v hv hne).IsCorona :=
          mem_closedMax.trans ⟨fun ⟨hv', hcor⟩ ↦
            (swapCoronaSet_eq_eraseMax hv hne hv').symm ▸ hcor,
            fun hcor ↦ ⟨hv_ins, swapCoronaSet_eq_eraseMax hv hne hv_ins ▸ hcor⟩⟩
        by_cases hcor : (swapCoronaSet d i v hv hne).IsCorona
        · have hv_cl := hcl_iff.mpr hcor
          simp only [show v ≠ w.mother from hne, ne_eq, not_false_eq_true, ↓reduceIte,
            hv_cl, ↓reduceDIte, offDiagTerm, hcond, hcor]
          have hsub : (⟨(d.insertMediant i).eraseMax
              ((d.insertMediant i).closedMax_subset_maxSet hv_cl), closedMax_isCorona hv_cl⟩ :
              Corona) = ⟨swapCoronaSet d i v hv hne, hcor⟩ :=
            Subtype.ext (swapCoronaSet_eq_eraseMax hv hne
              ((d.insertMediant i).closedMax_subset_maxSet hv_cl)).symm
          exact congrArg FreeAbelianGroup.of hsub
        · have hv_ncl := mt hcl_iff.mp hcor
          simp [show v ≠ w.mother from hne, hv_ncl, offDiagTerm, hcond, hcor]
    have hsum1 : (∑ a ∈ d.openEdges,
        if h : a ∈ d.openEdges then
          coronaDOp (FreeAbelianGroup.of ⟨d.insertMediant a, mem_openEdges.mp h⟩)
        else 0) =
        ∑ i ∈ d.openEdges, (FreeAbelianGroup.of c + ∑ v ∈ d.maxSet, offDiagTerm d i v) :=
      Finset.sum_congr rfl fun i hi ↦ by rw [dite_eq_left hi, hsplitA i hi]
    rw [hsum1, Finset.sum_add_distrib, Finset.sum_const, natCast_zsmul]
    congr 1
    have hfilt : (Finset.univ.filter fun i : Fin d.m ↦ i ∈ d.openEdges) = d.openEdges := by
      ext i; simp
    have hrew : (∑ x ∈ d.openEdges, ∑ v ∈ d.maxSet, offDiagTerm d x v) =
        ∑ i : Fin d.m, ∑ v ∈ d.maxSet,
          (if i ∈ d.openEdges then (1 : ℤ) else 0) • offDiagTerm d i v := by
      conv_lhs => rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h : i ∈ d.openEdges
      · simp only [h, ↓reduceIte, one_smul]
      · simp only [h, ↓reduceIte, zero_smul, Finset.sum_const_zero]
    rw [hrew, Finset.sum_comm]
  have hB : coronaDStarOp (coronaDOp (FreeAbelianGroup.of c)) =
      (d.closedMax.card : ℤ) • FreeAbelianGroup.of c +
        ∑ v ∈ d.maxSet, ∑ i : Fin d.m,
          (if v ∈ d.closedMax then (1 : ℤ) else 0) • offDiagTerm d i v := by
    rw [coronaDOp_of, map_sum, sum_attach_eq_sum_dite]
    have hsplitB : ∀ (v : PosRatPair) (hv_cl : v ∈ d.closedMax),
        coronaDStarOp (FreeAbelianGroup.of ⟨d.eraseMax (d.closedMax_subset_maxSet hv_cl),
          closedMax_isCorona hv_cl⟩) =
          FreeAbelianGroup.of c + ∑ i : Fin d.m, offDiagTerm d i v := fun v hv_cl ↦ by
      simp only [coronaDStarOp_of, sum_attach_eq_sum_dite]
      set d' := d.eraseMax (d.closedMax_subset_maxSet hv_cl)
      have hv : v ∈ d.maxSet := d.closedMax_subset_maxSet hv_cl
      have hm' : d'.m = d.m - 1 := m_eraseMax _
      have hvc : v ∈ d := maxSet_subset d hv
      obtain ⟨k, hk⟩ := d.mem_range_vertex_iff.mpr (.inr (.inr ⟨v, hvc, rfl⟩))
      obtain ⟨hk0, hkm, hvx, hvy⟩ := (d.mem_maxSet_iff_eq_add_adjacent hvc hk).mp hv
      let j₀ : Fin d'.m := ⟨k.1 - 1, by omega⟩
      have hbl : d'.vertex j₀.castSucc = d.vertex ⟨k.1 - 1, by omega⟩ :=
        (vertex_eraseMax _ hk j₀.castSucc).trans (congrArg d.vertex
          (Fin.ext (by dsimp only [j₀]; simp only [Fin.val_castSucc]; split_ifs <;> omega)))
      have hbr : d'.vertex j₀.succ = d.vertex ⟨k.1 + 1, by omega⟩ :=
        (vertex_eraseMax _ hk j₀.succ).trans (congrArg d.vertex
          (Fin.ext (by dsimp only [j₀]; simp only [Fin.val_succ]; split_ifs <;> omega)))
      have hmed_j0 : (d'.isFareyEdge_vertex j₀).mediant = v := by
        ext <;> simp [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, hbl, hbr, hvx, hvy]
      have hins_j0 : d'.insertMediant j₀ = d := by
        ext u; simp only [mem_carrier, mem_insertMediant, hmed_j0, d', mem_eraseMax]
        exact ⟨fun h ↦ h.elim (· ▸ hvc) (·.2),
          fun hu ↦ by by_cases huv : u = v <;> [exact .inl huv; exact .inr ⟨huv, hu⟩]⟩
      have hj0_op : j₀ ∈ d'.openEdges := mem_openEdges.mpr (hins_j0.symm ▸ c.2)
      rw [Finset.sum_subset (Finset.subset_univ _) (fun j _ hnot ↦ by simp [hnot]),
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀), dite_eq_left hj0_op]
      rw [show FreeAbelianGroup.of ⟨d'.insertMediant j₀, mem_openEdges.mp hj0_op⟩ =
        FreeAbelianGroup.of c from
        congrArg FreeAbelianGroup.of (Subtype.ext hins_j0 : _ = (c : Corona))]
      congr 1
      let skip : Fin d'.m → Fin d.m := fun j ↦
        if j.1 < k.1 - 1 then ⟨j.1, by omega⟩ else ⟨j.1 + 1, by omega⟩
      have hterm_eq : ∀ i : Fin d.m,
          offDiagTerm d i v = if i.1 ≠ k.1 - 1 ∧ i.1 ≠ k.1 then offDiagTerm d i v else 0 :=
        fun i ↦ by
          by_cases hi : i.1 ≠ k.1 - 1 ∧ i.1 ≠ k.1
          · rw [ite_eq_left hi]
          · have hmo : v = (d.isFareyEdge_vertex i).mediant.mother := by
              rw [eq_comm, mediant_mother_eq_iff_indices d hc hv hk i]; omega
            have hfalse : ¬ (v ∈ d.maxSet ∧ v ≠ (d.isFareyEdge_vertex i).mediant.mother) :=
              fun h ↦ h.2 hmo
            simp only [offDiagTerm, hfalse, ↓reduceDIte, hi, ↓reduceIte]
      rw [Finset.sum_congr rfl (fun i _ ↦ hterm_eq i), ← Finset.sum_filter]
      refine Finset.sum_bij (fun j _ ↦ skip j) ?_ ?_ ?_ ?_
      · intro j hj; have hj' : j.1 ≠ k.1 - 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by dsimp only [skip]; split_ifs <;> dsimp <;> omega⟩
      · intro j₁ _ j₂ _ heq; have heq1 := congrArg Fin.val heq; dsimp only [skip] at heq1
        split_ifs at heq1 <;> exact Fin.ext (by dsimp at heq1; omega)
      · intro i hi; rcases Finset.mem_filter.mp hi with ⟨_, hi1, hi2⟩
        by_cases hlt : i.1 < k.1 - 1
        · exact ⟨⟨i.1, by omega⟩, Finset.mem_erase.mpr
            ⟨Fin.ne_of_val_ne (by dsimp [j₀]; omega), Finset.mem_univ _⟩,
            Fin.ext (by dsimp only [skip]; split_ifs; rfl)⟩
        · refine ⟨⟨i.1 - 1, by omega⟩, Finset.mem_erase.mpr
            ⟨Fin.ne_of_val_ne (by dsimp [j₀]; omega), Finset.mem_univ _⟩, Fin.ext ?_⟩
          dsimp only [skip]; split_ifs <;> [exfalso; dsimp] <;> omega
      · intro j hj; have hj' : j.1 ≠ k.1 - 1 := Fin.val_ne_of_ne (Finset.mem_erase.mp hj).1
        have hne_mo : v ≠ (d.isFareyEdge_vertex (skip j)).mediant.mother := by
          rw [ne_comm, ne_eq, mediant_mother_eq_iff_indices d hc hv hk]
          dsimp only [skip]; split_ifs <;> dsimp <;> omega
        have hvl : d'.vertex j.castSucc = d.vertex (skip j).castSucc :=
          (vertex_eraseMax _ hk j.castSucc).trans (congrArg d.vertex
            (Fin.ext (by simp only [Fin.val_castSucc, skip]; split_ifs <;> dsimp <;> omega)))
        have hvr : d'.vertex j.succ = d.vertex (skip j).succ :=
          (vertex_eraseMax _ hk j.succ).trans (congrArg d.vertex
            (Fin.ext (by simp only [Fin.val_succ, skip]; split_ifs <;> dsimp <;> omega)))
        have hmed_eq : (d'.isFareyEdge_vertex j).mediant =
            (d.isFareyEdge_vertex (skip j)).mediant := by
          ext <;> simp [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y, hvl, hvr]
        have hins_eq : d'.insertMediant j = swapCoronaSet d (skip j) v hv hne_mo := by
          ext u; simp only [mem_carrier, mem_insertMediant, mem_swapCoronaSet, hmed_eq, d',
            mem_eraseMax]
          exact ⟨fun h ↦ h.elim (fun heq ↦ ⟨fun h' ↦ mediant_notMem d (skip j)
            (by rw [← heq, h']; exact hvc), .inl heq⟩) (fun ⟨hne, hu⟩ ↦ ⟨hne, .inr hu⟩),
            fun ⟨hne, h⟩ ↦ h.elim .inl (fun hu ↦ .inr ⟨hne, hu⟩)⟩
        have hop_iff : j ∈ d'.openEdges ↔ (swapCoronaSet d (skip j) v hv hne_mo).IsCorona := by
          rw [mem_openEdges, hins_eq]
        have hcond : v ∈ d.maxSet ∧ v ≠ (d.isFareyEdge_vertex (skip j)).mediant.mother :=
          ⟨hv, hne_mo⟩
        by_cases hcor : (swapCoronaSet d (skip j) v hv hne_mo).IsCorona
        · have hop := hop_iff.mpr hcor
          rw [dite_eq_left hop, offDiagTerm, dite_eq_left hcond, dite_eq_left hcor]
          have hsub : (⟨d'.insertMediant j, mem_openEdges.mp hop⟩ : Corona) =
              ⟨swapCoronaSet d (skip j) v hv hne_mo, hcor⟩ := Subtype.ext hins_eq
          exact congrArg FreeAbelianGroup.of hsub
        · have hnop := mt hop_iff.mp hcor
          rw [dite_eq_right hnop, offDiagTerm, dite_eq_left hcond, dite_eq_right hcor]
    have hsumB : (∑ v ∈ d.closedMax,
        if hv_cl : v ∈ d.closedMax then
          coronaDStarOp (FreeAbelianGroup.of ⟨d.eraseMax (d.closedMax_subset_maxSet hv_cl),
            closedMax_isCorona hv_cl⟩)
        else 0) =
        ∑ v ∈ d.closedMax, (FreeAbelianGroup.of c + ∑ i : Fin d.m, offDiagTerm d i v) :=
      Finset.sum_congr rfl fun v hv ↦ by rw [dite_eq_left hv, hsplitB v hv]
    have hfiltB : (d.maxSet.filter fun v ↦ v ∈ d.closedMax) = d.closedMax := by
      ext v; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      exact fun hv ↦ d.closedMax_subset_maxSet hv
    rw [hsumB, Finset.sum_add_distrib, Finset.sum_const, natCast_zsmul]
    congr 1
    conv_lhs => rw [← hfiltB, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases h : v ∈ d.closedMax
    · simp only [h, ↓reduceIte, one_smul]
    · simp only [h, ↓reduceIte, zero_smul, Finset.sum_const_zero]
  rw [coronaNOp, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hA, hB,
    add_sub_add_comm, ← sub_smul, ← eigenvalueE_def, ← Finset.sum_sub_distrib]
  congr 1; refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ (sub_smul _ _ _).symm

private lemma evalCoeff_offDiagTerm_eq_zero {d : IdealSet} {i : Fin d.m} {v : PosRatPair}
    {c' : Corona} (hne : ∀ hv hmo, swapCoronaSet d i v hv hmo ≠ c'.1) :
    evalCoeff c' (offDiagTerm d i v) = 0 := by
  dsimp only [offDiagTerm]; split_ifs with h1 h2
  · have hne' : (⟨swapCoronaSet d i v h1.1 h1.2, h2⟩ : Corona) ≠ c' :=
      fun heq ↦ hne h1.1 h1.2 (congrArg Subtype.val heq)
    simp [evalCoeff_of, hne']
  · simp
  · simp

/-- The diagonal $[c]$-coefficient of $N[c]$ is always $e_c = \#\mathrm{op}(c) - \#\mathrm{cl}(c)$
((7.8)). -/
theorem coronaNOp_coeff_self (c : Corona) :
    FreeAbelianGroup.toFinsupp (coronaNOp (FreeAbelianGroup.of c)) c = eigenvalueE c.1 := by
  rw [← evalCoeff_apply]
  rcases Finset.eq_empty_or_nonempty c.1.carrier with h0 | hc
  · have hce : c = ⟨empty, isCorona_empty⟩ :=
      Subtype.ext (IdealSet.ext (h0.trans rfl : c.1.carrier = empty.carrier))
    subst hce; rw [coronaNOp_of_empty, map_zsmul, evalCoeff_of]; simp
  · rw [coronaNOp_of_decomp c hc, map_add, map_zsmul, evalCoeff_of]
    simp only [↓reduceIte, zsmul_eq_mul, Int.cast_id, mul_one]
    rw [add_eq_left, map_sum (evalCoeff c) _ c.1.maxSet]
    refine Finset.sum_eq_zero fun v _ ↦ ?_
    rw [map_sum (evalCoeff c) _ Finset.univ]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [map_zsmul, evalCoeff_offDiagTerm_eq_zero fun hv hmo ↦ swapCoronaSet_ne_self hv hmo,
      smul_zero]

/-- Graded diagonal coefficient identity ((7.8)): the $[c]$-coefficient of
`coronaNumberOp m [c]` is $e_c$. -/
theorem coronaNumberOp_coeff_self (m : ℕ) (c : CoronaDeg m) :
    FreeAbelianGroup.toFinsupp (coronaNumberOp m (FreeAbelianGroup.of c)) c =
      eigenvalueE c.1.1 := by
  rw [← toFinsupp_coronaDegIncl_apply, coronaDegIncl_coronaNumberOp]
  simpa [coronaDegIncl] using coronaNOp_coeff_self c.1

/-- Exact off-diagonal coefficient of a swapped corona $c' = (c \cup \{w_i\}) \setminus \{v\}$ in
$N[c]$ ((7.7)--(7.8)). -/
theorem coronaNOp_coeff_swap (c : Corona) (hc : c.1.carrier.Nonempty) (i : Fin c.1.m)
    (v : PosRatPair) (hv : v ∈ c.1.maxSet) (hne : v ≠ (c.1.isFareyEdge_vertex i).mediant.mother)
    (c' : Corona) (hc' : c'.1 = swapCoronaSet c.1 i v hv hne) :
    FreeAbelianGroup.toFinsupp (coronaNOp (FreeAbelianGroup.of c)) c' =
      (if i ∈ c.1.openEdges then (1 : ℤ) else 0) -
        (if v ∈ c.1.closedMax then (1 : ℤ) else 0) := by
  rw [← evalCoeff_apply]
  have hc'_ne : c ≠ c' := fun heq ↦
    swapCoronaSet_ne_self hv hne (hc'.symm.trans (congrArg Subtype.val heq.symm))
  rw [coronaNOp_of_decomp c hc, map_add, map_zsmul, evalCoeff_of]
  simp only [hc'_ne, ↓reduceIte, smul_zero, zero_add]
  rw [map_sum (evalCoeff c') _ c.1.maxSet, Finset.sum_eq_single v]
  · rw [map_sum (evalCoeff c') _ Finset.univ, Finset.sum_eq_single i]
    · rw [map_zsmul]
      have hcond : v ∈ c.1.maxSet ∧ v ≠ (c.1.isFareyEdge_vertex i).mediant.mother := ⟨hv, hne⟩
      have hcor : (swapCoronaSet c.1 i v hv hne).IsCorona := hc' ▸ c'.2
      have hsub_eq : (⟨swapCoronaSet c.1 i v hv hne, hcor⟩ : Corona) = c' := Subtype.ext hc'.symm
      simp [offDiagTerm, hcond, hcor, evalCoeff_of, hsub_eq]
    · intro i' _ hi'; rw [map_zsmul, evalCoeff_offDiagTerm_eq_zero fun h1 h2 heq ↦
        hi' (swapCoronaSet_inj h1 h2 hv hne (heq.trans hc')).1, smul_zero]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · intro v' _ hv'_ne; rw [map_sum (evalCoeff c') _ Finset.univ]
    refine Finset.sum_eq_zero fun i' _ ↦ ?_
    rw [map_zsmul, evalCoeff_offDiagTerm_eq_zero fun h1 h2 heq ↦
      hv'_ne (swapCoronaSet_inj h1 h2 hv hne (heq.trans hc')).2, smul_zero]
  · intro hv_not; exact absurd hv hv_not

/-- Off-diagonal corona-commutation condition on $c$: whenever inserting the $i$-th mediant and
removing an unrelated maximal point $v$ yields a corona, $i \in \mathrm{op}(c) \iff v \in
\mathrm{cl}(c)$. -/
@[expose] def CommutesOffDiag (d : IdealSet) : Prop :=
  ∀ (i : Fin d.m) (v : PosRatPair) (hv : v ∈ d.maxSet)
    (hne : v ≠ (d.isFareyEdge_vertex i).mediant.mother),
    (swapCoronaSet d i v hv hne).IsCorona → (i ∈ d.openEdges ↔ v ∈ d.closedMax)

/-- Necessary and sufficient criterion for $N[c] = e_c \cdot [c]$ ((7.8)). -/
theorem coronaNOp_eq_diag_iff_commutesOffDiag (c : Corona) :
    coronaNOp (FreeAbelianGroup.of c) = eigenvalueE c.1 • FreeAbelianGroup.of c ↔
      CommutesOffDiag c.1 := by
  rcases Finset.eq_empty_or_nonempty c.1.carrier with h0 | hc
  · have hce : c = ⟨empty, isCorona_empty⟩ :=
      Subtype.ext (IdealSet.ext (h0.trans rfl : c.1.carrier = empty.carrier))
    subst hce; exact ⟨fun _ _ _ hv _ _ ↦ absurd hv (by simp [maxSet_empty]),
      fun _ ↦ coronaNOp_of_empty⟩
  · refine ⟨fun hdiag i v hv hne hswap ↦ ?_, fun hcomm ↦ ?_⟩
    · have hcoeff := coronaNOp_coeff_swap c hc i v hv hne ⟨_, hswap⟩ rfl
      have hc'_ne : c ≠ ⟨swapCoronaSet c.1 i v hv hne, hswap⟩ := fun heq ↦
        swapCoronaSet_ne_self hv hne (congrArg Subtype.val heq.symm)
      rw [← evalCoeff_apply, hdiag, map_zsmul, evalCoeff_of] at hcoeff
      simp only [hc'_ne, ↓reduceIte, smul_zero] at hcoeff
      by_cases hop : i ∈ c.1.openEdges <;> by_cases hcl : v ∈ c.1.closedMax <;>
        simp [hop, hcl] at hcoeff ⊢
    · rw [coronaNOp_of_decomp c hc, add_eq_left]
      refine Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases h1 : v ∈ c.1.maxSet ∧ v ≠ (c.1.isFareyEdge_vertex i).mediant.mother
      · by_cases h2 : (swapCoronaSet c.1 i v h1.1 h1.2).IsCorona
        · have hiff := hcomm i v h1.1 h1.2 h2
          have hzero : (if i ∈ c.1.openEdges then (1 : ℤ) else 0) -
              (if v ∈ c.1.closedMax then (1 : ℤ) else 0) = 0 := by
            by_cases hop : i ∈ c.1.openEdges <;>
              [simp [hop, hiff.mp hop]; simp [hop, mt hiff.mpr hop]]
          rw [hzero, zero_smul]
        · rw [offDiagTerm, dite_eq_left h1, dite_eq_right h2]; exact smul_zero _
      · rw [offDiagTerm, dite_eq_right h1]; exact smul_zero _

/-- Graded diagonalization under `CommutesOffDiag` ((7.8)). -/
theorem coronaNumberOp_eq_diag_of_commute (m : ℕ) (c : CoronaDeg m)
    (hcomm : CommutesOffDiag c.1.1) :
    coronaNumberOp m (FreeAbelianGroup.of c) = eigenvalueE c.1.1 • FreeAbelianGroup.of c :=
  coronaDegIncl_injective m <| by
    rw [coronaDegIncl_coronaNumberOp, map_zsmul]
    simpa [coronaDegIncl] using (coronaNOp_eq_diag_iff_commutesOffDiag c.1).mpr hcomm

end IdealSet

end Papers.arxiv_2105_14537

end
