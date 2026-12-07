module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_14537.CoronaDNA
public import Papers.arxiv_2105_14537.FareyPotential

import Mathlib.Tactic

/-!
# Zero-DNA Coronas and Non-Equidistribution of Pure Mediant Subdivision

Formalization of Remark 10.13 and (10.14) (`fib.tex:3725-3742`) of Shai Haran,
*Meditations on the Farey Fractal* (`arXiv:2105.14537v2`), proved under standard Lean axioms.

## Main declarations

- Mediant subdivision of zero-DNA coronas $c(n)$ (`Corona.zeroDNACorona`):
  `zeroDNACorona_succ_eq_comp`, `zeroDNACorona_succ_eq_biUnion_mediant`,
  `vertexList_zeroDNACorona_succ`, `toPartialIdeal_zeroDNACorona_succ`,
  `vertex_zeroDNACorona_two_mul`, `vertex_zeroDNACorona_two_mul_add_one`,
  `zeroDNAVertex`, `zeroDNAVertex_one`.
- Quadratic discrepancy $S_n$ ((10.14)) and $\delta_2(c(n))$:
  `zeroDNADiscrepancy`, `zeroDNADiscrepancy_eq_sum_coords`,
  `zeroDNADiscrepancy_eq_deltaP_two`, `zeroDNADiscrepancy_succ_eq_add_odd`,
  `zeroDNADiscrepancy_succ_eq_add_odd_fin`.
- Exact values, strict monotonicity, and non-convergence to $0$:
  `zeroDNADiscrepancy_zero`, `zeroDNADiscrepancy_one`, `zeroDNADiscrepancy_two`,
  `zeroDNADiscrepancy_three`, `zeroDNADiscrepancy_chain_lt`,
  `zeroDNADiscrepancy_le_succ`, `zeroDNADiscrepancy_lt_succ`,
  `strictMonoOn_zeroDNADiscrepancy`, `one_div_72_le_zeroDNADiscrepancy`,
  `not_tendsto_zeroDNADiscrepancy_zero`, `not_tendsto_deltaP_two_zeroDNACorona_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14537

open IdealSet

/-! ### Part 1: Mediant Subdivision for Zero-Vector Composition and `zeroDNACorona` -/

private lemma compVecCorona_val (c : Corona) (ν : Fin c.1.m → ℤ) :
    (IdealSet.compVecCorona c ν).1 = c.1.compVec ν := rfl

private lemma insertMediants_vertices (p : PartialIdeal) :
    p.insertMediants.vertices = insertMediantsVertices p.vertices p.isChain_edge := rfl

private lemma partialIdeal_vertex_eq (p : PartialIdeal) (i : Fin (p.m + 1)) :
    p.vertex i = p.vertices[i.1]'(by rw [p.length_vertices]; exact i.2) := rfl

private lemma toPartialIdeal_vertex (c : IdealSet) (i : Fin (c.toPartialIdeal.m + 1)) :
    c.toPartialIdeal.vertex i = c.vertex (i.cast (congrArg (· + 1) c.m_toPartialIdeal)) := rfl

private lemma potentialH_eq_div (v : FareyVertex) :
    potentialH v = (v.y : ℝ) / ((v.x : ℝ) + (v.y : ℝ)) := rfl

private lemma mediant_congr {u₁ w₁ u₂ w₂ : FareyVertex} (h₁ : IsFareyEdge u₁ w₁)
    (h₂ : IsFareyEdge u₂ w₂) (hu : u₁ = u₂) (hw : w₁ = w₂) :
    h₁.mediant = h₂.mediant := by
  subst hu; subst hw; rfl

private lemma sortedLT_partialIdeal_vertices (p : PartialIdeal) : p.vertices.SortedLT := by
  rw [List.sortedLT_iff_pairwise, List.pairwise_iff_getElem]
  intro a b ha hb hab
  have ha' : a < p.m + 1 := by rw [← p.length_vertices]; exact ha
  have hb' : b < p.m + 1 := by rw [← p.length_vertices]; exact hb
  exact p.strictMono_vertex (a := ⟨a, ha'⟩) (b := ⟨b, hb'⟩) (Fin.mk_lt_mk.mpr hab)

private lemma mem_vertexList_iff_aux (c : IdealSet) (x : FareyVertex) :
    x ∈ c.vertexList ↔
      x = FareyVertex.zero ∨ x = FareyVertex.infty ∨ ∃ v ∈ c, (v : FareyVertex) = x := by
  simp only [IdealSet.vertexList_def, List.mem_cons, List.mem_append, List.mem_map,
    List.mem_nil_iff, or_false, IdealSet.mem_sortedList]
  exact or_congr_right or_comm

/-- Elements of $c \circ 0$ are those of $c$ together with all consecutive boundary mediants
$c_i + c_{i+1}$. -/
theorem mem_compVec_zero_iff (c : IdealSet) (v : PosRatPair) :
    v ∈ c.compVec 0 ↔ v ∈ c ∨ ∃ i : Fin c.m, v = (c.isFareyEdge_vertex i).mediant := by
  rw [IdealSet.compVec_def, IdealSet.mem_comp_iff]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨i, u, hu, rfl⟩
    change u ∈ intIdeal 0 at hu
    rw [IdealSet.intIdeal_zero, IdealSet.mem_root] at hu
    subst hu
    exact ⟨i, IdealSet.one_act_edgeMat c i⟩
  · rintro ⟨i, rfl⟩
    refine ⟨i, PosRatPair.one, ?_, IdealSet.one_act_edgeMat c i⟩
    change PosRatPair.one ∈ intIdeal 0
    rw [IdealSet.intIdeal_zero, IdealSet.mem_root]

/-- Carrier description of $c \circ 0$ as $c$ united with all consecutive boundary mediants. -/
theorem carrier_compVec_zero (c : IdealSet) :
    (c.compVec 0).carrier =
      c.carrier ∪ Finset.univ.biUnion fun i : Fin c.m ↦ {(c.isFareyEdge_vertex i).mediant} := by
  ext v
  simp only [IdealSet.mem_carrier, mem_compVec_zero_iff, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_singleton]

private lemma mem_vertexList_compVec_zero_iff (c : IdealSet) (x : FareyVertex) :
    x ∈ (c.compVec 0).vertexList ↔
      x ∈ c.vertexList ∨ ∃ i : Fin c.m, x = ((c.isFareyEdge_vertex i).mediant : FareyVertex) := by
  rw [mem_vertexList_iff_aux, mem_vertexList_iff_aux]
  constructor
  · rintro (h0 | hi | ⟨v, hv, rfl⟩)
    · exact .inl (.inl h0)
    · exact .inl (.inr (.inl hi))
    · rcases (mem_compVec_zero_iff c v).mp hv with hvc | ⟨i, rfl⟩
      · exact .inl (.inr (.inr ⟨v, hvc, rfl⟩))
      · exact .inr ⟨i, rfl⟩
  · rintro ((h0 | hi | ⟨v, hv, rfl⟩) | ⟨i, rfl⟩)
    · exact .inl h0
    · exact .inr (.inl hi)
    · exact .inr (.inr ⟨v, (mem_compVec_zero_iff c v).mpr (.inl hv), rfl⟩)
    · exact .inr (.inr ⟨(c.isFareyEdge_vertex i).mediant,
        (mem_compVec_zero_iff c _).mpr (.inr ⟨i, rfl⟩), rfl⟩)

private lemma mem_insertMediants_vertices_iff (c : IdealSet) (x : FareyVertex) :
    x ∈ c.toPartialIdeal.insertMediants.vertices ↔
      x ∈ c.vertexList ∨ ∃ i : Fin c.m, x = ((c.isFareyEdge_vertex i).mediant : FareyVertex) := by
  set p := c.toPartialIdeal
  set q := p.insertMediants
  have hpm : p.m = c.m := c.m_toPartialIdeal
  have hqm : q.m = 2 * p.m := p.m_insertMediants
  constructor
  · intro hx
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hx
    have hk' : k < q.m + 1 := by rw [← q.length_vertices]; exact hk
    have hq_eq : q.vertices[k]'hk = q.vertex ⟨k, hk'⟩ := (partialIdeal_vertex_eq q ⟨k, hk'⟩).symm
    rw [hq_eq]
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · left
      have hj : j < p.m + 1 := by omega
      have h1 : q.vertex ⟨2 * j, hk'⟩ = p.vertex ⟨j, hj⟩ :=
        p.vertex_insertMediants_two_mul ⟨j, hj⟩
      rw [h1, toPartialIdeal_vertex, IdealSet.vertex_def]
      exact List.getElem_mem _
    · right
      have hj : j < p.m := by omega
      have h1 : q.vertex ⟨2 * j + 1, hk'⟩ =
          ((p.isFareyEdge_vertex ⟨j, hj⟩).mediant : FareyVertex) :=
        p.vertex_insertMediants_two_mul_add_one ⟨j, hj⟩
      refine ⟨⟨j, hpm ▸ hj⟩, h1.trans (congrArg PosRatPair.toVertex ?_)⟩
      exact mediant_congr (p.isFareyEdge_vertex ⟨j, hj⟩) (c.isFareyEdge_vertex ⟨j, hpm ▸ hj⟩)
        (toPartialIdeal_vertex c _) (toPartialIdeal_vertex c _)
  · rintro (hx | ⟨i, rfl⟩)
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
      have hjc : j < c.m + 1 := by rw [← c.length_vertexList]; exact hj
      have hjp : j < p.m + 1 := by omega
      have h2j : 2 * j < q.m + 1 := by omega
      have hmem : q.vertex ⟨2 * j, h2j⟩ ∈ q.vertices := by
        rw [partialIdeal_vertex_eq]; exact List.getElem_mem _
      have heq : q.vertex ⟨2 * j, h2j⟩ = c.vertexList[j]'hj := by
        rw [p.vertex_insertMediants_two_mul ⟨j, hjp⟩, toPartialIdeal_vertex, IdealSet.vertex_def]
        rfl
      rwa [heq] at hmem
    · have hip : i.1 < p.m := by omega
      have h2i : 2 * i.1 + 1 < q.m + 1 := by omega
      have hmem : q.vertex ⟨2 * i.1 + 1, h2i⟩ ∈ q.vertices := by
        rw [partialIdeal_vertex_eq]; exact List.getElem_mem _
      have heq : q.vertex ⟨2 * i.1 + 1, h2i⟩ =
          ((c.isFareyEdge_vertex i).mediant : FareyVertex) := by
        rw [p.vertex_insertMediants_two_mul_add_one ⟨i.1, hip⟩]
        exact congrArg PosRatPair.toVertex (mediant_congr (p.isFareyEdge_vertex ⟨i.1, hip⟩)
          (c.isFareyEdge_vertex i) (toPartialIdeal_vertex c _) (toPartialIdeal_vertex c _))
      rwa [heq] at hmem

/-- The boundary vertex list of $c \circ 0$ is obtained by inserting all consecutive mediants into
$c$'s boundary vertex list. -/
theorem vertexList_compVec_zero (c : IdealSet) :
    (c.compVec 0).vertexList =
      insertMediantsVertices c.vertexList c.isChain_isFareyEdge_vertexList := by
  have h1 : c.toPartialIdeal.insertMediants.vertices =
      insertMediantsVertices c.vertexList c.isChain_isFareyEdge_vertexList :=
    insertMediants_vertices c.toPartialIdeal
  rw [← h1]
  refine List.SortedLT.eq_of_mem_iff (c.compVec 0).sortedLT_vertexList
    (sortedLT_partialIdeal_vertices c.toPartialIdeal.insertMediants) fun x ↦ ?_
  exact (mem_vertexList_compVec_zero_iff c x).trans (mem_insertMediants_vertices_iff c x).symm

/-- Passing to `PartialIdeal`, zero-vector composition $c \circ 0$ coincides with
`PartialIdeal.insertMediants`. -/
theorem toPartialIdeal_compVec_zero (c : IdealSet) :
    (c.compVec 0).toPartialIdeal = c.toPartialIdeal.insertMediants :=
  PartialIdeal.ext (vertexList_compVec_zero c)

/-- Operadic recurrence for zero-DNA coronas: $c(n+1) = c(n) \circ \{\nu_0\}$
(Remark 10.13). -/
theorem zeroDNACorona_succ_eq_comp (n : ℕ) :
    (Corona.zeroDNACorona (n + 1)).1 = (Corona.zeroDNACorona n).1.comp (fun _ ↦ intIdeal 0) := by
  rw [Corona.zeroDNACorona_succ, compVecCorona_val, IdealSet.compVec_def]
  rfl

/-- Carrier mediant-subdivision step for zero-DNA coronas (Remark 10.13):
$c(n+1)$ is obtained from $c(n)$ by adding all consecutive boundary mediants $c_i + c_{i+1}$. -/
theorem zeroDNACorona_succ_eq_biUnion_mediant (n : ℕ) :
    (Corona.zeroDNACorona (n + 1)).1.carrier =
      (Corona.zeroDNACorona n).1.carrier ∪
        Finset.univ.biUnion fun i : Fin (Corona.zeroDNACorona n).1.m ↦
          {((Corona.zeroDNACorona n).1.isFareyEdge_vertex i).mediant} := by
  rw [Corona.zeroDNACorona_succ, compVecCorona_val]
  exact carrier_compVec_zero (Corona.zeroDNACorona n).1

/-- Boundary vertex list recurrence for zero-DNA coronas (Remark 10.13). -/
theorem vertexList_zeroDNACorona_succ (n : ℕ) :
    (Corona.zeroDNACorona (n + 1)).1.vertexList =
      insertMediantsVertices (Corona.zeroDNACorona n).1.vertexList
        (Corona.zeroDNACorona n).1.isChain_isFareyEdge_vertexList := by
  rw [Corona.zeroDNACorona_succ, compVecCorona_val]
  exact vertexList_compVec_zero (Corona.zeroDNACorona n).1

/-- Partial-ideal identification: $c(n+1)$ is `PartialIdeal.insertMediants` applied to $c(n)$. -/
theorem toPartialIdeal_zeroDNACorona_succ (n : ℕ) :
    (Corona.zeroDNACorona (n + 1)).1.toPartialIdeal =
      (Corona.zeroDNACorona n).1.toPartialIdeal.insertMediants :=
  PartialIdeal.ext (vertexList_zeroDNACorona_succ n)

/-- Even boundary vertices of $c(n+1)$ reproduce the boundary vertices of $c(n)$
(Remark 10.13). -/
theorem vertex_zeroDNACorona_two_mul (n : ℕ) (j : Fin (2 ^ n + 1)) :
    (Corona.zeroDNACorona (n + 1)).1.vertex
        ⟨2 * j.1, by rw [Corona.m_zeroDNACorona, pow_succ']; have := j.2; omega⟩ =
      (Corona.zeroDNACorona n).1.vertex
        ⟨j.1, by rw [Corona.m_zeroDNACorona]; exact j.2⟩ := by
  let c := (Corona.zeroDNACorona n).1
  have hmc : c.m = 2 ^ n := Corona.m_zeroDNACorona n
  have hjp : j.1 < c.toPartialIdeal.m + 1 := by rw [c.m_toPartialIdeal, hmc]; exact j.2
  have hstep := c.toPartialIdeal.vertex_insertMediants_two_mul ⟨j.1, hjp⟩
  have h1 : (Corona.zeroDNACorona (n + 1)).1.vertex
      ⟨2 * j.1, by rw [Corona.m_zeroDNACorona, pow_succ']; have := j.2; omega⟩ =
      c.toPartialIdeal.insertMediants.vertex
        ⟨2 * j.1, by rw [c.toPartialIdeal.m_insertMediants, c.m_toPartialIdeal, hmc]; omega⟩ := by
    rw [IdealSet.vertex_def, partialIdeal_vertex_eq]
    have hinv : c.toPartialIdeal.insertMediants.vertices =
        (Corona.zeroDNACorona (n + 1)).1.vertexList :=
      (vertexList_zeroDNACorona_succ n).symm
    exact Option.some.inj (by
      rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hinv])
  exact h1.trans (hstep.trans (toPartialIdeal_vertex c ⟨j.1, hjp⟩))

/-- Odd boundary vertices of $c(n+1)$ are the mediants of consecutive boundary vertices of $c(n)$
(Remark 10.13). -/
theorem vertex_zeroDNACorona_two_mul_add_one (n : ℕ) (j : Fin (2 ^ n)) :
    (Corona.zeroDNACorona (n + 1)).1.vertex
        ⟨2 * j.1 + 1, by rw [Corona.m_zeroDNACorona, pow_succ']; have := j.2; omega⟩ =
      (((Corona.zeroDNACorona n).1.isFareyEdge_vertex
        ⟨j.1, by rw [Corona.m_zeroDNACorona]; exact j.2⟩).mediant : FareyVertex) := by
  let c := (Corona.zeroDNACorona n).1
  have hmc : c.m = 2 ^ n := Corona.m_zeroDNACorona n
  have hjp : j.1 < c.toPartialIdeal.m := by rw [c.m_toPartialIdeal, hmc]; exact j.2
  have hstep := c.toPartialIdeal.vertex_insertMediants_two_mul_add_one ⟨j.1, hjp⟩
  have h1 : (Corona.zeroDNACorona (n + 1)).1.vertex
      ⟨2 * j.1 + 1, by rw [Corona.m_zeroDNACorona, pow_succ']; have := j.2; omega⟩ =
      c.toPartialIdeal.insertMediants.vertex
        ⟨2 * j.1 + 1,
          by rw [c.toPartialIdeal.m_insertMediants, c.m_toPartialIdeal, hmc]; omega⟩ := by
    rw [IdealSet.vertex_def, partialIdeal_vertex_eq]
    have hinv : c.toPartialIdeal.insertMediants.vertices =
        (Corona.zeroDNACorona (n + 1)).1.vertexList :=
      (vertexList_zeroDNACorona_succ n).symm
    exact Option.some.inj (by
      rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, hinv])
  refine h1.trans (hstep.trans (congrArg PosRatPair.toVertex ?_))
  exact mediant_congr (c.toPartialIdeal.isFareyEdge_vertex ⟨j.1, hjp⟩)
    (c.isFareyEdge_vertex ⟨j.1, by rw [hmc]; exact j.2⟩)
    (toPartialIdeal_vertex c _) (toPartialIdeal_vertex c _)

/-! ### Part 2: Indexed Vertices `zeroDNAVertex` and Quadratic Discrepancy `S_n` -/

/-- The $i$-th boundary vertex $c(n)_i \in \mathcal{G}_0$ of the zero-DNA height-$n$ corona $c(n)$
(defaulting to $\underline{0}$ for $i > 2^n$). -/
@[expose] noncomputable def zeroDNAVertex (n i : ℕ) : FareyVertex :=
  if hi : i < (Corona.zeroDNACorona n).1.m + 1 then
    (Corona.zeroDNACorona n).1.vertex ⟨i, hi⟩
  else FareyVertex.zero

lemma zeroDNAVertex_def (n i : ℕ) :
    zeroDNAVertex n i =
      if hi : i < (Corona.zeroDNACorona n).1.m + 1 then
        (Corona.zeroDNACorona n).1.vertex ⟨i, hi⟩
      else FareyVertex.zero := rfl

lemma zeroDNAVertex_eq {n i : ℕ} (hi : i < 2 ^ n + 1) :
    zeroDNAVertex n i =
      (Corona.zeroDNACorona n).1.vertex ⟨i, by rw [Corona.m_zeroDNACorona]; exact hi⟩ := by
  rw [zeroDNAVertex_def]
  split_ifs with h
  · rfl
  · exact False.elim (h (by rw [Corona.m_zeroDNACorona]; exact hi))

@[simp] theorem zeroDNAVertex_zero (n : ℕ) : zeroDNAVertex n 0 = FareyVertex.zero := by
  rw [zeroDNAVertex_eq (Nat.succ_pos _)]
  exact (Corona.zeroDNACorona n).1.vertex_zero

@[simp] theorem zeroDNAVertex_pow (n : ℕ) : zeroDNAVertex n (2 ^ n) = FareyVertex.infty := by
  rw [zeroDNAVertex_eq (Nat.lt_succ_self _)]
  have hlast :
      (⟨2 ^ n, by rw [Corona.m_zeroDNACorona]; exact Nat.lt_succ_self _⟩ :
        Fin ((Corona.zeroDNACorona n).1.m + 1)) =
      Fin.last (Corona.zeroDNACorona n).1.m :=
    Fin.ext (Corona.m_zeroDNACorona n).symm
  rw [hlast]
  exact (Corona.zeroDNACorona n).1.vertex_last

theorem zeroDNAVertex_two_mul (n : ℕ) {j : ℕ} (hj : j < 2 ^ n + 1) :
    zeroDNAVertex (n + 1) (2 * j) = zeroDNAVertex n j := by
  rw [zeroDNAVertex_eq (by rw [pow_succ']; omega), zeroDNAVertex_eq hj]
  exact vertex_zeroDNACorona_two_mul n ⟨j, hj⟩

theorem zeroDNAVertex_two_mul_add_one (n : ℕ) {j : ℕ} (hj : j < 2 ^ n) :
    zeroDNAVertex (n + 1) (2 * j + 1) =
      (((Corona.zeroDNACorona n).1.isFareyEdge_vertex
        ⟨j, by rw [Corona.m_zeroDNACorona]; exact hj⟩).mediant : FareyVertex) := by
  rw [zeroDNAVertex_eq (by rw [pow_succ']; omega)]
  exact vertex_zeroDNACorona_two_mul_add_one n ⟨j, hj⟩

private lemma zeroDNAVertex_two_mul_add_one_xy (n : ℕ) {j : ℕ} (hj : j < 2 ^ n) :
    (zeroDNAVertex (n + 1) (2 * j + 1)).x =
        (zeroDNAVertex n j).x + (zeroDNAVertex n (j + 1)).x ∧
      (zeroDNAVertex (n + 1) (2 * j + 1)).y =
        (zeroDNAVertex n j).y + (zeroDNAVertex n (j + 1)).y := by
  rw [zeroDNAVertex_two_mul_add_one n hj, zeroDNAVertex_eq (by omega), zeroDNAVertex_eq (by omega)]
  constructor
  · simp [PosRatPair.toVertex_x, IsFareyEdge.mediant_x]
  · simp [PosRatPair.toVertex_y, IsFareyEdge.mediant_y]

/-- Exact formula for the first positive boundary vertex of $c(n)$: $c(n)_1 = (n, 1)$ for all
$n \in \mathbb{N}$ (so $c(0)_1 = \underline{\infty} = (0, 1)$ and $c(n)_1 = (n, 1) \in c(n)$ for
$n \ge 1$). -/
theorem zeroDNAVertex_one (n : ℕ) :
    zeroDNAVertex n 1 = ⟨n, 1, Nat.coprime_one_right n⟩ := by
  induction n with
  | zero =>
    have h1 : zeroDNAVertex 0 1 = FareyVertex.infty := by
      simpa using zeroDNAVertex_pow 0
    rw [h1]; rfl
  | succ n ih =>
    have hxy := zeroDNAVertex_two_mul_add_one_xy n (j := 0) (Nat.two_pow_pos n)
    simp only [mul_zero, zero_add] at hxy
    rw [zeroDNAVertex_zero, ih] at hxy
    ext
    · rw [hxy.1, FareyVertex.zero_x]; dsimp; omega
    · rw [hxy.2, FareyVertex.zero_y]; rfl

/-- For $1 \le i \le 2^n - 1$, `zeroDNAVertex n i` is the $(i-1)$-th element of the strictly
increasing sorted list of $c(n)$ (Remark 10.13). -/
theorem zeroDNAVertex_succ_eq_sortedList (n : ℕ) (k : Fin (2 ^ n - 1)) :
    zeroDNAVertex n (k.1 + 1) =
      (((Corona.zeroDNACorona n).1.sortedList[k.1]'(by
        rw [IdealSet.length_sortedList, Corona.card_zeroDNACorona]; exact k.2) :
        PosRatPair) : FareyVertex) := by
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  rw [zeroDNAVertex_eq (by have := k.2; omega), IdealSet.vertex_def]
  have hk_len : k.1 < (Corona.zeroDNACorona n).1.sortedList.length := by
    rw [IdealSet.length_sortedList, Corona.card_zeroDNACorona]; exact k.2
  have hlen : k.1 < ((Corona.zeroDNACorona n).1.sortedList.map PosRatPair.toVertex).length := by
    rw [List.length_map]; exact hk_len
  exact Option.some.inj (by
    rw [← List.getElem?_eq_getElem, IdealSet.vertexList_def, List.getElem?_cons_succ,
      List.getElem?_append_left hlen, List.getElem?_map, List.getElem?_eq_getElem hk_len,
      Option.map_some])

/-- Quadratic discrepancy $S_n = \sum_{i=1}^{2^n-1} |i / 2^n - H(c(n)_i)|^2$ of the zero-DNA
height-$n$ corona $c(n)$ (Remark 10.13, (10.14)). -/
@[expose] noncomputable def zeroDNADiscrepancy (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ n),
    |((i : ℝ) / (2 ^ n : ℝ)) - potentialH (zeroDNAVertex n i)| ^ 2

lemma zeroDNADiscrepancy_def (n : ℕ) :
    zeroDNADiscrepancy n =
      ∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ n),
        |((i : ℝ) / (2 ^ n : ℝ)) - potentialH (zeroDNAVertex n i)| ^ 2 := rfl

/-- Coordinate form of (10.14):
$S_n = \sum_{i=1}^{2^n-1} |i / 2^n - y_i / (x_i + y_i)|^2$. -/
theorem zeroDNADiscrepancy_eq_sum_coords (n : ℕ) :
    zeroDNADiscrepancy n =
      ∑ i ∈ Finset.Ico (1 : ℕ) (2 ^ n),
        |((i : ℝ) / (2 ^ n : ℝ)) -
          ((zeroDNAVertex n i).y : ℝ) /
            (((zeroDNAVertex n i).x : ℝ) + ((zeroDNAVertex n i).y : ℝ))| ^ 2 :=
  Finset.sum_congr rfl fun i _ ↦ by rw [potentialH_eq_div]

/-- Equality $S_n = \delta_2(c(n))$ connecting (10.14) to (10.7). -/
theorem zeroDNADiscrepancy_eq_deltaP_two (n : ℕ) :
    zeroDNADiscrepancy n = deltaP 2 (Corona.zeroDNACorona n).1 := by
  rw [zeroDNADiscrepancy_def, deltaP_eq_sum_Icc 2 (Corona.zeroDNACorona n).1]
  have hm : (Corona.zeroDNACorona n).1.m = 2 ^ n := Corona.m_zeroDNACorona n
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hIco : Finset.Icc 1 ((Corona.zeroDNACorona n).1.m - 1) = Finset.Ico 1 (2 ^ n) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_Ico, hm]; omega
  rw [hIco]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hilt : i < 2 ^ n := (Finset.mem_Ico.mp hi).2
  have hv : (Corona.zeroDNACorona n).1.vertexList.getD i FareyVertex.zero =
      zeroDNAVertex n i := by
    have hlt_vl : i < (Corona.zeroDNACorona n).1.vertexList.length := by
      rw [IdealSet.length_vertexList, hm]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_vl, Option.getD_some,
      zeroDNAVertex_eq (by omega), IdealSet.vertex_def]
  rw [hm, hv, Real.rpow_two]; norm_cast

/-- Even-index embedding identity (Remark 10.13, `fib.tex:3736`):
$S_n$ appears in all the even places of $S_{n+1}$, leaving the sum over all odd indices
$2j + 1$ ($0 \le j < 2^n$). -/
theorem zeroDNADiscrepancy_succ_eq_add_odd (n : ℕ) :
    zeroDNADiscrepancy (n + 1) = zeroDNADiscrepancy n +
      ∑ j ∈ Finset.range (2 ^ n),
        |((2 * (j : ℝ) + 1) / (2 ^ (n + 1) : ℝ)) -
          potentialH (zeroDNAVertex (n + 1) (2 * j + 1))| ^ 2 := by
  let ev : Finset ℕ := (Finset.Ico 1 (2 ^ n)).image (fun j ↦ 2 * j)
  let od : Finset ℕ := (Finset.range (2 ^ n)).image (fun j ↦ 2 * j + 1)
  have hdisj : Disjoint ev od := by
    rw [Finset.disjoint_left]
    intro x hx hy
    rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨b, _, hab⟩
    omega
  have hunion : Finset.Ico 1 (2 ^ (n + 1)) = ev ∪ od := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_union, ev, od, Finset.mem_image, Finset.mem_range]
    rw [pow_succ']
    constructor
    · rintro ⟨hx1, hx2⟩
      rcases Nat.even_or_odd' x with ⟨j, rfl | rfl⟩
      · exact .inl ⟨j, ⟨by omega, by omega⟩, rfl⟩
      · exact .inr ⟨j, by omega, rfl⟩
    · rintro (⟨j, ⟨hj1, hj2⟩, rfl⟩ | ⟨j, hj, rfl⟩) <;> omega
  rw [zeroDNADiscrepancy_def, hunion, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h ↦ by omega), Finset.sum_image (fun a _ b _ h ↦ by omega)]
  congr 1
  · rw [zeroDNADiscrepancy_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjlt : j < 2 ^ n := (Finset.mem_Ico.mp hj).2
    have hratio : ((2 * j : ℕ) : ℝ) / (2 ^ (n + 1) : ℝ) = (j : ℝ) / (2 ^ n : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, pow_succ', mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    rw [hratio, zeroDNAVertex_two_mul n (by omega)]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]

/-- `Fin`-indexed version of `zeroDNADiscrepancy_succ_eq_add_odd` directly referencing
`IdealSet.vertex` of `Corona.zeroDNACorona (n + 1)`. -/
theorem zeroDNADiscrepancy_succ_eq_add_odd_fin (n : ℕ) :
    zeroDNADiscrepancy (n + 1) = zeroDNADiscrepancy n +
      ∑ j : Fin (2 ^ n),
        |((2 * (j.1 : ℝ) + 1) / (2 ^ (n + 1) : ℝ)) -
          potentialH ((Corona.zeroDNACorona (n + 1)).1.vertex
            ⟨2 * j.1 + 1, by rw [Corona.m_zeroDNACorona, pow_succ']; have := j.2; omega⟩)| ^ 2 := by
  rw [zeroDNADiscrepancy_succ_eq_add_odd n]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zeroDNAVertex_eq (by rw [pow_succ']; have := j.2; omega)]

/-! ### Part 3: Exact Evaluations $S_0, S_1, S_2, S_3$, Strict Monotonicity, and Non-Convergence -/

/-- Base evaluation $S_0 = 0$. -/
@[simp] theorem zeroDNADiscrepancy_zero : zeroDNADiscrepancy 0 = 0 := by
  rw [zeroDNADiscrepancy_def]
  simp

private lemma zeroDNAVertex_one_one :
    (zeroDNAVertex 1 1).x = 1 ∧ (zeroDNAVertex 1 1).y = 1 := by
  rw [zeroDNAVertex_one 1]; exact ⟨rfl, rfl⟩

private lemma zeroDNAVertex_two_vals :
    ((zeroDNAVertex 2 1).x = 2 ∧ (zeroDNAVertex 2 1).y = 1) ∧
    ((zeroDNAVertex 2 2).x = 1 ∧ (zeroDNAVertex 2 2).y = 1) ∧
    ((zeroDNAVertex 2 3).x = 1 ∧ (zeroDNAVertex 2 3).y = 2) := by
  have h1 : (zeroDNAVertex 2 1).x = 2 ∧ (zeroDNAVertex 2 1).y = 1 := by
    rw [zeroDNAVertex_one 2]; exact ⟨rfl, rfl⟩
  have h2 : (zeroDNAVertex 2 2).x = 1 ∧ (zeroDNAVertex 2 2).y = 1 := by
    rw [show (2 : ℕ) = 2 * 1 by rfl, zeroDNAVertex_two_mul 1 (by decide)]
    exact zeroDNAVertex_one_one
  have h3 := zeroDNAVertex_two_mul_add_one_xy 1 (j := 1) (by decide)
  have hpow1 : zeroDNAVertex 1 (1 + 1) = FareyVertex.infty := zeroDNAVertex_pow 1
  rw [hpow1] at h3
  exact ⟨h1, h2, by rw [h3.1, zeroDNAVertex_one_one.1, FareyVertex.infty_x],
    by rw [h3.2, zeroDNAVertex_one_one.2, FareyVertex.infty_y]⟩

private lemma zeroDNAVertex_three_odd_vals :
    ((zeroDNAVertex 3 1).x = 3 ∧ (zeroDNAVertex 3 1).y = 1) ∧
    ((zeroDNAVertex 3 3).x = 3 ∧ (zeroDNAVertex 3 3).y = 2) ∧
    ((zeroDNAVertex 3 5).x = 2 ∧ (zeroDNAVertex 3 5).y = 3) ∧
    ((zeroDNAVertex 3 7).x = 1 ∧ (zeroDNAVertex 3 7).y = 3) := by
  obtain ⟨⟨hx21, hy21⟩, ⟨hx22, hy22⟩, ⟨hx23, hy23⟩⟩ := zeroDNAVertex_two_vals
  have h1 : (zeroDNAVertex 3 1).x = 3 ∧ (zeroDNAVertex 3 1).y = 1 := by
    rw [zeroDNAVertex_one 3]; exact ⟨rfl, rfl⟩
  have h3 := zeroDNAVertex_two_mul_add_one_xy 2 (j := 1) (by decide)
  have h5 := zeroDNAVertex_two_mul_add_one_xy 2 (j := 2) (by decide)
  have h7 := zeroDNAVertex_two_mul_add_one_xy 2 (j := 3) (by decide)
  have hpow2 : zeroDNAVertex 2 (3 + 1) = FareyVertex.infty := zeroDNAVertex_pow 2
  rw [hpow2] at h7
  exact ⟨h1,
    ⟨by rw [h3.1, hx21, hx22], by rw [h3.2, hy21, hy22]⟩,
    ⟨by rw [h5.1, hx22, hx23], by rw [h5.2, hy22, hy23]⟩,
    ⟨by rw [h7.1, hx23, FareyVertex.infty_x], by rw [h7.2, hy23, FareyVertex.infty_y]⟩⟩

/-- Exact evaluation $S_1 = 0$ (Remark 10.13). -/
@[simp] theorem zeroDNADiscrepancy_one : zeroDNADiscrepancy 1 = 0 := by
  rw [zeroDNADiscrepancy_succ_eq_add_odd 0, zeroDNADiscrepancy_zero, zero_add]
  simp only [pow_zero, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, zero_add,
    pow_one, potentialH_eq_div, zeroDNAVertex_one_one.1, zeroDNAVertex_one_one.2]
  norm_num

/-- Exact evaluation $S_2 = 2/144 = 1/72$ (Remark 10.13). -/
theorem zeroDNADiscrepancy_two : zeroDNADiscrepancy 2 = 1 / 72 := by
  obtain ⟨⟨hx21, hy21⟩, _, ⟨hx23, hy23⟩⟩ := zeroDNAVertex_two_vals
  rw [zeroDNADiscrepancy_succ_eq_add_odd 1, zeroDNADiscrepancy_one, zero_add]
  rw [show (2 ^ 1 : ℕ) = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [potentialH_eq_div, hx21, hy21, hx23, hy23]
  norm_num

/-- Exact evaluation $S_3 = 668/14400 = 167/3600$ (Remark 10.13). -/
theorem zeroDNADiscrepancy_three : zeroDNADiscrepancy 3 = 167 / 3600 := by
  obtain ⟨⟨hx31, hy31⟩, ⟨hx33, hy33⟩, ⟨hx35, hy35⟩, ⟨hx37, hy37⟩⟩ := zeroDNAVertex_three_odd_vals
  rw [zeroDNADiscrepancy_succ_eq_add_odd 2, zeroDNADiscrepancy_two]
  rw [show (2 ^ 2 : ℕ) = 4 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [potentialH_eq_div, hx31, hy31, hx33, hy33, hx35, hy35, hx37, hy37]
  norm_num

/-- Strict initial chain $S_1 = 0 < S_2 = 2/144 < S_3 = 668/14400$ (Remark 10.13). -/
theorem zeroDNADiscrepancy_chain_lt :
    zeroDNADiscrepancy 1 < zeroDNADiscrepancy 2 ∧
      zeroDNADiscrepancy 2 < zeroDNADiscrepancy 3 := by
  rw [zeroDNADiscrepancy_one, zeroDNADiscrepancy_two, zeroDNADiscrepancy_three]
  norm_num

/-- Monotone step $S_n \le S_{n+1}$ for all $n \in \mathbb{N}$ (Remark 10.13). -/
theorem zeroDNADiscrepancy_le_succ (n : ℕ) :
    zeroDNADiscrepancy n ≤ zeroDNADiscrepancy (n + 1) := by
  rw [zeroDNADiscrepancy_succ_eq_add_odd n]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Non-decreasing monotonicity of $n \mapsto S_n$ on $\mathbb{N}$ (Remark 10.13). -/
theorem monotone_zeroDNADiscrepancy : Monotone zeroDNADiscrepancy :=
  monotone_nat_of_le_succ zeroDNADiscrepancy_le_succ

private lemma add_two_lt_two_pow_succ {n : ℕ} (hn : 1 ≤ n) : n + 2 < 2 ^ (n + 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
    · norm_num
    · have hk1 := ih hk
      rw [pow_succ']
      omega

/-- Strict step $S_n < S_{n+1}$ for every $n \ge 1$ (Remark 10.13): the $j = 0$ odd term
contributes $|1 / 2^{n+1} - 1 / (n + 2)|^2 > 0$. -/
theorem zeroDNADiscrepancy_lt_succ {n : ℕ} (hn : 1 ≤ n) :
    zeroDNADiscrepancy n < zeroDNADiscrepancy (n + 1) := by
  rw [zeroDNADiscrepancy_succ_eq_add_odd n]
  refine lt_add_of_pos_right _ ?_
  have h0_mem : 0 ∈ Finset.range (2 ^ n) := Finset.mem_range.mpr (Nat.two_pow_pos n)
  have hle :
      |((2 * ((0 : ℕ) : ℝ) + 1) / (2 ^ (n + 1) : ℝ)) -
          potentialH (zeroDNAVertex (n + 1) 1)| ^ 2 ≤
        ∑ j ∈ Finset.range (2 ^ n),
          |((2 * (j : ℝ) + 1) / (2 ^ (n + 1) : ℝ)) -
            potentialH (zeroDNAVertex (n + 1) (2 * j + 1))| ^ 2 := by
    simpa using Finset.single_le_sum
      (f := fun j : ℕ ↦
        |((2 * (j : ℝ) + 1) / (2 ^ (n + 1) : ℝ)) -
          potentialH (zeroDNAVertex (n + 1) (2 * j + 1))| ^ 2)
      (fun _ _ ↦ sq_nonneg _) h0_mem
  refine lt_of_lt_of_le ?_ hle
  rw [Nat.cast_zero, mul_zero, zero_add, zeroDNAVertex_one (n + 1),
    potentialH_eq_div]
  dsimp only
  rw [Nat.cast_one]
  have hlt : ((n + 2 : ℕ) : ℝ) < (2 ^ (n + 1) : ℝ) := by
    exact_mod_cast add_two_lt_two_pow_succ hn
  have hpos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  have hdiv_lt : (1 : ℝ) / (2 ^ (n + 1) : ℝ) < (1 : ℝ) / ((n + 2 : ℕ) : ℝ) :=
    one_div_lt_one_div_of_lt hpos hlt
  have hne : (1 : ℝ) / (2 ^ (n + 1) : ℝ) - (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) ≠ 0 := by
    have hcast : (((n + 1 : ℕ) : ℝ) + 1) = ((n + 2 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    exact sub_ne_zero.mpr hdiv_lt.ne
  exact sq_pos_of_pos (abs_pos.mpr hne)

/-- Strict monotonicity of $S_n$ for $n \ge 1$ (Remark 10.13):
$S_1 < S_2 < S_3 < \cdots$. -/
theorem strictMonoOn_zeroDNADiscrepancy :
    StrictMonoOn zeroDNADiscrepancy {n : ℕ | 1 ≤ n} := by
  intro a ha b _ hab
  exact (zeroDNADiscrepancy_lt_succ ha).trans_le (monotone_zeroDNADiscrepancy (by omega))

/-- Uniform positive lower bound $S_n \ge 1/72$ for all $n \ge 2$ (Remark 10.13). -/
theorem one_div_72_le_zeroDNADiscrepancy {n : ℕ} (hn : 2 ≤ n) :
    (1 / 72 : ℝ) ≤ zeroDNADiscrepancy n := by
  rw [← zeroDNADiscrepancy_two]
  exact monotone_zeroDNADiscrepancy hn

/-- Non-convergence to $0$ (Remark 10.13): pure mediant subdivision with identically zero
d.n.a. fails to equidistribute, contrasting with Franel's criterion (10.8). -/
theorem not_tendsto_zeroDNADiscrepancy_zero :
    ¬ Filter.Tendsto zeroDNADiscrepancy Filter.atTop (nhds 0) := by
  intro h
  have hle : (1 / 72 : ℝ) ≤ 0 :=
    ge_of_tendsto h
      (Filter.eventually_atTop.mpr ⟨2, fun _ hn ↦ one_div_72_le_zeroDNADiscrepancy hn⟩)
  norm_num at hle

/-- Equivalent statement in terms of $\delta_2$: $\delta_2(c(n)) \not\to 0$ as $n \to \infty$
(Remark 10.13, (10.14)). -/
theorem not_tendsto_deltaP_two_zeroDNACorona_zero :
    ¬ Filter.Tendsto (fun n ↦ deltaP 2 (Corona.zeroDNACorona n).1) Filter.atTop (nhds 0) := by
  simpa only [← zeroDNADiscrepancy_eq_deltaP_two] using not_tendsto_zeroDNADiscrepancy_zero

end Papers.arxiv_2105_14537

end
