module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Klobusicky, "Markov models of
   coarsening in two-dimensional foams with edge rupture", arXiv:2101.00966 (v2),
   https://arxiv.org/abs/2101.00966, DOI: https://doi.org/10.1007/s00332-021-09696-3. Original
   paper copyright (c) 2020 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_00966.SimpleFoam

import Mathlib.Basic.Countable.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-!
# Combinatorial Foams, Facial Left Loops, and Rupturability (`arXiv:2101.00966v2`, §2.1–2.2)

Formalizes Definitions 2–6 and Lemma 1 of `arXiv:2101.00966v2`:

1. **Left turns, left paths, and left loops (Definition 2)**: `IsLeftTurn`, `IsLeftPath`,
   `IsLeftLoop`, and the bijection between facial orbits of `M.facePerm` (`FaceId`) and cyclic
   left loops (`leftLoopOfDart`, `isLeftLoop_leftLoopOfDart`), together with the connectivity
   bridge `connected_deleteEdges_of_not_sameFace`.
2. **Combinatorial foams `CombinatorialFoam` (Definition 3, $\mathcal{C}(S)$)**: finite connected
   cubic planar maps `(G, M, outer)` realizable by a simple foam embedding, together with
   `Countable CombinatorialFoam`, boundary characterization (`isBoundaryVertex`, `isBoundaryEdge`),
   and face length lower bound `3 ≤ faceSize`.
3. **Edge and vertex neighbors (Definition 4) and Lemma 1**: `edgeNeighbors`, `vertexNeighbors`,
   `allNeighbors`, cubic rotation lemmas (`rot_ne_self_of_cubic`, `rot_orbit_of_cubic`,
   `rot_sq_eq_inv_of_cubic`, `u1OfDart`, `u2OfDart`, `v1OfDart`, `v2OfDart`), and the sharp bound
   `card ≤ 4` with `(2, 2)` decomposition when equal to `4`.
4. **Repaired Definitions 5 and 6**: `IsTypicalEdge` (requiring four distinct neighbors for
   interior edges and disjoint edge/vertex neighbors for boundary edges) and `IsRupturable`
   (adding non-adjacency of merged neighbors, distinct added edges, and outer-cycle length bounds
   to guarantee closure in `CombinatorialFoam`).

## Source correspondence

- `manuscript.tex:421-492` (Section 2.1, Definition 2, Definition 3): `IsLeftTurn`, `IsLeftPath`,
  `IsLeftLoop`, `CombinatorialFoam`.
- `manuscript.tex:542-615` (Section 2.2, Definition 4, Lemma 1, Definitions 5–6):
  `edgeNeighbors`, `vertexNeighbors`, `lemma_one_neighbors`, `IsTypicalEdge`, `IsRupturable`.

## Formalization notes

- Lemma 1 (`manuscript.tex:560`) prints "two will be vertex neighbors, and two will be vertex
  neighbors"; formalized as two edge neighbors and two vertex neighbors (`lemma_one_neighbors`).
- Definition 5 (`manuscript.tex:581`) prints "four edge neighbors" for typical interior edges;
  repaired to four distinct neighbors (`IsTypicalInteriorEdge`).
- Definition 5(a) (`manuscript.tex:585-587`) omits disjointness of the edge and vertex neighbors;
  repaired via `Disjoint` (`IsTypicalBoundaryEdge`).
- Definition 6 (`manuscript.tex:610-615`) omits non-adjacency of smoothed neighbors, distinctness
  of the two added edges, and outer-cycle length bounds; repaired in `IsRupturable`.
-/

public section

namespace Papers.arxiv_2101_00966

open Complex Function Set SimpleGraph TauCeti

/-! ### 1. Left Turns, Left Paths, Left Loops, and Planar Faces -/

section LeftLoops

variable {V : Type*} {G : SimpleGraph V}

/-- A **left turn** `(u, v, w)` in `(G, M)` (`manuscript.tex:426-428`): consecutive edges
`u — v — w` with `M.facePerm` mapping dart `(u, v)` to `(v, w)`. -/
def IsLeftTurn (M : PlanarMap G) (u v w : V) : Prop :=
  ∃ (h1 : G.Adj u v) (h2 : G.Adj v w), M.facePerm ⟨(u, v), h1⟩ = ⟨(v, w), h2⟩

/-- Explicit unfolding of `IsLeftTurn`. -/
theorem isLeftTurn_def (M : PlanarMap G) (u v w : V) :
    IsLeftTurn M u v w ↔
      ∃ (h1 : G.Adj u v) (h2 : G.Adj v w), M.facePerm ⟨(u, v), h1⟩ = ⟨(v, w), h2⟩ :=
  Iff.rfl

theorem IsLeftTurn.adj₁ {M : PlanarMap G} {u v w : V} (h : IsLeftTurn M u v w) : G.Adj u v :=
  h.1

theorem IsLeftTurn.adj₂ {M : PlanarMap G} {u v w : V} (h : IsLeftTurn M u v w) : G.Adj v w :=
  h.2.1

theorem IsLeftTurn.unique_next {M : PlanarMap G} {u v w₁ w₂ : V}
    (h1 : IsLeftTurn M u v w₁) (h2 : IsLeftTurn M u v w₂) : w₁ = w₂ := by
  rcases h1 with ⟨huv1, hvw1, heq1⟩
  rcases h2 with ⟨_, hvw2, heq2⟩
  exact congrArg (fun d : G.Dart ↦ d.snd) (heq1.symm.trans heq2)

/-- A **left path** in `(G, M)` (`manuscript.tex:422-427`): a vertex list `σ = (v₁, ..., vₙ)` of
length `≥ 2` with adjacent consecutive vertices and every length-3 subpath a left turn. -/
def IsLeftPath (M : PlanarMap G) (σ : List V) : Prop :=
  2 ≤ σ.length ∧
  (∀ i : ℕ, (hi : i + 1 < σ.length) → G.Adj (σ[i]'(by omega)) (σ[i + 1]'hi)) ∧
  (∀ i : ℕ, (hi : i + 2 < σ.length) →
    IsLeftTurn M (σ[i]'(by omega)) (σ[i + 1]'(by omega)) (σ[i + 2]'hi))

/-- Explicit unfolding of `IsLeftPath`. -/
theorem isLeftPath_def (M : PlanarMap G) (σ : List V) :
    IsLeftPath M σ ↔
      2 ≤ σ.length ∧
      (∀ i : ℕ, (hi : i + 1 < σ.length) → G.Adj (σ[i]'(by omega)) (σ[i + 1]'hi)) ∧
      (∀ i : ℕ, (hi : i + 2 < σ.length) →
        IsLeftTurn M (σ[i]'(by omega)) (σ[i + 1]'(by omega)) (σ[i + 2]'hi)) :=
  Iff.rfl

/-- A **left loop** `(v₁, ..., vₙ, vₙ₊₁)` in `(G, M)` (`arXiv:2101.00966v2`, Definition 2):
a left path with (i) `v₁ = vₙ₊₁`, (ii) distinct cyclic left turns, and (iii) `(vₙ, v₁, v₂)` a
left turn. -/
def IsLeftLoop (M : PlanarMap G) (L : List V) : Prop :=
  IsLeftPath M L ∧
  ∃ (hlen : 3 ≤ L.length),
    (∀ hne : L ≠ [], L[0]'(by omega) = L.getLast hne) ∧
    (List.ofFn fun i : Fin (L.length - 1) ↦
      (L[i.1]'(by omega),
       L[(i.1 + 1) % (L.length - 1)]'(Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)),
       L[(i.1 + 2) % (L.length - 1)]'(Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)))).Nodup ∧
    IsLeftTurn M (L[L.length - 2]'(by omega)) (L[0]'(by omega)) (L[1]'(by omega))

/-- Explicit unfolding of `IsLeftLoop`. -/
theorem isLeftLoop_def (M : PlanarMap G) (L : List V) :
    IsLeftLoop M L ↔
      IsLeftPath M L ∧
      ∃ (hlen : 3 ≤ L.length),
        (∀ hne : L ≠ [], L[0]'(by omega) = L.getLast hne) ∧
        (List.ofFn fun i : Fin (L.length - 1) ↦
          (L[i.1]'(by omega),
           L[(i.1 + 1) % (L.length - 1)]'
             (Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)),
           L[(i.1 + 2) % (L.length - 1)]'
             (Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)))).Nodup ∧
        IsLeftTurn M (L[L.length - 2]'(by omega)) (L[0]'(by omega)) (L[1]'(by omega)) :=
  Iff.rfl

/-- Equivalence classes of `M.SameFace` darts represent faces of `M`. -/
abbrev FaceId (M : PlanarMap G) : Type _ := Quotient (Equiv.Perm.SameCycle.setoid M.facePerm)

/-- Number of darts (sides) in face `f : FaceId M`. -/
noncomputable def faceSize [Finite V] (M : PlanarMap G) (f : FaceId M) : ℕ :=
  have _ : Finite G.Dart := M.finite_dart
  Nat.card {d : G.Dart // Quotient.mk _ d = f}

/-- Explicit unfolding of `faceSize`. -/
theorem faceSize_def [Finite V] (M : PlanarMap G) (f : FaceId M) :
    faceSize M f =
      have _ : Finite G.Dart := M.finite_dart
      Nat.card {d : G.Dart // Quotient.mk _ d = f} := by
  rfl

theorem faceSize_pos [Finite V] (M : PlanarMap G) (f : FaceId M) : 0 < faceSize M f := by
  have _ : Finite G.Dart := M.finite_dart
  induction f using Quotient.inductionOn with | _ d =>
  change 0 < Nat.card {d' : G.Dart // Quotient.mk _ d' = Quotient.mk _ d}
  exact Nat.card_pos_iff.mpr ⟨⟨d, rfl⟩, inferInstance⟩

theorem faceSize_eq_card_sameFace [Finite V] (M : PlanarMap G) (d : G.Dart)
    [Fintype G.Dart] [DecidablePred fun d' ↦ M.SameFace d d'] :
    faceSize M (Quotient.mk _ d) =
      (Finset.univ.filter fun d' : G.Dart ↦ M.SameFace d d').card := by
  have _ : Finite G.Dart := M.finite_dart
  rw [faceSize]
  have heq :
      Nat.card {d' : G.Dart //
          Quotient.mk _ d' = Quotient.mk (Equiv.Perm.SameCycle.setoid M.facePerm) d} =
        Nat.card {d' : G.Dart // M.SameFace d d'} :=
    Nat.card_congr
      (Equiv.subtypeEquivRight fun d' ↦
        ⟨fun h ↦ (Quotient.exact h).symm, fun h ↦ Quotient.sound h.symm⟩)
  rw [heq, Nat.card_eq_fintype_card, Fintype.card_subtype]

private lemma pow_lt_injOn_of_faceSize [Finite V] (M : PlanarMap G) (d : G.Dart) :
    let n := faceSize M (Quotient.mk _ d)
    ∀ j k : ℕ, j < n → k < n → (M.facePerm ^ j) d = (M.facePerm ^ k) d → j = k := by
  have _ : Finite G.Dart := M.finite_dart
  have _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  classical
  intro n j k hj hk heq
  by_contra hne
  wlog hjk : j < k generalizing j k
  · exact this k j hk hj heq.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hjk) (Ne.symm hne))
  let p := k - j
  have hp_pos : 0 < p := by omega
  have hfix : (M.facePerm ^ p) d = d := by
    apply (M.facePerm ^ j).injective
    rw [← Equiv.Perm.mul_apply, ← pow_add, show j + p = k by omega, heq]
  have hpow_period : ∀ t : ℕ, (M.facePerm ^ t) d = (M.facePerm ^ (t % p)) d := by
    intro t
    have hdiv : (M.facePerm ^ (p * (t / p))) d = d := by
      induction (t / p) with
      | zero => simp
      | succ q ih =>
        rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, hfix, ih]
    calc (M.facePerm ^ t) d
        = (M.facePerm ^ (t % p + p * (t / p))) d := by rw [Nat.mod_add_div t p]
      _ = (M.facePerm ^ (t % p)) ((M.facePerm ^ (p * (t / p))) d) := by
          rw [pow_add, Equiv.Perm.mul_apply]
      _ = (M.facePerm ^ (t % p)) d := by rw [hdiv]
  let S := Finset.univ.filter fun d' : G.Dart ↦ M.SameFace d d'
  have hn_eq : S.card = faceSize M (Quotient.mk _ d) := (faceSize_eq_card_sameFace M d).symm
  have hsub : S ⊆ Finset.image (fun r : ℕ ↦ (M.facePerm ^ r) d) (Finset.range p) := by
    intro d' hd'
    rw [Finset.mem_filter] at hd'
    obtain ⟨m, hm⟩ := hd'.2.exists_nat_pow_eq
    refine Finset.mem_image.mpr ⟨m % p, Finset.mem_range.mpr (Nat.mod_lt m hp_pos), ?_⟩
    rw [← hm, hpow_period m]
  have hle : S.card ≤ p :=
    (Finset.card_le_card hsub).trans ((Finset.card_image_le).trans (by rw [Finset.card_range]))
  have hnp : n ≤ p := by dsimp [n]; rw [← hn_eq]; exact hle
  omega

theorem pow_faceSize_eq_self [Finite V] (M : PlanarMap G) (d : G.Dart) :
    (M.facePerm ^ faceSize M (Quotient.mk _ d)) d = d := by
  have _ : Finite G.Dart := M.finite_dart
  have _ : Fintype G.Dart := Fintype.ofFinite G.Dart
  classical
  let n := faceSize M (Quotient.mk _ d)
  let S := Finset.univ.filter fun d' : G.Dart ↦ M.SameFace d d'
  have hn_eq : S.card = faceSize M (Quotient.mk _ d) := (faceSize_eq_card_sameFace M d).symm
  let f : Fin n → S := fun k ↦ ⟨(M.facePerm ^ k.1) d, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, ⟨(k.1 : ℤ), by simp⟩⟩⟩
  have hfinj : Injective f := fun a b hab ↦ Fin.ext <|
    pow_lt_injOn_of_faceSize M d a.1 b.1 a.2 b.2 (congrArg Subtype.val hab)
  have hsurj : Surjective f := ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj, by simp [hn_eq, n]⟩).2
  have hn_pos : 0 < n := faceSize_pos M (Quotient.mk _ d)
  have hmem : (M.facePerm ^ n) d ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨(n : ℤ), by simp⟩⟩
  obtain ⟨⟨k, hk⟩, hfk⟩ := hsurj ⟨(M.facePerm ^ n) d, hmem⟩
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk_ne
    have heq_sub : (M.facePerm ^ (n - k)) d = d := by
      apply (M.facePerm ^ k).injective
      rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hk.le]
      exact (congrArg Subtype.val hfk).symm
    have hlt_n : n - k < n := by omega
    have hcontra := pow_lt_injOn_of_faceSize M d (n - k) 0 hlt_n hn_pos (by simpa using heq_sub)
    omega
  have hk_fin : (⟨k, hk⟩ : Fin n) = ⟨0, hn_pos⟩ := Fin.ext hk0
  have hval := congrArg Subtype.val hfk
  rw [hk_fin] at hval
  simp only [f, pow_zero, Equiv.Perm.one_apply] at hval
  exact hval.symm

theorem sameFace_iff_exists_pow_lt_faceSize [Finite V] (M : PlanarMap G) (d₁ d₂ : G.Dart) :
    M.SameFace d₁ d₂ ↔
      ∃ k : ℕ, k < faceSize M (Quotient.mk _ d₁) ∧ (M.facePerm ^ k) d₁ = d₂ := by
  have _ : Finite G.Dart := M.finite_dart
  constructor
  · intro hsc
    obtain ⟨m, hm⟩ := hsc.exists_nat_pow_eq
    let n := faceSize M (Quotient.mk _ d₁)
    have hn_pos : 0 < n := faceSize_pos M (Quotient.mk _ d₁)
    refine ⟨m % n, Nat.mod_lt m hn_pos, ?_⟩
    have hpow_period : ∀ t : ℕ, (M.facePerm ^ t) d₁ = (M.facePerm ^ (t % n)) d₁ := by
      intro t
      have hdiv : (M.facePerm ^ (n * (t / n))) d₁ = d₁ := by
        induction (t / n) with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, pow_add, Equiv.Perm.mul_apply, pow_faceSize_eq_self, ih]
      calc (M.facePerm ^ t) d₁
          = (M.facePerm ^ (t % n + n * (t / n))) d₁ := by rw [Nat.mod_add_div t n]
        _ = (M.facePerm ^ (t % n)) ((M.facePerm ^ (n * (t / n))) d₁) := by
            rw [pow_add, Equiv.Perm.mul_apply]
        _ = (M.facePerm ^ (t % n)) d₁ := by rw [hdiv]
    rw [← hpow_period m, hm]
  · rintro ⟨k, -, rfl⟩
    exact ⟨(k : ℤ), by simp⟩

/-- Sequence of darts around the facial cycle starting at `d`. -/
noncomputable def faceWalkDarts [Finite V] (M : PlanarMap G) (d : G.Dart) : List G.Dart :=
  List.ofFn fun k : Fin (faceSize M (Quotient.mk _ d)) ↦ (M.facePerm ^ k.1) d

@[simp]
theorem length_faceWalkDarts [Finite V] (M : PlanarMap G) (d : G.Dart) :
    (faceWalkDarts M d).length = faceSize M (Quotient.mk _ d) := by
  simp [faceWalkDarts]

/-- The closed vertex left loop `(v₁, ..., vₙ, v₁)` determined by a starting dart `d`. -/
noncomputable def leftLoopOfDart [Finite V] (M : PlanarMap G) (d : G.Dart) : List V :=
  (faceWalkDarts M d).map (fun x ↦ x.fst) ++ [d.fst]

theorem isLeftLoop_leftLoopOfDart [Finite V] (M : PlanarMap G) (d : G.Dart)
    (hsize : 2 ≤ faceSize M (Quotient.mk _ d)) :
    IsLeftLoop M (leftLoopOfDart M d) := by
  let n := faceSize M (Quotient.mk _ d)
  let L := leftLoopOfDart M d
  have hlenL : L.length = n + 1 := by simp [L, leftLoopOfDart, n]
  have hgetL_lt : ∀ (i : ℕ) (hi : i < n),
      L[i]'(by rw [hlenL]; omega) = ((M.facePerm ^ i) d).fst := fun i hi ↦ by
    simp only [L, leftLoopOfDart]
    rw [List.getElem_append_left (by simp [n, hi]), List.getElem_map]
    simp [faceWalkDarts]
  have hgetL_n : L[n]'(by rw [hlenL]; omega) = d.fst := by
    simp only [L, leftLoopOfDart]
    rw [List.getElem_append_right (by simp [n])]
    simp [n]
  have hget_mod : ∀ (i : ℕ) (hi : i ≤ n),
      L[i]'(by rw [hlenL]; omega) = ((M.facePerm ^ (i % n)) d).fst := fun i hi ↦ by
    rcases lt_or_eq_of_le hi with hlt | rfl
    · rw [Nat.mod_eq_of_lt hlt, hgetL_lt i hlt]
    · rw [Nat.mod_self, pow_zero, Equiv.Perm.one_apply, hgetL_n]
  have hstep_adj : ∀ k : ℕ, G.Adj ((M.facePerm ^ k) d).fst ((M.facePerm ^ (k + 1)) d).fst :=
    fun k ↦ by
      rw [pow_succ', Equiv.Perm.mul_apply, M.facePerm_fst]
      exact ((M.facePerm ^ k) d).adj
  have hadj_mod : ∀ i : ℕ,
      G.Adj ((M.facePerm ^ (i % n)) d).fst ((M.facePerm ^ ((i + 1) % n)) d).fst := fun i ↦ by
    by_cases hlast : i % n + 1 = n
    · have hmod : (i + 1) % n = 0 := by
        rw [← Nat.mod_add_mod, show i % n + 1 = n from hlast, Nat.mod_self]
      rw [hmod, pow_zero, Equiv.Perm.one_apply]
      conv_rhs => rw [← pow_faceSize_eq_self M d]
      change G.Adj ((M.facePerm ^ (i % n)) d).fst ((M.facePerm ^ n) d).fst
      conv_rhs => rw [← hlast]
      exact hstep_adj (i % n)
    · have hlt : i % n < n := Nat.mod_lt i (by omega)
      have hmod : (i + 1) % n = i % n + 1 := by
        rw [← Nat.mod_add_mod]; exact Nat.mod_eq_of_lt (by omega)
      rw [hmod]
      exact hstep_adj (i % n)
  have hturn_mod : ∀ i : ℕ, IsLeftTurn M
      ((M.facePerm ^ (i % n)) d).fst ((M.facePerm ^ ((i + 1) % n)) d).fst
      ((M.facePerm ^ ((i + 2) % n)) d).fst := fun i ↦ by
    let d1 := (M.facePerm ^ (i % n)) d
    let d2 := M.facePerm d1
    have hd2_fst : d2.fst = ((M.facePerm ^ ((i + 1) % n)) d).fst := by
      have h1 : d2 = (M.facePerm ^ (i % n + 1)) d := by rw [pow_succ', Equiv.Perm.mul_apply]
      by_cases hlast : i % n + 1 = n
      · have hmod : (i + 1) % n = 0 := by
          rw [← Nat.mod_add_mod, hlast, Nat.mod_self]
        rw [h1, hlast, pow_faceSize_eq_self, hmod, pow_zero, Equiv.Perm.one_apply]
      · have hlt : i % n < n := Nat.mod_lt i (by omega)
        have hmod : (i + 1) % n = i % n + 1 := by
          rw [← Nat.mod_add_mod]; exact Nat.mod_eq_of_lt (by omega)
        rw [h1, hmod]
    have hd2_snd : d2.snd = ((M.facePerm ^ ((i + 2) % n)) d).fst := by
      rw [← M.facePerm_fst d2]
      have h2 : M.facePerm d2 = (M.facePerm ^ (i % n + 2)) d := by
        change M.facePerm (M.facePerm ((M.facePerm ^ (i % n)) d)) = _
        rw [← Equiv.Perm.mul_apply, ← pow_two, ← Equiv.Perm.mul_apply, ← pow_add,
          Nat.add_comm 2 (i % n)]
      rw [h2]
      by_cases hlast : i % n + 1 = n
      · have hmod : (i + 2) % n = 1 % n := by
          rw [← Nat.mod_add_mod, show i % n + 2 = n + 1 by omega, Nat.add_mod_left]
        have hdiv : (M.facePerm ^ (n + 1)) d = (M.facePerm ^ (1 % n)) d := by
          have hpow : (M.facePerm ^ (n + 1)) d = M.facePerm d := by
            rw [pow_succ', Equiv.Perm.mul_apply, pow_faceSize_eq_self]
          have h1lt : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
          rw [hpow, h1lt, pow_one]
        rw [show i % n + 2 = n + 1 by omega, hmod, hdiv]
      · by_cases hpen : i % n + 2 = n
        · have hmod : (i + 2) % n = 0 := by
            rw [← Nat.mod_add_mod, hpen, Nat.mod_self]
          rw [hpen, pow_faceSize_eq_self, hmod, pow_zero, Equiv.Perm.one_apply]
        · have hlt : i % n < n := Nat.mod_lt i (by omega)
          have hmod : (i + 2) % n = i % n + 2 := by
            rw [← Nat.mod_add_mod]; exact Nat.mod_eq_of_lt (by omega)
          rw [hmod]
    have h1 : G.Adj d1.fst ((M.facePerm ^ ((i + 1) % n)) d).fst := by
      rw [← hd2_fst, M.facePerm_fst]; exact d1.adj
    have h2 : G.Adj ((M.facePerm ^ ((i + 1) % n)) d).fst ((M.facePerm ^ ((i + 2) % n)) d).fst := by
      rw [← hd2_fst, ← hd2_snd]; exact d2.adj
    refine ⟨h1, h2, ?_⟩
    apply Dart.ext
    have heq_arg : (⟨(d1.fst, ((M.facePerm ^ ((i + 1) % n)) d).fst), h1⟩ : G.Dart) = d1 := by
      apply Dart.ext
      exact Prod.ext rfl (hd2_fst.symm.trans (M.facePerm_fst d1))
    rw [heq_arg]
    exact Prod.ext hd2_fst hd2_snd
  change IsLeftLoop M L
  refine ⟨⟨by omega, ?_, ?_⟩, by omega, ?_, ?_, ?_⟩
  · intro i hi
    rw [hget_mod i (by omega), hget_mod (i + 1) (by omega)]
    exact hadj_mod i
  · intro i hi
    rw [hget_mod i (by omega), hget_mod (i + 1) (by omega), hget_mod (i + 2) (by omega)]
    exact hturn_mod i
  · intro hne
    rw [List.getLast_eq_getElem hne, hgetL_lt 0 (by omega), pow_zero, Equiv.Perm.one_apply]
    have hlast_eq : L[L.length - 1]'(by omega) = L[n]'(by rw [hlenL]; omega) := by
      congr 1; omega
    exact (hlast_eq.trans hgetL_n).symm
  · refine (List.nodup_ofFn).mpr fun a b hab ↦ ?_
    have ha_lt : a.1 < n := by have := a.2; omega
    have hb_lt : b.1 < n := by have := b.2; omega
    have hfa : ((M.facePerm ^ a.1) d).fst = ((M.facePerm ^ b.1) d).fst := by
      have ha_eq := congrArg Prod.fst hab
      dsimp only at ha_eq
      rw [hgetL_lt a.1 ha_lt, hgetL_lt b.1 hb_lt] at ha_eq
      exact ha_eq
    have hsa : ((M.facePerm ^ a.1) d).snd = ((M.facePerm ^ b.1) d).snd := by
      have ha_eq := congrArg (fun p ↦ p.2.1) hab
      dsimp only at ha_eq
      have hlen1 : L.length - 1 = n := by omega
      have hmoda : (a.1 + 1) % (L.length - 1) = (a.1 + 1) % n :=
        congrArg ((a.1 + 1) % ·) hlen1
      have hmodb : (b.1 + 1) % (L.length - 1) = (b.1 + 1) % n :=
        congrArg ((b.1 + 1) % ·) hlen1
      have hm1 : L[(a.1 + 1) % (L.length - 1)]'
          (Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)) =
          ((M.facePerm ^ ((a.1 + 1) % n)) d).fst := by
        simpa only [hmoda] using hgetL_lt ((a.1 + 1) % n) (Nat.mod_lt _ (by omega))
      have hm2 : L[(b.1 + 1) % (L.length - 1)]'
          (Nat.lt_trans (Nat.mod_lt _ (by omega)) (by omega)) =
          ((M.facePerm ^ ((b.1 + 1) % n)) d).fst := by
        simpa only [hmodb] using hgetL_lt ((b.1 + 1) % n) (Nat.mod_lt _ (by omega))
      rw [hm1, hm2] at ha_eq
      have step : ∀ k : ℕ, k < n → ((M.facePerm ^ k) d).snd =
          ((M.facePerm ^ ((k + 1) % n)) d).fst := fun k hk_lt ↦ by
        by_cases hk : k + 1 = n
        · have hmod : (k + 1) % n = 0 := by rw [hk, Nat.mod_self]
          rw [hmod, pow_zero, Equiv.Perm.one_apply, ← M.facePerm_fst, ← Equiv.Perm.mul_apply,
            ← pow_succ', hk, pow_faceSize_eq_self]
        · have hmod : (k + 1) % n = k + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hmod, pow_succ', Equiv.Perm.mul_apply, M.facePerm_fst]
      rw [step a.1 ha_lt, step b.1 hb_lt]
      exact ha_eq
    have hd_eq : (M.facePerm ^ a.1) d = (M.facePerm ^ b.1) d := by
      apply Dart.ext; exact Prod.ext hfa hsa
    exact Fin.ext (pow_lt_injOn_of_faceSize M d a.1 b.1 ha_lt hb_lt hd_eq)
  · have hm_eq : L[L.length - 2]'(by omega) = L[n - 1]'(by rw [hlenL]; omega) := by
      congr 1; omega
    have hm : L[L.length - 2]'(by omega) = ((M.facePerm ^ (n - 1)) d).fst :=
      hm_eq.trans (hgetL_lt (n - 1) (by omega))
    have h0L : L[0]'(by omega) = ((M.facePerm ^ 0) d).fst := hgetL_lt 0 (by omega)
    have h1L : L[1]'(by omega) = ((M.facePerm ^ 1) d).fst := hgetL_lt 1 (by omega)
    rw [hm, h0L, h1L]
    have h0 : 0 = (n - 1 + 1) % n := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have h1 : 1 = (n - 1 + 2) % n := by
      have : n - 1 + 2 = n + 1 := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hnm : n - 1 = (n - 1) % n := (Nat.mod_eq_of_lt (by omega)).symm
    have htm := hturn_mod (n - 1)
    rwa [← hnm, ← h0, ← h1] at htm

private lemma reachable_endpoints_deleteEdges_of_not_sameFace [Finite V] {M : PlanarMap G}
    {d : G.Dart} (hns : ¬ M.SameFace d d.symm) :
    (G.deleteEdges {s(d.fst, d.snd)}).Reachable d.snd d.fst := by
  let n := faceSize M (Quotient.mk _ d)
  have hn_pos : 0 < n := faceSize_pos M (Quotient.mk _ d)
  have hwalk : ∀ m : ℕ, 1 ≤ m → m ≤ n →
      (G.deleteEdges {s(d.fst, d.snd)}).Reachable d.snd ((M.facePerm ^ m) d).fst := by
    intro m hm1 hmn
    induction m with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm1) with hk0 | hkpos
      · rw [← hk0, zero_add, pow_one, M.facePerm_fst]
      · have ih' := ih (by omega) (by omega)
        have hkeq : (M.facePerm ^ k) d ≠ d ∧ (M.facePerm ^ k) d ≠ d.symm := by
          refine ⟨fun h ↦ ?_, fun h ↦ hns ⟨(k : ℤ), by simpa using h⟩⟩
          have heq := pow_lt_injOn_of_faceSize M d k 0 (by omega) hn_pos (by simpa using h)
          omega
        have hadj : (G.deleteEdges {s(d.fst, d.snd)}).Adj
            ((M.facePerm ^ k) d).fst ((M.facePerm ^ (k + 1)) d).fst := by
          rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
          refine ⟨?_, ?_⟩
          · rw [pow_succ', Equiv.Perm.mul_apply, M.facePerm_fst]
            exact ((M.facePerm ^ k) d).adj
          · intro heq
            rw [pow_succ', Equiv.Perm.mul_apply, M.facePerm_fst] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact hkeq.1 (by apply Dart.ext; exact Prod.ext h1 h2)
            · exact hkeq.2 (by apply Dart.ext; exact Prod.ext h1 h2)
        exact ih'.trans hadj.reachable
  have hlast := hwalk n hn_pos le_rfl
  rwa [pow_faceSize_eq_self] at hlast

/-- If the two darts of edge `e` lie in distinct faces of `M`, removing `e` leaves `G`
connected (`arXiv:2101.00966v2`, Lemma 3 / `conlem`). -/
theorem connected_deleteEdges_of_not_sameFace [Finite V] (hG : G.Connected)
    (M : PlanarMap G) {d : G.Dart} (hns : ¬ M.SameFace d d.symm) :
    (G.deleteEdges {s(d.fst, d.snd)}).Connected := by
  have hnb : ¬ G.IsBridge s(d.fst, d.snd) := by
    rw [SimpleGraph.isBridge_iff]
    exact not_not.mpr (reachable_endpoints_deleteEdges_of_not_sameFace hns).symm
  let H := G.deleteEdges {s(d.fst, d.snd)}
  have hreach_uv : H.Reachable d.fst d.snd :=
    (reachable_endpoints_deleteEdges_of_not_sameFace hns).symm
  have hpre : H.Preconnected := fun a b ↦ by
    obtain ⟨w⟩ := hG.preconnected a b
    induction w with
    | nil => exact SimpleGraph.Reachable.refl _
    | @cons x y z hxy q ih =>
      have hxy' : H.Reachable x y := by
        by_cases he : s(x, y) = s(d.fst, d.snd)
        · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hreach_uv
          · exact hreach_uv.symm
        · exact (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, he⟩).reachable
      exact hxy'.trans ih
  exact { preconnected := hpre, nonempty := hG.nonempty }

end LeftLoops

/-! ### 2. Combinatorial Foams $\mathcal{C}(S)$ (Definition 3) -/

section CombinatorialFoamDefs

/-- The space $\mathcal{C}(S)$ of **combinatorial foams** in the unit square $S = [0,1]^2$
(`arXiv:2101.00966v2`, Definition 3): finite simple connected trivalent planar maps `(G, M, outer)`
obtained from a simple foam embedding, carrying no geometric coordinates. -/
structure CombinatorialFoam where
  /-- Finite vertex label set. -/
  verts : Finset ℕ
  /-- Underlying simple connected cubic graph on `verts`. -/
  G : SimpleGraph verts
  connected : G.Connected
  cubic : G.IsCubic
  /-- Combinatorial rotation system (`PlanarMap G`). -/
  M : PlanarMap G
  /-- Cyclic outer boundary vertex list tracing `∂S` clockwise. -/
  outer : List verts
  realizable : ∃ (ν : verts → ℂ) (poly : ∀ ⦃u v : verts⦄, G.Adj u v → PolygonalPath),
    IsSimpleFoamEmbedding G M outer ν poly

/-- Forgetful projection from a `SimpleFoam` to `CombinatorialFoam`. -/
@[expose] def SimpleFoam.toCombinatorial (F : SimpleFoam) : CombinatorialFoam where
  verts := F.verts
  G := F.G
  connected := F.connected
  cubic := F.cubic
  M := F.M
  outer := F.outer
  realizable := ⟨F.ν, F.poly, F.valid⟩

@[simp]
theorem SimpleFoam.toCombinatorial_verts (F : SimpleFoam) :
    F.toCombinatorial.verts = F.verts := by rfl

private lemma planarMap_eq_of_rot_eq {V : Type*} {G : SimpleGraph V} {M₁ M₂ : PlanarMap G}
    (h : M₁.rot = M₂.rot) : M₁ = M₂ := by
  cases M₁; cases M₂
  congr

private noncomputable def combFoamAdjFinset (𝒢 : CombinatorialFoam) : Finset (ℕ × ℕ) :=
  have _ := Classical.propDecidable
  (𝒢.verts ×ˢ 𝒢.verts).filter (fun p ↦ ∃ h1 h2, 𝒢.G.Adj ⟨p.1, h1⟩ ⟨p.2, h2⟩)

private lemma mem_combFoamAdjFinset_iff (𝒢 : CombinatorialFoam) {a b : ℕ}
    (ha : a ∈ 𝒢.verts) (hb : b ∈ 𝒢.verts) :
    (a, b) ∈ combFoamAdjFinset 𝒢 ↔ 𝒢.G.Adj ⟨a, ha⟩ ⟨b, hb⟩ := by
  classical
  simp only [combFoamAdjFinset, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ h, fun h ↦ ⟨⟨ha, hb⟩, ha, hb, h⟩⟩

private noncomputable def combFoamRotFinset (𝒢 : CombinatorialFoam) :
    Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  have _ := Classical.propDecidable
  ((𝒢.verts ×ˢ 𝒢.verts) ×ˢ (𝒢.verts ×ˢ 𝒢.verts)).filter (fun q ↦
    ∃ h1 h2 h12 h3 h4 h34,
      𝒢.M.rot ⟨(⟨q.1.1, h1⟩, ⟨q.1.2, h2⟩), h12⟩ =
        ⟨(⟨q.2.1, h3⟩, ⟨q.2.2, h4⟩), h34⟩)

private lemma mem_combFoamRotFinset_iff (𝒢 : CombinatorialFoam) {a b c d : ℕ}
    (ha : a ∈ 𝒢.verts) (hb : b ∈ 𝒢.verts) (hab : 𝒢.G.Adj ⟨a, ha⟩ ⟨b, hb⟩)
    (hc : c ∈ 𝒢.verts) (hd : d ∈ 𝒢.verts) (hcd : 𝒢.G.Adj ⟨c, hc⟩ ⟨d, hd⟩) :
    ((a, b), (c, d)) ∈ combFoamRotFinset 𝒢 ↔
      𝒢.M.rot ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩ = ⟨(⟨c, hc⟩, ⟨d, hd⟩), hcd⟩ := by
  classical
  simp only [combFoamRotFinset, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun ⟨_, _, _, _, _, _, _, h⟩ ↦ h,
    fun h ↦ ⟨⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩, ha, hb, hab, hc, hd, hcd, h⟩⟩

private lemma combinatorialFoam_encode_inj :
    Function.Injective (fun 𝒢 : CombinatorialFoam ↦
      (𝒢.verts, combFoamAdjFinset 𝒢, combFoamRotFinset 𝒢, 𝒢.outer.map Subtype.val)) := by
  intro 𝒢₁ 𝒢₂ h
  let 𝒢₁' := 𝒢₁
  let 𝒢₂' := 𝒢₂
  have hV : 𝒢₁.verts = 𝒢₂.verts := congrArg Prod.fst h
  rcases 𝒢₁ with ⟨V₁, G₁, conn₁, cub₁, M₁, out₁, real₁⟩
  rcases 𝒢₂ with ⟨V₂, G₂, conn₂, cub₂, M₂, out₂, real₂⟩
  dsimp only at hV
  subst hV
  have hG_set : combFoamAdjFinset 𝒢₁' = combFoamAdjFinset 𝒢₂' := congrArg (fun t ↦ t.2.1) h
  have hG : G₁ = G₂ := by
    ext ⟨a, ha⟩ ⟨b, hb⟩
    have hm := congrArg (fun s : Finset (ℕ × ℕ) ↦ (a, b) ∈ s) hG_set
    have h1 := mem_combFoamAdjFinset_iff 𝒢₁' ha hb
    have h2 := mem_combFoamAdjFinset_iff 𝒢₂' ha hb
    dsimp only [𝒢₁', 𝒢₂'] at h1 h2 hm
    rw [h1, h2] at hm
    exact hm.to_iff
  subst hG
  have hM_set : combFoamRotFinset 𝒢₁' = combFoamRotFinset 𝒢₂' := congrArg (fun t ↦ t.2.2.1) h
  have hrot : M₁.rot = M₂.rot := by
    apply Equiv.ext
    intro d
    have hm := congrArg (fun s : Finset ((ℕ × ℕ) × (ℕ × ℕ)) ↦
        ((d.fst.1, d.snd.1), ((M₁.rot d).fst.1, (M₁.rot d).snd.1)) ∈ s) hM_set
    have h1 := mem_combFoamRotFinset_iff 𝒢₁' d.fst.2 d.snd.2 d.adj (M₁.rot d).fst.2
      (M₁.rot d).snd.2 (M₁.rot d).adj
    have h2 := mem_combFoamRotFinset_iff 𝒢₂' d.fst.2 d.snd.2 d.adj (M₁.rot d).fst.2
      (M₁.rot d).snd.2 (M₁.rot d).adj
    dsimp only [𝒢₁', 𝒢₂'] at h1 h2 hm
    rw [h1, h2] at hm
    exact (hm.mp rfl).symm
  have hM : M₁ = M₂ := planarMap_eq_of_rot_eq hrot
  subst hM
  have hout : out₁ = out₂ := List.map_injective_iff.mpr Subtype.val_injective
    (congrArg (fun t ↦ t.2.2.2) h)
  subst hout
  rfl

/-- `CombinatorialFoam` is countable (discrete Markov-chain state space). -/
instance : Countable CombinatorialFoam :=
  Function.Injective.countable combinatorialFoam_encode_inj

/-- The simple cycle of outer boundary vertices of a `CombinatorialFoam`. -/
theorem CombinatorialFoam.outerCycle (𝒢 : CombinatorialFoam) :
    ChenYuPlanar.IsSimpleCycle 𝒢.G 𝒢.outer := by
  obtain ⟨_, _, hvalid⟩ := 𝒢.realizable
  exact hvalid.outerDrawing.cycle

/-- The initial dart along the outer face cycle of `𝒢`. -/
def CombinatorialFoam.outerDart0 (𝒢 : CombinatorialFoam) : 𝒢.G.Dart :=
  cycleDart 𝒢.outerCycle ⟨0, 𝒢.outerCycle.length_pos⟩

/-- Explicit unfolding of `CombinatorialFoam.outerDart0`. -/
theorem CombinatorialFoam.outerDart0_def (𝒢 : CombinatorialFoam) :
    𝒢.outerDart0 = cycleDart 𝒢.outerCycle ⟨0, 𝒢.outerCycle.length_pos⟩ := by
  rfl

/-- The outer face orbit `Quotient.mk _ 𝒢.outerDart0` (omitted from $\Pi$). -/
def CombinatorialFoam.outerFace (𝒢 : CombinatorialFoam) : FaceId 𝒢.M :=
  Quotient.mk _ 𝒢.outerDart0

/-- Explicit unfolding of `CombinatorialFoam.outerFace`. -/
theorem CombinatorialFoam.outerFace_def (𝒢 : CombinatorialFoam) :
    𝒢.outerFace = Quotient.mk _ 𝒢.outerDart0 := by
  rfl

/-- The combinatorial embedding $\Pi$ of inner faces of `𝒢` (omitting `outerFace`). -/
noncomputable def CombinatorialFoam.innerFaces (𝒢 : CombinatorialFoam) : Finset (FaceId 𝒢.M) :=
  have _ : Finite 𝒢.G.Dart := 𝒢.M.finite_dart
  have _ : Finite (FaceId 𝒢.M) := Finite.of_surjective _ Quotient.exists_rep
  have _ : Fintype (FaceId 𝒢.M) := Fintype.ofFinite (FaceId 𝒢.M)
  have _ := Classical.propDecidable
  Finset.univ.filter fun f ↦ f ≠ 𝒢.outerFace

/-- Predicate for a vertex lying on the boundary `∂S` (the outer cycle `𝒢.outer`). -/
def CombinatorialFoam.isBoundaryVertex (𝒢 : CombinatorialFoam) (v : 𝒢.verts) : Prop :=
  v ∈ 𝒢.outer

/-- Explicit unfolding of `CombinatorialFoam.isBoundaryVertex`. -/
theorem CombinatorialFoam.isBoundaryVertex_def (𝒢 : CombinatorialFoam) (v : 𝒢.verts) :
    𝒢.isBoundaryVertex v ↔ v ∈ 𝒢.outer :=
  Iff.rfl

/-- Predicate for an edge lying along the wall `∂S`. -/
def CombinatorialFoam.isBoundaryEdge (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) : Prop :=
  e ∈ ChenYuPlanar.cycleEdgeSet 𝒢.outer

/-- Explicit unfolding of `CombinatorialFoam.isBoundaryEdge`. -/
theorem CombinatorialFoam.isBoundaryEdge_def (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) :
    𝒢.isBoundaryEdge e ↔ e ∈ ChenYuPlanar.cycleEdgeSet 𝒢.outer :=
  Iff.rfl

@[simp]
theorem CombinatorialFoam.mem_innerFaces_iff (𝒢 : CombinatorialFoam) (f : FaceId 𝒢.M) :
    f ∈ 𝒢.innerFaces ↔ f ≠ 𝒢.outerFace := by
  classical
  simp only [CombinatorialFoam.innerFaces, Finset.mem_filter, Finset.mem_univ, true_and]

theorem CombinatorialFoam.sameFace_outerDart_iff (𝒢 : CombinatorialFoam) (d : 𝒢.G.Dart) :
    𝒢.M.SameFace d 𝒢.outerDart0 ↔
      ∃ i : Fin 𝒢.outer.length, d = cycleDart 𝒢.outerCycle i := by
  obtain ⟨ν, poly, hvalid⟩ := 𝒢.realizable
  exact hvalid.sameFace_outerDart_iff d

theorem CombinatorialFoam.mem_outer_iff_sameFace (𝒢 : CombinatorialFoam) (v : 𝒢.verts) :
    v ∈ 𝒢.outer ↔ ∃ d : 𝒢.G.Dart, d.fst = v ∧ 𝒢.M.SameFace d 𝒢.outerDart0 := by
  constructor
  · intro hv
    rw [List.mem_iff_getElem] at hv
    obtain ⟨i, hi, rfl⟩ := hv
    refine ⟨cycleDart 𝒢.outerCycle ⟨i, hi⟩, ?_, ?_⟩
    · rw [cycleDart_def]
    · exact (𝒢.sameFace_outerDart_iff _).mpr ⟨⟨i, hi⟩, rfl⟩
  · rintro ⟨d, rfl, hd⟩
    obtain ⟨i, rfl⟩ := (𝒢.sameFace_outerDart_iff d).mp hd
    rw [cycleDart_def]
    exact List.getElem_mem i.2

/-- A dart belongs to `𝒢.outerFace` iff it is one of the forward outer-cycle darts. -/
theorem CombinatorialFoam.eq_outerFace_iff (𝒢 : CombinatorialFoam) (d : 𝒢.G.Dart) :
    Quotient.mk _ d = 𝒢.outerFace ↔
      ∃ i : Fin 𝒢.outer.length, d = cycleDart 𝒢.outerCycle i := by
  rw [CombinatorialFoam.outerFace, Quotient.eq]
  change 𝒢.M.SameFace d 𝒢.outerDart0 ↔ _
  exact 𝒢.sameFace_outerDart_iff d

end CombinatorialFoamDefs

/-! ### 3. Cubic Rotation Structure, Neighbors (Def 4), Lemma 1, and Repaired Defs 5–6 -/

section NeighborsAndRupturability

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_third_dart_of_cubic (hG : G.IsCubic) {d₁ d₂ : G.Dart}
    (h1 : d₁.fst = d₂.fst) : ∃ e : G.Dart, e.fst = d₁.fst ∧ e ≠ d₁ ∧ e ≠ d₂ := by
  classical
  have _ : G.LocallyFinite := fun v ↦
    (Set.encard_ne_top_iff.mp (by simp [(isCubic_iff_encard.mp hG) v])).fintype
  have _ : Fintype {e : G.Dart // e.fst = d₁.fst} :=
    Fintype.ofEquiv _ (G.dartFstEquivNeighborSet d₁.fst).symm
  have hreg := isCubic_iff.mp hG
  have hcard : Fintype.card {e : G.Dart // e.fst = d₁.fst} = 3 := by
    rw [Fintype.card_congr (G.dartFstEquivNeighborSet d₁.fst), card_neighborSet_eq_degree,
      hreg d₁.fst]
  let S : Finset {e : G.Dart // e.fst = d₁.fst} := {⟨d₁, rfl⟩, ⟨d₂, h1.symm⟩}
  have hScard : S.card ≤ 2 := Finset.card_le_two
  have hne_sdiff : (Finset.univ \ S).Nonempty := Finset.sdiff_nonempty.mpr fun hsub ↦ by
    have hle := (Finset.card_le_card hsub).trans hScard
    rw [Finset.card_univ, hcard] at hle
    omega
  obtain ⟨⟨e, he⟩, heS⟩ := hne_sdiff
  rw [Finset.mem_sdiff] at heS
  refine ⟨e, he, ?_, ?_⟩ <;> intro heq <;> apply heS.2 <;> simp [S, heq]

theorem rot_ne_self_of_cubic (hG : G.IsCubic) (M : PlanarMap G) (d : G.Dart) : M.rot d ≠ d := by
  intro hfix
  obtain ⟨e, he, hne, -⟩ := exists_third_dart_of_cubic hG (d₁ := d) (d₂ := d) rfl
  exact hne ((M.sameCycle_of_fst_eq d e he.symm).eq_of_left hfix).symm

private lemma rot_rot_ne_self_of_cubic (hG : G.IsCubic) (M : PlanarMap G) (d : G.Dart) :
    M.rot (M.rot d) ≠ d := by
  intro h2
  obtain ⟨e, he, hed, herot⟩ := exists_third_dart_of_cubic hG (M.rot_fst d).symm
  obtain ⟨z, hz⟩ := M.sameCycle_of_fst_eq d e he.symm
  have hinv_d : M.rot⁻¹ d = M.rot d := by
    apply M.rot.injective; simpa using h2.symm
  have hinv_rot : M.rot⁻¹ (M.rot d) = d := by
    simp
  have hzpow : ∀ n : ℤ, (M.rot ^ n) d = d ∨ (M.rot ^ n) d = M.rot d := fun n ↦ by
    induction n using Int.induction_on with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [add_comm, zpow_add, zpow_one, Equiv.Perm.mul_apply]
      rcases ih with ih | ih
      · exact Or.inr (congrArg M.rot ih)
      · exact Or.inl (by rw [ih, h2])
    | pred k ih =>
      rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply]
      rcases ih with ih | ih
      · exact Or.inr (by rw [ih, hinv_d])
      · exact Or.inl (by rw [ih, hinv_rot])
  rcases hzpow z with hzd | hzd
  · exact hed (hz.symm.trans hzd)
  · exact herot (hz.symm.trans hzd)

theorem rot_orbit_of_cubic (hG : G.IsCubic) (M : PlanarMap G) {d d' : G.Dart}
    (hfst : d'.fst = d.fst) : d' = d ∨ d' = M.rot d ∨ d' = M.rot⁻¹ d := by
  classical
  have _ : G.LocallyFinite := fun v ↦
    (Set.encard_ne_top_iff.mp (by simp [(isCubic_iff_encard.mp hG) v])).fintype
  have _ : Fintype {e : G.Dart // e.fst = d.fst} :=
    Fintype.ofEquiv _ (G.dartFstEquivNeighborSet d.fst).symm
  have hreg := isCubic_iff.mp hG
  have hcard : Fintype.card {e : G.Dart // e.fst = d.fst} = 3 := by
    rw [Fintype.card_congr (G.dartFstEquivNeighborSet d.fst), card_neighborSet_eq_degree,
      hreg d.fst]
  have hne1 : M.rot d ≠ d := rot_ne_self_of_cubic hG M d
  have hne2 : M.rot⁻¹ d ≠ d := fun h ↦ hne1 (by simpa using congrArg M.rot h.symm)
  have hne12 : M.rot d ≠ M.rot⁻¹ d := fun h ↦
    rot_rot_ne_self_of_cubic hG M d (by simpa using congrArg M.rot h)
  let S : Finset {e : G.Dart // e.fst = d.fst} :=
    {⟨d, rfl⟩, ⟨M.rot d, M.rot_fst d⟩,
     ⟨M.rot⁻¹ d, by simpa using (M.rot_fst (M.rot⁻¹ d)).symm⟩}
  have hScard : S.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair]
    · exact fun heq ↦ hne12 (congrArg Subtype.val heq)
    · simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff]
      exact not_or.mpr ⟨hne1.symm, hne2.symm⟩
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by omega)
  have hmem : (⟨d', hfst⟩ : {e : G.Dart // e.fst = d.fst}) ∈ S := by
    rw [hSuniv]; exact Finset.mem_univ _
  simp only [S, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
  exact hmem

theorem rot_sq_eq_inv_of_cubic (hG : G.IsCubic) (M : PlanarMap G) (d : G.Dart) :
    M.rot (M.rot d) = M.rot⁻¹ d := by
  have hne12 : M.rot (M.rot d) ≠ M.rot d := rot_ne_self_of_cubic hG M (M.rot d)
  have hne0 : M.rot (M.rot d) ≠ d := rot_rot_ne_self_of_cubic hG M d
  rcases rot_orbit_of_cubic hG M ((M.rot_fst (M.rot d)).trans (M.rot_fst d)) with h | h | h
  · exact (hne0 h).elim
  · exact (hne12 h).elim
  · exact h

theorem three_le_faceSize_of_cubic [Finite V] (hG : G.IsCubic) (M : PlanarMap G)
    (f : FaceId M) : 3 ≤ faceSize M f := by
  induction f using Quotient.inductionOn with | _ d =>
  have h1 : 0 < faceSize M (Quotient.mk _ d) := faceSize_pos M (Quotient.mk _ d)
  have hne1 : faceSize M (Quotient.mk _ d) ≠ 1 := by
    intro heq
    have hfp := pow_faceSize_eq_self M d
    rw [heq, pow_one] at hfp
    have hfst : (M.facePerm d).fst = d.fst := congrArg (fun x : G.Dart ↦ x.fst) hfp
    rw [M.facePerm_fst] at hfst
    exact d.adj.ne hfst.symm
  have hne2 : faceSize M (Quotient.mk _ d) ≠ 2 := by
    intro heq
    have hfp := pow_faceSize_eq_self M d
    rw [heq, pow_two, Equiv.Perm.mul_apply] at hfp
    have hfp1 : M.facePerm d = M.facePerm⁻¹ d := by
      apply M.facePerm.injective; simpa using hfp
    have hrot_fix : M.rot d.symm = d.symm := by
      have h1' : M.facePerm d = d.symm := by
        apply Dart.ext; refine Prod.ext (M.facePerm_fst d) ?_
        calc (M.facePerm d).snd = (M.rot d.symm).snd := rfl
          _ = (M.facePerm (M.facePerm d)).fst := (M.facePerm_fst _).symm
          _ = d.fst := by rw [hfp]
      simpa [PlanarMap.facePerm_apply] using h1'
    exact rot_ne_self_of_cubic hG M d.symm hrot_fix
  omega

/-- Left vertex neighbor `u₁` around `u₀ = d.fst` (`M.rot⁻¹ d = (u₀ → u₁)`). -/
def u1OfDart (M : PlanarMap G) (d : G.Dart) : V := (M.rot⁻¹ d).snd

/-- Explicit unfolding of `u1OfDart`. -/
theorem u1OfDart_def (M : PlanarMap G) (d : G.Dart) : u1OfDart M d = (M.rot⁻¹ d).snd := by rfl

/-- Left vertex neighbor `u₂` around `u₀ = d.fst` (`M.rot d = (u₀ → u₂)`). -/
def u2OfDart (M : PlanarMap G) (d : G.Dart) : V := (M.rot d).snd

/-- Explicit unfolding of `u2OfDart`. -/
theorem u2OfDart_def (M : PlanarMap G) (d : G.Dart) : u2OfDart M d = (M.rot d).snd := by rfl

/-- Left vertex neighbor `v₁` around `v₀ = d.snd` (`M.rot d.symm = (v₀ → v₁)`). -/
def v1OfDart (M : PlanarMap G) (d : G.Dart) : V := (M.rot d.symm).snd

/-- Explicit unfolding of `v1OfDart`. -/
theorem v1OfDart_def (M : PlanarMap G) (d : G.Dart) : v1OfDart M d = (M.rot d.symm).snd := by rfl

/-- Left vertex neighbor `v₂` around `v₀ = d.snd` (`M.rot⁻¹ d.symm = (v₀ → v₂)`). -/
def v2OfDart (M : PlanarMap G) (d : G.Dart) : V := (M.rot⁻¹ d.symm).snd

/-- Explicit unfolding of `v2OfDart`. -/
theorem v2OfDart_def (M : PlanarMap G) (d : G.Dart) :
    v2OfDart M d = (M.rot⁻¹ d.symm).snd := by rfl

theorem adj_u1OfDart (M : PlanarMap G) (d : G.Dart) : G.Adj d.fst (u1OfDart M d) := by
  have hfst : (M.rot⁻¹ d).fst = d.fst := by simpa using (M.rot_fst (M.rot⁻¹ d)).symm
  simp [u1OfDart, ← hfst]

theorem adj_u2OfDart (M : PlanarMap G) (d : G.Dart) : G.Adj d.fst (u2OfDart M d) := by
  have hfst : (M.rot d).fst = d.fst := M.rot_fst d
  simp [u2OfDart, ← hfst]

theorem adj_v1OfDart (M : PlanarMap G) (d : G.Dart) : G.Adj d.snd (v1OfDart M d) :=
  adj_u2OfDart M d.symm

theorem adj_v2OfDart (M : PlanarMap G) (d : G.Dart) : G.Adj d.snd (v2OfDart M d) :=
  adj_u1OfDart M d.symm

theorem u1OfDart_ne_snd (hG : G.IsCubic) (M : PlanarMap G) (d : G.Dart) :
    u1OfDart M d ≠ d.snd := by
  intro heq
  have hfst : (M.rot⁻¹ d).fst = d.fst := by simpa using (M.rot_fst (M.rot⁻¹ d)).symm
  have hdeq : M.rot⁻¹ d = d := by apply Dart.ext; exact Prod.ext hfst heq
  exact rot_ne_self_of_cubic hG M d (by simpa using congrArg M.rot hdeq.symm)

theorem u2OfDart_ne_snd (hG : G.IsCubic) (M : PlanarMap G) (d : G.Dart) :
    u2OfDart M d ≠ d.snd := by
  intro heq
  exact rot_ne_self_of_cubic hG M d (by apply Dart.ext; exact Prod.ext (M.rot_fst d) heq)

theorem u1OfDart_ne_u2OfDart (hG : G.IsCubic) (M : PlanarMap G) (d : G.Dart) :
    u1OfDart M d ≠ u2OfDart M d := by
  intro heq
  have hfst1 : (M.rot⁻¹ d).fst = d.fst := by simpa using (M.rot_fst (M.rot⁻¹ d)).symm
  have hdeq : M.rot⁻¹ d = M.rot d := by
    apply Dart.ext; exact Prod.ext (hfst1.trans (M.rot_fst d).symm) heq
  have hsq : M.rot (M.rot d) = d := by simpa using congrArg M.rot hdeq.symm
  rw [rot_sq_eq_inv_of_cubic hG M d] at hsq
  exact rot_ne_self_of_cubic hG M d (by simpa using congrArg M.rot hsq.symm)

theorem v1OfDart_ne_fst (hG : G.IsCubic) (M : PlanarMap G) (d : G.Dart) :
    v1OfDart M d ≠ d.fst := u2OfDart_ne_snd hG M d.symm

theorem v2OfDart_ne_fst (hG : G.IsCubic) (M : PlanarMap G) (d : G.Dart) :
    v2OfDart M d ≠ d.fst := u1OfDart_ne_snd hG M d.symm

theorem v1OfDart_ne_v2OfDart (hG : G.IsCubic) (M : PlanarMap G) (d : G.Dart) :
    v1OfDart M d ≠ v2OfDart M d := (u1OfDart_ne_u2OfDart hG M d.symm).symm

/-- `M.facePerm` maps `(u₁ → u₀)` to `d = (u₀ → v₀)`. -/
theorem facePerm_u1_eq (M : PlanarMap G) (d : G.Dart) :
    M.facePerm ⟨(u1OfDart M d, d.fst), (adj_u1OfDart M d).symm⟩ = d := by
  have hfst : (M.rot⁻¹ d).fst = d.fst := by simpa using (M.rot_fst (M.rot⁻¹ d)).symm
  have hsymm : (⟨(u1OfDart M d, d.fst), (adj_u1OfDart M d).symm⟩ : G.Dart).symm = M.rot⁻¹ d := by
    apply Dart.ext; exact Prod.ext hfst.symm rfl
  rw [PlanarMap.facePerm_apply, hsymm]
  exact M.rot.apply_symm_apply d

/-- `M.facePerm` maps `(u₂ → u₀)` to `(u₀ → u₁)` in a cubic planar map. -/
theorem facePerm_u2_eq_of_cubic (hG : G.IsCubic) (M : PlanarMap G) (d : G.Dart) :
    M.facePerm ⟨(u2OfDart M d, d.fst), (adj_u2OfDart M d).symm⟩ = M.rot⁻¹ d := by
  have hsymm : (⟨(u2OfDart M d, d.fst), (adj_u2OfDart M d).symm⟩ : G.Dart).symm = M.rot d := by
    apply Dart.ext; exact Prod.ext (M.rot_fst d).symm rfl
  rw [PlanarMap.facePerm_apply, hsymm, rot_sq_eq_inv_of_cubic hG M d]

/-- **Definition 4 (`manuscript.tex:542-548`)**: edge neighbors of edge `e` in `Π`. -/
noncomputable def edgeNeighbors (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) :
    Finset (FaceId 𝒢.M) :=
  have _ := Classical.propDecidable
  𝒢.innerFaces.filter fun f ↦ ∃ d : 𝒢.G.Dart, s(d.fst, d.snd) = e ∧ Quotient.mk _ d = f

/-- **Definition 4 (`manuscript.tex:545-547`)**: vertex neighbors of edge `e` in `Π`. -/
noncomputable def vertexNeighbors (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) :
    Finset (FaceId 𝒢.M) :=
  have _ := Classical.propDecidable
  𝒢.innerFaces.filter fun f ↦
    ∃ d : 𝒢.G.Dart, d.snd ∈ e ∧ d.fst ∉ e ∧ (𝒢.M.facePerm d).snd ∉ e ∧ Quotient.mk _ d = f

/-- Combined set of edge and vertex neighbors of `e` in `Π`. -/
noncomputable def allNeighbors (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) :
    Finset (FaceId 𝒢.M) :=
  have _ := Classical.propDecidable
  edgeNeighbors 𝒢 e ∪ vertexNeighbors 𝒢 e

theorem allNeighbors_eq_union (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts)
    [DecidableEq (FaceId 𝒢.M)] :
    allNeighbors 𝒢 e = edgeNeighbors 𝒢 e ∪ vertexNeighbors 𝒢 e := by
  rw [allNeighbors]
  ext f
  simp only [Finset.mem_union]

@[simp]
theorem mem_edgeNeighbors_iff (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) (f : FaceId 𝒢.M) :
    f ∈ edgeNeighbors 𝒢 e ↔
      f ∈ 𝒢.innerFaces ∧ ∃ d : 𝒢.G.Dart, s(d.fst, d.snd) = e ∧ Quotient.mk _ d = f := by
  classical
  simp only [edgeNeighbors, Finset.mem_filter]

@[simp]
theorem mem_vertexNeighbors_iff (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) (f : FaceId 𝒢.M) :
    f ∈ vertexNeighbors 𝒢 e ↔
      f ∈ 𝒢.innerFaces ∧
        ∃ d : 𝒢.G.Dart, d.snd ∈ e ∧ d.fst ∉ e ∧ (𝒢.M.facePerm d).snd ∉ e ∧ Quotient.mk _ d = f := by
  classical
  simp only [vertexNeighbors, Finset.mem_filter]

/-- **Lemma 1 (`arXiv:2101.00966v2`, `manuscript.tex:556-562`)**, with wording repaired from
"vertex ... vertex" to "edge ... vertex": an edge `e` has at most `4` distinct neighbors (`≤ 2`
edge neighbors and `≤ 2` vertex neighbors), and if it has `4` distinct neighbors then `2` are
edge neighbors and `2` are vertex neighbors (and disjoint). -/
theorem lemma_one_neighbors (𝒢 : CombinatorialFoam) {d : 𝒢.G.Dart} :
    let e := s(d.fst, d.snd)
    (edgeNeighbors 𝒢 e).card ≤ 2 ∧
    (vertexNeighbors 𝒢 e).card ≤ 2 ∧
    (allNeighbors 𝒢 e).card ≤ 4 ∧
    ((allNeighbors 𝒢 e).card = 4 →
      (edgeNeighbors 𝒢 e).card = 2 ∧
      (vertexNeighbors 𝒢 e).card = 2 ∧
      Disjoint (edgeNeighbors 𝒢 e) (vertexNeighbors 𝒢 e)) := by
  classical
  intro e
  have hedge_sub : edgeNeighbors 𝒢 e ⊆ {Quotient.mk _ d, Quotient.mk _ d.symm} := by
    intro f hf
    rw [mem_edgeNeighbors_iff] at hf
    rcases hf.2 with ⟨d', hd', rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases Sym2.eq_iff.mp hd' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (congrArg (Quotient.mk _) (by apply Dart.ext; exact Prod.ext h1 h2))
    · exact Or.inr (congrArg (Quotient.mk _) (by apply Dart.ext; exact Prod.ext h1 h2))
  let du : 𝒢.G.Dart := ⟨(u2OfDart 𝒢.M d, d.fst), (adj_u2OfDart 𝒢.M d).symm⟩
  let dv : 𝒢.G.Dart := ⟨(v1OfDart 𝒢.M d, d.snd), (adj_v1OfDart 𝒢.M d).symm⟩
  have hvert_sub : vertexNeighbors 𝒢 e ⊆ {Quotient.mk _ du, Quotient.mk _ dv} := by
    intro f hf
    rw [mem_vertexNeighbors_iff] at hf
    rcases hf.2 with ⟨d', hd'_snd, hd'_fst, hfp_snd, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases Sym2.mem_iff.mp hd'_snd with hfst | hsnd
    · have hd'_symm_fst : d'.symm.fst = d.fst := hfst
      rcases rot_orbit_of_cubic 𝒢.cubic 𝒢.M hd'_symm_fst with h | h | h
      · exact (hd'_fst (by
          have : d' = d.symm := by simpa using congrArg Dart.symm h
          rw [this]; exact Sym2.mem_mk_right d.fst d.snd)).elim
      · have hrot_d' : d'.symm = 𝒢.M.rot d := h
        refine Or.inl (congrArg (Quotient.mk _) (by
          apply Dart.ext
          exact Prod.ext (by change d'.fst = (𝒢.M.rot d).snd; rw [← hrot_d']; rfl) hfst))
      · have hrot_eq : 𝒢.M.rot d'.symm = d := by simpa using congrArg 𝒢.M.rot h
        have hsnd_mem : (𝒢.M.facePerm d').snd ∈ e := by
          rw [PlanarMap.facePerm_apply, hrot_eq]; exact Sym2.mem_mk_right d.fst d.snd
        exact (hfp_snd hsnd_mem).elim
    · have hd'_symm_fst : d'.symm.fst = d.symm.fst := hsnd
      rcases rot_orbit_of_cubic 𝒢.cubic 𝒢.M hd'_symm_fst with h | h | h
      · exact (hd'_fst (by
          have : d' = d := by simpa using congrArg Dart.symm h
          rw [this]; exact Sym2.mem_mk_left d.fst d.snd)).elim
      · have hrot_d' : d'.symm = 𝒢.M.rot d.symm := h
        refine Or.inr (congrArg (Quotient.mk _) (by
          apply Dart.ext
          exact Prod.ext (by change d'.fst = (𝒢.M.rot d.symm).snd; rw [← hrot_d']; rfl) hsnd))
      · have hrot_eq : 𝒢.M.rot d'.symm = d.symm := by simpa using congrArg 𝒢.M.rot h
        have hsnd_mem : (𝒢.M.facePerm d').snd ∈ e := by
          rw [PlanarMap.facePerm_apply, hrot_eq]; exact Sym2.mem_mk_left d.fst d.snd
        exact (hfp_snd hsnd_mem).elim
  have h1 : (edgeNeighbors 𝒢 e).card ≤ 2 :=
    (Finset.card_le_card hedge_sub).trans (Finset.card_le_two)
  have h2 : (vertexNeighbors 𝒢 e).card ≤ 2 :=
    (Finset.card_le_card hvert_sub).trans (Finset.card_le_two)
  have hall : (allNeighbors 𝒢 e).card ≤ 4 := by
    rw [allNeighbors_eq_union]
    have hu := Finset.card_union_le (edgeNeighbors 𝒢 e) (vertexNeighbors 𝒢 e)
    omega
  refine ⟨h1, h2, hall, fun h4 ↦ ?_⟩
  rw [allNeighbors_eq_union] at h4
  have hu := Finset.card_union_add_card_inter (edgeNeighbors 𝒢 e) (vertexNeighbors 𝒢 e)
  have hinter0 : (edgeNeighbors 𝒢 e ∩ vertexNeighbors 𝒢 e).card = 0 := by omega
  refine ⟨by omega, by omega,
    Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp hinter0)⟩

/-- **Repaired Definition 5 (`manuscript.tex:581`)**: a **typical interior edge** is an interior
edge with `4` distinct neighbors (`2` edge neighbors and `2` vertex neighbors). -/
def IsTypicalInteriorEdge (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) : Prop :=
  ∃ d : 𝒢.G.Dart, s(d.fst, d.snd) = e ∧
    ¬ 𝒢.isBoundaryVertex d.fst ∧ ¬ 𝒢.isBoundaryVertex d.snd ∧
    (allNeighbors 𝒢 e).card = 4

/-- Explicit unfolding of `IsTypicalInteriorEdge`. -/
theorem isTypicalInteriorEdge_def (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) :
    IsTypicalInteriorEdge 𝒢 e ↔
      ∃ d : 𝒢.G.Dart, s(d.fst, d.snd) = e ∧
        ¬ 𝒢.isBoundaryVertex d.fst ∧ ¬ 𝒢.isBoundaryVertex d.snd ∧
        (allNeighbors 𝒢 e).card = 4 :=
  Iff.rfl

/-- **Repaired Definition 5 (`manuscript.tex:583-591`)**: a **typical boundary edge** has either
(a) exactly one vertex on `∂S`, two edge neighbors, and one disjoint vertex neighbor, or
(b) both vertices on `∂S`, two edge neighbors, and no vertex neighbors. -/
def IsTypicalBoundaryEdge (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) : Prop :=
  ∃ d : 𝒢.G.Dart, s(d.fst, d.snd) = e ∧
    (((𝒢.isBoundaryVertex d.fst ≠ 𝒢.isBoundaryVertex d.snd) ∧
      (edgeNeighbors 𝒢 e).card = 2 ∧ (vertexNeighbors 𝒢 e).card = 1 ∧
      Disjoint (edgeNeighbors 𝒢 e) (vertexNeighbors 𝒢 e)) ∨
    (𝒢.isBoundaryVertex d.fst ∧ 𝒢.isBoundaryVertex d.snd ∧
      (edgeNeighbors 𝒢 e).card = 2 ∧ (vertexNeighbors 𝒢 e).card = 0))

/-- Explicit unfolding of `IsTypicalBoundaryEdge`. -/
theorem isTypicalBoundaryEdge_def (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) :
    IsTypicalBoundaryEdge 𝒢 e ↔
      ∃ d : 𝒢.G.Dart, s(d.fst, d.snd) = e ∧
        (((𝒢.isBoundaryVertex d.fst ≠ 𝒢.isBoundaryVertex d.snd) ∧
          (edgeNeighbors 𝒢 e).card = 2 ∧ (vertexNeighbors 𝒢 e).card = 1 ∧
          Disjoint (edgeNeighbors 𝒢 e) (vertexNeighbors 𝒢 e)) ∨
        (𝒢.isBoundaryVertex d.fst ∧ 𝒢.isBoundaryVertex d.snd ∧
          (edgeNeighbors 𝒢 e).card = 2 ∧ (vertexNeighbors 𝒢 e).card = 0)) :=
  Iff.rfl

/-- **Repaired Definition 5 (`manuscript.tex:592-593`)**: typical edges of `𝒢`. -/
def IsTypicalEdge (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) : Prop :=
  IsTypicalInteriorEdge 𝒢 e ∨ IsTypicalBoundaryEdge 𝒢 e

/-- Explicit unfolding of `IsTypicalEdge`. -/
theorem isTypicalEdge_def (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) :
    IsTypicalEdge 𝒢 e ↔ IsTypicalInteriorEdge 𝒢 e ∨ IsTypicalBoundaryEdge 𝒢 e :=
  Iff.rfl

/-- **Repaired Definition 6 (`manuscript.tex:610-615`)**: a typical edge `e` is **rupturable**
(`e ∈ ℛ(𝒢)`) if both vertex neighbors (when present) have `≥ 4` sides, at least one edge neighbor
has `≥ 4` sides, smoothed neighbor pairs are non-adjacent and distinct, and `outer` retains `≥ 3`
vertices after removing boundary endpoints of `e`. -/
def IsRupturable (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) : Prop :=
  have _ := Classical.propDecidable
  IsTypicalEdge 𝒢 e ∧
  (∀ f ∈ vertexNeighbors 𝒢 e, 4 ≤ faceSize 𝒢.M f) ∧
  (∃ f ∈ edgeNeighbors 𝒢 e, 4 ≤ faceSize 𝒢.M f) ∧
  (∀ d : 𝒢.G.Dart, s(d.fst, d.snd) = e →
    ¬ 𝒢.G.Adj (u1OfDart 𝒢.M d) (u2OfDart 𝒢.M d) ∧
    ¬ 𝒢.G.Adj (v1OfDart 𝒢.M d) (v2OfDart 𝒢.M d) ∧
    s(u1OfDart 𝒢.M d, u2OfDart 𝒢.M d) ≠ s(v1OfDart 𝒢.M d, v2OfDart 𝒢.M d) ∧
    3 + (if 𝒢.isBoundaryVertex d.fst then 1 else 0) +
      (if 𝒢.isBoundaryVertex d.snd then 1 else 0) ≤ 𝒢.outer.length)

/-- Explicit unfolding of `IsRupturable`. -/
theorem isRupturable_def (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) :
    IsRupturable 𝒢 e ↔
      have _ := Classical.propDecidable
      IsTypicalEdge 𝒢 e ∧
      (∀ f ∈ vertexNeighbors 𝒢 e, 4 ≤ faceSize 𝒢.M f) ∧
      (∃ f ∈ edgeNeighbors 𝒢 e, 4 ≤ faceSize 𝒢.M f) ∧
      (∀ d : 𝒢.G.Dart, s(d.fst, d.snd) = e →
        ¬ 𝒢.G.Adj (u1OfDart 𝒢.M d) (u2OfDart 𝒢.M d) ∧
        ¬ 𝒢.G.Adj (v1OfDart 𝒢.M d) (v2OfDart 𝒢.M d) ∧
        s(u1OfDart 𝒢.M d, u2OfDart 𝒢.M d) ≠ s(v1OfDart 𝒢.M d, v2OfDart 𝒢.M d) ∧
        3 + (if 𝒢.isBoundaryVertex d.fst then 1 else 0) +
          (if 𝒢.isBoundaryVertex d.snd then 1 else 0) ≤ 𝒢.outer.length) :=
  Iff.rfl

/-- The finite set $\mathcal{R}(\mathcal{G})$ of rupturable edges of `𝒢`. -/
noncomputable def rupturableEdges (𝒢 : CombinatorialFoam) : Finset (Sym2 𝒢.verts) :=
  have _ : Fintype 𝒢.G.edgeSet := Fintype.ofFinite 𝒢.G.edgeSet
  have _ := Classical.propDecidable
  𝒢.G.edgeFinset.filter fun e ↦ IsRupturable 𝒢 e

@[simp]
theorem mem_rupturableEdges_iff (𝒢 : CombinatorialFoam) (e : Sym2 𝒢.verts) :
    e ∈ rupturableEdges 𝒢 ↔ e ∈ 𝒢.G.edgeSet ∧ IsRupturable 𝒢 e := by
  classical
  simp only [rupturableEdges, Finset.mem_filter, mem_edgeFinset]

end NeighborsAndRupturability

end Papers.arxiv_2101_00966
