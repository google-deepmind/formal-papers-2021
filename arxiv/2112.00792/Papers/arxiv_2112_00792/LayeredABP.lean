module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Circuit.Arithmetic.Border
public import Papers.arxiv_2112_00792.BideterminantReduction

import Papers.arxiv_2112_00792.Border

import CslibFrontier.Foundations.LinearAlgebra.Matrix.BranchingProgramDeterminant
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Layered Algebraic Branching Programs and Laurent-Series Order Calculus

This module defines layered algebraic branching programs (`LayeredABP`), proves homogenization
(`abp_to_hom_abp`, `lem:abp to hom abp`) and Valiant-style determinant conversion with unit
leading principal minors (`abp_to_det`, `lem:abp to det`), and provides Laurent-series exponent
scaling (`scaleLaurentSeries`) and order-bound calculus (`OrderGe`) reused across the
determinantal and Pfaffian ideal hardness reductions.
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Cslib.Circuits.Arithmetic
open scoped Matrix LaurentSeries LaurentPolynomial

section LayeredABP

/-- A layered algebraic branching program on `m` vertices (with `0 < m`), numbered in topological
order so that vertex `0` is the source, vertex `m - 1` is the sink, every edge goes strictly
forward (`i < j`) between consecutive layers, and every edge weight is affine-linear
(`totalDegree ≤ 1`). -/
structure LayeredABP (K : Type*) [CommRing K] (σ : Type*) (m : ℕ) where
  /-- At least one vertex (`s` and `t`). -/
  hm : 0 < m
  /-- Weighted adjacency matrix with affine-linear entries. -/
  adj : Matrix (Fin m) (Fin m) (MvPolynomial σ K)
  /-- Every edge weight has total degree at most `1`. -/
  adj_deg : ∀ i j, (adj i j).totalDegree ≤ 1
  /-- Topological ordering: no edge `i → j` with `j ≤ i`. -/
  strictUpper : ∀ i j, j ≤ i → adj i j = 0
  /-- Layer assignment of vertices. -/
  layer : Fin m → ℕ
  /-- The source vertex `0` sits at layer `0`. -/
  layer_source : layer ⟨0, hm⟩ = 0
  /-- Every nonzero edge advances the layer by `1`. -/
  layer_edge : ∀ i j, adj i j ≠ 0 → layer j = layer i + 1

namespace LayeredABP

variable {K : Type*} [CommRing K] {σ : Type*} {m : ℕ}

/-- Recursive value computed at vertex `i` of a `LayeredABP`, defined by strong recursion on `i.1`.
-/
noncomputable def valAux (P : LayeredABP K σ m) : ∀ (i : ℕ), i < m → MvPolynomial σ K :=
  fun i hi =>
    (if i = 0 then 1 else 0) +
      ∑ j : Fin m, if _hji : j.1 < i then P.valAux j.1 j.2 * P.adj j ⟨i, hi⟩ else 0
termination_by i => i

/-- The polynomial computed at vertex `i : Fin m` of `P`. -/
@[expose] noncomputable def val (P : LayeredABP K σ m) (i : Fin m) : MvPolynomial σ K :=
  P.valAux i.1 i.2

theorem val_eq (P : LayeredABP K σ m) (i : Fin m) :
    P.val i = (if i.1 = 0 then 1 else 0) +
      ∑ j : Fin m, if j.1 < i.1 then P.val j * P.adj j i else 0 := by
  change P.valAux i.1 i.2 = _
  rw [valAux]
  rfl

/-- The path-weight vector `P.val` satisfies the Bellman equation `q = e_0 + q ᵥ* adj`. -/
theorem val_eq_single_add_vecMul (P : LayeredABP K σ m) :
    P.val = Pi.single ⟨0, P.hm⟩ (1 : MvPolynomial σ K) + P.val ᵥ* P.adj := by
  funext i
  rw [val_eq, Pi.add_apply, Pi.single_apply, Matrix.vecMul, dotProduct]
  congr 1
  · by_cases h : i.1 = 0
    · have hi : i = ⟨0, P.hm⟩ := Fin.ext h
      simp [hi]
    · have hi : i ≠ ⟨0, P.hm⟩ := fun heq => h (congrArg Fin.val heq)
      simp [h, hi]
  · refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hlt
    · rfl
    · rw [P.strictUpper j i (not_lt.1 hlt), mul_zero]

/-- The polynomial computed by a layered ABP (the value at the sink vertex `m - 1`). -/
@[expose] noncomputable def eval (P : LayeredABP K σ m) : MvPolynomial σ K :=
  P.val ⟨m - 1, Nat.sub_lt P.hm Nat.zero_lt_one⟩

theorem eval_def (P : LayeredABP K σ m) :
    P.eval = P.val ⟨m - 1, Nat.sub_lt P.hm Nat.zero_lt_one⟩ := rfl

/-- Uniqueness of solutions to the acyclic Bellman equation `q = e_0 + q ᵥ* P.adj`. -/
theorem val_unique (P : LayeredABP K σ m) {q : Fin m → MvPolynomial σ K}
    (hq : q = Pi.single ⟨0, P.hm⟩ (1 : MvPolynomial σ K) + q ᵥ* P.adj) : q = P.val := by
  funext i
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strongRecOn with
  | ind k ih =>
    have hq_k := congrFun hq ⟨k, hk⟩
    rw [Pi.add_apply, Matrix.vecMul, dotProduct] at hq_k
    rw [hq_k, val_eq]
    congr 1
    · by_cases hk0 : k = 0
      · subst hk0; simp
      · have hne : (⟨k, hk⟩ : Fin m) ≠ ⟨0, P.hm⟩ := fun h => hk0 (congrArg Fin.val h)
        simp [hk0, hne]
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hlt
      · rw [ih j.1 hlt j.2]
      · rw [P.strictUpper j ⟨k, hk⟩ (not_lt.1 hlt), mul_zero]

/-- Padding a layered ABP on `m` vertices to `r ≥ m` vertices without changing its computed
polynomial. -/
noncomputable def pad (P : LayeredABP K σ m) {r : ℕ} (hmr : m ≤ r) : LayeredABP K σ r :=
  have hr_pos : 0 < r := lt_of_lt_of_le P.hm hmr
  if h1 : m = 1 then
    if hr1 : r = 1 then
      { hm := hr_pos
        adj := 0
        adj_deg := fun _ _ => by simp
        strictUpper := fun _ _ _ => rfl
        layer := fun _ => 0
        layer_source := rfl
        layer_edge := fun _ _ h => absurd rfl h }
    else
      { hm := hr_pos
        adj := Matrix.single ⟨0, hr_pos⟩ ⟨r - 1, Nat.sub_lt hr_pos Nat.zero_lt_one⟩ 1
        adj_deg := fun i j => by
          simp only [Matrix.single, Matrix.of_apply]
          split_ifs <;> simp
        strictUpper := fun i j hji => by
          simp only [Matrix.single, Matrix.of_apply]
          split_ifs with h
          · exfalso
            have hi : 0 = i.1 := congrArg Fin.val h.1
            have hj : r - 1 = j.1 := congrArg Fin.val h.2
            have : j.1 ≤ i.1 := hji
            omega
          · rfl
        layer := fun i => if i.1 = r - 1 then 1 else 0
        layer_source := by simp [show (0 : ℕ) ≠ r - 1 by omega]
        layer_edge := fun i j hij => by
          simp only [Matrix.single, Matrix.of_apply] at hij
          split_ifs at hij with h
          · have hi : i.1 = 0 := (congrArg Fin.val h.1).symm
            have hj : j.1 = r - 1 := (congrArg Fin.val h.2).symm
            have h0ne : (0 : ℕ) ≠ r - 1 := by omega
            simp [hi, hj, h0ne]
          · exact absurd rfl hij }
  else
    let toOld : Fin r → Option (Fin m) := fun i =>
      if hlt : i.1 < m - 1 then some ⟨i.1, by omega⟩
      else if i.1 = r - 1 then some ⟨m - 1, Nat.sub_lt P.hm Nat.zero_lt_one⟩
      else none
    { hm := hr_pos
      adj := Matrix.of fun i j =>
        match toOld i, toOld j with
        | some a, some b => P.adj a b
        | _, _ => 0
      adj_deg := fun i j => by
        simp only [Matrix.of_apply]
        cases toOld i <;> cases toOld j <;> simp [P.adj_deg]
      strictUpper := fun i j hji => by
        simp only [Matrix.of_apply]
        have hmono : ∀ a b, toOld i = some a → toOld j = some b → j ≤ i → b ≤ a := by
          intro a b ha hb hle
          simp only [toOld] at ha hb
          split_ifs at ha with h1i h2i <;> split_ifs at hb with h1j h2j
          · cases ha; cases hb; exact hle
          · exfalso; have : j.1 ≤ i.1 := hle; omega
          · cases ha; cases hb
            change j.1 ≤ m - 1; omega
          · cases ha; cases hb; exact le_rfl
        cases ha : toOld i with
        | none => rfl
        | some a =>
          cases hb : toOld j with
          | none => rfl
          | some b => exact P.strictUpper a b (hmono a b ha hb hji)
      layer := fun i =>
        match toOld i with
        | some a => P.layer a
        | none => 0
      layer_source := by
        have hm2 : 2 ≤ m := by have := P.hm; omega
        have h0 : (0 : ℕ) < m - 1 := by omega
        simp only [toOld, h0, ↓reduceDIte]
        exact P.layer_source
      layer_edge := fun i j hij => by
        simp only [Matrix.of_apply] at hij
        cases ha : toOld i with
        | none => simp [ha] at hij
        | some a =>
          cases hb : toOld j with
          | none => simp [ha, hb] at hij
          | some b =>
            simp only [ha, hb] at hij ⊢
            exact P.layer_edge a b hij }

theorem pad_eval (P : LayeredABP K σ m) {r : ℕ} (hmr : m ≤ r) :
    (P.pad hmr).eval = P.eval := by
  have hr_pos : 0 < r := lt_of_lt_of_le P.hm hmr
  by_cases h1 : m = 1
  · have hP : P.eval = 1 := by
      have hm0 : m - 1 = 0 := by omega
      simp [eval, val_eq, hm0]
    rw [hP]
    by_cases hr1 : r = 1
    · rw [eval, val_eq]
      have hr0 : r - 1 = 0 := by omega
      simp [hr0]
    · unfold pad
      simp only [h1, ↓reduceDIte, hr1]
      let P' : LayeredABP K σ r :=
        { hm := hr_pos
          adj := Matrix.single ⟨0, hr_pos⟩ ⟨r - 1, Nat.sub_lt hr_pos Nat.zero_lt_one⟩ 1
          adj_deg := fun i j => by
            simp only [Matrix.single, Matrix.of_apply]
            split_ifs <;> simp
          strictUpper := fun i j hji => by
            simp only [Matrix.single, Matrix.of_apply]
            split_ifs with h
            · exfalso
              have hi : 0 = i.1 := congrArg Fin.val h.1
              have hj : r - 1 = j.1 := congrArg Fin.val h.2
              have : j.1 ≤ i.1 := hji
              omega
            · rfl
          layer := fun i => if i.1 = r - 1 then 1 else 0
          layer_source := by simp [show (0 : ℕ) ≠ r - 1 by omega]
          layer_edge := fun i j hij => by
            simp only [Matrix.single, Matrix.of_apply] at hij
            split_ifs at hij with h
            · have hi : i.1 = 0 := (congrArg Fin.val h.1).symm
              have hj : j.1 = r - 1 := (congrArg Fin.val h.2).symm
              have h0ne : (0 : ℕ) ≠ r - 1 := by omega
              simp [hi, hj, h0ne]
            · exact absurd rfl hij }
      change P'.eval = 1
      let q : Fin r → MvPolynomial σ K := fun i =>
        if i.1 = 0 ∨ i.1 = r - 1 then 1 else 0
      have hq : q = Pi.single ⟨0, P'.hm⟩ (1 : MvPolynomial σ K) + q ᵥ* P'.adj := by
        funext i
        rw [Pi.add_apply, Pi.single_apply, Matrix.vecMul, dotProduct]
        have hdot : (∑ j : Fin r, q j * P'.adj j i) = if i.1 = r - 1 then 1 else 0 := by
          rw [Finset.sum_eq_single ⟨0, P'.hm⟩]
          · by_cases hi : i.1 = r - 1
            · have hi' : (⟨r - 1, Nat.sub_lt hr_pos Nat.zero_lt_one⟩ : Fin r) = i :=
                Fin.ext hi.symm
              simp [q, P', Matrix.single, hi, hi']
            · have hi' : (⟨r - 1, Nat.sub_lt hr_pos Nat.zero_lt_one⟩ : Fin r) ≠ i :=
                fun h => hi (congrArg Fin.val h).symm
              simp [q, P', Matrix.single, hi, hi']
          · intro j _ hj
            have hj' : (⟨0, hr_pos⟩ : Fin r) ≠ j := Ne.symm hj
            simp [P', Matrix.single, hj']
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hdot]
        by_cases h0 : i.1 = 0
        · have hi0 : i = ⟨0, P'.hm⟩ := Fin.ext h0
          have hne : (0 : ℕ) ≠ r - 1 := by omega
          simp [q, hi0, hne]
        · have hi0 : i ≠ ⟨0, P'.hm⟩ := fun h => h0 (congrArg Fin.val h)
          by_cases hr : i.1 = r - 1 <;> simp [q, h0, hi0, hr]
      have hval := P'.val_unique hq
      change P'.val ⟨r - 1, _⟩ = 1
      rw [← hval]
      simp [q]
  · have hm2 : 2 ≤ m := by have := P.hm; omega
    let toOld : Fin r → Option (Fin m) := fun i =>
      if hlt : i.1 < m - 1 then some ⟨i.1, by omega⟩
      else if i.1 = r - 1 then some ⟨m - 1, Nat.sub_lt P.hm Nat.zero_lt_one⟩
      else none
    let q : Fin r → MvPolynomial σ K := fun i =>
      match toOld i with
      | some a => P.val a
      | none => 0
    have hq_eq : q = (P.pad hmr).val := by
      unfold pad; simp only [h1, ↓reduceDIte]
      refine LayeredABP.val_unique _ ?_
      funext i
      rw [Pi.add_apply, Pi.single_apply, Matrix.vecMul, dotProduct]
      have h0 : (0 : ℕ) < m - 1 := by omega
      cases hi : toOld i with
      | none =>
        have hi0 : i ≠ ⟨0, hr_pos⟩ := by
          intro heq; subst heq; simp [toOld, h0] at hi
        simp only [q, hi, hi0, ↓reduceIte, zero_add]
        symm
        refine Finset.sum_eq_zero fun j _ => ?_
        change (match toOld j with | some a => P.val a | none => 0) *
          (match toOld j, toOld i with | some a, some b => P.adj a b | _, _ => 0) = 0
        simp [hi]
      | some a =>
        simp only [q, hi]
        have hP := congrFun P.val_eq_single_add_vecMul a
        rw [Pi.add_apply, Pi.single_apply, Matrix.vecMul, dotProduct] at hP
        rw [hP]
        congr 1
        · have hiff : a = ⟨0, P.hm⟩ ↔ i = ⟨0, hr_pos⟩ := by
            constructor
            · intro ha
              simp only [toOld] at hi
              split_ifs at hi with hlt hlast
              · cases hi
                exact Fin.ext (congrArg (Fin.val (n := m)) ha)
              · cases hi
                exfalso
                have := congrArg (Fin.val (n := m)) ha
                simp at this; omega
            · intro hi0; subst hi0; simp only [toOld, h0, ↓reduceDIte] at hi; cases hi; rfl
          simp [hiff]
        · let emb : Fin m → Fin r := fun b =>
            if hb : b.1 < m - 1 then ⟨b.1, by omega⟩ else ⟨r - 1, Nat.sub_lt hr_pos Nat.zero_lt_one⟩
          have hemb_toOld : ∀ b : Fin m, toOld (emb b) = some b := fun b => by
            by_cases hb : b.1 < m - 1
            · simp [emb, hb, toOld]
            · have hb_eq : b.1 = m - 1 := by omega
              have hnot : ¬ (r - 1 < m - 1) := by omega
              simp only [emb, hb, ↓reduceDIte, toOld, hnot, ↓reduceIte]
              exact congrArg some (Fin.ext hb_eq.symm)
          have hemb_inj : Function.Injective emb := fun b₁ b₂ h => by
            have := congrArg toOld h
            rw [hemb_toOld, hemb_toOld] at this
            exact Option.some.inj this
          symm
          rw [← Finset.sum_subset (s₁ := Finset.univ.image emb) (Finset.subset_univ _)]
          · rw [Finset.sum_image (fun _ _ _ _ h => hemb_inj h)]
            refine Finset.sum_congr rfl fun b _ => ?_
            change (match toOld (emb b) with | some x => P.val x | none => 0) *
              (match toOld (emb b), toOld i with | some x, some y => P.adj x y | _, _ => 0) = _
            simp [hemb_toOld, hi]
          · intro j _ hj
            change (match toOld j with | some x => P.val x | none => 0) *
              (match toOld j, toOld i with | some x, some y => P.adj x y | _, _ => 0) = 0
            cases hto : toOld j with
            | none => simp
            | some b =>
              exfalso
              apply hj
              rw [Finset.mem_image]
              refine ⟨b, Finset.mem_univ _, ?_⟩
              simp only [toOld] at hto
              split_ifs at hto with hlt hlast
              · cases hto; simp [emb, hlt]
              · cases hto
                have hnot : ¬ (m - 1 < m - 1) := lt_irrefl _
                simp only [emb, hnot, ↓reduceDIte]
                exact Fin.ext hlast.symm
    change (P.pad hmr).val ⟨r - 1, Nat.sub_lt hr_pos Nat.zero_lt_one⟩ =
      P.val ⟨m - 1, Nat.sub_lt P.hm Nat.zero_lt_one⟩
    rw [← hq_eq]
    have hnot : ¬ (r - 1 < m - 1) := by omega
    simp [q, toOld, hnot]

/-! ### Lemma `lem:abp to hom abp`: homogenizing a layered ABP -/

/-- Homogenization of an affine-linear polynomial `p ∈ MvPolynomial σ K` using a fresh variable
`none : Option σ`. -/
@[expose] noncomputable def homLin (p : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  MvPolynomial.C (p.coeff 0) * MvPolynomial.X none +
    ∑ v ∈ p.vars, MvPolynomial.C (p.coeff (Finsupp.single v 1)) * MvPolynomial.X (some v)

theorem homLin_zero : homLin (0 : MvPolynomial σ K) = 0 := by
  simp [homLin]

theorem homLin_isHomogeneous (p : MvPolynomial σ K) : (homLin p).IsHomogeneous 1 := by
  unfold homLin
  refine IsHomogeneous.add ?_ ?_
  · exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _) |> fun h => by simpa using h
  · refine IsHomogeneous.sum _ _ _ fun v _ => ?_
    exact (isHomogeneous_C _ _).mul (isHomogeneous_X _ _) |> fun h => by simpa using h

theorem homLin_totalDegree_le (p : MvPolynomial σ K) : (homLin p).totalDegree ≤ 1 :=
  (homLin_isHomogeneous p).totalDegree_le

/-- Evaluating `z ↦ 1` on `homLin p` recovers `p` whenever `p.totalDegree ≤ 1`. -/
theorem eval_one_homLin {p : MvPolynomial σ K} (hp : p.totalDegree ≤ 1) :
    MvPolynomial.eval₂ MvPolynomial.C (Option.elim · 1 MvPolynomial.X) (homLin p) = p := by
  classical
  have h1 : MvPolynomial.eval₂ MvPolynomial.C (Option.elim · 1 MvPolynomial.X) (homLin p) =
      MvPolynomial.C (p.coeff 0) +
        ∑ v ∈ p.vars, MvPolynomial.C (p.coeff (Finsupp.single v 1)) * MvPolynomial.X v := by
    simp [homLin, MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_sum]
  rw [h1]
  ext e
  by_cases he : e = 0
  · subst he
    simp [MvPolynomial.coeff_C, MvPolynomial.coeff_X]
  · have hdeg : e ∈ p.support → e.sum (fun _ k => k) = 1 := by
      intro hmem
      have hle : e.sum (fun _ k => k) ≤ 1 := le_trans (MvPolynomial.le_totalDegree hmem) hp
      have hpos : 0 < e.sum (fun _ k => k) := by
        by_contra h0
        have hsum0 : e.sum (fun _ k => k) = 0 := Nat.eq_zero_of_not_pos h0
        apply he
        ext v
        have hle' : e v ≤ e.sum (fun _ k => k) := by
          by_cases hv : v ∈ e.support
          · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hv
          · simp [Finsupp.notMem_support_iff.1 hv]
        change e v = 0
        omega
      omega
    by_cases hmem : e ∈ p.support
    · have hsum1 := hdeg hmem
      have hcard : e.support.card = 1 := by
        have hge : 1 ≤ e.support.card := Finset.one_le_card.2 (Finsupp.support_nonempty_iff.2 he)
        have hle : e.support.card ≤ e.sum (fun _ k => k) := by
          calc e.support.card = ∑ _v ∈ e.support, 1 := by simp
            _ ≤ ∑ v ∈ e.support, e v :=
              Finset.sum_le_sum fun v hv => Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hv)
        omega
      obtain ⟨v₀, hv₀⟩ := Finset.card_eq_one.1 hcard
      have hev₀ : e v₀ = 1 := by
        have : e.sum (fun _ k => k) = e v₀ := by simp [Finsupp.sum, hv₀]
        omega
      have he_eq : e = Finsupp.single v₀ 1 := by
        ext v
        by_cases hvv : v = v₀
        · subst hvv; simp [hev₀]
        · have hnot : v ∉ e.support := by simp [hv₀, hvv]
          simp [Finsupp.notMem_support_iff.1 hnot, hvv]
      have hv₀_vars : v₀ ∈ p.vars := by
        rw [MvPolynomial.mem_vars_iff_mem_support]
        exact ⟨e, hmem, by rw [hv₀]; simp⟩
      rw [he_eq]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      have h0ne : (0 : σ →₀ ℕ) ≠ Finsupp.single v₀ 1 := by
        intro h; have := DFunLike.congr_fun h v₀; simp at this
      simp only [h0ne, ↓reduceIte, zero_add]
      rw [Finset.sum_eq_single v₀]
      · simp
      · intro v _ hvv
        have hne : Finsupp.single v 1 ≠ Finsupp.single v₀ 1 := fun h => by
          have := DFunLike.congr_fun h v; simp [hvv] at this
        simp [hne]
      · intro h; exact absurd hv₀_vars h
    · have hp0 : p.coeff e = 0 := MvPolynomial.notMem_support_iff.1 hmem
      rw [hp0]
      simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      simp only [Ne.symm he, ↓reduceIte, zero_add]
      refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs with hsingle
      · rw [hsingle, hp0, zero_mul]
      · rw [mul_zero]

/-- Homogenizing every edge of a layered ABP with a fresh variable `none : Option σ`. -/
noncomputable def hom (P : LayeredABP K σ m) : LayeredABP K (Option σ) m where
  hm := P.hm
  adj := Matrix.of fun i j => homLin (P.adj i j)
  adj_deg i j := homLin_totalDegree_le (P.adj i j)
  strictUpper i j hji := by simp [P.strictUpper i j hji, homLin_zero]
  layer := P.layer
  layer_source := P.layer_source
  layer_edge i j hij := P.layer_edge i j (fun h0 => hij (by simp [h0, homLin_zero]))

theorem hom_val_isHomogeneous (P : LayeredABP K σ m) (i : Fin m) :
    (P.hom.val i).IsHomogeneous (P.layer i) := by
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [val_eq]
    refine IsHomogeneous.add ?_ ?_
    · split_ifs with hk0
      · subst hk0
        rw [P.layer_source]
        exact isHomogeneous_one _ _
      · exact isHomogeneous_zero _ _ _
    · refine IsHomogeneous.sum _ _ _ fun j _ => ?_
      split_ifs with hlt
      · by_cases hadj : P.hom.adj j ⟨k, hk⟩ = 0
        · rw [hadj, mul_zero]; exact isHomogeneous_zero _ _ _
        · have hlay : P.layer ⟨k, hk⟩ = P.layer j + 1 := P.hom.layer_edge j ⟨k, hk⟩ hadj
          rw [hlay]
          exact (ih j.1 hlt j.2).mul (homLin_isHomogeneous (P.adj j ⟨k, hk⟩))
      · exact isHomogeneous_zero _ _ _

theorem eval_one_hom_val (P : LayeredABP K σ m) (i : Fin m) :
    MvPolynomial.eval₂ MvPolynomial.C (Option.elim · 1 MvPolynomial.X) (P.hom.val i) = P.val i := by
  obtain ⟨k, hk⟩ := i
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [val_eq, val_eq, MvPolynomial.eval₂_add, MvPolynomial.eval₂_sum]
    congr 1
    · split_ifs <;> simp
    · refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs with hlt
      · rw [MvPolynomial.eval₂_mul, ih j.1 hlt j.2]
        exact congrArg (P.val j * ·) (eval_one_homLin (P.adj_deg j ⟨k, hk⟩))
      · simp

/-- **Lemma `lem:abp to hom abp`**: Homogenizing an `m`-vertex layered ABP yields an `m`-vertex
layered ABP computing a homogeneous polynomial `ĝ(y, z)` of degree `P.layer (m - 1)` such that
`ĝ(y, 1) = P.eval`. -/
theorem abp_to_hom_abp (P : LayeredABP K σ m) :
    (P.hom.eval).IsHomogeneous (P.layer ⟨m - 1, Nat.sub_lt P.hm Nat.zero_lt_one⟩) ∧
      MvPolynomial.eval₂ MvPolynomial.C (Option.elim · 1 MvPolynomial.X) P.hom.eval = P.eval :=
  ⟨P.hom_val_isHomogeneous _, P.eval_one_hom_val _⟩

/-! ### Lemma `lem:abp to det`: ABP to determinant with unit leading principal minors -/

/-- The `m × m` affine-linear matrix `(1 - P.adj) + E_{m-1, 0}` associated to a layered ABP. -/
@[expose] noncomputable def toDetMat (P : LayeredABP K σ m) :
    Matrix (Fin m) (Fin m) (MvPolynomial σ K) :=
  (1 - P.adj) + Matrix.single ⟨m - 1, Nat.sub_lt P.hm Nat.zero_lt_one⟩ ⟨0, P.hm⟩ 1

theorem toDetMat_deg (P : LayeredABP K σ m) (i j : Fin m) :
    (P.toDetMat i j).totalDegree ≤ 1 := by
  unfold toDetMat
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.single, Matrix.of_apply]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (P.adj_deg i j))
    split_ifs <;> simp
  · split_ifs <;> simp

theorem toDetMat_det (P : LayeredABP K σ m) : P.toDetMat.det = 1 + P.eval := by
  let k := m - 1
  have hm_eq : k + 1 = m := Nat.sub_add_cancel P.hm
  let e : Fin (k + 1) ≃ Fin m := finCongr hm_eq
  let N : Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial σ K) := P.adj.submatrix e e
  let q : Fin (k + 1) → MvPolynomial σ K := P.val ∘ e
  have hN : ∀ i j : Fin (k + 1), j ≤ i → N i j = 0 := fun i j hji =>
    P.strictUpper (e i) (e j) hji
  have hq : q = Pi.single (0 : Fin (k + 1)) 1 + q ᵥ* N := by
    funext i
    have hP := congrFun P.val_eq_single_add_vecMul (e i)
    rw [Pi.add_apply, Pi.single_apply, Matrix.vecMul, dotProduct] at hP
    change P.val (e i) = _
    rw [hP, Pi.add_apply, Pi.single_apply, Matrix.vecMul, dotProduct]
    congr 1
    · have hiff : e i = ⟨0, P.hm⟩ ↔ i = 0 := by
        constructor
        · intro h; exact Fin.ext (congrArg (Fin.val (n := m)) h)
        · intro h; subst h; exact Fin.ext rfl
      simp [hiff]
    · exact (Equiv.sum_comp e (fun j => P.val j * P.adj j (e i))).symm
  have hbp : q (Fin.last k) = ((N - 1).submatrix Fin.castSucc Fin.succ).det :=
    Matrix.eq_det_submatrix_sub_one_of_eq_single_add_vecMul N hN hq
  have hdet_eq : P.toDetMat.det = ((1 - N) + Matrix.single (Fin.last k) 0 1).det := by
    rw [← Matrix.det_submatrix_equiv_self e P.toDetMat]
    congr 1
    ext i j
    simp only [Matrix.submatrix_apply, toDetMat, Matrix.add_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.single, Matrix.of_apply, N]
    have h1 : (e i = e j) ↔ (i = j) := e.injective.eq_iff
    have h2 : (⟨m - 1, Nat.sub_lt P.hm Nat.zero_lt_one⟩ = e i) ↔ (Fin.last k = i) := by
      constructor
      · intro h; exact Fin.ext (congrArg (Fin.val (n := m)) h)
      · intro h; subst h; exact Fin.ext rfl
    have h3 : (⟨0, P.hm⟩ = e j) ↔ (0 = j) := by
      constructor
      · intro h; exact Fin.ext (congrArg (Fin.val (n := m)) h)
      · intro h; subst h; exact Fin.ext rfl
    simp [h1, h2, h3]
  rw [hdet_eq]
  have hupd : (1 - N) + Matrix.single (Fin.last k) 0 (1 : MvPolynomial σ K) =
      (1 - N).updateRow (Fin.last k)
        ((1 - N) (Fin.last k) + Pi.single 0 (1 : MvPolynomial σ K)) := by
    ext i j
    by_cases hi : i = Fin.last k
    · subst hi
      simp [Matrix.single, Pi.single_apply, eq_comm]
    · have hi' : Fin.last k ≠ i := Ne.symm hi
      simp [Matrix.single, hi, hi']
  rw [hupd, Matrix.det_updateRow_add]
  have h1 : (1 - N).updateRow (Fin.last k) ((1 - N) (Fin.last k)) = 1 - N :=
    Matrix.updateRow_eq_self _ _
  have hdet1 : (1 - N).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_eq_one fun i _ => ?_
      simp [hN i i le_rfl]
    · intro i j hij
      have hne : i ≠ j := ne_of_gt hij
      simp [hne, hN i j (le_of_lt hij)]
  rw [h1, hdet1]
  congr 1
  rw [Matrix.det_succ_row _ (Fin.last k), Finset.sum_eq_single (0 : Fin (k + 1))]
  · simp only [Fin.val_last, Fin.val_zero, add_zero, Matrix.updateRow_self, Pi.single_eq_same,
      mul_one, Fin.succAbove_last, Fin.succAbove_zero]
    have hsub : ((1 - N).updateRow (Fin.last k) (Pi.single 0 1)).submatrix Fin.castSucc Fin.succ =
        -((N - 1).submatrix Fin.castSucc Fin.succ) := by
      ext i j
      have hne : Fin.castSucc i ≠ Fin.last k := Fin.castSucc_ne_last i
      simp [hne]
    rw [hsub, Matrix.det_neg, Fintype.card_fin, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp only [neg_one_sq, one_pow, one_mul, ← hbp]
    rfl
  · intro j _ hj
    simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem toDetMat_leadingPrincipal_det (P : LayeredABP K σ m) {k : ℕ} (hk : k < m) :
    (P.toDetMat.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ => ?_
    have hne : (⟨m - 1, Nat.sub_lt P.hm Nat.zero_lt_one⟩ : Fin m) ≠ Fin.castLE hk.le i := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    simp [toDetMat, Matrix.single, hne, P.strictUpper _ _ le_rfl]
  · intro i j hij
    have hlt : j.1 < i.1 := hij
    have hne_ij : (Fin.castLE hk.le i : Fin m) ≠ Fin.castLE hk.le j := fun h => by
      have := congrArg Fin.val h; simp at this; omega
    have hne_last : (⟨m - 1, Nat.sub_lt P.hm Nat.zero_lt_one⟩ : Fin m) ≠ Fin.castLE hk.le i := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    have hle : (Fin.castLE hk.le j : Fin m) ≤ Fin.castLE hk.le i := by
      change j.1 ≤ i.1; omega
    simp [toDetMat, Matrix.single, hne_ij, hne_last, P.strictUpper _ _ hle]

end LayeredABP

/-- **Lemma `lem:abp to det`**: Any polynomial `g` computed by an `m`-vertex layered ABP has an
`m × m` affine-linear matrix `A` with `det(A) = 1 + g` and all proper leading principal minors
equal to `1`. -/
theorem abp_to_det {K : Type*} [CommRing K] {σ : Type*} {m : ℕ} (P : LayeredABP K σ m) :
    ∃ A : Matrix (Fin m) (Fin m) (MvPolynomial σ K),
      (∀ i j, (A i j).totalDegree ≤ 1) ∧
      A.det = 1 + P.eval ∧
      ∀ (k : ℕ) (hk : k < m),
        (A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det = 1 :=
  ⟨P.toDetMat, P.toDetMat_deg, P.toDetMat_det, fun _ hk => P.toDetMat_leadingPrincipal_det hk⟩

end LayeredABP

/-! ### Extending a square matrix and evaluating canonical bideterminants -/

section ExtendMatrix

variable {R : Type*} [CommRing R]

/-- Extend an `r × r` matrix `A` to an `n × m` matrix by putting `1` on the main diagonal outside
the top-left `r × r` block and `0` elsewhere. -/
@[expose] def extendMat {r n m : ℕ} (A : Matrix (Fin r) (Fin r) R) : Matrix (Fin n) (Fin m) R :=
  Matrix.of fun i j =>
    if hi : i.1 < r then
      if hj : j.1 < r then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
    else if i.1 = j.1 then 1 else 0

theorem extendMat_def {r n m : ℕ} (A : Matrix (Fin r) (Fin r) R) :
    extendMat (n := n) (m := m) A =
      Matrix.of fun i j =>
        if hi : i.1 < r then
          if hj : j.1 < r then A ⟨i.1, hi⟩ ⟨j.1, hj⟩ else 0
        else if i.1 = j.1 then 1 else 0 := rfl

theorem extendMat_leading_det_lt {r n m k : ℕ} (A : Matrix (Fin r) (Fin r) R)
    (hkr : k < r) (hkn : k ≤ n) (hkm : k ≤ m) :
    ((extendMat (n := n) (m := m) A).submatrix (Fin.castLE hkn) (Fin.castLE hkm)).det =
      (A.submatrix (Fin.castLE hkr.le) (Fin.castLE hkr.le)).det := by
  congr 1
  ext i j
  have hi : i.1 < r := lt_trans i.2 hkr
  have hj : j.1 < r := lt_trans j.2 hkr
  simp only [Matrix.submatrix_apply, extendMat, Matrix.of_apply, Fin.val_castLE, hi, hj,
    ↓reduceDIte]
  rfl

theorem extendMat_leading_det_ge {r n m k : ℕ} (A : Matrix (Fin r) (Fin r) R)
    (hrk : r ≤ k) (hkn : k ≤ n) (hkm : k ≤ m) :
    ((extendMat (n := n) (m := m) A).submatrix (Fin.castLE hkn) (Fin.castLE hkm)).det =
      A.det := by
  let M : Matrix (Fin k) (Fin k) R :=
    (extendMat (n := n) (m := m) A).submatrix (Fin.castLE hkn) (Fin.castLE hkm)
  let e : Fin r ⊕ Fin (k - r) ≃ Fin k :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hrk))
  have hblock : M.submatrix e e = Matrix.fromBlocks A 0 0 (1 : Matrix (Fin (k - r)) _ R) := by
    ext a b
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        simp [M, extendMat, e, i.2, j.2]
      | inr j =>
        have hnot : ¬ (r + j.1 < r) := by omega
        simp [M, extendMat, e, i.2, hnot]
    | inr i =>
      cases b with
      | inl j =>
        have hnot : ¬ (r + i.1 < r) := by omega
        have hne : r + i.1 ≠ j.1 := by omega
        simp [M, extendMat, e, hnot, hne]
      | inr j =>
        have hnot : ¬ (r + i.1 < r) := by omega
        simp [M, extendMat, e, hnot, Matrix.one_apply, Fin.ext_iff]
  rw [← Matrix.det_submatrix_equiv_self e M, hblock, Matrix.det_fromBlocks_zero₂₁,
    Matrix.det_one, mul_one]

theorem aeval_extendMat_canonBidet {S : Type*} [CommRing S] [Algebra R S]
    {r n m : ℕ} (A : Matrix (Fin r) (Fin r) S)
    (hA_lt : ∀ (k : ℕ) (hk : k < r),
      (A.submatrix (Fin.castLE hk.le) (Fin.castLE hk.le)).det = 1)
    {σ : List ℕ} (hσn : ∀ x ∈ σ, x ≤ n) (hσm : ∀ x ∈ σ, x ≤ m) :
    MvPolynomial.aeval (fun p : Fin n × Fin m => extendMat (n := n) (m := m) A p.1 p.2)
        (bidet R (canonTab n σ) (canonTab m σ)) =
      A.det ^ (σ.filter (fun x => decide (r ≤ x))).length := by
  induction σ with
  | nil => simp [canonTab_def, bidet_def]
  | cons k σ' ih =>
    have hkn : k ≤ n := hσn k (List.mem_cons_self ..)
    have hkm : k ≤ m := hσm k (List.mem_cons_self ..)
    have ih' := ih (fun x hx => hσn x (List.mem_cons_of_mem _ hx))
      (fun x hx => hσm x (List.mem_cons_of_mem _ hx))
    let rN : List (Fin n) :=
      (List.finRange (min k n)).map (fun i => ⟨i.1, lt_of_lt_of_le i.2 (min_le_right k n)⟩)
    let rM : List (Fin m) :=
      (List.finRange (min k m)).map (fun i => ⟨i.1, lt_of_lt_of_le i.2 (min_le_right k m)⟩)
    have hcons : bidet R (canonTab n (k :: σ')) (canonTab m (k :: σ')) =
        rowMinor R rN rM * bidet R (canonTab n σ') (canonTab m σ') := by
      simp [canonTab_def, bidet_def, rN, rM]
    rw [hcons, map_mul, ih']
    have hrow : MvPolynomial.aeval
        (fun p : Fin n × Fin m => extendMat (n := n) (m := m) A p.1 p.2)
        (rowMinor R rN rM) =
        ((extendMat (n := n) (m := m) A).submatrix (Fin.castLE hkn) (Fin.castLE hkm)).det := by
      simp only [rowMinor_def]
      have hmin_n : min k n = k := min_eq_left hkn
      have hmin_m : min k m = k := min_eq_left hkm
      have hlen : rN.length = rM.length := by simp [rN, rM, hmin_n, hmin_m]
      simp only [hlen, ↓reduceDIte]
      rw [AlgHom.map_det]
      let e : Fin rN.length ≃ Fin k := finCongr (by simp [rN, hmin_n])
      rw [← Matrix.det_submatrix_equiv_self e.symm]
      congr 1
      ext a b
      simp [e, rN, rM, extendMat]
    rw [hrow]
    by_cases hrk : r ≤ k
    · rw [extendMat_leading_det_ge A hrk hkn hkm]
      simp [hrk, pow_succ']
    · have hkr : k < r := not_le.1 hrk
      rw [extendMat_leading_det_lt A hkr hkn hkm, hA_lt k hkr, one_mul]
      simp [hrk]

end ExtendMatrix

/-! ### Laurent-series exponent scaling and order bounds -/

section LaurentOrder

/-- Scaling the Laurent-series indeterminate `X ↦ X^M` (`M ≥ 1`) on `R⸨X⸩`. -/
noncomputable def scaleLaurentSeries (R : Type*) [CommRing R] (M : ℕ) (hM : 1 ≤ M) :
    R⸨X⸩ →+* R⸨X⸩ :=
  HahnSeries.embDomainRingHom
    { toFun := fun k : ℤ => (M : ℤ) * k
      map_zero' := mul_zero (M : ℤ)
      map_add' := fun a b => mul_add (M : ℤ) a b }
    (fun a b hab => mul_left_cancel₀ (by positivity : (M : ℤ) ≠ 0) hab)
    (fun a b => mul_le_mul_iff_right₀ (by positivity : (0 : ℤ) < M))

variable {R : Type*} [CommRing R] {σ : Type*}

theorem scaleLaurentSeries_coeff (M : ℕ) (hM : 1 ≤ M) (s : R⸨X⸩) (t : ℤ) :
    (scaleLaurentSeries R M hM s).coeff t =
      if (M : ℤ) ∣ t then s.coeff (t / (M : ℤ)) else 0 := by
  unfold scaleLaurentSeries
  by_cases hd : (M : ℤ) ∣ t
  · rcases hd with ⟨k, rfl⟩
    have hM0 : (M : ℤ) ≠ 0 := by positivity
    simp only [dvd_mul_right, ↓reduceIte, Int.mul_ediv_cancel_left k hM0]
    exact HahnSeries.embDomain_coeff (f := _) (x := s) (a := k)
  · simp only [hd, ↓reduceIte]
    refine HahnSeries.embDomain_of_notMem_range ?_
    rintro ⟨k, hk⟩
    exact hd ⟨k, hk.symm⟩

theorem scaleLaurentSeries_C (M : ℕ) (hM : 1 ≤ M) (r : R) :
    scaleLaurentSeries R M hM (HahnSeries.C r) = HahnSeries.C r :=
  HahnSeries.embDomainRingHom_C

/-- `OrderGe K P` means every Laurent-series coefficient of `P` vanishes below exponent `K`,
i.e., `P = O(ε^K)`. -/
@[expose] def OrderGe (K : ℤ) (P : MvPolynomial σ R⸨X⸩) : Prop :=
  ∀ (d : σ →₀ ℕ) (t : ℤ), t < K → (P.coeff d).coeff t = 0

theorem orderGe_zero (K : ℤ) : OrderGe K (0 : MvPolynomial σ R⸨X⸩) := fun _ _ _ => by simp

theorem orderGe_mono {K₁ K₂ : ℤ} {P : MvPolynomial σ R⸨X⸩} (h : K₁ ≤ K₂) (hP : OrderGe K₂ P) :
    OrderGe K₁ P :=
  fun d t ht => hP d t (lt_of_lt_of_le ht h)

theorem orderGe_add {K : ℤ} {P Q : MvPolynomial σ R⸨X⸩} (hP : OrderGe K P) (hQ : OrderGe K Q) :
    OrderGe K (P + Q) := fun d t ht => by
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, HahnSeries.coeff_add, hP d t ht, hQ d t ht,
    add_zero]

theorem orderGe_sub {K : ℤ} {P Q : MvPolynomial σ R⸨X⸩} (hP : OrderGe K P) (hQ : OrderGe K Q) :
    OrderGe K (P - Q) := fun d t ht => by
  rw [MvPolynomial.coeff_sub, HahnSeries.coeff_sub, hP d t ht, hQ d t ht, sub_zero]

theorem orderGe_neg {K : ℤ} {P : MvPolynomial σ R⸨X⸩} (hP : OrderGe K P) : OrderGe K (-P) :=
  fun d t ht => by rw [MvPolynomial.coeff_neg, HahnSeries.coeff_neg, hP d t ht, neg_zero]

theorem orderGe_sum {ι : Type*} {s : Finset ι} {K : ℤ} {f : ι → MvPolynomial σ R⸨X⸩}
    (hf : ∀ i ∈ s, OrderGe K (f i)) : OrderGe K (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [orderGe_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact orderGe_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem orderGe_mul {K₁ K₂ : ℤ} {P Q : MvPolynomial σ R⸨X⸩}
    (hP : OrderGe K₁ P) (hQ : OrderGe K₂ Q) : OrderGe (K₁ + K₂) (P * Q) := by
  classical
  intro d t ht
  rw [MvPolynomial.coeff_mul, HahnSeries.coeff_sum]
  refine Finset.sum_eq_zero fun ab _ => ?_
  rw [HahnSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ij hij => ?_
  have hab : ij.1 + ij.2 = t := (Finset.mem_antidiagonal.1 hij).2.2
  by_cases ha : ij.1 < K₁
  · rw [hP ab.1 ij.1 ha, zero_mul]
  · have hb : ij.2 < K₂ := by omega
    rw [hQ ab.2 ij.2 hb, mul_zero]

theorem orderGe_pow {K : ℤ} {P : MvPolynomial σ R⸨X⸩} (hP : OrderGe K P) (n : ℕ) :
    OrderGe ((n : ℤ) * K) (P ^ n) := by
  classical
  induction n with
  | zero =>
    intro d t ht
    simp only [Nat.cast_zero, zero_mul] at ht
    rw [pow_zero]
    by_cases hd : d = 0
    · subst hd
      simp [ne_of_lt ht]
    · simp [MvPolynomial.coeff_one, Ne.symm hd]
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact orderGe_mul ih hP

theorem orderGe_C_single (k : ℤ) (r : R) :
    OrderGe k (MvPolynomial.C (HahnSeries.single k r) : MvPolynomial σ R⸨X⸩) := fun d t ht => by
  classical
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact HahnSeries.coeff_single_of_ne (ne_of_lt ht)
  · simp

theorem orderGe_map_C (p : MvPolynomial σ R) :
    OrderGe 0 (MvPolynomial.map HahnSeries.C p) := fun d t ht => by
  rw [MvPolynomial.coeff_map, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (ne_of_lt ht)]

theorem orderGe_C_of_natCast (n : ℕ) :
    OrderGe 0 ((n : MvPolynomial σ R⸨X⸩)) := by
  have h : (n : MvPolynomial σ R⸨X⸩) = MvPolynomial.map HahnSeries.C (n : MvPolynomial σ R) := by
    simp
  rw [h]
  exact orderGe_map_C _

theorem exists_orderGe (P : MvPolynomial σ R⸨X⸩) : ∃ B : ℤ, OrderGe B P := by
  classical
  have hs : ∀ s : R⸨X⸩, ∃ b : ℤ, ∀ t < b, s.coeff t = 0 := fun s => by
    by_cases hne : s.support.Nonempty
    · refine ⟨s.isPWO_support.isWF.min hne, fun t ht => ?_⟩
      by_contra h0
      have hmem : t ∈ s.support := (HahnSeries.mem_support s t).2 h0
      exact absurd ht (not_lt.2 (s.isPWO_support.isWF.min_le hne hmem))
    · refine ⟨0, fun t _ => ?_⟩
      by_contra h0
      exact hne ⟨t, (HahnSeries.mem_support s t).2 h0⟩
  choose f hf using hs
  refine ⟨if h : P.support.Nonempty then P.support.inf' h (fun d => f (P.coeff d)) else 0, ?_⟩
  intro d t ht
  by_cases hd : d ∈ P.support
  · have hne : P.support.Nonempty := ⟨d, hd⟩
    simp only [hne, ↓reduceDIte] at ht
    have hle : P.support.inf' hne (fun e => f (P.coeff e)) ≤ f (P.coeff d) :=
      Finset.inf'_le _ hd
    exact hf (P.coeff d) t (lt_of_lt_of_le ht hle)
  · rw [MvPolynomial.notMem_support_iff.1 hd]; simp

theorem orderGe_sub_of_approximates {Q : MvPolynomial σ R⸨X⸩} {P : MvPolynomial σ R}
    (h : Approximates Q P) :
    OrderGe 1 (Q - MvPolynomial.map HahnSeries.C P) := fun d t ht => by
  rw [MvPolynomial.coeff_sub, HahnSeries.coeff_sub, MvPolynomial.coeff_map, HahnSeries.C_apply]
  have hle : t ≤ 0 := by omega
  rw [h d t hle]
  by_cases ht0 : t = 0
  · subst ht0; simp
  · simp [ht0, HahnSeries.coeff_single_of_ne ht0]

theorem approximates_of_orderGe_sub {Q : MvPolynomial σ R⸨X⸩} {P : MvPolynomial σ R}
    (h : OrderGe 1 (Q - MvPolynomial.map HahnSeries.C P)) :
    Approximates Q P := fun d t ht => by
  have h0 := h d t (by omega : t < 1)
  rw [MvPolynomial.coeff_sub, HahnSeries.coeff_sub, MvPolynomial.coeff_map, HahnSeries.C_apply,
    sub_eq_zero] at h0
  rw [h0]
  by_cases ht0 : t = 0
  · subst ht0; simp
  · simp [ht0, HahnSeries.coeff_single_of_ne ht0]

theorem orderGe_scale_sub_of_approximates {Q : MvPolynomial σ R⸨X⸩} {P : MvPolynomial σ R}
    (h : Approximates Q P) {M : ℕ} (hM : 1 ≤ M) :
    OrderGe (M : ℤ)
      (MvPolynomial.map (scaleLaurentSeries R M hM) Q - MvPolynomial.map HahnSeries.C P) := by
  intro d t ht
  rw [MvPolynomial.coeff_sub, HahnSeries.coeff_sub, MvPolynomial.coeff_map, MvPolynomial.coeff_map,
    scaleLaurentSeries_coeff, HahnSeries.C_apply]
  by_cases ht0 : t = 0
  · subst ht0
    have h0 := h d 0 le_rfl
    simp [h0]
  · rw [HahnSeries.coeff_single_of_ne ht0, sub_zero]
    split_ifs with hd
    · rcases hd with ⟨k, rfl⟩
      have hM0 : (M : ℤ) ≠ 0 := by positivity
      rw [Int.mul_ediv_cancel_left k hM0]
      have hk_neg : k < 0 := by
        by_contra hge
        have hge' : 0 ≤ k := not_lt.1 hge
        have hk0 : k ≠ 0 := fun hk0 => ht0 (by simp [hk0])
        have hk1 : 1 ≤ k := by omega
        have : (M : ℤ) * 1 ≤ (M : ℤ) * k :=
          mul_le_mul_of_nonneg_left hk1 (by positivity)
        omega
      have hle : k ≤ 0 := le_of_lt hk_neg
      rw [h d k hle]
      simp [ne_of_lt hk_neg]
    · rfl

theorem orderGe_pow_sub_pow {K M : ℤ} {V E : MvPolynomial σ R⸨X⸩}
    (hV : OrderGe K V) (hE : OrderGe (K + M) E) (hM : 0 ≤ M) (N : ℕ) :
    OrderGe ((N : ℤ) * K + M) ((V + E) ^ N - V ^ N) := by
  rw [add_pow, Finset.sum_range_succ]
  have hlast : V ^ N * E ^ (N - N) * (N.choose N : MvPolynomial σ R⸨X⸩) = V ^ N := by simp
  rw [hlast, add_sub_cancel_right]
  refine orderGe_sum fun i hi => ?_
  have hi_lt : i < N := Finset.mem_range.1 hi
  have h1 : OrderGe ((i : ℤ) * K) (V ^ i) := orderGe_pow hV i
  have h2 : OrderGe (((N - i : ℕ) : ℤ) * (K + M)) (E ^ (N - i)) := orderGe_pow hE (N - i)
  have h3 : OrderGe 0 ((N.choose i : MvPolynomial σ R⸨X⸩)) := orderGe_C_of_natCast _
  have hmul := orderGe_mul (orderGe_mul h1 h2) h3
  refine orderGe_mono ?_ hmul
  have hni : 1 ≤ ((N - i : ℕ) : ℤ) := by omega
  have hadd : (i : ℤ) + ((N - i : ℕ) : ℤ) = (N : ℤ) := by omega
  have hM_le : M ≤ ((N - i : ℕ) : ℤ) * M := le_mul_of_one_le_left hM hni
  have hmulK : (i : ℤ) * K + ((N - i : ℕ) : ℤ) * K = (N : ℤ) * K := by
    rw [← add_mul, hadd]
  linarith

end LaurentOrder

/-! ### Theorem `thm:proj to small abp`: depth-three oracle circuit for border layered ABPs -/


/-- A polynomial `g ∈ MvPolynomial σ F` lies in the border of `r`-vertex layered ABPs if there is a
layered ABP `P` on `m ≤ r` vertices over `F⸨X⸩` approximating `g`. -/
@[expose] def InBorderLayeredABP (F : Type*) [Field F] (σ : Type*) (r : ℕ)
    (g : MvPolynomial σ F) : Prop :=
  ∃ (m : ℕ) (_ : m ≤ r) (P : LayeredABP F⸨X⸩ σ m), Approximates P.eval g

end Papers.arxiv_2112_00792
