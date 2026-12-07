module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See Papers/arxiv_2105_14537/README.md for full attribution. -/

public import Papers.arxiv_2105_14537.SternBrocotParents

import Mathlib.Tactic

/-!
# Great-Grandmother Theorem and Fins Around a Vertex

Formalization of the great-grandmother theorem ((3.17)--(3.18)), Farey edge
linear combinations, and fins around a vertex ((3.19)) of Shai Haran, *Meditations on the
Farey Fractal* (`arXiv:2105.14537v2`).

## Main declarations

- `Papers.arxiv_2105_14537.PosRatPair.existsUnique_greatGrandmother`,
  `Papers.arxiv_2105_14537.PosRatPair.existsUnique_greatGrandmother_of_ne_one`,
  `Papers.arxiv_2105_14537.PosRatPair.greatGrandmother_coords_of_cfSignBool_true`,
  `Papers.arxiv_2105_14537.PosRatPair.greatGrandmother_coords_of_cfSignBool_false`: every rational
  father is a unique $(1 + m)$-th iterate of $M$ inside $\underline{\mathbb{Q}}^+ \setminus
  \{\underline{1}\}$, with $v = (1 + m) F(v) + t_{-\delta(v)}(F(v))$.
- `Papers.arxiv_2105_14537.IsFareyEdge.addMulRight`,
  `Papers.arxiv_2105_14537.IsFareyEdge.addMulLeft`, `Papers.arxiv_2105_14537.PosRatPair.posFin`,
  `Papers.arxiv_2105_14537.PosRatPair.negFin`, `Papers.arxiv_2105_14537.PosRatPair.finSet`,
  `Papers.arxiv_2105_14537.PosRatPair.offsprings_union_fatherPreimage_eq_finSet`: Farey edge
  linear combinations and decomposition $f_v = M^{-1}(v) \amalg F^{-1}(v) = f_v^+ \amalg f_v^-$.

## Source correspondence

- Equations (3.17)--(3.18):
  `Papers.arxiv_2105_14537.PosRatPair.existsUnique_greatGrandmother`,
  `Papers.arxiv_2105_14537.PosRatPair.existsUnique_greatGrandmother_of_ne_one`,
  `Papers.arxiv_2105_14537.PosRatPair.greatGrandmother_coords_of_cfSignBool_true`,
  `Papers.arxiv_2105_14537.PosRatPair.greatGrandmother_coords_of_cfSignBool_false`,
  `Papers.arxiv_2105_14537.PosRatPair.iterate_mother_coords_of_cfSignBool_true`,
  `Papers.arxiv_2105_14537.PosRatPair.iterate_mother_coords_of_cfSignBool_false`.
- Equation (3.19): `Papers.arxiv_2105_14537.IsFareyEdge.addMulRight`,
  `Papers.arxiv_2105_14537.IsFareyEdge.addMulLeft`,
  `Papers.arxiv_2105_14537.PosRatPair.posFinElem`,
  `Papers.arxiv_2105_14537.PosRatPair.posFinAt`,
  `Papers.arxiv_2105_14537.PosRatPair.negFinElem`,
  `Papers.arxiv_2105_14537.PosRatPair.negFinAt`, `Papers.arxiv_2105_14537.PosRatPair.posFin`,
  `Papers.arxiv_2105_14537.PosRatPair.negFin`, `Papers.arxiv_2105_14537.PosRatPair.finSet`,
  `Papers.arxiv_2105_14537.PosRatPair.disjoint_posFin_negFin`,
  `Papers.arxiv_2105_14537.PosRatPair.disjoint_offsprings_fatherPreimage`,
  `Papers.arxiv_2105_14537.PosRatPair.offsprings_union_fatherPreimage_eq_finSet`,
  `Papers.arxiv_2105_14537.PosRatPair.setOf_father_eq_infty`,
  `Papers.arxiv_2105_14537.PosRatPair.setOf_father_eq_zero`,
  `Papers.arxiv_2105_14537.PosRatPair.setOf_father_eq_zero_or_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14537

/-! ### Part 1: Great-Grandmother Theorem -/

namespace PosRatPair

private lemma one_act_gPlus_pow_mul (k : ℕ) (z : PosRatPair) :
    (PosRatPair.one.act (gPlus ^ k * z.toSL2Nat)).x = z.x + k * z.upperVertex.x ∧
      (PosRatPair.one.act (gPlus ^ k * z.toSL2Nat)).y = z.y + k * z.upperVertex.y := by
  induction k with
  | zero => simp
  | succ k ih =>
    set w := PosRatPair.one.act (gPlus ^ k * z.toSL2Nat)
    have hw_sl : gPlus ^ k * z.toSL2Nat = w.toSL2Nat := (toSL2Nat_one_act _).symm
    have hw_up : w.upperVertex = z.upperVertex := by
      rw [upperVertex_def, ← hw_sl, infty_act_gPlus_pow, ← upperVertex_def]
    rw [pow_succ', mul_assoc, hw_sl, ← sl2NatEquivPosRatPair_apply, ← upperChild_def,
      upperChild_x, upperChild_y, hw_up, ih.1, ih.2]
    exact ⟨by ring, by ring⟩

private lemma one_act_gMinus_pow_mul (k : ℕ) (z : PosRatPair) :
    (PosRatPair.one.act (gMinus ^ k * z.toSL2Nat)).x = z.x + k * z.lowerVertex.x ∧
      (PosRatPair.one.act (gMinus ^ k * z.toSL2Nat)).y = z.y + k * z.lowerVertex.y := by
  induction k with
  | zero => simp
  | succ k ih =>
    set w := PosRatPair.one.act (gMinus ^ k * z.toSL2Nat)
    have hw_sl : gMinus ^ k * z.toSL2Nat = w.toSL2Nat := (toSL2Nat_one_act _).symm
    have hw_lo : w.lowerVertex = z.lowerVertex := by
      rw [lowerVertex_def, ← hw_sl, zero_act_gMinus_pow, ← lowerVertex_def]
    rw [pow_succ', mul_assoc, hw_sl, ← sl2NatEquivPosRatPair_apply, ← lowerChild_def,
      lowerChild_x, lowerChild_y, hw_lo, ih.1, ih.2]
    exact ⟨by ring, by ring⟩

private lemma iterate_upperChild_mother (k : ℕ) (z : PosRatPair) :
    PosRatPair.mother^[k] (sl2NatEquivPosRatPair (gPlus ^ k * z.toSL2Nat)) = z := by
  induction k with
  | zero => simp
  | succ k ih =>
    set w := sl2NatEquivPosRatPair (gPlus ^ k * z.toSL2Nat)
    have hw_sl : w.toSL2Nat = gPlus ^ k * z.toSL2Nat := toSL2Nat_one_act _
    have hw : gPlus ^ (k + 1) * z.toSL2Nat = gPlus * w.toSL2Nat := by
      rw [pow_succ', mul_assoc, hw_sl]
    rw [hw, ← upperChild_def, Function.iterate_succ_apply, mother_upperChild, ih]

private lemma iterate_lowerChild_mother (k : ℕ) (z : PosRatPair) :
    PosRatPair.mother^[k] (sl2NatEquivPosRatPair (gMinus ^ k * z.toSL2Nat)) = z := by
  induction k with
  | zero => simp
  | succ k ih =>
    set w := sl2NatEquivPosRatPair (gMinus ^ k * z.toSL2Nat)
    have hw_sl : w.toSL2Nat = gMinus ^ k * z.toSL2Nat := toSL2Nat_one_act _
    have hw : gMinus ^ (k + 1) * z.toSL2Nat = gMinus * w.toSL2Nat := by
      rw [pow_succ', mul_assoc, hw_sl]
    rw [hw, ← lowerChild_def, Function.iterate_succ_apply, mother_lowerChild, ih]

private lemma father_eq_toVertex_iff_matrix {v u : PosRatPair} :
    v.father = (u : FareyVertex) ↔
      ∃ m : ℕ, 1 ≤ m ∧
        ((v.cfSignBool = false ∧ v.toSL2Nat = gPlus ^ m * u.lowerChild.toSL2Nat) ∨
          (v.cfSignBool = true ∧ v.toSL2Nat = gMinus ^ m * u.upperChild.toSL2Nat)) := by
  constructor
  · intro hf
    have hlen_ne0 : v.cfWord.length ≠ 0 := by
      intro h0
      have := father_of_length_eq_zero h0
      rw [hf] at this
      exact toVertex_ne_infty u this
    have hne : v.cfWord.tail ≠ [] := mt RunLengthWord.length_eq_zero_iff.mpr hlen_ne0
    set m := v.cfWord.tail.getLast hne
    have hm : 1 ≤ m := v.cfWord.tail_pos m (List.getLast_mem hne)
    refine ⟨m, hm, ?_⟩
    rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr hlen_ne0) with h1 | h2
    · have hlen1 : v.cfWord.length = 1 := h1.symm
      have hs : v.cfSignBool = true := by
        rw [cfSignBool_def, RunLengthWord.signBool_def, hlen1]; rfl
      have hxy := father_of_length_eq_one hlen1
      rw [hf, toVertex_x, toVertex_y] at hxy
      have ha₀ : 1 ≤ v.cfWord.a₀ := by rw [← hxy.2]; exact u.y_pos
      have hu_sl : u.toSL2Nat = gPlus ^ (v.cfWord.a₀ - 1) := by
        set z := sl2NatEquivPosRatPair (gPlus ^ (v.cfWord.a₀ - 1))
        have hzx : z.x = 1 ∧ z.y = v.cfWord.a₀ := by
          have := one_act_gPlus_pow_mul (v.cfWord.a₀ - 1) PosRatPair.one
          rw [toSL2Nat_one, mul_one] at this
          simpa [z, show 1 + (v.cfWord.a₀ - 1) = v.cfWord.a₀ by omega] using this
        have hzu : u = z := PosRatPair.ext (hxy.1.trans hzx.1.symm) (hxy.2.trans hzx.2.symm)
        rw [hzu]
        exact toSL2Nat_one_act _
      have huc : u.upperChild.toSL2Nat = gPlus ^ v.cfWord.a₀ := by
        rw [toSL2Nat_upperChild, hu_sl, ← pow_succ', Nat.sub_add_cancel ha₀]
      have hdnil : v.cfWord.tail.dropLast = [] := by
        rw [← List.length_eq_zero_iff, List.length_dropLast, ← RunLengthWord.length_def, hlen1]
      have hsplit : v.cfWord.tail = [m] := by
        have hs0 := List.dropLast_append_getLast hne
        rw [hdnil, List.nil_append] at hs0
        exact hs0.symm
      right
      refine ⟨hs, ?_⟩
      rw [← toSL2Nat_cfWord, RunLengthWord.toSL2Nat_def, hsplit]
      simp [huc]
    · have hlen2 : 2 ≤ v.cfWord.length := h2
      let w' : RunLengthWord :=
        ⟨v.cfWord.a₀, v.cfWord.tail.dropLast,
          fun a ha ↦ v.cfWord.tail_pos a (List.dropLast_subset _ ha)⟩
      let z : PosRatPair := runLengthWordEquivPosRatPair w'
      have hzf := father_of_two_le_length hlen2
      rw [hf, toVertex_inj] at hzf
      have hdl : v.cfWord.tail.dropLast.length + 1 = v.cfWord.length := by
        rw [List.length_dropLast, ← RunLengthWord.length_def]; omega
      have hw'_len : w'.length + 1 = v.cfWord.length := by rwa [RunLengthWord.length_mk]
      have hz_ne : z ≠ PosRatPair.one := by
        intro hz0
        have hw0 : w' = RunLengthWord.zero := by
          rw [← cfWord_runLengthWordEquivPosRatPair w']
          exact cfWord_eq_zero_iff.mpr hz0
        have hl := congrArg RunLengthWord.length hw0
        rw [RunLengthWord.length_zero] at hl
        omega
      have hz_sb : z.cfSignBool = !v.cfSignBool := by
        rw [cfSignBool_def, cfWord_runLengthWordEquivPosRatPair, cfSignBool_def,
          RunLengthWord.signBool_def, RunLengthWord.signBool_def, ← hw'_len]
        have hmod : (w'.length + 1) % 2 = (w'.length % 2 + 1) % 2 := by omega
        rw [hmod]
        rcases Nat.mod_two_eq_zero_or_one w'.length with h | h <;> simp [h]
      have hsplit := List.dropLast_append_getLast hne
      have hsl : v.toSL2Nat = genOfBool v.cfSignBool ^ m * z.toSL2Nat := by
        rw [← toSL2Nat_cfWord, RunLengthWord.toSL2Nat_def]
        conv_lhs => rw [← hsplit]
        rw [evalRunLengthSL2_append_singleton, hdl, ← RunLengthWord.signBool_def, ← cfSignBool_def,
          toSL2Nat_runLengthWordEquivPosRatPair, RunLengthWord.toSL2Nat_def]
      cases hs : v.cfSignBool
      · left
        have hzu : z = u.lowerChild := by
          rw [hzf]; exact eq_lowerChild_mother_of_ne_one hz_ne (by simpa [hs] using hz_sb)
        exact ⟨rfl, by simpa [hs, hzu] using hsl⟩
      · right
        have hzu : z = u.upperChild := by
          rw [hzf]; exact eq_upperChild_mother_of_ne_one hz_ne (by simpa [hs] using hz_sb)
        exact ⟨rfl, by simpa [hs, hzu] using hsl⟩
  · rintro ⟨m, hm, ⟨-, hsl⟩ | ⟨-, hsl⟩⟩
    · set z := sl2NatEquivPosRatPair (gPlus ^ (m - 1) * u.lowerChild.toSL2Nat)
      have hz_sl : z.toSL2Nat = gPlus ^ (m - 1) * u.lowerChild.toSL2Nat := toSL2Nat_one_act _
      have hv_uc : v = z.upperChild := by
        apply sl2NatEquivPosRatPair.symm.injective
        change v.toSL2Nat = z.upperChild.toSL2Nat
        rw [toSL2Nat_upperChild, hz_sl, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm, hsl]
      rw [hv_uc, father_def, cfSignBool_upperChild]
      simp only [↓reduceIte]
      rw [upperVertex_upperChild, upperVertex_def, hz_sl, infty_act_gPlus_pow, ← upperVertex_def,
        upperVertex_lowerChild]
    · set z := sl2NatEquivPosRatPair (gMinus ^ (m - 1) * u.upperChild.toSL2Nat)
      have hz_sl : z.toSL2Nat = gMinus ^ (m - 1) * u.upperChild.toSL2Nat := toSL2Nat_one_act _
      have hv_lc : v = z.lowerChild := by
        apply sl2NatEquivPosRatPair.symm.injective
        change v.toSL2Nat = z.lowerChild.toSL2Nat
        rw [toSL2Nat_lowerChild, hz_sl, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hm, hsl]
      rw [hv_lc, father_def, cfSignBool_lowerChild]
      simp only [Bool.true_eq_false, ↓reduceIte]
      rw [lowerVertex_lowerChild, lowerVertex_def, hz_sl, zero_act_gMinus_pow, ← lowerVertex_def,
        lowerVertex_upperChild]

lemma iterate_mother_eq_one_of_le {v : PosRatPair} {j k : ℕ} (hjk : j ≤ k)
    (hj : PosRatPair.mother^[j] v = PosRatPair.one) :
    PosRatPair.mother^[k] v = PosRatPair.one := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  rw [Nat.add_comm j d, Function.iterate_add_apply, hj]
  clear hjk hj
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih, mother_one]

private lemma l1Norm_iterate_mother_strictAnti {v : PosRatPair} {a b : ℕ} (hab : a < b)
    (hb : PosRatPair.mother^[b - 1] v ≠ PosRatPair.one) :
    (PosRatPair.mother^[b] v).l1Norm < (PosRatPair.mother^[a] v).l1Norm := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt hab
  have hstep : ∀ t : ℕ, PosRatPair.mother^[a + t] v ≠ PosRatPair.one →
      (PosRatPair.mother^[a + t + 1] v).l1Norm < (PosRatPair.mother^[a + t] v).l1Norm := by
    intro t hne
    rw [Function.iterate_succ_apply']
    exact l1Norm_mother_lt hne
  subst hd
  clear hab
  induction d with
  | zero =>
    simpa using hstep 0 (by simpa using hb)
  | succ d ih =>
    have hprev : PosRatPair.mother^[a + d] v ≠ PosRatPair.one := by
      intro h0
      exact hb (iterate_mother_eq_one_of_le (by omega) h0)
    have hlast : (PosRatPair.mother^[a + (d + 1) + 1] v).l1Norm <
        (PosRatPair.mother^[a + (d + 1)] v).l1Norm :=
      hstep (d + 1) (by simpa using hb)
    exact hlast.trans (ih (by simpa using hprev))

/-- Great-grandmother theorem ((3.17)): whenever $F(v) = u \in \underline{\mathbb{Q}}^+$,
there is a unique $m \ge 1$ with $M^m(v) \ne \underline{1}$ (so all $1 + m$ mother steps lie in
$\underline{\mathbb{Q}}^+ \setminus \{\underline{1}\}$) and $M^{1 + m}(v) = u$. -/
theorem existsUnique_greatGrandmother {v u : PosRatPair} (hf : v.father = (u : FareyVertex)) :
    ∃! m : ℕ, 1 ≤ m ∧ PosRatPair.mother^[m] v ≠ PosRatPair.one ∧
      PosRatPair.mother^[1 + m] v = u := by
  obtain ⟨m, hm, hcases⟩ := father_eq_toVertex_iff_matrix.mp hf
  have hex : PosRatPair.mother^[m] v ≠ PosRatPair.one ∧ PosRatPair.mother^[1 + m] v = u := by
    rcases hcases with ⟨-, hsl⟩ | ⟨-, hsl⟩
    · have hv : v = sl2NatEquivPosRatPair (gPlus ^ m * u.lowerChild.toSL2Nat) := by
        rw [← one_act_toSL2Nat v, hsl, sl2NatEquivPosRatPair_apply]
      have hm_eq : PosRatPair.mother^[m] v = u.lowerChild := by
        rw [hv]; exact iterate_upperChild_mother m u.lowerChild
      refine ⟨hm_eq ▸ lowerChild_ne_one u, ?_⟩
      rw [Nat.add_comm 1 m, Function.iterate_succ_apply', hm_eq, mother_lowerChild]
    · have hv : v = sl2NatEquivPosRatPair (gMinus ^ m * u.upperChild.toSL2Nat) := by
        rw [← one_act_toSL2Nat v, hsl, sl2NatEquivPosRatPair_apply]
      have hm_eq : PosRatPair.mother^[m] v = u.upperChild := by
        rw [hv]; exact iterate_lowerChild_mother m u.upperChild
      refine ⟨hm_eq ▸ upperChild_ne_one u, ?_⟩
      rw [Nat.add_comm 1 m, Function.iterate_succ_apply', hm_eq, mother_upperChild]
  refine ⟨m, ⟨hm, hex.1, hex.2⟩, ?_⟩
  rintro m' ⟨-, hm'1, hm'2⟩
  rcases lt_trichotomy m' m with hlt | rfl | hgt
  · exfalso
    have hnorm := l1Norm_iterate_mother_strictAnti (a := 1 + m') (b := 1 + m) (by omega)
      (by simpa using hex.1)
    rw [hm'2, hex.2] at hnorm
    exact lt_irrefl _ hnorm
  · rfl
  · exfalso
    have hnorm := l1Norm_iterate_mother_strictAnti (a := 1 + m) (b := 1 + m') (by omega)
      (by simpa using hm'1)
    rw [hm'2, hex.2] at hnorm
    exact lt_irrefl _ hnorm

/-- When $u \ne \underline{1}$, the domain guard $M^m(v) \ne \underline{1}$ in (3.17) is
automatic, giving `∃! m : ℕ, 1 ≤ m ∧ PosRatPair.mother^[1 + m] v = u`. -/
theorem existsUnique_greatGrandmother_of_ne_one {v u : PosRatPair}
    (hf : v.father = (u : FareyVertex)) (hu : u ≠ PosRatPair.one) :
    ∃! m : ℕ, 1 ≤ m ∧ PosRatPair.mother^[1 + m] v = u := by
  obtain ⟨m, ⟨hm, _, hmu⟩, huniq⟩ := existsUnique_greatGrandmother hf
  refine ⟨m, ⟨hm, hmu⟩, ?_⟩
  rintro m' ⟨hm'1, hm'2⟩
  apply huniq m' ⟨hm'1, ?_, hm'2⟩
  intro h0
  apply hu
  rw [← hm'2, Nat.add_comm 1 m', Function.iterate_succ_apply', h0, mother_one]

/-- Intermediate mother-iterate coordinates in the concave case ($\delta(v) = -$), matching
Figure 2 (`fib.tex:1063–1068`). -/
theorem iterate_mother_coords_of_cfSignBool_true {v u : PosRatPair} {m k : ℕ}
    (hf : v.father = (u : FareyVertex)) (hs : v.cfSignBool = true)
    (hm_ne : PosRatPair.mother^[m] v ≠ PosRatPair.one)
    (hmu : PosRatPair.mother^[1 + m] v = u) (hk : k ≤ m) :
    (PosRatPair.mother^[k] v).x = (1 + (m - k)) * u.x + u.upperVertex.x ∧
      (PosRatPair.mother^[k] v).y = (1 + (m - k)) * u.y + u.upperVertex.y := by
  obtain ⟨m₀, hm₀1, hcases⟩ := father_eq_toVertex_iff_matrix.mp hf
  rcases hcases with ⟨hs0, -⟩ | ⟨-, hsl⟩
  · rw [hs] at hs0; cases hs0
  · have hv : v = sl2NatEquivPosRatPair (gMinus ^ m₀ * u.upperChild.toSL2Nat) := by
      rw [← one_act_toSL2Nat v, hsl, sl2NatEquivPosRatPair_apply]
    have hm₀_eq : PosRatPair.mother^[m₀] v = u.upperChild := by
      rw [hv]; exact iterate_lowerChild_mother m₀ u.upperChild
    have hm_eq_m₀ : m = m₀ := by
      have hex := existsUnique_greatGrandmother hf
      have h1 : 1 ≤ m := by
        by_contra hm0
        have hm_zero : m = 0 := by omega
        rw [hm_zero, Function.iterate_zero_apply] at hm_ne
        rw [hm_zero, Nat.add_zero, Function.iterate_one] at hmu
        exact mother_ne_father_of_ne_one hm_ne (by rw [hmu, hf])
      exact hex.unique ⟨h1, hm_ne, hmu⟩
        ⟨hm₀1, hm₀_eq ▸ upperChild_ne_one u, by
          rw [Nat.add_comm 1 m₀, Function.iterate_succ_apply', hm₀_eq, mother_upperChild]⟩
    subst hm_eq_m₀
    set z := sl2NatEquivPosRatPair (gMinus ^ (m - k) * u.upperChild.toSL2Nat)
    have hvz : v = sl2NatEquivPosRatPair (gMinus ^ k * z.toSL2Nat) := by
      rw [hv]
      apply congrArg sl2NatEquivPosRatPair
      rw [show z.toSL2Nat = gMinus ^ (m - k) * u.upperChild.toSL2Nat from toSL2Nat_one_act _,
        ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
    have hiter : PosRatPair.mother^[k] v = z := by
      rw [hvz]; exact iterate_lowerChild_mother k z
    rw [hiter]
    have hcoords := one_act_gMinus_pow_mul (m - k) u.upperChild
    simp only [z, sl2NatEquivPosRatPair_apply, upperChild_x, upperChild_y,
      lowerVertex_upperChild, toVertex_x, toVertex_y] at hcoords ⊢
    exact ⟨by linear_combination hcoords.1, by linear_combination hcoords.2⟩

/-- Intermediate mother-iterate coordinates in the convex case ($\delta(v) = +$), matching
Figure 2 (`fib.tex:1019–1024`). -/
theorem iterate_mother_coords_of_cfSignBool_false {v u : PosRatPair} {m k : ℕ}
    (hf : v.father = (u : FareyVertex)) (hs : v.cfSignBool = false)
    (hm_ne : PosRatPair.mother^[m] v ≠ PosRatPair.one)
    (hmu : PosRatPair.mother^[1 + m] v = u) (hk : k ≤ m) :
    (PosRatPair.mother^[k] v).x = (1 + (m - k)) * u.x + u.lowerVertex.x ∧
      (PosRatPair.mother^[k] v).y = (1 + (m - k)) * u.y + u.lowerVertex.y := by
  obtain ⟨m₀, hm₀1, hcases⟩ := father_eq_toVertex_iff_matrix.mp hf
  rcases hcases with ⟨-, hsl⟩ | ⟨hs1, -⟩
  · have hv : v = sl2NatEquivPosRatPair (gPlus ^ m₀ * u.lowerChild.toSL2Nat) := by
      rw [← one_act_toSL2Nat v, hsl, sl2NatEquivPosRatPair_apply]
    have hm₀_eq : PosRatPair.mother^[m₀] v = u.lowerChild := by
      rw [hv]; exact iterate_upperChild_mother m₀ u.lowerChild
    have hm_eq_m₀ : m = m₀ := by
      have hex := existsUnique_greatGrandmother hf
      have h1 : 1 ≤ m := by
        by_contra hm0
        have hm_zero : m = 0 := by omega
        rw [hm_zero, Function.iterate_zero_apply] at hm_ne
        rw [hm_zero, Nat.add_zero, Function.iterate_one] at hmu
        exact mother_ne_father_of_ne_one hm_ne (by rw [hmu, hf])
      exact hex.unique ⟨h1, hm_ne, hmu⟩
        ⟨hm₀1, hm₀_eq ▸ lowerChild_ne_one u, by
          rw [Nat.add_comm 1 m₀, Function.iterate_succ_apply', hm₀_eq, mother_lowerChild]⟩
    subst hm_eq_m₀
    set z := sl2NatEquivPosRatPair (gPlus ^ (m - k) * u.lowerChild.toSL2Nat)
    have hvz : v = sl2NatEquivPosRatPair (gPlus ^ k * z.toSL2Nat) := by
      rw [hv]
      apply congrArg sl2NatEquivPosRatPair
      rw [show z.toSL2Nat = gPlus ^ (m - k) * u.lowerChild.toSL2Nat from toSL2Nat_one_act _,
        ← mul_assoc, ← pow_add, Nat.add_sub_of_le hk]
    have hiter : PosRatPair.mother^[k] v = z := by
      rw [hvz]; exact iterate_upperChild_mother k z
    rw [hiter]
    have hcoords := one_act_gPlus_pow_mul (m - k) u.lowerChild
    simp only [z, sl2NatEquivPosRatPair_apply, lowerChild_x, lowerChild_y,
      upperVertex_lowerChild, toVertex_x, toVertex_y] at hcoords ⊢
    exact ⟨by linear_combination hcoords.1, by linear_combination hcoords.2⟩
  · rw [hs] at hs1; cases hs1

/-- Great-grandmother linear combination in the concave case $\delta(v) = -$ ((3.18)):
$v = (1 + m) u + u_+$. -/
theorem greatGrandmother_coords_of_cfSignBool_true {v u : PosRatPair} {m : ℕ}
    (hf : v.father = (u : FareyVertex)) (hs : v.cfSignBool = true)
    (hm_ne : PosRatPair.mother^[m] v ≠ PosRatPair.one)
    (hmu : PosRatPair.mother^[1 + m] v = u) :
    v.x = (1 + m) * u.x + u.upperVertex.x ∧ v.y = (1 + m) * u.y + u.upperVertex.y := by
  simpa using iterate_mother_coords_of_cfSignBool_true hf hs hm_ne hmu (Nat.zero_le m)

/-- Great-grandmother linear combination in the convex case $\delta(v) = +$ ((3.18)):
$v = (1 + m) u + u_-$. -/
theorem greatGrandmother_coords_of_cfSignBool_false {v u : PosRatPair} {m : ℕ}
    (hf : v.father = (u : FareyVertex)) (hs : v.cfSignBool = false)
    (hm_ne : PosRatPair.mother^[m] v ≠ PosRatPair.one)
    (hmu : PosRatPair.mother^[1 + m] v = u) :
    v.x = (1 + m) * u.x + u.lowerVertex.x ∧ v.y = (1 + m) * u.y + u.lowerVertex.y := by
  simpa using iterate_mother_coords_of_cfSignBool_false hf hs hm_ne hmu (Nat.zero_le m)

end PosRatPair

namespace IsFareyEdge

/-- Farey vertex $u + n \cdot w \in \mathcal{G}_0$ formed along an oriented Farey edge
$(u, w) \in \mathcal{G}_1$. -/
def addMulRight {u w : FareyVertex} (h : IsFareyEdge u w) (n : ℕ) : FareyVertex where
  x := u.x + n * w.x
  y := u.y + n * w.y
  coprime := by
    rw [← Nat.isCoprime_iff_coprime]
    refine ⟨w.y, -w.x, ?_⟩
    have hdet := isFareyEdge_iff.mp h
    push_cast
    linear_combination hdet

lemma addMulRight_def {u w : FareyVertex} (h : IsFareyEdge u w) (n : ℕ) :
    (h.addMulRight n).x = u.x + n * w.x ∧ (h.addMulRight n).y = u.y + n * w.y := ⟨rfl, rfl⟩

@[simp, grind =] lemma addMulRight_x {u w : FareyVertex} (h : IsFareyEdge u w) (n : ℕ) :
    (h.addMulRight n).x = u.x + n * w.x := by rfl

@[simp, grind =] lemma addMulRight_y {u w : FareyVertex} (h : IsFareyEdge u w) (n : ℕ) :
    (h.addMulRight n).y = u.y + n * w.y := by rfl

/-- $(u + n \cdot w, w)$ remains an oriented Farey edge for all $n \in \mathbb{N}$. -/
theorem isFareyEdge_addMulRight {u w : FareyVertex} (h : IsFareyEdge u w) (n : ℕ) :
    IsFareyEdge (h.addMulRight n) w := by
  rw [isFareyEdge_iff] at h ⊢
  simp only [addMulRight_x, addMulRight_y]
  push_cast
  linear_combination h

/-- Reduced positive rational pair $u + n \cdot w \in \underline{\mathbb{Q}}^+$ when $n \ge 1$. -/
def addMulRightPos {u w : FareyVertex} (h : IsFareyEdge u w) {n : ℕ} (hn : 1 ≤ n) : PosRatPair where
  x := u.x + n * w.x
  y := u.y + n * w.y
  x_pos := Nat.add_pos_left h.x_pos_left _
  y_pos := Nat.add_pos_right _ (Nat.mul_pos hn h.y_pos_right)
  coprime := (h.addMulRight n).coprime

@[simp, grind =] lemma toVertex_addMulRightPos {u w : FareyVertex} (h : IsFareyEdge u w)
    {n : ℕ} (hn : 1 ≤ n) :
    (h.addMulRightPos hn : FareyVertex) = h.addMulRight n := by
  ext <;> rfl

/-- Farey vertex $w + n \cdot u \in \mathcal{G}_0$ formed along an oriented Farey edge
$(u, w) \in \mathcal{G}_1$. -/
def addMulLeft {u w : FareyVertex} (h : IsFareyEdge u w) (n : ℕ) : FareyVertex where
  x := w.x + n * u.x
  y := w.y + n * u.y
  coprime := by
    rw [← Nat.isCoprime_iff_coprime]
    refine ⟨-u.y, u.x, ?_⟩
    have hdet := isFareyEdge_iff.mp h
    push_cast
    linear_combination hdet

lemma addMulLeft_def {u w : FareyVertex} (h : IsFareyEdge u w) (n : ℕ) :
    (h.addMulLeft n).x = w.x + n * u.x ∧ (h.addMulLeft n).y = w.y + n * u.y := ⟨rfl, rfl⟩

@[simp, grind =] lemma addMulLeft_x {u w : FareyVertex} (h : IsFareyEdge u w) (n : ℕ) :
    (h.addMulLeft n).x = w.x + n * u.x := by rfl

@[simp, grind =] lemma addMulLeft_y {u w : FareyVertex} (h : IsFareyEdge u w) (n : ℕ) :
    (h.addMulLeft n).y = w.y + n * u.y := by rfl

/-- $(u, w + n \cdot u)$ remains an oriented Farey edge for all $n \in \mathbb{N}$. -/
theorem isFareyEdge_addMulLeft {u w : FareyVertex} (h : IsFareyEdge u w) (n : ℕ) :
    IsFareyEdge u (h.addMulLeft n) := by
  rw [isFareyEdge_iff] at h ⊢
  simp only [addMulLeft_x, addMulLeft_y]
  push_cast
  linear_combination h

/-- Reduced positive rational pair $w + n \cdot u \in \underline{\mathbb{Q}}^+$ when $n \ge 1$. -/
def addMulLeftPos {u w : FareyVertex} (h : IsFareyEdge u w) {n : ℕ} (hn : 1 ≤ n) : PosRatPair where
  x := w.x + n * u.x
  y := w.y + n * u.y
  x_pos := Nat.add_pos_right _ (Nat.mul_pos hn h.x_pos_left)
  y_pos := Nat.add_pos_left h.y_pos_right _
  coprime := (h.addMulLeft n).coprime

@[simp, grind =] lemma toVertex_addMulLeftPos {u w : FareyVertex} (h : IsFareyEdge u w)
    {n : ℕ} (hn : 1 ≤ n) :
    (h.addMulLeftPos hn : FareyVertex) = h.addMulLeft n := by
  ext <;> rfl

end IsFareyEdge

namespace PosRatPair

lemma isFareyEdge_self_upperVertex (v : PosRatPair) :
    IsFareyEdge (v : FareyVertex) v.upperVertex := by
  have h := v.isFareyEdge_lower_upper.mediant_right
  rwa [mediant_isFareyEdge_lower_upper] at h

lemma isFareyEdge_lowerVertex_self (v : PosRatPair) :
    IsFareyEdge v.lowerVertex (v : FareyVertex) := by
  have h := v.isFareyEdge_lower_upper.left_mediant
  rwa [mediant_isFareyEdge_lower_upper] at h

/-- Positive fin vertex $v_+ + n \cdot v \in \mathcal{G}_0$ for $n \in \mathbb{N}$
((3.19)). -/
noncomputable def posFinElem (v : PosRatPair) (n : ℕ) : FareyVertex :=
  v.isFareyEdge_self_upperVertex.addMulLeft n

lemma posFinElem_def (v : PosRatPair) (n : ℕ) :
    v.posFinElem n = v.isFareyEdge_self_upperVertex.addMulLeft n := by rfl

@[simp, grind =] lemma posFinElem_x (v : PosRatPair) (n : ℕ) :
    (v.posFinElem n).x = v.upperVertex.x + n * v.x := by
  simp [posFinElem_def]

@[simp, grind =] lemma posFinElem_y (v : PosRatPair) (n : ℕ) :
    (v.posFinElem n).y = v.upperVertex.y + n * v.y := by
  simp [posFinElem_def]

/-- Positive fin element $v_+ + (k + 1) \cdot v \in \underline{\mathbb{Q}}^+$ indexed by
$k \in \mathbb{N}$ ((3.19)). -/
noncomputable def posFinAt (v : PosRatPair) (k : ℕ) : PosRatPair :=
  v.isFareyEdge_self_upperVertex.addMulLeftPos (Nat.succ_pos k)

lemma posFinAt_def (v : PosRatPair) (k : ℕ) :
    v.posFinAt k = v.isFareyEdge_self_upperVertex.addMulLeftPos (Nat.succ_pos k) := by rfl

@[simp, grind =] lemma toVertex_posFinAt (v : PosRatPair) (k : ℕ) :
    (v.posFinAt k : FareyVertex) = v.posFinElem (k + 1) := by
  simp [posFinAt_def, posFinElem_def]

@[simp, grind =] lemma posFinAt_x (v : PosRatPair) (k : ℕ) :
    (v.posFinAt k).x = v.upperVertex.x + (k + 1) * v.x := by
  have hx := congrArg FareyVertex.x (toVertex_posFinAt v k)
  simpa only [toVertex_x, posFinElem_x] using hx

@[simp, grind =] lemma posFinAt_y (v : PosRatPair) (k : ℕ) :
    (v.posFinAt k).y = v.upperVertex.y + (k + 1) * v.y := by
  have hy := congrArg FareyVertex.y (toVertex_posFinAt v k)
  simpa only [toVertex_y, posFinElem_y] using hy

lemma posFinAt_eq_sl2Nat (v : PosRatPair) (k : ℕ) :
    v.posFinAt k = sl2NatEquivPosRatPair (gMinus ^ k * v.upperChild.toSL2Nat) := by
  have hcoords := one_act_gMinus_pow_mul k v.upperChild
  simp only [upperChild_x, upperChild_y, lowerVertex_upperChild, toVertex_x,
    toVertex_y] at hcoords
  ext
  · rw [posFinAt_x, sl2NatEquivPosRatPair_apply, hcoords.1]; ring
  · rw [posFinAt_y, sl2NatEquivPosRatPair_apply, hcoords.2]; ring

@[simp, grind =] lemma posFinAt_zero (v : PosRatPair) : v.posFinAt 0 = v.upperChild := by
  rw [posFinAt_eq_sl2Nat, pow_zero, one_mul]
  exact sl2NatEquivPosRatPair.apply_symm_apply _

/-- Negative fin vertex $v_- + n \cdot v \in \mathcal{G}_0$ for $n \in \mathbb{N}$
((3.19)). -/
noncomputable def negFinElem (v : PosRatPair) (n : ℕ) : FareyVertex :=
  v.isFareyEdge_lowerVertex_self.addMulRight n

lemma negFinElem_def (v : PosRatPair) (n : ℕ) :
    v.negFinElem n = v.isFareyEdge_lowerVertex_self.addMulRight n := by rfl

@[simp, grind =] lemma negFinElem_x (v : PosRatPair) (n : ℕ) :
    (v.negFinElem n).x = v.lowerVertex.x + n * v.x := by
  simp [negFinElem_def]

@[simp, grind =] lemma negFinElem_y (v : PosRatPair) (n : ℕ) :
    (v.negFinElem n).y = v.lowerVertex.y + n * v.y := by
  simp [negFinElem_def]

/-- Negative fin element $v_- + (k + 1) \cdot v \in \underline{\mathbb{Q}}^+$ indexed by
$k \in \mathbb{N}$ ((3.19)). -/
noncomputable def negFinAt (v : PosRatPair) (k : ℕ) : PosRatPair :=
  v.isFareyEdge_lowerVertex_self.addMulRightPos (Nat.succ_pos k)

lemma negFinAt_def (v : PosRatPair) (k : ℕ) :
    v.negFinAt k = v.isFareyEdge_lowerVertex_self.addMulRightPos (Nat.succ_pos k) := by rfl

@[simp, grind =] lemma toVertex_negFinAt (v : PosRatPair) (k : ℕ) :
    (v.negFinAt k : FareyVertex) = v.negFinElem (k + 1) := by
  simp [negFinAt_def, negFinElem_def]

@[simp, grind =] lemma negFinAt_x (v : PosRatPair) (k : ℕ) :
    (v.negFinAt k).x = v.lowerVertex.x + (k + 1) * v.x := by
  have hx := congrArg FareyVertex.x (toVertex_negFinAt v k)
  simpa only [toVertex_x, negFinElem_x] using hx

@[simp, grind =] lemma negFinAt_y (v : PosRatPair) (k : ℕ) :
    (v.negFinAt k).y = v.lowerVertex.y + (k + 1) * v.y := by
  have hy := congrArg FareyVertex.y (toVertex_negFinAt v k)
  simpa only [toVertex_y, negFinElem_y] using hy

lemma negFinAt_eq_sl2Nat (v : PosRatPair) (k : ℕ) :
    v.negFinAt k = sl2NatEquivPosRatPair (gPlus ^ k * v.lowerChild.toSL2Nat) := by
  have hcoords := one_act_gPlus_pow_mul k v.lowerChild
  simp only [lowerChild_x, lowerChild_y, upperVertex_lowerChild, toVertex_x,
    toVertex_y] at hcoords
  ext
  · rw [negFinAt_x, sl2NatEquivPosRatPair_apply, hcoords.1]; ring
  · rw [negFinAt_y, sl2NatEquivPosRatPair_apply, hcoords.2]; ring

@[simp, grind =] lemma negFinAt_zero (v : PosRatPair) : v.negFinAt 0 = v.lowerChild := by
  rw [negFinAt_eq_sl2Nat, pow_zero, one_mul]
  exact sl2NatEquivPosRatPair.apply_symm_apply _

/-- Positive fin $f_v^+ = \{v_+ + n \cdot v \mid n \ge 1\} \subseteq \underline{\mathbb{Q}}^+$
((3.19)). -/
noncomputable def posFin (v : PosRatPair) : Set PosRatPair := Set.range v.posFinAt

lemma posFin_def (v : PosRatPair) : v.posFin = Set.range v.posFinAt := by rfl

@[simp, grind =] lemma mem_posFin_iff {v w : PosRatPair} :
    w ∈ v.posFin ↔ ∃ n ≥ 1, (w : FareyVertex) = v.posFinElem n := by
  rw [posFin_def, Set.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, Nat.succ_pos k, toVertex_posFinAt v k⟩
  · rintro ⟨n, hn, hw⟩
    refine ⟨n - 1, toVertex_injective ?_⟩
    rw [toVertex_posFinAt, Nat.sub_add_cancel hn, hw]

/-- Negative fin $f_v^- = \{v_- + n \cdot v \mid n \ge 1\} \subseteq \underline{\mathbb{Q}}^+$
((3.19)). -/
noncomputable def negFin (v : PosRatPair) : Set PosRatPair := Set.range v.negFinAt

lemma negFin_def (v : PosRatPair) : v.negFin = Set.range v.negFinAt := by rfl

@[simp, grind =] lemma mem_negFin_iff {v w : PosRatPair} :
    w ∈ v.negFin ↔ ∃ n ≥ 1, (w : FareyVertex) = v.negFinElem n := by
  rw [negFin_def, Set.mem_range]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨k + 1, Nat.succ_pos k, toVertex_negFinAt v k⟩
  · rintro ⟨n, hn, hw⟩
    refine ⟨n - 1, toVertex_injective ?_⟩
    rw [toVertex_negFinAt, Nat.sub_add_cancel hn, hw]

/-- Full fin $f_v = f_v^+ \cup f_v^- \subseteq \underline{\mathbb{Q}}^+$ around $v$
((3.19)). -/
noncomputable def finSet (v : PosRatPair) : Set PosRatPair := v.posFin ∪ v.negFin

lemma finSet_def (v : PosRatPair) : v.finSet = v.posFin ∪ v.negFin := by rfl

lemma lt_of_mem_posFin {v w : PosRatPair} (hw : w ∈ v.posFin) : v < w := by
  rw [posFin_def] at hw
  rcases hw with ⟨k, rfl⟩
  rw [← toVertex_lt_toVertex, toVertex_posFinAt, posFinElem_def]
  exact (v.isFareyEdge_self_upperVertex.isFareyEdge_addMulLeft (k + 1)).lt

lemma lt_of_mem_negFin {v w : PosRatPair} (hw : w ∈ v.negFin) : w < v := by
  rw [negFin_def] at hw
  rcases hw with ⟨k, rfl⟩
  rw [← toVertex_lt_toVertex, toVertex_negFinAt, negFinElem_def]
  exact (v.isFareyEdge_lowerVertex_self.isFareyEdge_addMulRight (k + 1)).lt

/-- Disjointness $f_v^+ \cap f_v^- = \emptyset$ ((3.19)). -/
theorem disjoint_posFin_negFin (v : PosRatPair) : Disjoint v.posFin v.negFin :=
  Set.disjoint_left.mpr fun _ hp hn ↦ (lt_of_mem_posFin hp).not_gt (lt_of_mem_negFin hn)

/-- Disjointness $M^{-1}(v) \cap F^{-1}(v) = \emptyset$ ((3.19)). -/
theorem disjoint_offsprings_fatherPreimage (v : PosRatPair) :
    Disjoint {w : PosRatPair | w ≠ PosRatPair.one ∧ w.mother = v}
      {w : PosRatPair | w ≠ PosRatPair.one ∧ w.father = (v : FareyVertex)} :=
  Set.disjoint_left.mpr fun _ ⟨hw, hm⟩ ⟨_, hf⟩ ↦
    mother_ne_father_of_ne_one hw (by rw [hm, hf])

/-- Fin decomposition $M^{-1}(v) \cup F^{-1}(v) = f_v^+ \cup f_v^- = f_v$ ((3.19)). -/
theorem offsprings_union_fatherPreimage_eq_finSet (v : PosRatPair) :
    {w : PosRatPair | w ≠ PosRatPair.one ∧ w.mother = v} ∪
        {w : PosRatPair | w ≠ PosRatPair.one ∧ w.father = (v : FareyVertex)} =
      v.finSet := by
  rw [setOf_ne_one_and_mother_eq, finSet_def, posFin_def, negFin_def]
  ext w
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
    Set.mem_range]
  constructor
  · rintro ((rfl | rfl) | ⟨-, hf⟩)
    · exact Or.inl ⟨0, posFinAt_zero v⟩
    · exact Or.inr ⟨0, negFinAt_zero v⟩
    · obtain ⟨m, _, ⟨-, hsl⟩ | ⟨-, hsl⟩⟩ := father_eq_toVertex_iff_matrix.mp hf
      · refine Or.inr ⟨m, ?_⟩
        rw [negFinAt_eq_sl2Nat, ← hsl, sl2NatEquivPosRatPair_apply, one_act_toSL2Nat]
      · refine Or.inl ⟨m, ?_⟩
        rw [posFinAt_eq_sl2Nat, ← hsl, sl2NatEquivPosRatPair_apply, one_act_toSL2Nat]
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · cases k with
      | zero => exact Or.inl (Or.inl (posFinAt_zero v))
      | succ k =>
        right
        have hf : (v.posFinAt (k + 1)).father = (v : FareyVertex) := by
          rw [father_eq_toVertex_iff_matrix]
          refine ⟨k + 1, Nat.succ_pos k, Or.inr ⟨?_, ?_⟩⟩
          · have hlc : v.posFinAt (k + 1) = (v.posFinAt k).lowerChild := by
              apply sl2NatEquivPosRatPair.symm.injective
              change (v.posFinAt (k + 1)).toSL2Nat = (v.posFinAt k).lowerChild.toSL2Nat
              rw [toSL2Nat_lowerChild, posFinAt_eq_sl2Nat, posFinAt_eq_sl2Nat,
                sl2NatEquivPosRatPair_apply, sl2NatEquivPosRatPair_apply, toSL2Nat_one_act,
                toSL2Nat_one_act, pow_succ', mul_assoc]
            rw [hlc, cfSignBool_lowerChild]
          · rw [posFinAt_eq_sl2Nat, sl2NatEquivPosRatPair_apply, toSL2Nat_one_act]
        exact ⟨fun h1 ↦ toVertex_ne_infty v (by rw [← hf, h1, father_one]), hf⟩
    · cases k with
      | zero => exact Or.inl (Or.inr (negFinAt_zero v))
      | succ k =>
        right
        have hf : (v.negFinAt (k + 1)).father = (v : FareyVertex) := by
          rw [father_eq_toVertex_iff_matrix]
          refine ⟨k + 1, Nat.succ_pos k, Or.inl ⟨?_, ?_⟩⟩
          · have huc : v.negFinAt (k + 1) = (v.negFinAt k).upperChild := by
              apply sl2NatEquivPosRatPair.symm.injective
              change (v.negFinAt (k + 1)).toSL2Nat = (v.negFinAt k).upperChild.toSL2Nat
              rw [toSL2Nat_upperChild, negFinAt_eq_sl2Nat, negFinAt_eq_sl2Nat,
                sl2NatEquivPosRatPair_apply, sl2NatEquivPosRatPair_apply, toSL2Nat_one_act,
                toSL2Nat_one_act, pow_succ', mul_assoc]
            rw [huc, cfSignBool_upperChild]
          · rw [negFinAt_eq_sl2Nat, sl2NatEquivPosRatPair_apply, toSL2Nat_one_act]
        exact ⟨fun h1 ↦ toVertex_ne_infty v (by rw [← hf, h1, father_one]), hf⟩

/-- Boundary fin characterization $F^{-1}(\underline{\infty}) = \{(1, n) \mid n \ge 1\}$
((3.19)). -/
theorem setOf_father_eq_infty :
    {w : PosRatPair | w.father = FareyVertex.infty} = {v : PosRatPair | v.x = 1} := by
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hf
    rw [father_def] at hf
    split_ifs at hf with hs
    · exact (upperVertex_eq_infty_iff w).mp hf
    · exact absurd hf (lowerVertex_ne_infty w)
  · intro hwx
    have hup : w.upperVertex = FareyVertex.infty := (upperVertex_eq_infty_iff w).mpr hwx
    by_cases hw1 : w = PosRatPair.one
    · subst hw1; exact father_one
    · have hs : w.cfSignBool = false := by
        cases hsb : w.cfSignBool
        · rfl
        · exfalso
          have hm := (father_and_mother_of_cfSignBool_true hw1 hsb).2
          rw [hup] at hm
          exact toVertex_ne_infty w.mother hm
      rw [father_def, hs]
      simp [hup]

/-- Boundary fin characterization $F^{-1}(\underline{0}) = \{(n, 1) \mid n \ge 2\}$ for our
single-valued `father` (which assigns `one.father = infty`, (3.14)). -/
theorem setOf_father_eq_zero :
    {w : PosRatPair | w.father = FareyVertex.zero} =
      {v : PosRatPair | v ≠ PosRatPair.one ∧ v.y = 1} := by
  ext w
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hf
    have hw1 : w ≠ PosRatPair.one := by
      rintro rfl; rw [father_one] at hf; exact FareyVertex.zero_lt_infty.ne' hf
    refine ⟨hw1, ?_⟩
    rw [father_def] at hf
    split_ifs at hf with hs
    · exact absurd hf (upperVertex_ne_zero w)
    · exact (lowerVertex_eq_zero_iff w).mp hf
  · rintro ⟨hw1, hwy⟩
    have hlo : w.lowerVertex = FareyVertex.zero := (lowerVertex_eq_zero_iff w).mpr hwy
    have hs : w.cfSignBool = true := by
      cases hsb : w.cfSignBool
      · exfalso
        have hm := (father_and_mother_of_cfSignBool_false hw1 hsb).2
        rw [hlo] at hm
        exact toVertex_ne_zero w.mother hm
      · rfl
    rw [father_def, hs]
    simp [hlo]

/-- Boundary fin including the root $\underline{1}$ (`fib.tex:937–940`, (3.19)):
$\{w \mid F(w) = \underline{0} \lor w = \underline{1}\} = \{(n, 1) \mid n \ge 1\}$. -/
theorem setOf_father_eq_zero_or_eq_one :
    {w : PosRatPair | w.father = FareyVertex.zero ∨ w = PosRatPair.one} =
      {v : PosRatPair | v.y = 1} := by
  ext w
  have hz := Set.ext_iff.mp setOf_father_eq_zero w
  simp only [Set.mem_ofPred_eq] at hz ⊢
  rw [hz]
  constructor
  · rintro (⟨-, hy⟩ | rfl)
    · exact hy
    · rfl
  · intro hy
    by_cases hw1 : w = PosRatPair.one
    · exact Or.inr hw1
    · exact Or.inl ⟨hw1, hy⟩

end PosRatPair

end Papers.arxiv_2105_14537
