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

public import Papers.arxiv_2105_14537.ContinuedFraction

import Mathlib.Tactic

/-!
# Stern--Brocot Offsprings, Mother, Father, and Continued-Fraction Kinship

Formalization of upper/lower bounds ((3.10)), Stern--Brocot offsprings
((3.11)--(3.12)), mother and father maps ((3.13)--(3.15)),
and continued-fraction kinship formulas ((3.16)) of Shai Haran, *Meditations on the
Farey Fractal* (`arXiv:2105.14537v2`).

## Main declarations

- `Papers.arxiv_2105_14537.PosRatPair.upperChild`,
  `Papers.arxiv_2105_14537.PosRatPair.lowerChild`, `Papers.arxiv_2105_14537.PosRatPair.mother`,
  `Papers.arxiv_2105_14537.PosRatPair.father`: Stern--Brocot offsprings $v + v_+$ and $v + v_-$,
  mother $M(v)$, and father $F(v)$.
- `Papers.arxiv_2105_14537.PosRatPair.cfWord_mother`,
  `Papers.arxiv_2105_14537.PosRatPair.toRat_mother_of_one_lt_getLast`,
  `Papers.arxiv_2105_14537.PosRatPair.toRat_mother_of_getLast_eq_one`,
  `Papers.arxiv_2105_14537.PosRatPair.father_counterexample_gt_one`,
  `Papers.arxiv_2105_14537.PosRatPair.father_counterexample_eq_one`,
  `Papers.arxiv_2105_14537.PosRatPair.father_of_two_le_length`,
  `Papers.arxiv_2105_14537.PosRatPair.toRat_father_of_two_le_length`: continued-fraction formulas
  for $M(v)$ and $F(v)$ across all word lengths $\ell \ge 0$.

## Source correspondence

- Equation (3.10): `Papers.arxiv_2105_14537.PosRatPair.setOf_upperVertex_eq_infty`,
  `Papers.arxiv_2105_14537.PosRatPair.setOf_lowerVertex_eq_zero`.
- Equations (3.11)--(3.12): `Papers.arxiv_2105_14537.PosRatPair.upperChild`,
  `Papers.arxiv_2105_14537.PosRatPair.lowerChild`,
  `Papers.arxiv_2105_14537.PosRatPair.lt_upperChild`,
  `Papers.arxiv_2105_14537.PosRatPair.lowerChild_lt`.
- Equation (3.13): `Papers.arxiv_2105_14537.PosRatPair.mother`,
  `Papers.arxiv_2105_14537.PosRatPair.toVertex_mother_of_ne_one`,
  `Papers.arxiv_2105_14537.PosRatPair.setOf_ne_one_and_mother_eq`,
  `Papers.arxiv_2105_14537.PosRatPair.l1Norm_mother_lt`,
  `Papers.arxiv_2105_14537.PosRatPair.toVertex_mother_eq_ite_l1Norm`.
- Equations (3.14)--(3.15): `Papers.arxiv_2105_14537.PosRatPair.father`,
  `Papers.arxiv_2105_14537.PosRatPair.pair_lowerVertex_upperVertex_one`,
  `Papers.arxiv_2105_14537.PosRatPair.pair_mother_father_of_ne_one`.
- Equation (3.16): `Papers.arxiv_2105_14537.PosRatPair.cfWord_mother`,
  `Papers.arxiv_2105_14537.PosRatPair.toRat_mother_of_length_eq_zero`,
  `Papers.arxiv_2105_14537.PosRatPair.toRat_mother_of_one_lt_getLast`,
  `Papers.arxiv_2105_14537.PosRatPair.toRat_mother_of_getLast_eq_one`,
  `Papers.arxiv_2105_14537.PosRatPair.father_counterexample_gt_one`,
  `Papers.arxiv_2105_14537.PosRatPair.father_counterexample_eq_one`,
  `Papers.arxiv_2105_14537.PosRatPair.father_of_length_eq_zero`,
  `Papers.arxiv_2105_14537.PosRatPair.father_of_length_eq_one`,
  `Papers.arxiv_2105_14537.PosRatPair.father_of_two_le_length`,
  `Papers.arxiv_2105_14537.PosRatPair.toRat_father_of_two_le_length`.

## Formalization Notes

- **Statement discrepancy in the continued-fraction display (3.16) for $F(v)$ when
  $\ell \ge 2$ (`arXiv:2105.14537v2`, `fib.tex:941–967`)**: Because the shifted continued fraction
  notation (3.9) ends in $a_\ell + 1$, dropping $a_\ell$ from $v = \ldbrack a_0, \dots,
  a_\ell \rdbrack$ ($\ell \ge 2$) yields the intermediate word $u = \ldbrack a_0, \dots, a_{\ell-1}
  \rdbrack$, whereas the father $F(v) = t_{\delta(v)}(v)$ equals $M(u)$ rather than $u$ (when
  $a_\ell > 1$) or $\ldbrack a_0, \dots, a_{\ell-2} \rdbrack$ unconditionally (when $a_\ell = 1$).
  Specifically, for $v = (19, 44)$ with word $(2, [3, 5])$ ($\ell = 2$, $a_2 = 5 > 1$), $F(v) = (3,
  7)$ has rational value $7 / 3$, whereas $\ldbrack 2, 3 \rdbrack = 9 / 4$
  (`Papers.arxiv_2105_14537.PosRatPair.father_counterexample_gt_one`); and for $v' = (7, 16)$ with
  word $(2, [3, 1])$ ($\ell = 2$, $a_2 = 1$), $F(v') = (3, 7)$ again has rational value $7 / 3$,
  whereas $\ldbrack 2 \rdbrack = 3$
  (`Papers.arxiv_2105_14537.PosRatPair.father_counterexample_eq_one`). For all $\ell \ge 2$,
  $F(v)$ depends on $a_{\ell-1}$ (independently of $a_\ell$) and equals $M(\ldbrack a_0, \dots,
  a_{\ell-1} \rdbrack)$, giving $\ldbrack a_0, \dots, a_{\ell-1} - 1 \rdbrack$ if $a_{\ell-1} > 1$
  and $\ldbrack a_0, \dots, a_{\ell-2} \rdbrack$ if $a_{\ell-1} = 1$
  (`Papers.arxiv_2105_14537.PosRatPair.father_of_two_le_length`,
  `Papers.arxiv_2105_14537.PosRatPair.toRat_father_of_two_le_length`).
-/

public section

namespace Papers.arxiv_2105_14537

namespace PosRatPair

/-! ### Part 1: Upper/Lower Bounds, Offsprings, Mother, and Father -/

@[simp, grind =] lemma lowerVertex_one : PosRatPair.one.lowerVertex = FareyVertex.zero := by
  simp [lowerVertex_def]

@[simp, grind =] lemma upperVertex_one : PosRatPair.one.upperVertex = FareyVertex.infty := by
  simp [upperVertex_def]

lemma lowerVertex_ne_infty (v : PosRatPair) : v.lowerVertex ≠ FareyVertex.infty :=
  v.isFareyEdge_lower_upper.ne_infty_left

lemma upperVertex_ne_zero (v : PosRatPair) : v.upperVertex ≠ FareyVertex.zero :=
  v.isFareyEdge_lower_upper.ne_zero_right

lemma l1Norm_eq_add_lower_upper (v : PosRatPair) :
    v.l1Norm = v.lowerVertex.l1Norm + v.upperVertex.l1Norm := by
  have hx := congrArg PosRatPair.x (mediant_isFareyEdge_lower_upper v)
  have hy := congrArg PosRatPair.y (mediant_isFareyEdge_lower_upper v)
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y] at hx hy
  rw [l1Norm_def, FareyVertex.l1Norm_def, FareyVertex.l1Norm_def, ← hx, ← hy]
  omega

/-- Preimage characterization $v_+ = \underline{\infty} \iff v.x = 1$. -/
@[simp, grind =] theorem upperVertex_eq_infty_iff (v : PosRatPair) :
    v.upperVertex = FareyVertex.infty ↔ v.x = 1 := by
  have hx := congrArg PosRatPair.x (mediant_isFareyEdge_lower_upper v)
  simp only [IsFareyEdge.mediant_x] at hx
  have hlx : 0 < v.lowerVertex.x := v.isFareyEdge_lower_upper.x_pos_left
  constructor
  · intro h
    rw [h, FareyVertex.infty_x, add_zero] at hx
    have hdet := isFareyEdge_iff.mp v.isFareyEdge_lower_upper
    rw [h, FareyVertex.infty_x, FareyVertex.infty_y] at hdet
    omega
  · intro hvx
    rw [← FareyVertex.x_eq_zero_iff]
    omega

/-- Preimage $t_+^{-1}(\underline{\infty}) = \{(1, n) \mid n \ge 1\}$ ((3.10)). -/
theorem setOf_upperVertex_eq_infty :
    {v : PosRatPair | v.upperVertex = FareyVertex.infty} = {v : PosRatPair | v.x = 1} := by
  ext v; exact upperVertex_eq_infty_iff v

/-- Preimage characterization $v_- = \underline{0} \iff v.y = 1$. -/
@[simp, grind =] theorem lowerVertex_eq_zero_iff (v : PosRatPair) :
    v.lowerVertex = FareyVertex.zero ↔ v.y = 1 := by
  have hy := congrArg PosRatPair.y (mediant_isFareyEdge_lower_upper v)
  simp only [IsFareyEdge.mediant_y] at hy
  have huy : 0 < v.upperVertex.y := v.isFareyEdge_lower_upper.y_pos_right
  constructor
  · intro h
    rw [h, FareyVertex.zero_y, zero_add] at hy
    have hdet := isFareyEdge_iff.mp v.isFareyEdge_lower_upper
    rw [h, FareyVertex.zero_x, FareyVertex.zero_y] at hdet
    omega
  · intro hvy
    rw [← FareyVertex.y_eq_zero_iff]
    omega

/-- Preimage $t_-^{-1}(\underline{0}) = \{(n, 1) \mid n \ge 1\}$ ((3.10)). -/
theorem setOf_lowerVertex_eq_zero :
    {v : PosRatPair | v.lowerVertex = FareyVertex.zero} = {v : PosRatPair | v.y = 1} := by
  ext v; exact lowerVertex_eq_zero_iff v

/-- Upper Stern--Brocot offspring $v + v_+ \in \underline{\mathbb{Q}}^+$ ((3.11)),
corresponding to $g_+ \cdot g_v$ ((3.12)). -/
noncomputable def upperChild (v : PosRatPair) : PosRatPair :=
  sl2NatEquivPosRatPair (gPlus * v.toSL2Nat)

/-- Lower Stern--Brocot offspring $v + v_- \in \underline{\mathbb{Q}}^+$ ((3.11)),
corresponding to $g_- \cdot g_v$ ((3.12)). -/
noncomputable def lowerChild (v : PosRatPair) : PosRatPair :=
  sl2NatEquivPosRatPair (gMinus * v.toSL2Nat)

lemma upperChild_def (v : PosRatPair) :
    v.upperChild = sl2NatEquivPosRatPair (gPlus * v.toSL2Nat) := by rfl

lemma lowerChild_def (v : PosRatPair) :
    v.lowerChild = sl2NatEquivPosRatPair (gMinus * v.toSL2Nat) := by rfl

@[simp, grind =] lemma toSL2Nat_upperChild (v : PosRatPair) :
    v.upperChild.toSL2Nat = gPlus * v.toSL2Nat :=
  toSL2Nat_one_act (gPlus * v.toSL2Nat)

@[simp, grind =] lemma toSL2Nat_lowerChild (v : PosRatPair) :
    v.lowerChild.toSL2Nat = gMinus * v.toSL2Nat :=
  toSL2Nat_one_act (gMinus * v.toSL2Nat)

@[simp, grind =] lemma upperChild_x (v : PosRatPair) :
    v.upperChild.x = v.x + v.upperVertex.x :=
  (one_act_gPlus_mul_toSL2Nat v).1

@[simp, grind =] lemma upperChild_y (v : PosRatPair) :
    v.upperChild.y = v.y + v.upperVertex.y :=
  (one_act_gPlus_mul_toSL2Nat v).2

@[simp, grind =] lemma lowerChild_x (v : PosRatPair) :
    v.lowerChild.x = v.x + v.lowerVertex.x :=
  (one_act_gMinus_mul_toSL2Nat v).1

@[simp, grind =] lemma lowerChild_y (v : PosRatPair) :
    v.lowerChild.y = v.y + v.lowerVertex.y :=
  (one_act_gMinus_mul_toSL2Nat v).2

@[simp, grind =] lemma lowerVertex_upperChild (v : PosRatPair) :
    v.upperChild.lowerVertex = (v : FareyVertex) := by
  have hz : FareyVertex.zero.act gPlus = (PosRatPair.one : FareyVertex) := by
    ext <;> apply Int.ofNat_inj.mp <;> simp
  rw [lowerVertex_def, toSL2Nat_upperChild, FareyVertex.act_mul, hz, ← toVertex_act,
    one_act_toSL2Nat]

@[simp, grind =] lemma upperVertex_upperChild (v : PosRatPair) :
    v.upperChild.upperVertex = v.upperVertex := by
  have hi : FareyVertex.infty.act gPlus = FareyVertex.infty := by
    ext <;> apply Int.ofNat_inj.mp <;> simp
  rw [upperVertex_def, toSL2Nat_upperChild, FareyVertex.act_mul, hi, upperVertex_def]

@[simp, grind =] lemma lowerVertex_lowerChild (v : PosRatPair) :
    v.lowerChild.lowerVertex = v.lowerVertex := by
  have hz : FareyVertex.zero.act gMinus = FareyVertex.zero := by
    ext <;> apply Int.ofNat_inj.mp <;> simp
  rw [lowerVertex_def, toSL2Nat_lowerChild, FareyVertex.act_mul, hz, lowerVertex_def]

@[simp, grind =] lemma upperVertex_lowerChild (v : PosRatPair) :
    v.lowerChild.upperVertex = (v : FareyVertex) := by
  have hi : FareyVertex.infty.act gMinus = (PosRatPair.one : FareyVertex) := by
    ext <;> apply Int.ofNat_inj.mp <;> simp
  rw [upperVertex_def, toSL2Nat_lowerChild, FareyVertex.act_mul, hi, ← toVertex_act,
    one_act_toSL2Nat]

/-- Every $v \in \underline{\mathbb{Q}}^+$ satisfies $v < v + v_+$. -/
@[simp] theorem lt_upperChild (v : PosRatPair) : v < v.upperChild := by
  have he := v.upperChild.isFareyEdge_lower_upper
  have hlt := he.lt_mediant
  rwa [mediant_isFareyEdge_lower_upper, lowerVertex_upperChild, toVertex_lt_toVertex] at hlt

/-- Every $v \in \underline{\mathbb{Q}}^+$ satisfies $v + v_- < v$. -/
@[simp] theorem lowerChild_lt (v : PosRatPair) : v.lowerChild < v := by
  have he := v.lowerChild.isFareyEdge_lower_upper
  have hlt := he.mediant_lt
  rwa [mediant_isFareyEdge_lower_upper, upperVertex_lowerChild, toVertex_lt_toVertex] at hlt

theorem upperChild_ne_lowerChild (v : PosRatPair) : v.upperChild ≠ v.lowerChild :=
  ((lowerChild_lt v).trans (lt_upperChild v)).ne'

@[simp, grind =] lemma cfWord_upperChild (v : PosRatPair) :
    v.upperChild.cfWord = v.cfWord.prependGen false := by
  apply RunLengthWord.toSL2Nat_injective; simp

@[simp, grind =] lemma cfWord_lowerChild (v : PosRatPair) :
    v.lowerChild.cfWord = v.cfWord.prependGen true := by
  apply RunLengthWord.toSL2Nat_injective; simp

@[simp, grind =] lemma cfSignBool_upperChild (v : PosRatPair) :
    v.upperChild.cfSignBool = false := by
  simp [cfSignBool_def]

@[simp, grind =] lemma cfSignBool_lowerChild (v : PosRatPair) :
    v.lowerChild.cfSignBool = true := by
  simp [cfSignBool_def]

lemma upperChild_ne_one (v : PosRatPair) : v.upperChild ≠ PosRatPair.one :=
  fun h ↦ RunLengthWord.prependGen_ne_zero false v.cfWord
    (cfWord_upperChild v ▸ cfWord_eq_zero_iff.mpr h)

lemma lowerChild_ne_one (v : PosRatPair) : v.lowerChild ≠ PosRatPair.one :=
  fun h ↦ RunLengthWord.prependGen_ne_zero true v.cfWord
    (cfWord_lowerChild v ▸ cfWord_eq_zero_iff.mpr h)

/-- Mother map $M : \underline{\mathbb{Q}}^+ \to \underline{\mathbb{Q}}^+$ ((3.13)),
stripping one leftmost generator from $g_v$ for $v \ne \underline{1}$ and fixing
$\underline{1} = (1, 1)$. -/
noncomputable def mother (v : PosRatPair) : PosRatPair :=
  runLengthWordEquivPosRatPair v.cfWord.dropLeft

lemma mother_def (v : PosRatPair) :
    v.mother = runLengthWordEquivPosRatPair v.cfWord.dropLeft := by rfl

@[simp, grind =] lemma cfWord_mother (v : PosRatPair) :
    v.mother.cfWord = v.cfWord.dropLeft := by
  rw [mother_def, cfWord_runLengthWordEquivPosRatPair]

@[simp, grind =] lemma mother_one : PosRatPair.one.mother = PosRatPair.one := by
  simp [mother_def]

@[simp, grind =] theorem mother_upperChild (v : PosRatPair) : v.upperChild.mother = v := by
  simp [mother_def]

@[simp, grind =] theorem mother_lowerChild (v : PosRatPair) : v.lowerChild.mother = v := by
  simp [mother_def]

lemma eq_upperChild_mother_of_ne_one {v : PosRatPair} (hv : v ≠ PosRatPair.one)
    (hs : v.cfSignBool = false) : v = v.mother.upperChild := by
  have hw : v.cfWord ≠ RunLengthWord.zero := mt cfWord_eq_zero_iff.mp hv
  apply sl2NatEquivPosRatPair.symm.injective
  change v.toSL2Nat = v.mother.upperChild.toSL2Nat
  rw [toSL2Nat_upperChild, ← toSL2Nat_cfWord v,
    RunLengthWord.toSL2Nat_eq_genOfBool_mul_dropLeft hw, ← cfSignBool_def, hs, genOfBool_false,
    ← cfWord_mother, toSL2Nat_cfWord]

lemma eq_lowerChild_mother_of_ne_one {v : PosRatPair} (hv : v ≠ PosRatPair.one)
    (hs : v.cfSignBool = true) : v = v.mother.lowerChild := by
  have hw : v.cfWord ≠ RunLengthWord.zero := mt cfWord_eq_zero_iff.mp hv
  apply sl2NatEquivPosRatPair.symm.injective
  change v.toSL2Nat = v.mother.lowerChild.toSL2Nat
  rw [toSL2Nat_lowerChild, ← toSL2Nat_cfWord v,
    RunLengthWord.toSL2Nat_eq_genOfBool_mul_dropLeft hw, ← cfSignBool_def, hs, genOfBool_true,
    ← cfWord_mother, toSL2Nat_cfWord]

/-- Mother formula $M(v) = t_{-\delta(v)}(v)$ for $v \ne \underline{1}$ ((3.13)). -/
theorem toVertex_mother_of_ne_one {v : PosRatPair} (hv : v ≠ PosRatPair.one) :
    (v.mother : FareyVertex) =
      if v.cfSignBool = false then v.lowerVertex else v.upperVertex := by
  cases hs : v.cfSignBool
  · have heq := eq_upperChild_mother_of_ne_one hv hs
    simp only [↓reduceIte]
    conv_rhs => rw [heq, lowerVertex_upperChild]
  · have heq := eq_lowerChild_mother_of_ne_one hv hs
    simp only [Bool.true_eq_false, ↓reduceIte]
    conv_rhs => rw [heq, upperVertex_lowerChild]

/-- Offspring preimage $M^{-1}(v) = \{v + v_+, v + v_-\}$ inside
$\underline{\mathbb{Q}}^+ \setminus \{\underline{1}\}$ ((3.13)). -/
theorem setOf_ne_one_and_mother_eq (v : PosRatPair) :
    {w : PosRatPair | w ≠ PosRatPair.one ∧ w.mother = v} = {v.upperChild, v.lowerChild} := by
  ext w
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hw, rfl⟩
    cases hs : w.cfSignBool
    · exact Or.inl (eq_upperChild_mother_of_ne_one hw hs)
    · exact Or.inr (eq_lowerChild_mother_of_ne_one hw hs)
  · rintro (rfl | rfl)
    · exact ⟨upperChild_ne_one v, mother_upperChild v⟩
    · exact ⟨lowerChild_ne_one v, mother_lowerChild v⟩

/-- Strict $\ell^1$-norm descent $|M(v)|_1 < |v|_1$ for $v \ne \underline{1}$. -/
theorem l1Norm_mother_lt {v : PosRatPair} (hv : v ≠ PosRatPair.one) :
    v.mother.l1Norm < v.l1Norm := by
  cases hs : v.cfSignBool
  · conv_rhs => rw [eq_upperChild_mother_of_ne_one hv hs, l1Norm_eq_add_lower_upper,
      lowerVertex_upperChild, upperVertex_upperChild, l1Norm_toVertex]
    have hpos := FareyVertex.one_le_l1Norm v.mother.upperVertex
    omega
  · conv_rhs => rw [eq_lowerChild_mother_of_ne_one hv hs, l1Norm_eq_add_lower_upper,
      lowerVertex_lowerChild, upperVertex_lowerChild, l1Norm_toVertex]
    have hpos := FareyVertex.one_le_l1Norm v.mother.lowerVertex
    omega

lemma l1Norm_upperVertex_lt_lowerVertex_of_cfSignBool_false {v : PosRatPair}
    (hv : v ≠ PosRatPair.one) (hs : v.cfSignBool = false) :
    v.upperVertex.l1Norm < v.lowerVertex.l1Norm := by
  rw [eq_upperChild_mother_of_ne_one hv hs, upperVertex_upperChild, lowerVertex_upperChild,
    l1Norm_toVertex, l1Norm_eq_add_lower_upper]
  have := FareyVertex.one_le_l1Norm v.mother.lowerVertex
  omega

lemma l1Norm_lowerVertex_lt_upperVertex_of_cfSignBool_true {v : PosRatPair}
    (hv : v ≠ PosRatPair.one) (hs : v.cfSignBool = true) :
    v.lowerVertex.l1Norm < v.upperVertex.l1Norm := by
  rw [eq_lowerChild_mother_of_ne_one hv hs, lowerVertex_lowerChild, upperVertex_lowerChild,
    l1Norm_toVertex, l1Norm_eq_add_lower_upper]
  have := FareyVertex.one_le_l1Norm v.mother.upperVertex
  omega

/-- For $v \ne \underline{1}$, $M(v)$ is whichever of $v_-$, $v_+$ has strictly larger
$\ell^1$ norm. -/
theorem toVertex_mother_eq_ite_l1Norm {v : PosRatPair} (hv : v ≠ PosRatPair.one) :
    (v.mother : FareyVertex) =
      if v.upperVertex.l1Norm < v.lowerVertex.l1Norm then v.lowerVertex else v.upperVertex := by
  rw [toVertex_mother_of_ne_one hv]
  cases hs : v.cfSignBool
  · have hlt := l1Norm_upperVertex_lt_lowerVertex_of_cfSignBool_false hv hs
    simp [hlt]
  · have hlt := l1Norm_lowerVertex_lt_upperVertex_of_cfSignBool_true hv hs
    have hnot : ¬ v.upperVertex.l1Norm < v.lowerVertex.l1Norm := by omega
    simp [hnot]

/-- Father map $F(v) = t_{\delta(v)}(v) \in \mathcal{G}_0$ ((3.14)). -/
noncomputable def father (v : PosRatPair) : FareyVertex :=
  if v.cfSignBool = false then v.upperVertex else v.lowerVertex

lemma father_def (v : PosRatPair) :
    v.father = if v.cfSignBool = false then v.upperVertex else v.lowerVertex := by rfl

@[simp, grind =] lemma father_one : PosRatPair.one.father = FareyVertex.infty := by
  simp [father_def]

/-- For the root $\underline{1} = (1, 1)$, $\{t_-(\underline{1}), t_+(\underline{1})\} =
\{\underline{0}, \underline{\infty}\}$ (`fib.tex:937–940`). -/
theorem pair_lowerVertex_upperVertex_one :
    ({PosRatPair.one.lowerVertex, PosRatPair.one.upperVertex} : Set FareyVertex) =
      {FareyVertex.zero, FareyVertex.infty} := by
  simp

/-- Convex case ($\delta(v) = +$): $F(v) = v_+$ and $M(v) = v_-$ ((3.14)). -/
theorem father_and_mother_of_cfSignBool_false {v : PosRatPair} (hv : v ≠ PosRatPair.one)
    (hs : v.cfSignBool = false) :
    v.father = v.upperVertex ∧ (v.mother : FareyVertex) = v.lowerVertex := by
  rw [father_def, toVertex_mother_of_ne_one hv, hs]
  simp

/-- Concave case ($\delta(v) = -$): $F(v) = v_-$ and $M(v) = v_+$ ((3.14)). -/
theorem father_and_mother_of_cfSignBool_true {v : PosRatPair} (hv : v ≠ PosRatPair.one)
    (hs : v.cfSignBool = true) :
    v.father = v.lowerVertex ∧ (v.mother : FareyVertex) = v.upperVertex := by
  rw [father_def, toVertex_mother_of_ne_one hv, hs]
  simp

/-- Unordered pair identity $\{M(v), F(v)\} = \{v_+, v_-\}$ for $v \ne \underline{1}$
((3.15)). -/
theorem pair_mother_father_of_ne_one {v : PosRatPair} (hv : v ≠ PosRatPair.one) :
    ({(v.mother : FareyVertex), v.father} : Set FareyVertex) =
      {v.upperVertex, v.lowerVertex} := by
  cases hs : v.cfSignBool
  · obtain ⟨hf, hm⟩ := father_and_mother_of_cfSignBool_false hv hs
    rw [hf, hm, Set.pair_comm]
  · obtain ⟨hf, hm⟩ := father_and_mother_of_cfSignBool_true hv hs
    rw [hf, hm]

lemma mother_ne_father_of_ne_one {v : PosRatPair} (hv : v ≠ PosRatPair.one) :
    (v.mother : FareyVertex) ≠ v.father := by
  have hlt := v.isFareyEdge_lower_upper.lt
  cases hs : v.cfSignBool
  · obtain ⟨hf, hm⟩ := father_and_mother_of_cfSignBool_false hv hs
    rw [hf, hm]; exact hlt.ne
  · obtain ⟨hf, hm⟩ := father_and_mother_of_cfSignBool_true hv hs
    rw [hf, hm]; exact hlt.ne'

/-! ### Part 2: Continued-Fraction Formulas for $M(v)$ and $F(v)$ -/

/-- Continued-fraction formula for $M(v)$ when $\ell = 0$ and $a_0 \ge 1$ ((3.16)). -/
theorem toRat_mother_of_length_eq_zero {v : PosRatPair} (hlen : v.cfWord.length = 0) :
    v.mother.toRat = evalShiftedCF (v.cfWord.a₀ - 1) [] := by
  have hnil : v.cfWord.tail = [] := RunLengthWord.length_eq_zero_iff.mp hlen
  rw [toRat_eq_evalShiftedCF_cfWord, cfWord_mother, RunLengthWord.dropLeft_a₀,
    RunLengthWord.dropLeft_tail]
  simp [hnil]

/-- Continued-fraction formula for $M(v)$ when $\ell \ge 1$ and $a_\ell > 1$:
$M(v) = \ldbrack a_0, \dots, a_\ell - 1 \rdbrack$ ((3.16)). -/
theorem toRat_mother_of_one_lt_getLast {v : PosRatPair} (hne : v.cfWord.tail ≠ [])
    (hgt : 1 < v.cfWord.tail.getLast hne) :
    v.mother.toRat =
      evalShiftedCF v.cfWord.a₀ (v.cfWord.tail.dropLast ++ [v.cfWord.tail.getLast hne - 1]) := by
  rw [toRat_eq_evalShiftedCF_cfWord, cfWord_mother, RunLengthWord.dropLeft_a₀,
    RunLengthWord.dropLeft_tail]
  simp [hne, hgt]

/-- Continued-fraction formula for $M(v)$ when $\ell \ge 1$ and $a_\ell = 1$:
$M(v) = \ldbrack a_0, \dots, a_{\ell-1} \rdbrack$ ((3.16)). -/
theorem toRat_mother_of_getLast_eq_one {v : PosRatPair} (hne : v.cfWord.tail ≠ [])
    (heq1 : v.cfWord.tail.getLast hne = 1) :
    v.mother.toRat = evalShiftedCF v.cfWord.a₀ v.cfWord.tail.dropLast := by
  have hng : ¬ 1 < v.cfWord.tail.getLast hne := by omega
  rw [toRat_eq_evalShiftedCF_cfWord, cfWord_mother, RunLengthWord.dropLeft_a₀,
    RunLengthWord.dropLeft_tail]
  simp [hne, hng]

lemma infty_act_gPlus_pow (a : ℕ) (h : SL2Nat) :
    FareyVertex.infty.act (gPlus ^ a * h) = FareyVertex.infty.act h := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hi : FareyVertex.infty.act gPlus = FareyVertex.infty := by
      ext <;> apply Int.ofNat_inj.mp <;> simp
    rw [pow_succ', mul_assoc, FareyVertex.act_mul, hi, ih]

lemma zero_act_gMinus_pow (a : ℕ) (h : SL2Nat) :
    FareyVertex.zero.act (gMinus ^ a * h) = FareyVertex.zero.act h := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hz : FareyVertex.zero.act gMinus = FareyVertex.zero := by
      ext <;> apply Int.ofNat_inj.mp <;> simp
    rw [pow_succ', mul_assoc, FareyVertex.act_mul, hz, ih]

lemma zero_act_gPlus_pow (a₀ : ℕ) :
    (FareyVertex.zero.act (gPlus ^ a₀)).x = 1 ∧
      (FareyVertex.zero.act (gPlus ^ a₀)).y = a₀ := by
  induction a₀ with
  | zero => simp
  | succ a₀ ih =>
    rw [pow_succ, FareyVertex.act_mul]
    set z := FareyVertex.zero.act (gPlus ^ a₀)
    have hzx : (z.act gPlus).x = z.x := by apply Int.ofNat_inj.mp; simp
    have hzy : (z.act gPlus).y = z.x + z.y := by apply Int.ofNat_inj.mp; simp
    exact ⟨hzx.trans ih.1, by rw [hzy, ih.1, ih.2, add_comm]⟩

/-- When $\ell = 0$, $F(v) = \underline{\infty}$ ((3.16)). -/
theorem father_of_length_eq_zero {v : PosRatPair} (hlen : v.cfWord.length = 0) :
    v.father = FareyVertex.infty := by
  have hnil : v.cfWord.tail = [] := RunLengthWord.length_eq_zero_iff.mp hlen
  have hs : v.cfSignBool = false := by
    rw [cfSignBool_def, RunLengthWord.signBool_def, hlen]; rfl
  have hsl : v.toSL2Nat = gPlus ^ v.cfWord.a₀ * 1 := by
    rw [mul_one, ← toSL2Nat_cfWord, RunLengthWord.toSL2Nat_def, hnil, evalRunLengthSL2_nil]
  rw [father_def, hs]
  simp only [↓reduceIte]
  rw [upperVertex_def, hsl, infty_act_gPlus_pow, FareyVertex.act_one]

/-- When $\ell = 1$, $F(v) = (1, a_0)$, which equals $\underline{0}$ if $a_0 = 0$ and the reduced
rational $a_0 = \ldbrack a_0 - 1 \rdbrack$ if $a_0 \ge 1$ ((3.16)). -/
theorem father_of_length_eq_one {v : PosRatPair} (hlen : v.cfWord.length = 1) :
    v.father.x = 1 ∧ v.father.y = v.cfWord.a₀ := by
  have hs : v.cfSignBool = true := by
    rw [cfSignBool_def, RunLengthWord.signBool_def, hlen]; rfl
  have hne : v.cfWord.tail ≠ [] := by
    rw [← List.length_pos_iff, ← RunLengthWord.length_def, hlen]; omega
  set a₁ := v.cfWord.tail.getLast hne
  have hdnil : v.cfWord.tail.dropLast = [] := by
    rw [← List.length_eq_zero_iff, List.length_dropLast, ← RunLengthWord.length_def, hlen]
  have hsplit : v.cfWord.tail = [a₁] := by
    have hs0 := List.dropLast_append_getLast hne
    rw [hdnil, List.nil_append] at hs0
    exact hs0.symm
  have hsl : v.toSL2Nat = gMinus ^ a₁ * gPlus ^ v.cfWord.a₀ := by
    rw [← toSL2Nat_cfWord, RunLengthWord.toSL2Nat_def, hsplit]
    simp
  rw [father_def, hs]
  simp only [Bool.true_eq_false, ↓reduceIte]
  rw [lowerVertex_def, hsl, zero_act_gMinus_pow]
  exact zero_act_gPlus_pow v.cfWord.a₀

lemma father_of_length_eq_one_a0_eq_zero {v : PosRatPair} (hlen : v.cfWord.length = 1)
    (ha₀ : v.cfWord.a₀ = 0) : v.father = FareyVertex.zero := by
  have hxy := father_of_length_eq_one hlen
  exact FareyVertex.y_eq_zero_iff.mp (hxy.2.trans ha₀)

lemma father_of_length_eq_one_pos {v : PosRatPair} (hlen : v.cfWord.length = 1)
    (ha₀ : 1 ≤ v.cfWord.a₀) :
    v.father = (⟨1, v.cfWord.a₀, Nat.one_pos, ha₀, Nat.coprime_one_left _⟩ : PosRatPair) := by
  have hxy := father_of_length_eq_one hlen
  ext
  · exact hxy.1
  · exact hxy.2

/-- Repaired general formula for $F(v)$ when $\ell \ge 2$ ((3.16)): $F(v)$ equals the
mother of the truncated word $(a_0, \mathrm{dropLast}(a_1, \dots, a_\ell))$, independently of
$a_\ell$. -/
theorem father_of_two_le_length {v : PosRatPair} (hlen : 2 ≤ v.cfWord.length) :
    v.father =
      ((runLengthWordEquivPosRatPair
          ⟨v.cfWord.a₀, v.cfWord.tail.dropLast,
            fun a ha ↦ v.cfWord.tail_pos a (List.dropLast_subset _ ha)⟩).mother :
        FareyVertex) := by
  have hne : v.cfWord.tail ≠ [] := by
    rw [← List.length_pos_iff, ← RunLengthWord.length_def]; omega
  set w' : RunLengthWord :=
    ⟨v.cfWord.a₀, v.cfWord.tail.dropLast,
      fun a ha ↦ v.cfWord.tail_pos a (List.dropLast_subset _ ha)⟩
  set u : PosRatPair := runLengthWordEquivPosRatPair w'
  have hdl : v.cfWord.tail.dropLast.length + 1 = v.cfWord.length := by
    rw [List.length_dropLast, ← RunLengthWord.length_def]; omega
  have hw'_len : w'.length + 1 = v.cfWord.length := by
    rwa [RunLengthWord.length_mk]
  have hu_ne : u ≠ PosRatPair.one := by
    intro hz
    have hw0 : w' = RunLengthWord.zero := by
      rw [← cfWord_runLengthWordEquivPosRatPair w']
      exact cfWord_eq_zero_iff.mpr hz
    have hl := congrArg RunLengthWord.length hw0
    rw [RunLengthWord.length_zero] at hl
    omega
  have hu_sb : u.cfSignBool = !v.cfSignBool := by
    rw [cfSignBool_def, cfWord_runLengthWordEquivPosRatPair, cfSignBool_def,
      RunLengthWord.signBool_def, RunLengthWord.signBool_def, ← hw'_len]
    have hmod : (w'.length + 1) % 2 = (w'.length % 2 + 1) % 2 := by omega
    rw [hmod]
    rcases Nat.mod_two_eq_zero_or_one w'.length with h | h <;> simp [h]
  have hsplit := List.dropLast_append_getLast hne
  have hsl : v.toSL2Nat = genOfBool v.cfSignBool ^ v.cfWord.tail.getLast hne * u.toSL2Nat := by
    rw [← toSL2Nat_cfWord, RunLengthWord.toSL2Nat_def]
    conv_lhs => rw [← hsplit]
    rw [evalRunLengthSL2_append_singleton, hdl, ← RunLengthWord.signBool_def, ← cfSignBool_def,
      toSL2Nat_runLengthWordEquivPosRatPair, RunLengthWord.toSL2Nat_def]
  rw [toVertex_mother_of_ne_one hu_ne, hu_sb, father_def]
  cases hs : v.cfSignBool
  · simp only [↓reduceIte, Bool.not_false, Bool.true_eq_false]
    rw [upperVertex_def, hsl, hs, genOfBool_false, infty_act_gPlus_pow, ← upperVertex_def]
  · simp only [Bool.true_eq_false, ↓reduceIte, Bool.not_true]
    rw [lowerVertex_def, hsl, hs, genOfBool_true, zero_act_gMinus_pow, ← lowerVertex_def]

/-- Repaired rational evaluation of $F(v)$ for $\ell \ge 2$ ((3.16)): writing
$a_{\ell-1}$ for the last entry of `v.cfWord.tail.dropLast`, $F(v)$ represents
$\ldbrack a_0, \dots, a_{\ell-1} - 1 \rdbrack$ if $a_{\ell-1} > 1$ and
$\ldbrack a_0, \dots, a_{\ell-2} \rdbrack$ if $a_{\ell-1} = 1$. -/
theorem toRat_father_of_two_le_length {v : PosRatPair} (hlen : 2 ≤ v.cfWord.length) :
    ∃ u : PosRatPair, v.father = (u : FareyVertex) ∧
      ∀ hne' : v.cfWord.tail.dropLast ≠ [],
        u.toRat =
          if 1 < v.cfWord.tail.dropLast.getLast hne' then
            evalShiftedCF v.cfWord.a₀
              (v.cfWord.tail.dropLast.dropLast ++ [v.cfWord.tail.dropLast.getLast hne' - 1])
          else
            evalShiftedCF v.cfWord.a₀ v.cfWord.tail.dropLast.dropLast := by
  let w' : RunLengthWord :=
    ⟨v.cfWord.a₀, v.cfWord.tail.dropLast,
      fun a ha ↦ v.cfWord.tail_pos a (List.dropLast_subset _ ha)⟩
  let z : PosRatPair := runLengthWordEquivPosRatPair w'
  refine ⟨z.mother, father_of_two_le_length hlen, fun hne' ↦ ?_⟩
  have hz : z.cfWord = w' := cfWord_runLengthWordEquivPosRatPair w'
  have hzne : z.cfWord.tail ≠ [] := by rwa [hz]
  split_ifs with hgt
  · have hgt' : 1 < z.cfWord.tail.getLast hzne := by simpa [hz] using hgt
    simpa [hz] using toRat_mother_of_one_lt_getLast hzne hgt'
  · have hpos : 1 ≤ z.cfWord.tail.getLast hzne := z.cfWord.tail_pos _ (List.getLast_mem hzne)
    have heq1 : z.cfWord.tail.getLast hzne = 1 := by
      have : ¬ 1 < z.cfWord.tail.getLast hzne := by simpa [hz] using hgt
      omega
    simpa [hz] using toRat_mother_of_getLast_eq_one hzne heq1

/-- Counterexample to the printed $a_\ell > 1$ father formula in (3.16): for
$v = (19, 44)$ with continued-fraction word $(2, [3, 5])$ ($\ell = 2$, $a_2 = 5 > 1$),
$F(v) = (3, 7)$ has rational value $7 / 3 \ne 9 / 4 = \ldbrack 2, 3 \rdbrack$. -/
theorem father_counterexample_gt_one :
    let v : PosRatPair := ⟨19, 44, by decide, by decide, by decide⟩
    let u : PosRatPair := ⟨3, 7, by decide, by decide, by decide⟩
    v.cfWord = ⟨2, [3, 5], by decide⟩ ∧
      v.father = (u : FareyVertex) ∧
      u.toRat = 7 / 3 ∧
      evalShiftedCF 2 [3] = 9 / 4 ∧
      u.toRat ≠ evalShiftedCF 2 [3] := by
  dsimp only
  let v : PosRatPair := ⟨19, 44, by decide, by decide, by decide⟩
  let u : PosRatPair := ⟨3, 7, by decide, by decide, by decide⟩
  let w : RunLengthWord := ⟨2, [3, 5], by decide⟩
  have hcf : v.cfWord = w := by
    apply evalShiftedCF_injective_on_runLengthWord
    rw [← toRat_eq_evalShiftedCF_cfWord]
    norm_num [v, w, PosRatPair.toRat_def, evalShiftedCF_cons, evalShiftedCF_nil]
  have hlen : 2 ≤ v.cfWord.length := by rw [hcf, RunLengthWord.length_mk]; decide
  obtain ⟨z, hzf, hzr⟩ := toRat_father_of_two_le_length hlen
  have hne' : v.cfWord.tail.dropLast ≠ [] := by rw [hcf]; decide
  have hz_rat : z.toRat = 7 / 3 := by
    have hval := hzr hne'
    simp only [hcf, w, List.dropLast, List.getLast] at hval
    norm_num [evalShiftedCF_cons, evalShiftedCF_nil] at hval
    exact hval
  have hzu : z = u := by
    apply orderIsoPosRat.injective; ext
    rw [coe_orderIsoPosRat_apply, coe_orderIsoPosRat_apply, hz_rat]
    norm_num [u, PosRatPair.toRat_def]
  rw [hzu] at hzf
  refine ⟨hcf, hzf, ?_, ?_, ?_⟩ <;>
    norm_num [u, PosRatPair.toRat_def, evalShiftedCF_cons, evalShiftedCF_nil]

/-- Counterexample to the printed $a_\ell = 1$, $\ell \ge 2$ father formula in (3.16):
for $v' = (7, 16)$ with continued-fraction word $(2, [3, 1])$ ($\ell = 2$, $a_2 = 1$),
$F(v') = (3, 7)$ has rational value $7 / 3 \ne 3 = \ldbrack 2 \rdbrack$. -/
theorem father_counterexample_eq_one :
    let v' : PosRatPair := ⟨7, 16, by decide, by decide, by decide⟩
    let u : PosRatPair := ⟨3, 7, by decide, by decide, by decide⟩
    v'.cfWord = ⟨2, [3, 1], by decide⟩ ∧
      v'.father = (u : FareyVertex) ∧
      u.toRat = 7 / 3 ∧
      evalShiftedCF 2 [] = 3 ∧
      u.toRat ≠ evalShiftedCF 2 [] := by
  dsimp only
  let v' : PosRatPair := ⟨7, 16, by decide, by decide, by decide⟩
  let u : PosRatPair := ⟨3, 7, by decide, by decide, by decide⟩
  let w : RunLengthWord := ⟨2, [3, 1], by decide⟩
  have hcf : v'.cfWord = w := by
    apply evalShiftedCF_injective_on_runLengthWord
    rw [← toRat_eq_evalShiftedCF_cfWord]
    norm_num [v', w, PosRatPair.toRat_def, evalShiftedCF_cons, evalShiftedCF_nil]
  have hlen : 2 ≤ v'.cfWord.length := by rw [hcf, RunLengthWord.length_mk]; decide
  obtain ⟨z, hzf, hzr⟩ := toRat_father_of_two_le_length hlen
  have hne' : v'.cfWord.tail.dropLast ≠ [] := by rw [hcf]; decide
  have hz_rat : z.toRat = 7 / 3 := by
    have hval := hzr hne'
    simp only [hcf, w, List.dropLast, List.getLast] at hval
    norm_num [evalShiftedCF_cons, evalShiftedCF_nil] at hval
    exact hval
  have hzu : z = u := by
    apply orderIsoPosRat.injective; ext
    rw [coe_orderIsoPosRat_apply, coe_orderIsoPosRat_apply, hz_rat]
    norm_num [u, PosRatPair.toRat_def]
  rw [hzu] at hzf
  refine ⟨hcf, hzf, ?_, ?_, ?_⟩ <;>
    norm_num [u, PosRatPair.toRat_def, evalShiftedCF_nil]

/-- Computable matrix extraction `PosRatPair → SL2Nat` matching `PosRatPair.toSL2Nat`. -/
def toSL2NatComp (v : PosRatPair) : SL2Nat :=
  if hxy : v.x = v.y then
    1
  else if hlt : v.x < v.y then
    have hcop : Nat.Coprime v.x (v.y - v.x) := by
      rw [← Nat.isCoprime_iff_coprime]
      rcases Nat.isCoprime_iff_coprime.mpr v.coprime with ⟨a, b, hab⟩
      exact ⟨a + b, b, by push_cast [hlt.le]; linear_combination hab⟩
    have hdec : v.x + (v.y - v.x) < v.x + v.y := by have := v.x_pos; omega
    toSL2NatComp ⟨v.x, v.y - v.x, v.x_pos, Nat.sub_pos_of_lt hlt, hcop⟩ * gPlus
  else
    have hgt : v.y < v.x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy)
    have hcop : Nat.Coprime (v.x - v.y) v.y := by
      rw [← Nat.isCoprime_iff_coprime]
      rcases Nat.isCoprime_iff_coprime.mpr v.coprime with ⟨a, b, hab⟩
      exact ⟨a, a + b, by push_cast [hgt.le]; linear_combination hab⟩
    have hdec : (v.x - v.y) + v.y < v.x + v.y := by have := v.y_pos; omega
    toSL2NatComp ⟨v.x - v.y, v.y, Nat.sub_pos_of_lt hgt, v.y_pos, hcop⟩ * gMinus
termination_by v.x + v.y

lemma toSL2NatComp_eq (v : PosRatPair) : v.toSL2NatComp = v.toSL2Nat := by
  have aux : ∀ n : ℕ, ∀ v : PosRatPair, v.x + v.y ≤ n →
      PosRatPair.one.act v.toSL2NatComp = v := by
    intro n
    induction n with
    | zero => intro v hn; exfalso; have := v.x_pos; omega
    | succ n ih =>
      intro v hn
      unfold toSL2NatComp
      split_ifs with hxy hlt
      · have hcop := v.coprime
        rw [hxy, Nat.coprime_self] at hcop
        ext <;> simp [hxy, hcop]
      · have hxp := v.x_pos
        rw [act_mul, ih _ (by dsimp; omega)]
        ext
        · apply Int.ofNat_inj.mp; simp
        · apply Int.ofNat_inj.mp; simp; omega
      · have hgt : v.y < v.x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hxy)
        have hyp := v.y_pos
        rw [act_mul, ih _ (by dsimp; omega)]
        ext
        · apply Int.ofNat_inj.mp; simp; omega
        · apply Int.ofNat_inj.mp; simp
  apply sl2Nat_one_act_injective; dsimp only
  rw [aux (v.x + v.y) v le_rfl, one_act_toSL2Nat]

/-- Computable mother map matching `PosRatPair.mother`. -/
def motherComp (v : PosRatPair) : PosRatPair :=
  PosRatPair.one.act (RunLengthWord.ofSL2Nat v.toSL2NatComp).dropLeft.toSL2Nat

lemma motherComp_eq (v : PosRatPair) : v.motherComp = v.mother := by
  have hcf : v.cfWord = RunLengthWord.ofSL2Nat v.toSL2Nat := by
    apply RunLengthWord.toSL2Nat_injective
    rw [toSL2Nat_cfWord, RunLengthWord.toSL2Nat_ofSL2Nat]
  rw [motherComp, toSL2NatComp_eq, ← hcf, mother_def, runLengthWordEquivPosRatPair_def,
    sl2NatEquivPosRatPair_apply]

end PosRatPair

end Papers.arxiv_2105_14537
