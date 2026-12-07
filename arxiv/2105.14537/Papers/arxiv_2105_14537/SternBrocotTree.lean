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

public import Papers.arxiv_2105_14537.SternBrocotKinship

import Mathlib.Tactic

/-!
# Stern--Brocot Tree Order, Root Paths, Meet, and Fundamental Order

Formalization of the Stern--Brocot tree partial order $\unlhd$, Farey-edge tree comparability,
root paths $c_v$, the Stern--Brocot meet $\Lambda$ ((4.1), (4.5)--
(4.6)), and the pointwise $\prec$ and fundamental $\llcurly$ partial orders
((8.1)--(8.3)) of Shai Haran, *Meditations on the Farey Fractal*
(`arXiv:2105.14537v2`).

## Main declarations

- `Papers.arxiv_2105_14537.PosRatPair.TreeLE`, `Papers.arxiv_2105_14537.FareyVertex.TreeLE`,
  `Papers.arxiv_2105_14537.FareyVertex.TreeLT`,
  `Papers.arxiv_2105_14537.IsFareyEdge.treeLT_dichotomy`: Stern--Brocot tree partial order
  $\unlhd$ on $\underline{\mathbb{Q}}^+$ and $\mathcal{G}_0$, matrix characterization, and
  Farey-edge comparability dichotomy.
- `Papers.arxiv_2105_14537.PosRatPair.rootPath`, `Papers.arxiv_2105_14537.PosRatPair.treeInf`,
  `Papers.arxiv_2105_14537.PosRatPair.rootPath_treeInf`,
  `Papers.arxiv_2105_14537.PosRatPair.lt_iff_treeInf_child_treeLE`: finite root paths $c_v$ and
  Stern--Brocot meet semilattice $\Lambda$.
- `Papers.arxiv_2105_14537.FareyVertex.PointwiseLE`,
  `Papers.arxiv_2105_14537.PosRatPair.PointwiseLE`, `Papers.arxiv_2105_14537.PosRatPair.FundLE`,
  `Papers.arxiv_2105_14537.PosRatPair.TreeLE.fundLE`,
  `Papers.arxiv_2105_14537.PosRatPair.FundLE.pointwiseLE`,
  `Papers.arxiv_2105_14537.PosRatPair.exists_fundLE_and_not_treeLE`,
  `Papers.arxiv_2105_14537.PosRatPair.exists_pointwiseLE_and_not_fundLE`: pointwise order $\prec$
  and fundamental order $\llcurly$, strictness of $\unlhd \implies \llcurly \implies \prec$, and
  monotonicity of `upperChild` and `lowerChild`.

## Source correspondence

- Equation (4.1): `Papers.arxiv_2105_14537.PosRatPair.TreeLE`,
  `Papers.arxiv_2105_14537.PosRatPair.treeLE_iff_exists_mul_toSL2Nat`,
  `Papers.arxiv_2105_14537.FareyVertex.TreeLE`, `Papers.arxiv_2105_14537.FareyVertex.TreeLT`,
  `Papers.arxiv_2105_14537.IsFareyEdge.treeLT_dichotomy`.
- Equation (4.5): `Papers.arxiv_2105_14537.PosRatPair.rootPath`,
  `Papers.arxiv_2105_14537.PosRatPair.mem_rootPath_iff`.
- Equation (4.6): `Papers.arxiv_2105_14537.PosRatPair.treeInf`,
  `Papers.arxiv_2105_14537.PosRatPair.rootPath_treeInf`,
  `Papers.arxiv_2105_14537.PosRatPair.treeInf_assoc`,
  `Papers.arxiv_2105_14537.PosRatPair.treeInf_comm`,
  `Papers.arxiv_2105_14537.PosRatPair.treeInf_idem`,
  `Papers.arxiv_2105_14537.PosRatPair.treeLE_iff_treeInf_eq_left`,
  `Papers.arxiv_2105_14537.PosRatPair.lt_iff_treeInf_child_treeLE`.
- Equations (8.1)--(8.3): `Papers.arxiv_2105_14537.FareyVertex.PointwiseLE`,
  `Papers.arxiv_2105_14537.PosRatPair.PointwiseLE`, `Papers.arxiv_2105_14537.PosRatPair.FundLE`,
  `Papers.arxiv_2105_14537.PosRatPair.TreeLE.fundLE`,
  `Papers.arxiv_2105_14537.PosRatPair.FundLE.pointwiseLE`,
  `Papers.arxiv_2105_14537.PosRatPair.exists_fundLE_and_not_treeLE`,
  `Papers.arxiv_2105_14537.PosRatPair.exists_pointwiseLE_and_not_fundLE`,
  `Papers.arxiv_2105_14537.PosRatPair.FundLE.upperChild`,
  `Papers.arxiv_2105_14537.PosRatPair.FundLE.lowerChild`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14537

/-! ### Part 1: Tree Partial Order $\unlhd$ and Farey-Edge Comparability -/

namespace PosRatPair

/-- Stern--Brocot tree partial order $u \unlhd v$ ((4.1)), holding iff $u = M^n(v)$
for some $n \ge 0$. -/
def TreeLE (u v : PosRatPair) : Prop :=
  ∃ n : ℕ, PosRatPair.mother^[n] v = u

lemma treeLE_def (u v : PosRatPair) :
    u.TreeLE v ↔ ∃ n : ℕ, PosRatPair.mother^[n] v = u := by rfl

private lemma iterate_mother_eq_one_of_l1Norm_le (v : PosRatPair) :
    ∀ k : ℕ, v.l1Norm ≤ k → PosRatPair.mother^[k] v = PosRatPair.one := by
  intro k hk
  by_contra hne
  have h1 : PosRatPair.mother^[k - 1] v ≠ PosRatPair.one := by
    intro h0
    exact hne (iterate_mother_eq_one_of_le (Nat.sub_le k 1) h0)
  have hk_pos : 0 < k := by have := v.two_le_l1Norm; omega
  have aux : ∀ j : ℕ, j ≤ k → (PosRatPair.mother^[j] v).l1Norm + j ≤ v.l1Norm := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hjk
      have hj_ne : PosRatPair.mother^[j] v ≠ PosRatPair.one := by
        intro h0
        exact h1 (iterate_mother_eq_one_of_le (by omega) h0)
      have hlt : (PosRatPair.mother^[j + 1] v).l1Norm < (PosRatPair.mother^[j] v).l1Norm := by
        rw [Function.iterate_succ_apply']
        exact l1Norm_mother_lt hj_ne
      have := ih (by omega)
      omega
  have hbound := aux k le_rfl
  have htwo := (PosRatPair.mother^[k] v).two_le_l1Norm
  omega

/-- Computable `DecidableRel` instance on `PosRatPair.TreeLE`. -/
instance instDecidableRelTreeLE : DecidableRel PosRatPair.TreeLE := fun u v ↦
  decidable_of_iff
    (((List.range (v.l1Norm + 1)).any fun n ↦ PosRatPair.motherComp^[n] v == u) = true) <| by
    have hmc : PosRatPair.motherComp = PosRatPair.mother := funext motherComp_eq
    simp only [List.any_eq_true, List.mem_range, beq_iff_eq, hmc, treeLE_def]
    constructor
    · rintro ⟨n, -, hn⟩; exact ⟨n, hn⟩
    · rintro ⟨n, rfl⟩
      by_cases hn : n ≤ v.l1Norm
      · exact ⟨n, Nat.lt_succ_of_le hn, rfl⟩
      · refine ⟨v.l1Norm, Nat.lt_succ_self _, ?_⟩
        rw [iterate_mother_eq_one_of_l1Norm_le v v.l1Norm le_rfl,
          iterate_mother_eq_one_of_l1Norm_le v n (by omega)]

/-- Generator list in `List Bool` of $v \in \underline{\mathbb{Q}}^+$ via
`freeMonoidBoolMulEquivSL2Nat`. -/
noncomputable def toBoolList (v : PosRatPair) : List Bool :=
  (freeMonoidBoolMulEquivSL2Nat.symm v.toSL2Nat).toList

/-- Element of $\underline{\mathbb{Q}}^+$ evaluated from a binary generator word in `List Bool`. -/
noncomputable def ofBoolList (l : List Bool) : PosRatPair :=
  sl2NatEquivPosRatPair (freeMonoidBoolMulEquivSL2Nat (FreeMonoid.ofList l))

@[simp, grind =] lemma ofBoolList_toBoolList (v : PosRatPair) :
    ofBoolList (toBoolList v) = v := by
  simp [ofBoolList, toBoolList, FreeMonoid.ofList_toList]

@[simp, grind =] lemma toBoolList_ofBoolList (l : List Bool) :
    toBoolList (ofBoolList l) = l := by
  simp [ofBoolList, toBoolList, FreeMonoid.toList_ofList]

lemma toBoolList_injective : Function.Injective toBoolList := fun u w h ↦ by
  rw [← ofBoolList_toBoolList u, ← ofBoolList_toBoolList w, h]

@[simp, grind =] lemma toBoolList_one : toBoolList PosRatPair.one = [] := by
  simp [toBoolList]

@[simp, grind =] lemma toBoolList_upperChild (v : PosRatPair) :
    toBoolList v.upperChild = false :: toBoolList v := by
  have h : ofBoolList (false :: toBoolList v) = v.upperChild := by
    rw [ofBoolList, FreeMonoid.ofList_cons, map_mul, freeMonoidBoolMulEquivSL2Nat_of_false,
      toBoolList, FreeMonoid.ofList_toList, MulEquiv.apply_symm_apply, ← upperChild_def]
  rw [← h, toBoolList_ofBoolList]

@[simp, grind =] lemma toBoolList_lowerChild (v : PosRatPair) :
    toBoolList v.lowerChild = true :: toBoolList v := by
  have h : ofBoolList (true :: toBoolList v) = v.lowerChild := by
    rw [ofBoolList, FreeMonoid.ofList_cons, map_mul, freeMonoidBoolMulEquivSL2Nat_of_true,
      toBoolList, FreeMonoid.ofList_toList, MulEquiv.apply_symm_apply, ← lowerChild_def]
  rw [← h, toBoolList_ofBoolList]

@[simp, grind =] lemma toBoolList_mother (v : PosRatPair) :
    toBoolList v.mother = (toBoolList v).tail := by
  by_cases hv : v = PosRatPair.one
  · subst hv; simp [toBoolList_one]
  · cases hs : v.cfSignBool
    · conv_rhs => rw [eq_upperChild_mother_of_ne_one hv hs, toBoolList_upperChild, List.tail_cons]
    · conv_rhs => rw [eq_lowerChild_mother_of_ne_one hv hs, toBoolList_lowerChild, List.tail_cons]

lemma toBoolList_iterate_mother (n : ℕ) (v : PosRatPair) :
    toBoolList (PosRatPair.mother^[n] v) = (toBoolList v).drop n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', toBoolList_mother, ih, List.tail_drop]

private lemma treeLE_iff_isSuffix {u v : PosRatPair} :
    u.TreeLE v ↔ (toBoolList u).IsSuffix (toBoolList v) := by
  rw [treeLE_def]
  constructor
  · rintro ⟨n, rfl⟩
    rw [toBoolList_iterate_mother]
    exact List.drop_suffix n (toBoolList v)
  · rintro ⟨p, hp⟩
    refine ⟨p.length, toBoolList_injective ?_⟩
    rw [toBoolList_iterate_mother, ← hp, List.drop_left]

/-- Matrix characterization of the tree partial order ((4.1)):
$u \unlhd v \iff \exists h \in \mathrm{SL}_2(\mathbb{N}),\; g_v = h \cdot g_u$. -/
theorem treeLE_iff_exists_mul_toSL2Nat {u v : PosRatPair} :
    u.TreeLE v ↔ ∃ h : SL2Nat, v.toSL2Nat = h * u.toSL2Nat := by
  rw [treeLE_iff_isSuffix]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨freeMonoidBoolMulEquivSL2Nat (FreeMonoid.ofList p), ?_⟩
    have hv : FreeMonoid.ofList (toBoolList v) = freeMonoidBoolMulEquivSL2Nat.symm v.toSL2Nat := by
      simp [toBoolList, FreeMonoid.ofList_toList]
    have hu : FreeMonoid.ofList (toBoolList u) = freeMonoidBoolMulEquivSL2Nat.symm u.toSL2Nat := by
      simp [toBoolList, FreeMonoid.ofList_toList]
    have hmul : FreeMonoid.ofList (toBoolList v) =
        FreeMonoid.ofList p * FreeMonoid.ofList (toBoolList u) := by
      rw [← hp, FreeMonoid.ofList_append]
    rw [hv, hu] at hmul
    have := congrArg freeMonoidBoolMulEquivSL2Nat hmul
    simpa [map_mul] using this
  · rintro ⟨h, hh⟩
    refine ⟨(freeMonoidBoolMulEquivSL2Nat.symm h).toList, ?_⟩
    have hsym := congrArg freeMonoidBoolMulEquivSL2Nat.symm hh
    rw [map_mul] at hsym
    have hl := congrArg FreeMonoid.toList hsym
    simpa [toBoolList, FreeMonoid.toList_mul] using hl.symm

@[refl] theorem treeLE_refl (v : PosRatPair) : v.TreeLE v := ⟨0, rfl⟩

theorem treeLE_trans {u v w : PosRatPair} (huv : u.TreeLE v) (hvw : v.TreeLE w) :
    u.TreeLE w := by
  rcases huv with ⟨n₁, rfl⟩
  rcases hvw with ⟨n₂, rfl⟩
  exact ⟨n₁ + n₂, Function.iterate_add_apply _ n₁ n₂ w⟩

theorem treeLE_antisymm {u v : PosRatPair} (huv : u.TreeLE v) (hvu : v.TreeLE u) : u = v := by
  apply toBoolList_injective
  have h1 := treeLE_iff_isSuffix.mp huv
  have h2 := treeLE_iff_isSuffix.mp hvu
  have hle1 : (toBoolList u).length ≤ (toBoolList v).length := h1.length_le
  have hle2 : (toBoolList v).length ≤ (toBoolList u).length := h2.length_le
  rcases h1 with ⟨p, hp⟩
  have hplen : p.length = 0 := by
    have := congrArg List.length hp; simp at this; omega
  rw [List.length_eq_zero_iff.mp hplen, List.nil_append] at hp
  exact hp

/-- The root $\underline{1} = (1, 1)$ is the minimum element under `PosRatPair.TreeLE`. -/
@[simp] theorem one_treeLE (v : PosRatPair) : PosRatPair.one.TreeLE v :=
  ⟨v.l1Norm, iterate_mother_eq_one_of_l1Norm_le v v.l1Norm le_rfl⟩

lemma mother_treeLE (v : PosRatPair) : v.mother.TreeLE v := ⟨1, rfl⟩

end PosRatPair

namespace FareyVertex

/-- Extended tree partial order on $\mathcal{G}_0$, placing $\underline{0}$ and
$\underline{\infty}$ strictly below all $w \in \underline{\mathbb{Q}}^+$ while keeping
$\underline{0}$ and $\underline{\infty}$ mutually incomparable. -/
def TreeLE (u w : FareyVertex) : Prop :=
  u = w ∨
    ((u = FareyVertex.zero ∨ u = FareyVertex.infty) ∧
      w ≠ FareyVertex.zero ∧ w ≠ FareyVertex.infty) ∨
    ∃ u' w' : PosRatPair, u = u' ∧ w = w' ∧ u'.TreeLE w'

lemma treeLE_def (u w : FareyVertex) :
    u.TreeLE w ↔
      u = w ∨
        ((u = FareyVertex.zero ∨ u = FareyVertex.infty) ∧
          w ≠ FareyVertex.zero ∧ w ≠ FareyVertex.infty) ∨
        ∃ u' w' : PosRatPair, u = u' ∧ w = w' ∧ u'.TreeLE w' := by rfl

/-- Strict extended tree order $u \lhd w$ on $\mathcal{G}_0$. -/
def TreeLT (u w : FareyVertex) : Prop := u.TreeLE w ∧ u ≠ w

lemma treeLT_def (u w : FareyVertex) : u.TreeLT w ↔ u.TreeLE w ∧ u ≠ w := by rfl

@[simp, grind =] lemma coe_treeLE_coe {u' w' : PosRatPair} :
    (u' : FareyVertex).TreeLE (w' : FareyVertex) ↔ u'.TreeLE w' := by
  rw [treeLE_def]
  constructor
  · rintro (heq | ⟨h0i, -⟩ | ⟨a, b, ha, hb, hab⟩)
    · rw [PosRatPair.toVertex_inj.mp heq]
    · rcases h0i with hz | hi
      · exact absurd hz (PosRatPair.toVertex_ne_zero u')
      · exact absurd hi (PosRatPair.toVertex_ne_infty u')
    · rwa [PosRatPair.toVertex_inj.mp ha, PosRatPair.toVertex_inj.mp hb]
  · intro h
    exact Or.inr (Or.inr ⟨u', w', rfl, rfl, h⟩)

/-- Computable `DecidableRel` instance on `FareyVertex.TreeLE`. -/
instance instDecidableRelTreeLE : DecidableRel FareyVertex.TreeLE := fun u w ↦
  decidable_of_iff
    (u = w ∨
      ((u = FareyVertex.zero ∨ u = FareyVertex.infty) ∧
        w ≠ FareyVertex.zero ∧ w ≠ FareyVertex.infty) ∨
      ∃ (hx : 0 < u.x) (hy : 0 < u.y) (hwx : 0 < w.x) (hwy : 0 < w.y),
        PosRatPair.TreeLE ⟨u.x, u.y, hx, hy, u.coprime⟩ ⟨w.x, w.y, hwx, hwy, w.coprime⟩) <| by
    rw [treeLE_def]
    refine or_congr Iff.rfl (or_congr Iff.rfl ?_)
    constructor
    · rintro ⟨hx, hy, hwx, hwy, hle⟩
      exact ⟨⟨u.x, u.y, hx, hy, u.coprime⟩, ⟨w.x, w.y, hwx, hwy, w.coprime⟩,
        by ext <;> rfl, by ext <;> rfl, hle⟩
    · rintro ⟨u', w', rfl, rfl, hle⟩
      exact ⟨u'.x_pos, u'.y_pos, w'.x_pos, w'.y_pos, hle⟩

/-- Computable `DecidableRel` instance on `FareyVertex.TreeLT`. -/
instance instDecidableRelTreeLT : DecidableRel FareyVertex.TreeLT := fun u w ↦
  decidable_of_iff (u.TreeLE w ∧ u ≠ w) (treeLT_def u w).symm

@[refl] theorem treeLE_refl (u : FareyVertex) : u.TreeLE u := Or.inl rfl

theorem treeLE_antisymm {u w : FareyVertex} (huw : u.TreeLE w) (hwu : w.TreeLE u) : u = w := by
  rw [treeLE_def] at huw hwu
  rcases huw with heq | ⟨hu_bd, hw0, hwi⟩ | ⟨u', w', rfl, rfl, h1⟩
  · exact heq
  · rcases hwu with heq | ⟨hw_bd, -⟩ | ⟨_, u'', -, hu'', -⟩
    · exact heq.symm
    · rcases hw_bd with hwz | hw_inf
      · exact absurd hwz hw0
      · exact absurd hw_inf hwi
    · rcases hu_bd with huz | hui
      · exact absurd (hu''.symm.trans huz) (PosRatPair.toVertex_ne_zero u'')
      · exact absurd (hu''.symm.trans hui) (PosRatPair.toVertex_ne_infty u'')
  · rw [← treeLE_def, coe_treeLE_coe] at hwu
    exact congrArg PosRatPair.toVertex (PosRatPair.treeLE_antisymm h1 hwu)

theorem treeLE_trans {u v w : FareyVertex} (huv : u.TreeLE v) (hvw : v.TreeLE w) :
    u.TreeLE w := by
  rcases eq_or_ne u v with rfl | huv_ne
  · exact hvw
  rcases eq_or_ne v w with rfl | hvw_ne
  · exact huv
  rw [treeLE_def] at huv hvw ⊢
  rcases huv with heq | ⟨hu_bd, hv0, hvi⟩ | ⟨u', v', rfl, rfl, h1⟩
  · exact absurd heq huv_ne
  · rcases hvw with heq2 | ⟨hv_bd, -⟩ | ⟨_, w', _, rfl, -⟩
    · exact absurd heq2 hvw_ne
    · rcases hv_bd with hvz | hv_inf
      · exact absurd hvz hv0
      · exact absurd hv_inf hvi
    · exact Or.inr (Or.inl ⟨hu_bd, PosRatPair.toVertex_ne_zero w',
        PosRatPair.toVertex_ne_infty w'⟩)
  · rcases hvw with heq2 | ⟨hv_bd, -⟩ | ⟨v'', w', hv'', rfl, h2⟩
    · exact absurd heq2 hvw_ne
    · rcases hv_bd with h0 | hi
      · exact absurd h0 (PosRatPair.toVertex_ne_zero v')
      · exact absurd hi (PosRatPair.toVertex_ne_infty v')
    · rw [PosRatPair.toVertex_inj] at hv''
      subst hv''
      exact Or.inr (Or.inr ⟨u', w', rfl, rfl, PosRatPair.treeLE_trans h1 h2⟩)

lemma treeLT_asymm {u w : FareyVertex} (h : u.TreeLT w) : ¬ w.TreeLT u :=
  fun h' ↦ h.2 (treeLE_antisymm h.1 h'.1)

end FareyVertex

lemma PosRatPair.lowerVertex_treeLT (v : PosRatPair) : v.lowerVertex.TreeLT (v : FareyVertex) := by
  rw [FareyVertex.treeLT_def]
  refine ⟨?_, v.isFareyEdge_lower_upper.lt_mediant.trans_eq
    (congrArg PosRatPair.toVertex (mediant_isFareyEdge_lower_upper v)) |>.ne⟩
  rcases FareyVertex.eq_zero_or_eq_infty_or_exists_posRatPair v.lowerVertex with h0 | hi | ⟨u, hu⟩
  · rw [h0, FareyVertex.treeLE_def]
    exact Or.inr (Or.inl ⟨Or.inl rfl, PosRatPair.toVertex_ne_zero v,
      PosRatPair.toVertex_ne_infty v⟩)
  · exact absurd hi (PosRatPair.lowerVertex_ne_infty v)
  · rw [hu, FareyVertex.coe_treeLE_coe]
    have hv1 : v ≠ PosRatPair.one := by
      rintro rfl
      rw [PosRatPair.lowerVertex_one] at hu
      exact PosRatPair.toVertex_ne_zero u hu.symm
    cases hs : v.cfSignBool
    · have hm := (PosRatPair.father_and_mother_of_cfSignBool_false hv1 hs).2
      rw [hu, PosRatPair.toVertex_inj] at hm
      rw [← hm]
      exact PosRatPair.mother_treeLE v
    · have hf := (PosRatPair.father_and_mother_of_cfSignBool_true hv1 hs).1
      rw [← hf] at hu
      obtain ⟨m, ⟨-, -, hmu⟩, -⟩ := PosRatPair.existsUnique_greatGrandmother hu
      exact ⟨1 + m, hmu⟩

lemma PosRatPair.upperVertex_treeLT (v : PosRatPair) : v.upperVertex.TreeLT (v : FareyVertex) := by
  rw [FareyVertex.treeLT_def]
  refine ⟨?_, (PosRatPair.mediant_isFareyEdge_lower_upper v ▸
    v.isFareyEdge_lower_upper.mediant_lt).ne'⟩
  rcases FareyVertex.eq_zero_or_eq_infty_or_exists_posRatPair v.upperVertex with h0 | hi | ⟨u, hu⟩
  · exact absurd h0 (PosRatPair.upperVertex_ne_zero v)
  · rw [hi, FareyVertex.treeLE_def]
    exact Or.inr (Or.inl ⟨Or.inr rfl, PosRatPair.toVertex_ne_zero v,
      PosRatPair.toVertex_ne_infty v⟩)
  · rw [hu, FareyVertex.coe_treeLE_coe]
    have hv1 : v ≠ PosRatPair.one := by
      rintro rfl
      rw [PosRatPair.upperVertex_one] at hu
      exact PosRatPair.toVertex_ne_infty u hu.symm
    cases hs : v.cfSignBool
    · have hf := (PosRatPair.father_and_mother_of_cfSignBool_false hv1 hs).1
      rw [← hf] at hu
      obtain ⟨m, ⟨-, -, hmu⟩, -⟩ := PosRatPair.existsUnique_greatGrandmother hu
      exact ⟨1 + m, hmu⟩
    · have hm := (PosRatPair.father_and_mother_of_cfSignBool_true hv1 hs).2
      rw [hu, PosRatPair.toVertex_inj] at hm
      rw [← hm]
      exact PosRatPair.mother_treeLE v

/-- Fundamental Farey-edge tree comparability theorem: every non-root Farey edge
$(u, w) \in \mathcal{G}_1 \setminus \{(\underline{0}, \underline{\infty})\}$ satisfies strictly
either $u \lhd w$ with $u = w_-$ or $w \lhd u$ with $w = u_+$. -/
theorem IsFareyEdge.treeLT_dichotomy {u w : FareyVertex} (h : IsFareyEdge u w)
    (hne : ¬ (u = FareyVertex.zero ∧ w = FareyVertex.infty)) :
    ((u.TreeLT w ∧ ∃ w' : PosRatPair, w = w' ∧ u = w'.lowerVertex) ∨
      (w.TreeLT u ∧ ∃ u' : PosRatPair, u = u' ∧ w = u'.upperVertex)) ∧
      ¬ (u.TreeLT w ∧ w.TreeLT u) := by
  refine ⟨?_, fun ⟨h1, h2⟩ ↦ FareyVertex.treeLT_asymm h1 h2⟩
  set g : SL2Nat := sl2NatEquivFareyEdge.symm ⟨(u, w), h⟩
  have hu : FareyVertex.zero.act g = u := by
    rw [FareyVertex.zero_act, sl2NatEquivFareyEdge.apply_symm_apply]
  have hw : FareyVertex.infty.act g = w := by
    rw [FareyVertex.infty_act, sl2NatEquivFareyEdge.apply_symm_apply]
  have hg1 : g ≠ 1 := by
    intro hg1
    rw [hg1, FareyVertex.act_one] at hu hw
    exact hne ⟨hu.symm, hw.symm⟩
  rcases SL2Nat.eq_gPlus_mul_or_eq_gMinus_mul hg1 with ⟨k, hk⟩ | ⟨k, hk⟩
  · right
    set u' : PosRatPair := sl2NatEquivPosRatPair k
    have hk_eq : k = u'.toSL2Nat := (PosRatPair.toSL2Nat_one_act k).symm
    have hz : FareyVertex.zero.act gPlus = (PosRatPair.one : FareyVertex) := by
      ext <;> apply Int.ofNat_inj.mp <;> simp
    have hi : FareyVertex.infty.act gPlus = FareyVertex.infty := by
      ext <;> apply Int.ofNat_inj.mp <;> simp
    have hu_eq : u = u' := by
      rw [← hu, hk, hk_eq, FareyVertex.act_mul, hz, ← PosRatPair.toVertex_act,
        PosRatPair.one_act_toSL2Nat]
    have hw_eq : w = u'.upperVertex := by
      rw [← hw, hk, hk_eq, FareyVertex.act_mul, hi, ← PosRatPair.upperVertex_def]
    refine ⟨?_, u', hu_eq, hw_eq⟩
    rw [hu_eq, hw_eq]
    exact PosRatPair.upperVertex_treeLT u'
  · left
    set w' : PosRatPair := sl2NatEquivPosRatPair k
    have hk_eq : k = w'.toSL2Nat := (PosRatPair.toSL2Nat_one_act k).symm
    have hz : FareyVertex.zero.act gMinus = FareyVertex.zero := by
      ext <;> apply Int.ofNat_inj.mp <;> simp
    have hi : FareyVertex.infty.act gMinus = (PosRatPair.one : FareyVertex) := by
      ext <;> apply Int.ofNat_inj.mp <;> simp
    have hu_eq : u = w'.lowerVertex := by
      rw [← hu, hk, hk_eq, FareyVertex.act_mul, hz, ← PosRatPair.lowerVertex_def]
    have hw_eq : w = w' := by
      rw [← hw, hk, hk_eq, FareyVertex.act_mul, hi, ← PosRatPair.toVertex_act,
        PosRatPair.one_act_toSL2Nat]
    refine ⟨?_, w', hw_eq, hu_eq⟩
    rw [hu_eq, hw_eq]
    exact PosRatPair.lowerVertex_treeLT w'

/-! ### Part 2: Root Paths $c_v$ and Stern--Brocot Meet $\Lambda$ -/

namespace PosRatPair

/-- Stern--Brocot word depth of $v \in \underline{\mathbb{Q}}^+$, equal to the length in
`FreeMonoid Bool` of $g_v$. -/
noncomputable def treeDepth (v : PosRatPair) : ℕ :=
  (toBoolList v).length

lemma treeDepth_def (v : PosRatPair) : v.treeDepth = (toBoolList v).length := by rfl

@[simp, grind =] lemma treeDepth_one : PosRatPair.one.treeDepth = 0 := by
  simp [treeDepth_def]

@[simp, grind =] lemma treeDepth_upperChild (v : PosRatPair) :
    v.upperChild.treeDepth = v.treeDepth + 1 := by
  simp [treeDepth_def]

@[simp, grind =] lemma treeDepth_lowerChild (v : PosRatPair) :
    v.lowerChild.treeDepth = v.treeDepth + 1 := by
  simp [treeDepth_def]

lemma treeDepth_iterate_mother (k : ℕ) (v : PosRatPair) :
    (PosRatPair.mother^[k] v).treeDepth = v.treeDepth - k := by
  rw [treeDepth_def, treeDepth_def, toBoolList_iterate_mother, List.length_drop]

lemma iterate_mother_eq_one_iff_treeDepth_le {k : ℕ} {v : PosRatPair} :
    PosRatPair.mother^[k] v = PosRatPair.one ↔ v.treeDepth ≤ k := by
  constructor
  · intro h
    have hl := congrArg (fun x ↦ (toBoolList x).length) h
    rw [toBoolList_iterate_mother, toBoolList_one, List.length_drop, List.length_nil] at hl
    rw [treeDepth_def]
    omega
  · intro hk
    apply toBoolList_injective
    rw [toBoolList_iterate_mother, toBoolList_one, List.drop_eq_nil_iff, ← treeDepth_def]
    exact hk

/-- Finite root path $c_v = \{u \in \underline{\mathbb{Q}}^+ \mid u \unlhd v\} =
\{M^n(v)\}_{n \ge 0}$ ((4.5)). -/
noncomputable def rootPath (v : PosRatPair) : Finset PosRatPair :=
  (Finset.range (v.treeDepth + 1)).image (fun k ↦ PosRatPair.mother^[k] v)

lemma rootPath_def (v : PosRatPair) :
    v.rootPath = (Finset.range (v.treeDepth + 1)).image (fun k ↦ PosRatPair.mother^[k] v) := by
  rfl

/-- Membership characterization $u \in c_v \iff u \unlhd v$ ((4.5)). -/
@[simp, grind =] theorem mem_rootPath_iff {u v : PosRatPair} :
    u ∈ v.rootPath ↔ u.TreeLE v := by
  rw [rootPath_def, Finset.mem_image, treeLE_def]
  constructor
  · rintro ⟨k, -, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩
    by_cases hk : k ≤ v.treeDepth
    · exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk), rfl⟩
    · refine ⟨v.treeDepth, Finset.mem_range.mpr (Nat.lt_succ_self _), ?_⟩
      rw [iterate_mother_eq_one_iff_treeDepth_le.mpr le_rfl,
        iterate_mother_eq_one_iff_treeDepth_le.mpr (by omega)]

@[simp, grind =] lemma card_rootPath (v : PosRatPair) :
    v.rootPath.card = v.treeDepth + 1 := by
  rw [rootPath_def, Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb hab
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  have hd := congrArg treeDepth hab
  rw [treeDepth_iterate_mother, treeDepth_iterate_mother] at hd
  omega

/-- Longest common prefix of two `List Bool` words. -/
def listCommonPrefix : List Bool → List Bool → List Bool
  | a :: l₁, b :: l₂ => if a = b then a :: listCommonPrefix l₁ l₂ else []
  | _, _ => []

private lemma isPrefix_listCommonPrefix {p l₁ l₂ : List Bool} :
    p <+: listCommonPrefix l₁ l₂ ↔ p <+: l₁ ∧ p <+: l₂ := by
  induction p generalizing l₁ l₂ with
  | nil => simp
  | cons c p ih =>
    cases l₁ with
    | nil => simp [listCommonPrefix]
    | cons a l₁ =>
      cases l₂ with
      | nil => simp [listCommonPrefix]
      | cons b l₂ =>
        dsimp [listCommonPrefix]
        split_ifs with hab
        · subst hab
          simp only [List.cons_prefix_cons, ih]
          tauto
        · constructor
          · intro h
            rw [List.prefix_nil] at h
            cases h
          · simp only [List.cons_prefix_cons]
            rintro ⟨⟨rfl, -⟩, ⟨rfl, -⟩⟩
            exact absurd rfl hab

/-- Stern--Brocot meet $v_1 \Lambda v_2 \in \underline{\mathbb{Q}}^+$ ((4.6)), given by
the longest common suffix of the binary generator words of $v_1$ and $v_2$. -/
noncomputable def treeInf (v₁ v₂ : PosRatPair) : PosRatPair :=
  ofBoolList (listCommonPrefix (toBoolList v₁).reverse (toBoolList v₂).reverse).reverse

lemma treeInf_def (v₁ v₂ : PosRatPair) :
    v₁.treeInf v₂ =
      ofBoolList (listCommonPrefix (toBoolList v₁).reverse (toBoolList v₂).reverse).reverse := by
  rfl

/-- Universal meet property $u \unlhd v_1 \Lambda v_2 \iff u \unlhd v_1 \land u \unlhd v_2$. -/
@[simp, grind =] theorem treeLE_treeInf_iff {u v₁ v₂ : PosRatPair} :
    u.TreeLE (v₁.treeInf v₂) ↔ u.TreeLE v₁ ∧ u.TreeLE v₂ := by
  rw [treeLE_iff_isSuffix, treeLE_iff_isSuffix, treeLE_iff_isSuffix, treeInf_def,
    toBoolList_ofBoolList, ← List.reverse_prefix, List.reverse_reverse, isPrefix_listCommonPrefix,
    List.reverse_prefix, List.reverse_prefix]

/-- Root-path intersection identity $c_{v_1} \cap c_{v_2} = c_{v_1 \Lambda v_2}$
((4.6)). -/
@[simp] theorem rootPath_treeInf (v₁ v₂ : PosRatPair) :
    (v₁.treeInf v₂).rootPath = v₁.rootPath ∩ v₂.rootPath := by
  ext u
  simp [treeLE_treeInf_iff]

/-- Associativity of the Stern--Brocot meet $\Lambda$ ((4.6)). -/
theorem treeInf_assoc (v₁ v₂ v₃ : PosRatPair) :
    (v₁.treeInf v₂).treeInf v₃ = v₁.treeInf (v₂.treeInf v₃) := by
  apply treeLE_antisymm
  · rw [treeLE_treeInf_iff, treeLE_treeInf_iff]
    have h := (treeLE_treeInf_iff (u := (v₁.treeInf v₂).treeInf v₃)).mp (treeLE_refl _)
    have h12 := treeLE_treeInf_iff.mp h.1
    exact ⟨h12.1, h12.2, h.2⟩
  · rw [treeLE_treeInf_iff, treeLE_treeInf_iff]
    have h := (treeLE_treeInf_iff (u := v₁.treeInf (v₂.treeInf v₃))).mp (treeLE_refl _)
    have h23 := treeLE_treeInf_iff.mp h.2
    exact ⟨⟨h.1, h23.1⟩, h23.2⟩

/-- Commutativity of the Stern--Brocot meet $\Lambda$ ((4.6)). -/
theorem treeInf_comm (v₁ v₂ : PosRatPair) : v₁.treeInf v₂ = v₂.treeInf v₁ := by
  apply treeLE_antisymm
  · rw [treeLE_treeInf_iff]
    exact ((treeLE_treeInf_iff (u := v₁.treeInf v₂)).mp (treeLE_refl _)).symm
  · rw [treeLE_treeInf_iff]
    exact ((treeLE_treeInf_iff (u := v₂.treeInf v₁)).mp (treeLE_refl _)).symm

/-- Idempotence $v \Lambda v = v$ of the Stern--Brocot meet $\Lambda$. -/
@[simp, grind =] theorem treeInf_idem (v : PosRatPair) : v.treeInf v = v := by
  apply treeLE_antisymm
  · exact ((treeLE_treeInf_iff (u := v.treeInf v)).mp (treeLE_refl _)).1
  · rw [treeLE_treeInf_iff]
    exact ⟨treeLE_refl v, treeLE_refl v⟩

/-- Meet characterization of the tree partial order ((4.6)):
$v_1 \unlhd v_2 \iff v_1 \Lambda v_2 = v_1$. -/
theorem treeLE_iff_treeInf_eq_left {v₁ v₂ : PosRatPair} :
    v₁.TreeLE v₂ ↔ v₁.treeInf v₂ = v₁ := by
  constructor
  · intro h
    apply treeLE_antisymm
    · exact ((treeLE_treeInf_iff (u := v₁.treeInf v₂)).mp (treeLE_refl _)).1
    · exact treeLE_treeInf_iff.mpr ⟨treeLE_refl v₁, h⟩
  · intro h
    have href : v₁.TreeLE (v₁.treeInf v₂) := by rw [h]
    exact (treeLE_treeInf_iff.mp href).2

lemma lt_of_upperChild_treeLE {v w : PosRatPair} (h : v.upperChild.TreeLE w) : v < w := by
  obtain ⟨k, hk⟩ := treeLE_iff_exists_mul_toSL2Nat.mp h
  rw [toSL2Nat_upperChild, ← mul_assoc] at hk
  have hw_eq : w = (PosRatPair.one.act (k * gPlus)).act v.toSL2Nat := by
    rw [← act_mul, ← hk, one_act_toSL2Nat]
  have hv_eq : v = PosRatPair.one.act v.toSL2Nat := (one_act_toSL2Nat v).symm
  rw [hv_eq, hw_eq]
  apply strictMono_act v.toSL2Nat
  rw [lt_iff, one_x, one_y, one_mul, one_mul]
  have h01 := k.nonneg 0 1; have h11 := k.nonneg 1 1; have hdet := k.det_eq_one
  have hpos : 0 < k.1.1 0 1 + k.1.1 1 1 := by
    by_contra h0
    rw [show k.1.1 0 1 = 0 by omega, show k.1.1 1 1 = 0 by omega] at hdet
    norm_num at hdet
  zify
  simp only [act_x, act_y, one_x, one_y, Nat.cast_one, one_mul, SL2Nat.coe_mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, gPlus_00, gPlus_01, gPlus_10, gPlus_11, mul_one,
    mul_zero, add_zero]
  linarith

lemma lt_of_lowerChild_treeLE {v w : PosRatPair} (h : v.lowerChild.TreeLE w) : w < v := by
  obtain ⟨k, hk⟩ := treeLE_iff_exists_mul_toSL2Nat.mp h
  rw [toSL2Nat_lowerChild, ← mul_assoc] at hk
  have hw_eq : w = (PosRatPair.one.act (k * gMinus)).act v.toSL2Nat := by
    rw [← act_mul, ← hk, one_act_toSL2Nat]
  have hv_eq : v = PosRatPair.one.act v.toSL2Nat := (one_act_toSL2Nat v).symm
  rw [hv_eq, hw_eq]
  apply strictMono_act v.toSL2Nat
  rw [lt_iff, one_x, one_y, mul_one, mul_one]
  have h00 := k.nonneg 0 0; have h10 := k.nonneg 1 0; have hdet := k.det_eq_one
  have hpos : 0 < k.1.1 0 0 + k.1.1 1 0 := by
    by_contra h0
    rw [show k.1.1 0 0 = 0 by omega, show k.1.1 1 0 = 0 by omega] at hdet
    norm_num at hdet
  zify
  simp only [act_x, act_y, one_x, one_y, Nat.cast_one, one_mul, SL2Nat.coe_mul_apply,
    Matrix.mul_apply, Fin.sum_univ_two, gMinus_00, gMinus_01, gMinus_10, gMinus_11, mul_one,
    mul_zero, zero_add]
  linarith

private lemma eq_or_upperChild_treeLE_or_lowerChild_treeLE {v w : PosRatPair}
    (h : v.TreeLE w) :
    w = v ∨ v.upperChild.TreeLE w ∨ v.lowerChild.TreeLE w := by
  obtain ⟨k, hk⟩ := treeLE_iff_exists_mul_toSL2Nat.mp h
  by_cases hk1 : k = 1
  · left
    apply sl2NatEquivPosRatPair.symm.injective
    change w.toSL2Nat = v.toSL2Nat
    simpa [hk1] using hk
  · rcases SL2Nat.eq_mul_gPlus_or_eq_mul_gMinus hk1 with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · right; left
      rw [treeLE_iff_exists_mul_toSL2Nat, toSL2Nat_upperChild]
      exact ⟨q, by simpa [mul_assoc] using hk⟩
    · right; right
      rw [treeLE_iff_exists_mul_toSL2Nat, toSL2Nat_lowerChild]
      exact ⟨q, by simpa [mul_assoc] using hk⟩

/-- Linear order characterization via the Stern--Brocot meet ((4.6)):
$v_1 < v_2 \iff (v + v_+ \unlhd v_2 \lor v + v_- \unlhd v_1)$ where $v = v_1 \Lambda v_2$. -/
theorem lt_iff_treeInf_child_treeLE (v₁ v₂ : PosRatPair) :
    v₁ < v₂ ↔
      (let v := v₁.treeInf v₂;
        v.upperChild.TreeLE v₂ ∨ v.lowerChild.TreeLE v₁) := by
  dsimp only
  set v := v₁.treeInf v₂
  have hv : v.TreeLE v₁ ∧ v.TreeLE v₂ := treeLE_treeInf_iff.mp (treeLE_refl v)
  have hno_up : ¬ (v.upperChild.TreeLE v₁ ∧ v.upperChild.TreeLE v₂) := by
    intro hboth
    have hle : v.upperChild.TreeLE v := treeLE_treeInf_iff.mpr hboth
    exact (lt_of_upperChild_treeLE hle).false
  have hno_lo : ¬ (v.lowerChild.TreeLE v₁ ∧ v.lowerChild.TreeLE v₂) := by
    intro hboth
    have hle : v.lowerChild.TreeLE v := treeLE_treeInf_iff.mpr hboth
    exact (lt_of_lowerChild_treeLE hle).false
  rcases eq_or_upperChild_treeLE_or_lowerChild_treeLE hv.1 with heq1 | h1u | h1l <;>
    rcases eq_or_upperChild_treeLE_or_lowerChild_treeLE hv.2 with heq2 | h2u | h2l
  · rw [heq1, heq2]
    exact ⟨fun h ↦ absurd h (lt_irrefl _),
      fun h ↦ h.elim (fun hu ↦ absurd (lt_of_upperChild_treeLE hu) (lt_irrefl _))
        (fun hl ↦ absurd (lt_of_lowerChild_treeLE hl) (lt_irrefl _))⟩
  · rw [heq1]
    exact ⟨fun _ ↦ Or.inl h2u, fun _ ↦ lt_of_upperChild_treeLE h2u⟩
  · rw [heq1]
    exact ⟨fun h ↦ absurd h (lt_of_lowerChild_treeLE h2l).not_gt,
      fun h ↦ h.elim (fun hu ↦ absurd (lt_of_upperChild_treeLE hu)
        (lt_of_lowerChild_treeLE h2l).not_gt)
        (fun hl ↦ absurd (lt_of_lowerChild_treeLE hl) (lt_irrefl _))⟩
  · rw [heq2]
    exact ⟨fun h ↦ absurd h (lt_of_upperChild_treeLE h1u).not_gt,
      fun h ↦ h.elim (fun hu ↦ absurd (lt_of_upperChild_treeLE hu) (lt_irrefl _))
        (fun hl ↦ absurd (lt_of_lowerChild_treeLE hl)
          (lt_of_upperChild_treeLE h1u).not_gt)⟩
  · exact absurd ⟨h1u, h2u⟩ hno_up
  · have hlt21 : v₂ < v₁ := (lt_of_lowerChild_treeLE h2l).trans (lt_of_upperChild_treeLE h1u)
    exact ⟨fun h ↦ absurd h hlt21.not_gt,
      fun h ↦ h.elim (fun hu ↦ absurd (lt_of_upperChild_treeLE hu)
        (lt_of_lowerChild_treeLE h2l).not_gt)
        (fun hl ↦ absurd (lt_of_lowerChild_treeLE hl)
          (lt_of_upperChild_treeLE h1u).not_gt)⟩
  · rw [heq2]
    exact ⟨fun _ ↦ Or.inr h1l, fun _ ↦ lt_of_lowerChild_treeLE h1l⟩
  · exact ⟨fun _ ↦ Or.inl h2u,
      fun _ ↦ (lt_of_lowerChild_treeLE h1l).trans (lt_of_upperChild_treeLE h2u)⟩
  · exact absurd ⟨h1l, h2l⟩ hno_lo

end PosRatPair

/-! ### Part 3: Pointwise Order $\prec$ and Fundamental Order $\llcurly$ -/

namespace FareyVertex

/-- Pointwise coordinate partial order $(x, y) \prec (x', y')$ on $\mathcal{G}_0$
((8.1)). -/
def PointwiseLE (u w : FareyVertex) : Prop := u.x ≤ w.x ∧ u.y ≤ w.y

lemma pointwiseLE_def (u w : FareyVertex) :
    u.PointwiseLE w ↔ u.x ≤ w.x ∧ u.y ≤ w.y := by rfl

/-- Computable `DecidableRel` instance on `FareyVertex.PointwiseLE`. -/
instance instDecidableRelPointwiseLE : DecidableRel FareyVertex.PointwiseLE := fun u w ↦
  decidable_of_iff (u.x ≤ w.x ∧ u.y ≤ w.y) (pointwiseLE_def u w).symm

@[refl] theorem pointwiseLE_refl (u : FareyVertex) : u.PointwiseLE u := ⟨le_rfl, le_rfl⟩

theorem pointwiseLE_trans {u v w : FareyVertex} (huv : u.PointwiseLE v) (hvw : v.PointwiseLE w) :
    u.PointwiseLE w :=
  ⟨huv.1.trans hvw.1, huv.2.trans hvw.2⟩

theorem pointwiseLE_antisymm {u w : FareyVertex} (huw : u.PointwiseLE w) (hwu : w.PointwiseLE u) :
    u = w :=
  FareyVertex.ext (le_antisymm huw.1 hwu.1) (le_antisymm huw.2 hwu.2)

end FareyVertex

namespace PosRatPair

/-- Pointwise coordinate partial order $(x, y) \prec (x', y')$ on $\underline{\mathbb{Q}}^+$
((8.1)). -/
def PointwiseLE (u v : PosRatPair) : Prop := u.x ≤ v.x ∧ u.y ≤ v.y

lemma pointwiseLE_def (u v : PosRatPair) :
    u.PointwiseLE v ↔ u.x ≤ v.x ∧ u.y ≤ v.y := by rfl

@[simp, grind =] lemma coe_pointwiseLE_coe {u v : PosRatPair} :
    (u : FareyVertex).PointwiseLE (v : FareyVertex) ↔ u.PointwiseLE v := by
  rw [FareyVertex.pointwiseLE_def, pointwiseLE_def]; rfl

/-- Computable `DecidableRel` instance on `PosRatPair.PointwiseLE`. -/
instance instDecidableRelPointwiseLE : DecidableRel PosRatPair.PointwiseLE := fun u v ↦
  decidable_of_iff (u.x ≤ v.x ∧ u.y ≤ v.y) (pointwiseLE_def u v).symm

@[refl] theorem pointwiseLE_refl (v : PosRatPair) : v.PointwiseLE v := ⟨le_rfl, le_rfl⟩

theorem pointwiseLE_trans {u v w : PosRatPair} (huv : u.PointwiseLE v) (hvw : v.PointwiseLE w) :
    u.PointwiseLE w :=
  ⟨huv.1.trans hvw.1, huv.2.trans hvw.2⟩

theorem pointwiseLE_antisymm {u v : PosRatPair} (huv : u.PointwiseLE v) (hvu : v.PointwiseLE u) :
    u = v :=
  PosRatPair.ext (le_antisymm huv.1 hvu.1) (le_antisymm huv.2 hvu.2)

/-- Fundamental partial order $u \llcurly v$ on $\underline{\mathbb{Q}}^+$ ((8.2)),
requiring $u_+ \prec v_+$ and $u_- \prec v_-$. -/
def FundLE (u v : PosRatPair) : Prop :=
  u.upperVertex.PointwiseLE v.upperVertex ∧ u.lowerVertex.PointwiseLE v.lowerVertex

lemma fundLE_def (u v : PosRatPair) :
    u.FundLE v ↔
      u.upperVertex.PointwiseLE v.upperVertex ∧ u.lowerVertex.PointwiseLE v.lowerVertex := by
  rfl

/-- Computable `DecidableRel` instance on `PosRatPair.FundLE`. -/
instance instDecidableRelFundLE : DecidableRel PosRatPair.FundLE := fun u v ↦
  decidable_of_iff
    ((FareyVertex.infty.act u.toSL2NatComp).PointwiseLE
        (FareyVertex.infty.act v.toSL2NatComp) ∧
      (FareyVertex.zero.act u.toSL2NatComp).PointwiseLE
        (FareyVertex.zero.act v.toSL2NatComp)) <| by
    rw [toSL2NatComp_eq, toSL2NatComp_eq, ← upperVertex_def, ← upperVertex_def,
      ← lowerVertex_def, ← lowerVertex_def, ← fundLE_def]

@[refl] theorem fundLE_refl (v : PosRatPair) : v.FundLE v :=
  ⟨FareyVertex.pointwiseLE_refl _, FareyVertex.pointwiseLE_refl _⟩

theorem fundLE_trans {u v w : PosRatPair} (huv : u.FundLE v) (hvw : v.FundLE w) :
    u.FundLE w :=
  ⟨FareyVertex.pointwiseLE_trans huv.1 hvw.1, FareyVertex.pointwiseLE_trans huv.2 hvw.2⟩

theorem fundLE_antisymm {u v : PosRatPair} (huv : u.FundLE v) (hvu : v.FundLE u) :
    u = v := by
  have hup : u.upperVertex = v.upperVertex := FareyVertex.pointwiseLE_antisymm huv.1 hvu.1
  have hlo : u.lowerVertex = v.lowerVertex := FareyVertex.pointwiseLE_antisymm huv.2 hvu.2
  have hu := mediant_isFareyEdge_lower_upper u
  have hv := mediant_isFareyEdge_lower_upper v
  ext
  · have hux := congrArg PosRatPair.x hu
    have hvx := congrArg PosRatPair.x hv
    simp only [IsFareyEdge.mediant_x] at hux hvx
    rw [← hux, ← hvx, hlo, hup]
  · have huy := congrArg PosRatPair.y hu
    have hvy := congrArg PosRatPair.y hv
    simp only [IsFareyEdge.mediant_y] at huy hvy
    rw [← huy, ← hvy, hlo, hup]

/-- Implication $u \llcurly v \implies u \prec v$ ((8.3)). -/
theorem FundLE.pointwiseLE {u v : PosRatPair} (h : u.FundLE v) : u.PointwiseLE v := by
  have hu := mediant_isFareyEdge_lower_upper u
  have hv := mediant_isFareyEdge_lower_upper v
  have hux : u.x = u.lowerVertex.x + u.upperVertex.x := (congrArg PosRatPair.x hu).symm
  have huy : u.y = u.lowerVertex.y + u.upperVertex.y := (congrArg PosRatPair.y hu).symm
  have hvx : v.x = v.lowerVertex.x + v.upperVertex.x := (congrArg PosRatPair.x hv).symm
  have hvy : v.y = v.lowerVertex.y + v.upperVertex.y := (congrArg PosRatPair.y hv).symm
  rw [fundLE_def, FareyVertex.pointwiseLE_def, FareyVertex.pointwiseLE_def] at h
  rw [pointwiseLE_def, hux, huy, hvx, hvy]
  exact ⟨Nat.add_le_add h.2.1 h.1.1, Nat.add_le_add h.2.2 h.1.2⟩

/-- Monotonicity of `PosRatPair.upperChild` with respect to the fundamental order $\llcurly$. -/
theorem FundLE.upperChild {u v : PosRatPair} (h : u.FundLE v) :
    u.upperChild.FundLE v.upperChild := by
  rw [fundLE_def, upperVertex_upperChild, upperVertex_upperChild, lowerVertex_upperChild,
    lowerVertex_upperChild, coe_pointwiseLE_coe]
  exact ⟨h.1, h.pointwiseLE⟩

/-- Monotonicity of `PosRatPair.lowerChild` with respect to the fundamental order $\llcurly$. -/
theorem FundLE.lowerChild {u v : PosRatPair} (h : u.FundLE v) :
    u.lowerChild.FundLE v.lowerChild := by
  rw [fundLE_def, upperVertex_lowerChild, upperVertex_lowerChild, lowerVertex_lowerChild,
    lowerVertex_lowerChild, coe_pointwiseLE_coe]
  exact ⟨h.pointwiseLE, h.2⟩

private lemma mother_fundLE (w : PosRatPair) : w.mother.FundLE w := by
  by_cases hw : w = PosRatPair.one
  · subst hw; rw [mother_one]
  · have hmw := mediant_isFareyEdge_lower_upper w.mother
    have hmx : w.mother.x = w.mother.lowerVertex.x + w.mother.upperVertex.x :=
      (congrArg PosRatPair.x hmw).symm
    have hmy : w.mother.y = w.mother.lowerVertex.y + w.mother.upperVertex.y :=
      (congrArg PosRatPair.y hmw).symm
    cases hs : w.cfSignBool
    · conv_rhs => rw [eq_upperChild_mother_of_ne_one hw hs]
      rw [fundLE_def, upperVertex_upperChild, lowerVertex_upperChild, FareyVertex.pointwiseLE_def]
      exact ⟨FareyVertex.pointwiseLE_refl _, by simp [hmx], by simp [hmy]⟩
    · conv_rhs => rw [eq_lowerChild_mother_of_ne_one hw hs]
      rw [fundLE_def, lowerVertex_lowerChild, upperVertex_lowerChild, FareyVertex.pointwiseLE_def]
      exact ⟨⟨by simp [hmx], by simp [hmy]⟩, FareyVertex.pointwiseLE_refl _⟩

/-- Implication $u \unlhd v \implies u \llcurly v$ ((8.3)). -/
theorem TreeLE.fundLE {u v : PosRatPair} (h : u.TreeLE v) : u.FundLE v := by
  rcases h with ⟨n, rfl⟩
  induction n with
  | zero => exact fundLE_refl v
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact fundLE_trans (mother_fundLE _) ih

/-- Strictness of $u \unlhd v \implies u \llcurly v$ ((8.3)): $u = (1, 2)$ and
$v = (3, 2)$ satisfy $u \llcurly v$ ($u_+ = (0, 1) \prec (1, 1) = v_+$,
$u_- = (1, 1) \prec (2, 1) = v_-$) while $\neg (u \unlhd v)$. -/
theorem exists_fundLE_and_not_treeLE :
    ∃ u v : PosRatPair, u.FundLE v ∧ ¬ u.TreeLE v := by
  refine ⟨PosRatPair.one.upperChild, PosRatPair.one.lowerChild.upperChild, ?_, ?_⟩
  · rw [fundLE_def, upperVertex_upperChild, upperVertex_upperChild, lowerVertex_upperChild,
      lowerVertex_upperChild, upperVertex_one, upperVertex_lowerChild, coe_pointwiseLE_coe,
      FareyVertex.pointwiseLE_def, pointwiseLE_def]
    simp
  · rintro ⟨n, hn⟩
    rcases n with _ | _ | n
    · have hx := congrArg PosRatPair.x hn; simp [upperChild_x, lowerChild_x] at hx
    · rw [Function.iterate_succ_apply, mother_upperChild] at hn
      have hx := congrArg PosRatPair.x hn; simp [upperChild_x, lowerChild_x] at hx
    · rw [Function.iterate_succ_apply, mother_upperChild, Function.iterate_succ_apply,
        mother_lowerChild, iterate_mother_eq_one_of_le (v := PosRatPair.one) (Nat.zero_le n) rfl]
        at hn
      exact upperChild_ne_one PosRatPair.one hn.symm

/-- Strictness of $u \llcurly v \implies u \prec v$ ((8.3)): $u = (1, 3)$ and
$v = (2, 3)$ satisfy $u \prec v$ while $\neg (u \llcurly v)$ since
$u_- = (1, 2) \not\prec (1, 1) = v_-$. -/
theorem exists_pointwiseLE_and_not_fundLE :
    ∃ u v : PosRatPair, u.PointwiseLE v ∧ ¬ u.FundLE v := by
  refine ⟨PosRatPair.one.upperChild.upperChild, PosRatPair.one.upperChild.lowerChild, ?_, ?_⟩
  · rw [pointwiseLE_def]; simp
  · rw [fundLE_def, lowerVertex_upperChild, lowerVertex_lowerChild, lowerVertex_upperChild,
      coe_pointwiseLE_coe, pointwiseLE_def]
    simp

end PosRatPair

end Papers.arxiv_2105_14537
