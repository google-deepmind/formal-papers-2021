module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shai Haran,
"Meditations on the Farey Fractal", arXiv:2105.14537 (v2),
https://arxiv.org/abs/2105.14537. Original paper copyright (c) 2021 Shai Haran,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2105_14537.Coronas
public import Mathlib.Data.Nat.Fib.Basic
import Papers.arxiv_2105_14537.Zeckendorf

import Mathlib.Tactic

/-!
# Fundamentally Monotone Maps and Fibonacci Pullback Coronas

Formalization of Section 8 ((8.4)--(8.11), including Theorem 1 and
Claim) of Shai Haran, *Meditations on the Farey Fractal* (`arXiv:2105.14537v2`).

## Main declarations

- Equations (8.4)--(8.11), Theorem 1, Claim: `IsPointwiseMonotone`,
  `IsFundMonotone`, `fundIdeal`, `isStarSet_fundIdeal`, `PosRatPair.fibUpperShift`,
  `PosRatPair.fibLowerShift`, `PosRatPair.fibMotherFatherShift`, `fibNorm`, `iterNorm`,
  `isFundMonotone_fibNorm`, `fibNorm_eq_mother_father_of_pointwiseMono`, `phiIdeal_fundIdeal`,
  `isCorona_fundIdeal`, `fundCorona`, `iterate_phiCorona_fundCorona`,
  `iterate_phiCorona_subset_fibNorm`, `iterate_phiCorona_fundCorona_of_pointwiseMono`,
  `eq90_mother_father_counterexample`, `eq91_counterexample`.

## Formalization Notes

- **Pointwise monotonicity needed for (8.10)--(8.11) (`arXiv:2105.14537v2`,
  `fib.tex:3108--3152`)**: For an arbitrary fundamentally monotone map
  $f : \underline{\mathbb{Q}}^+ \to \mathbb{R}$, the unnumbered Claim and Theorem 1
  (`isCorona_fundIdeal`) hold unconditionally via `iterNorm`. Under
  `IsPointwiseMonotone f`, both the mother--father identity $|v|_n = |a_{n+2} M(v) + a_{n+1} F(v)|$
  (`fibNorm_eq_mother_father_of_pointwiseMono`, for $v \ne \underline{1}$) and the recurrence
  (8.11) (`fibNorm_succ_of_pointwiseMono`, `iterate_phiCorona_fundCorona_of_pointwiseMono`)
  hold. Under mere `IsFundMonotone f`, both fail: `eq90_mother_father_counterexample` refutes
  (8.10) at $v = (1, 2), n = 1$, and `eq91_counterexample` refutes (8.11) at
  $n = 2, R = 5$.
-/

public section

namespace Papers.arxiv_2105_14537

/-! ### Part 1: Fundamentally Monotone Maps, Claim, and Theorem 1 -/

/-- Pointwise coordinate monotonicity on $\underline{\mathbb{Q}}^+$ ((8.1),
`fib.tex:3153`): $u \prec v \implies f(u) \le f(v)$. -/
@[expose] def IsPointwiseMonotone (f : PosRatPair → ℝ) : Prop :=
  ∀ ⦃u v : PosRatPair⦄, u.PointwiseLE v → f u ≤ f v

lemma isPointwiseMonotone_def (f : PosRatPair → ℝ) :
    IsPointwiseMonotone f ↔ ∀ ⦃u v : PosRatPair⦄, u.PointwiseLE v → f u ≤ f v := Iff.rfl

lemma IsPointwiseMonotone.mono {f : PosRatPair → ℝ} (hf : IsPointwiseMonotone f)
    {u v : PosRatPair} (h : u.PointwiseLE v) : f u ≤ f v := hf h

/-- Fundamental monotonicity on $\underline{\mathbb{Q}}^+$ ((8.4)):
$u \llcurly v \implies f(u) \le f(v)$. -/
@[expose] def IsFundMonotone (f : PosRatPair → ℝ) : Prop :=
  ∀ ⦃u v : PosRatPair⦄, u.FundLE v → f u ≤ f v

lemma isFundMonotone_def (f : PosRatPair → ℝ) :
    IsFundMonotone f ↔ ∀ ⦃u v : PosRatPair⦄, u.FundLE v → f u ≤ f v := Iff.rfl

lemma IsFundMonotone.mono {f : PosRatPair → ℝ} (hf : IsFundMonotone f)
    {u v : PosRatPair} (h : u.FundLE v) : f u ≤ f v := hf h

/-- Combining (8.3) and (8.4): $u \unlhd v \implies f(u) \le f(v)$. -/
lemma IsFundMonotone.of_treeLE {f : PosRatPair → ℝ} (hf : IsFundMonotone f)
    {u v : PosRatPair} (h : u.TreeLE v) : f u ≤ f v := hf h.fundLE

/-- Every pointwise-monotone map is fundamentally monotone (`fib.tex:3154`). -/
lemma IsPointwiseMonotone.isFundMonotone {f : PosRatPair → ℝ} (hf : IsPointwiseMonotone f) :
    IsFundMonotone f := fun _ _ huv ↦ hf huv.pointwiseLE

/-- Sublevel $\lideal$-set $c(|\cdot| \le R) = \{v \in \underline{\mathbb{Q}}^+ \mid f(v) \le R\}$
for a fundamentally monotone map $f$ with finite $R$-sublevel set ((8.5)). -/
@[expose] noncomputable def fundIdeal {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (R : ℝ)
    (hfin : Set.Finite {v : PosRatPair | f v ≤ R}) : IdealSet where
  carrier := hfin.toFinset
  closed_tree {u v} hv huv := by
    rw [Set.Finite.mem_toFinset] at hv ⊢
    exact (hf.of_treeLE huv).trans hv

@[simp] theorem mem_fundIdeal {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (R : ℝ)
    (hfin : Set.Finite {v : PosRatPair | f v ≤ R}) {v : PosRatPair} :
    v ∈ fundIdeal hf R hfin ↔ f v ≤ R :=
  Set.Finite.mem_toFinset hfin

theorem carrier_fundIdeal {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (R : ℝ)
    (hfin : Set.Finite {v : PosRatPair | f v ≤ R}) :
    (fundIdeal hf R hfin).carrier = hfin.toFinset := rfl

theorem coe_fundIdeal {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (R : ℝ)
    (hfin : Set.Finite {v : PosRatPair | f v ≤ R}) :
    ((fundIdeal hf R hfin : IdealSet) : Set PosRatPair) = {v : PosRatPair | f v ≤ R} := by
  ext v; simp

theorem fundIdeal_mono_radius {f : PosRatPair → ℝ} (hf : IsFundMonotone f) {R₁ R₂ : ℝ}
    (hR : R₁ ≤ R₂) (hfin₁ : Set.Finite {v : PosRatPair | f v ≤ R₁})
    (hfin₂ : Set.Finite {v : PosRatPair | f v ≤ R₂}) :
    fundIdeal hf R₁ hfin₁ ≤ fundIdeal hf R₂ hfin₂ := fun v hv ↦ by
  rw [IdealSet.mem_carrier, mem_fundIdeal] at hv ⊢; exact hv.trans hR

theorem fundIdeal_mono_fun {f₁ f₂ : PosRatPair → ℝ} (hf₁ : IsFundMonotone f₁)
    (hf₂ : IsFundMonotone f₂) (hle : ∀ v, f₂ v ≤ f₁ v) (R : ℝ)
    (hfin₁ : Set.Finite {v : PosRatPair | f₁ v ≤ R})
    (hfin₂ : Set.Finite {v : PosRatPair | f₂ v ≤ R}) :
    fundIdeal hf₁ R hfin₁ ≤ fundIdeal hf₂ R hfin₂ := fun v hv ↦ by
  rw [IdealSet.mem_carrier, mem_fundIdeal] at hv ⊢; exact (hle v).trans hv

private lemma lowerVertex_upperVertex_posFinAt (v : PosRatPair) (k : ℕ) :
    (v.posFinAt k).lowerVertex = (v : FareyVertex) ∧
      (v.posFinAt k).upperVertex = v.posFinElem k := by
  induction k with
  | zero =>
    simp only [PosRatPair.posFinAt_zero, PosRatPair.lowerVertex_upperChild,
      PosRatPair.upperVertex_upperChild]
    exact ⟨trivial, by ext <;> simp⟩
  | succ k ih =>
    rw [IdealSet.posFinAt_succ, PosRatPair.lowerVertex_lowerChild,
      PosRatPair.upperVertex_lowerChild, PosRatPair.toVertex_posFinAt, ih.1]
    exact ⟨rfl, rfl⟩

private lemma lowerVertex_upperVertex_negFinAt (v : PosRatPair) (k : ℕ) :
    (v.negFinAt k).lowerVertex = v.negFinElem k ∧
      (v.negFinAt k).upperVertex = (v : FareyVertex) := by
  induction k with
  | zero =>
    simp only [PosRatPair.negFinAt_zero, PosRatPair.lowerVertex_lowerChild,
      PosRatPair.upperVertex_lowerChild]
    exact ⟨by ext <;> simp, trivial⟩
  | succ k ih =>
    rw [IdealSet.negFinAt_succ, PosRatPair.lowerVertex_upperChild,
      PosRatPair.upperVertex_upperChild, PosRatPair.toVertex_negFinAt, ih.2]
    exact ⟨rfl, rfl⟩

private lemma upperVertex_pointwiseLE_self (v : PosRatPair) :
    v.upperVertex.PointwiseLE (v : FareyVertex) := by
  have h := v.mediant_isFareyEdge_lower_upper
  have hx := congrArg PosRatPair.x h
  have hy := congrArg PosRatPair.y h
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y] at hx hy
  rw [FareyVertex.pointwiseLE_def, PosRatPair.toVertex_x, PosRatPair.toVertex_y, ← hx, ← hy]
  exact ⟨Nat.le_add_left _ _, Nat.le_add_left _ _⟩

private lemma lowerVertex_pointwiseLE_self (v : PosRatPair) :
    v.lowerVertex.PointwiseLE (v : FareyVertex) := by
  have h := v.mediant_isFareyEdge_lower_upper
  have hx := congrArg PosRatPair.x h
  have hy := congrArg PosRatPair.y h
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y] at hx hy
  rw [FareyVertex.pointwiseLE_def, PosRatPair.toVertex_x, PosRatPair.toVertex_y, ← hx, ← hy]
  exact ⟨Nat.le_add_right _ _, Nat.le_add_right _ _⟩

private lemma upperChild_fundLE_negFinAt {v : PosRatPair} {k : ℕ} (hk : 1 ≤ k) :
    v.upperChild.FundLE (v.negFinAt k) := by
  rw [PosRatPair.fundLE_def, PosRatPair.upperVertex_upperChild, PosRatPair.lowerVertex_upperChild,
    (lowerVertex_upperVertex_negFinAt v k).1, (lowerVertex_upperVertex_negFinAt v k).2]
  refine ⟨upperVertex_pointwiseLE_self v, ?_⟩
  rw [FareyVertex.pointwiseLE_def, PosRatPair.negFinElem_x, PosRatPair.negFinElem_y,
    PosRatPair.toVertex_x, PosRatPair.toVertex_y]
  exact ⟨le_trans (Nat.le_mul_of_pos_left _ hk) (Nat.le_add_left _ _),
    le_trans (Nat.le_mul_of_pos_left _ hk) (Nat.le_add_left _ _)⟩

private lemma lowerChild_fundLE_posFinAt {v : PosRatPair} {k : ℕ} (hk : 1 ≤ k) :
    v.lowerChild.FundLE (v.posFinAt k) := by
  rw [PosRatPair.fundLE_def, PosRatPair.upperVertex_lowerChild, PosRatPair.lowerVertex_lowerChild,
    (lowerVertex_upperVertex_posFinAt v k).1, (lowerVertex_upperVertex_posFinAt v k).2]
  refine ⟨?_, lowerVertex_pointwiseLE_self v⟩
  rw [FareyVertex.pointwiseLE_def, PosRatPair.posFinElem_x, PosRatPair.posFinElem_y,
    PosRatPair.toVertex_x, PosRatPair.toVertex_y]
  exact ⟨le_trans (Nat.le_mul_of_pos_left _ hk) (Nat.le_add_left _ _),
    le_trans (Nat.le_mul_of_pos_left _ hk) (Nat.le_add_left _ _)⟩

/-- Unnumbered Claim (Section 8): every finite sublevel ideal $c(|\cdot| \le R)$ of a fundamentally
monotone map is a $\star$-set ((8.6)--(8.7)). -/
theorem isStarSet_fundIdeal {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (R : ℝ)
    (hfin : Set.Finite {v : PosRatPair | f v ≤ R}) :
    (fundIdeal hf R hfin).IsStarSet := by
  set c := fundIdeal hf R hfin
  rw [IdealSet.isStarSet_iff_friezePattern]
  intro i _ _ v hv hi
  by_cases hmax : v ∈ c.maxSet
  · exact .inl hmax
  by_cases hphi : v ∈ c.Phi
  · exact .inr (.inl hphi)
  right; right
  have hmax_iff := c.mem_maxSet_iff_friezeIndex_eq_zero hv hi
  have hphi_iff := c.mem_Phi_iff_friezeIndex_pos hv hi
  have hsum := c.friezePattern_eq_add_friezeIndices hv hi
  have hpos_not_and : ¬ (0 < c.friezeNegIndex i ∧ 0 < c.friezePosIndex i) :=
    mt hphi_iff.mpr hphi
  have hnot_zero : ¬ (c.friezeNegIndex i = 0 ∧ c.friezePosIndex i = 0) :=
    mt hmax_iff.mpr hmax
  rcases Nat.eq_zero_or_pos (c.friezePosIndex i) with hp0 | hp_pos
  · have hm_pos : 0 < c.friezeNegIndex i := by omega
    by_cases hm1 : c.friezeNegIndex i = 1
    · rw [hsum, hp0, hm1]
    · have hm2 : 2 ≤ c.friezeNegIndex i := by omega
      have hnot_up : v.upperChild ∉ c := by
        rw [← PosRatPair.posFinAt_zero, ← c.lt_friezePosIndex_iff hi 0, hp0]; exact lt_irrefl 0
      have hmem_fin : v.negFinAt (c.friezeNegIndex i - 1) ∈ c :=
        (c.lt_friezeNegIndex_iff hi (c.friezeNegIndex i - 1)).mp (by omega)
      have hle : f v.upperChild ≤ f (v.negFinAt (c.friezeNegIndex i - 1)) :=
        hf (upperChild_fundLE_negFinAt (by omega : 1 ≤ c.friezeNegIndex i - 1))
      change v.negFinAt (c.friezeNegIndex i - 1) ∈ fundIdeal hf R hfin at hmem_fin
      rw [mem_fundIdeal] at hmem_fin
      exact absurd ((mem_fundIdeal hf R hfin).mpr (hle.trans hmem_fin)) hnot_up
  · have hn0 : c.friezeNegIndex i = 0 := by omega
    by_cases hm1 : c.friezePosIndex i = 1
    · rw [hsum, hn0, hm1]
    · have hm2 : 2 ≤ c.friezePosIndex i := by omega
      have hnot_lo : v.lowerChild ∉ c := by
        rw [← PosRatPair.negFinAt_zero, ← c.lt_friezeNegIndex_iff hi 0, hn0]; exact lt_irrefl 0
      have hmem_fin : v.posFinAt (c.friezePosIndex i - 1) ∈ c :=
        (c.lt_friezePosIndex_iff hi (c.friezePosIndex i - 1)).mp (by omega)
      have hle : f v.lowerChild ≤ f (v.posFinAt (c.friezePosIndex i - 1)) :=
        hf (lowerChild_fundLE_posFinAt (by omega : 1 ≤ c.friezePosIndex i - 1))
      change v.posFinAt (c.friezePosIndex i - 1) ∈ fundIdeal hf R hfin at hmem_fin
      rw [mem_fundIdeal] at hmem_fin
      exact absurd ((mem_fundIdeal hf R hfin).mpr (hle.trans hmem_fin)) hnot_lo

namespace PosRatPair

lemma toSL2Nat_00 (v : PosRatPair) :
    v.toSL2Nat.1.1 0 0 = (v.lowerVertex.x : ℤ) := by
  rw [lowerVertex_def, FareyVertex.zero_act, sl2NatEquivFareyEdge_apply_1_x]

lemma toSL2Nat_01 (v : PosRatPair) :
    v.toSL2Nat.1.1 0 1 = (v.lowerVertex.y : ℤ) := by
  rw [lowerVertex_def, FareyVertex.zero_act, sl2NatEquivFareyEdge_apply_1_y]

lemma toSL2Nat_10 (v : PosRatPair) :
    v.toSL2Nat.1.1 1 0 = (v.upperVertex.x : ℤ) := by
  rw [upperVertex_def, FareyVertex.infty_act, sl2NatEquivFareyEdge_apply_2_x]

lemma toSL2Nat_11 (v : PosRatPair) :
    v.toSL2Nat.1.1 1 1 = (v.upperVertex.y : ℤ) := by
  rw [upperVertex_def, FareyVertex.infty_act, sl2NatEquivFareyEdge_apply_2_y]

private lemma act_toSL2Nat_x (w v : PosRatPair) :
    (w.act v.toSL2Nat).x = w.y * v.upperVertex.x + w.x * v.lowerVertex.x := by
  apply Int.ofNat_inj.mp
  rw [PosRatPair.act_x, toSL2Nat_00, toSL2Nat_10]
  push_cast; ring

private lemma act_toSL2Nat_y (w v : PosRatPair) :
    (w.act v.toSL2Nat).y = w.y * v.upperVertex.y + w.x * v.lowerVertex.y := by
  apply Int.ofNat_inj.mp
  rw [PosRatPair.act_y, toSL2Nat_01, toSL2Nat_11]
  push_cast; ring

/-- Upper Fibonacci shift $a_{n+2} v_+ + a_{n+1} v_- \in \underline{\mathbb{Q}}^+$
((8.10)). -/
@[expose] noncomputable def fibUpperShift (v : PosRatPair) (n : ℕ) : PosRatPair :=
  (⟨Nat.fib (n + 1), Nat.fib (n + 2), Nat.fib_pos.mpr (Nat.succ_pos n),
    Nat.fib_pos.mpr (Nat.succ_pos (n + 1)),
    Nat.fib_coprime_fib_succ (n + 1)⟩ : PosRatPair).act v.toSL2Nat

/-- Lower Fibonacci shift $a_{n+1} v_+ + a_{n+2} v_- \in \underline{\mathbb{Q}}^+$
((8.10)). -/
@[expose] noncomputable def fibLowerShift (v : PosRatPair) (n : ℕ) : PosRatPair :=
  (⟨Nat.fib (n + 2), Nat.fib (n + 1), Nat.fib_pos.mpr (Nat.succ_pos (n + 1)),
    Nat.fib_pos.mpr (Nat.succ_pos n),
    (Nat.fib_coprime_fib_succ (n + 1)).symm⟩ : PosRatPair).act v.toSL2Nat

lemma fibUpperShift_def (v : PosRatPair) (n : ℕ) :
    v.fibUpperShift n =
      (⟨Nat.fib (n + 1), Nat.fib (n + 2), Nat.fib_pos.mpr (Nat.succ_pos n),
        Nat.fib_pos.mpr (Nat.succ_pos (n + 1)),
        Nat.fib_coprime_fib_succ (n + 1)⟩ : PosRatPair).act v.toSL2Nat := rfl

lemma fibLowerShift_def (v : PosRatPair) (n : ℕ) :
    v.fibLowerShift n =
      (⟨Nat.fib (n + 2), Nat.fib (n + 1), Nat.fib_pos.mpr (Nat.succ_pos (n + 1)),
        Nat.fib_pos.mpr (Nat.succ_pos n),
        (Nat.fib_coprime_fib_succ (n + 1)).symm⟩ : PosRatPair).act v.toSL2Nat := rfl

@[simp] lemma fibUpperShift_x (v : PosRatPair) (n : ℕ) :
    (v.fibUpperShift n).x =
      Nat.fib (n + 2) * v.upperVertex.x + Nat.fib (n + 1) * v.lowerVertex.x := by
  rw [fibUpperShift_def, act_toSL2Nat_x]

@[simp] lemma fibUpperShift_y (v : PosRatPair) (n : ℕ) :
    (v.fibUpperShift n).y =
      Nat.fib (n + 2) * v.upperVertex.y + Nat.fib (n + 1) * v.lowerVertex.y := by
  rw [fibUpperShift_def, act_toSL2Nat_y]

@[simp] lemma fibLowerShift_x (v : PosRatPair) (n : ℕ) :
    (v.fibLowerShift n).x =
      Nat.fib (n + 1) * v.upperVertex.x + Nat.fib (n + 2) * v.lowerVertex.x := by
  rw [fibLowerShift_def, act_toSL2Nat_x]

@[simp] lemma fibLowerShift_y (v : PosRatPair) (n : ℕ) :
    (v.fibLowerShift n).y =
      Nat.fib (n + 1) * v.upperVertex.y + Nat.fib (n + 2) * v.lowerVertex.y := by
  rw [fibLowerShift_def, act_toSL2Nat_y]

@[simp] lemma fibUpperShift_zero (v : PosRatPair) : v.fibUpperShift 0 = v := by
  rw [fibUpperShift_def]
  have h1 : (⟨Nat.fib 1, Nat.fib 2, Nat.fib_pos.mpr (Nat.succ_pos 0),
      Nat.fib_pos.mpr (Nat.succ_pos 1),
      Nat.fib_coprime_fib_succ 1⟩ : PosRatPair) = PosRatPair.one := by ext <;> rfl
  rw [h1, PosRatPair.one_act_toSL2Nat]

@[simp] lemma fibLowerShift_zero (v : PosRatPair) : v.fibLowerShift 0 = v := by
  rw [fibLowerShift_def]
  have h1 : (⟨Nat.fib 2, Nat.fib 1, Nat.fib_pos.mpr (Nat.succ_pos 1),
      Nat.fib_pos.mpr (Nat.succ_pos 0),
      (Nat.fib_coprime_fib_succ 1).symm⟩ : PosRatPair) = PosRatPair.one := by ext <;> rfl
  rw [h1, PosRatPair.one_act_toSL2Nat]

@[simp] lemma fibUpperShift_one (v : PosRatPair) : v.fibUpperShift 1 = v.upperChild := by
  have hm := v.mediant_isFareyEdge_lower_upper
  have hmx := congrArg PosRatPair.x hm; have hmy := congrArg PosRatPair.y hm
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y] at hmx hmy
  have hf2 : Nat.fib 2 = 1 := by decide
  have hf3 : Nat.fib 3 = 2 := by decide
  ext <;> simp [PosRatPair.upperChild_x, PosRatPair.upperChild_y, ← hmx, ← hmy, hf2, hf3] <;>
    ring

@[simp] lemma fibLowerShift_one (v : PosRatPair) : v.fibLowerShift 1 = v.lowerChild := by
  have hm := v.mediant_isFareyEdge_lower_upper
  have hmx := congrArg PosRatPair.x hm; have hmy := congrArg PosRatPair.y hm
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y] at hmx hmy
  have hf2 : Nat.fib 2 = 1 := by decide
  have hf3 : Nat.fib 3 = 2 := by decide
  ext <;> simp [PosRatPair.lowerChild_x, PosRatPair.lowerChild_y, ← hmx, ← hmy, hf2, hf3] <;>
    ring

lemma fibLowerShift_upperChild_succ (v : PosRatPair) (n : ℕ) :
    v.upperChild.fibLowerShift n = v.fibUpperShift (n + 1) := by
  have hm := v.mediant_isFareyEdge_lower_upper
  have hmx := congrArg PosRatPair.x hm; have hmy := congrArg PosRatPair.y hm
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y] at hmx hmy
  have hfib : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  ext <;> simp [PosRatPair.upperVertex_upperChild, PosRatPair.lowerVertex_upperChild, ← hmx,
    ← hmy, hfib] <;> ring

lemma fibUpperShift_lowerChild_succ (v : PosRatPair) (n : ℕ) :
    v.lowerChild.fibUpperShift n = v.fibLowerShift (n + 1) := by
  have hm := v.mediant_isFareyEdge_lower_upper
  have hmx := congrArg PosRatPair.x hm; have hmy := congrArg PosRatPair.y hm
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y] at hmx hmy
  have hfib : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  ext <;> simp [PosRatPair.upperVertex_lowerChild, PosRatPair.lowerVertex_lowerChild, ← hmx,
    ← hmy, hfib] <;> ring

lemma fibUpperShift_upperChild_pointwiseLE (v : PosRatPair) (n : ℕ) :
    (v.upperChild.fibUpperShift n).PointwiseLE (v.fibUpperShift (n + 1)) := by
  have hm := v.mediant_isFareyEdge_lower_upper
  have hmx := congrArg PosRatPair.x hm; have hmy := congrArg PosRatPair.y hm
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y] at hmx hmy
  have hfib : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have hle : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := Nat.fib_mono (Nat.le_succ _)
  rw [PosRatPair.pointwiseLE_def]
  simp only [fibUpperShift_x, fibUpperShift_y, PosRatPair.upperVertex_upperChild,
    PosRatPair.lowerVertex_upperChild, PosRatPair.toVertex_x, PosRatPair.toVertex_y, ← hmx, ← hmy,
    hfib]
  constructor
  · nlinarith
  · nlinarith

lemma fibLowerShift_lowerChild_pointwiseLE (v : PosRatPair) (n : ℕ) :
    (v.lowerChild.fibLowerShift n).PointwiseLE (v.fibLowerShift (n + 1)) := by
  have hm := v.mediant_isFareyEdge_lower_upper
  have hmx := congrArg PosRatPair.x hm; have hmy := congrArg PosRatPair.y hm
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y] at hmx hmy
  have hfib : Nat.fib (n + 3) = Nat.fib (n + 1) + Nat.fib (n + 2) := Nat.fib_add_two
  have hle : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := Nat.fib_mono (Nat.le_succ _)
  rw [PosRatPair.pointwiseLE_def]
  simp only [fibLowerShift_x, fibLowerShift_y, PosRatPair.upperVertex_lowerChild,
    PosRatPair.lowerVertex_lowerChild, PosRatPair.toVertex_x, PosRatPair.toVertex_y, ← hmx, ← hmy,
    hfib]
  constructor
  · nlinarith
  · nlinarith

lemma treeLE_fibUpperShift (v : PosRatPair) (n : ℕ) : v.TreeLE (v.fibUpperShift n) := by
  rw [fibUpperShift_def]
  have h := PosRatPair.treeLE_act (PosRatPair.one_treeLE
    ⟨Nat.fib (n + 1), Nat.fib (n + 2), Nat.fib_pos.mpr (Nat.succ_pos n),
      Nat.fib_pos.mpr (Nat.succ_pos (n + 1)), Nat.fib_coprime_fib_succ (n + 1)⟩) v.toSL2Nat
  rwa [PosRatPair.one_act_toSL2Nat] at h

lemma treeLE_fibLowerShift (v : PosRatPair) (n : ℕ) : v.TreeLE (v.fibLowerShift n) := by
  rw [fibLowerShift_def]
  have h := PosRatPair.treeLE_act (PosRatPair.one_treeLE
    ⟨Nat.fib (n + 2), Nat.fib (n + 1), Nat.fib_pos.mpr (Nat.succ_pos (n + 1)),
      Nat.fib_pos.mpr (Nat.succ_pos n), (Nat.fib_coprime_fib_succ (n + 1)).symm⟩) v.toSL2Nat
  rwa [PosRatPair.one_act_toSL2Nat] at h

lemma fundLE_act_right (w : PosRatPair) {u v : PosRatPair} (h : u.FundLE v) :
    (w.act u.toSL2Nat).FundLE (w.act v.toSL2Nat) := by
  rw [fundLE_def, FareyVertex.pointwiseLE_def, FareyVertex.pointwiseLE_def] at h
  rw [fundLE_def]
  have hu_up : (w.act u.toSL2Nat).upperVertex = w.upperVertex.act u.toSL2Nat := by
    rw [upperVertex_def, toSL2Nat_act, FareyVertex.act_mul, ← upperVertex_def]
  have hv_up : (w.act v.toSL2Nat).upperVertex = w.upperVertex.act v.toSL2Nat := by
    rw [upperVertex_def, toSL2Nat_act, FareyVertex.act_mul, ← upperVertex_def]
  have hu_lo : (w.act u.toSL2Nat).lowerVertex = w.lowerVertex.act u.toSL2Nat := by
    rw [lowerVertex_def, toSL2Nat_act, FareyVertex.act_mul, ← lowerVertex_def]
  have hv_lo : (w.act v.toSL2Nat).lowerVertex = w.lowerVertex.act v.toSL2Nat := by
    rw [lowerVertex_def, toSL2Nat_act, FareyVertex.act_mul, ← lowerVertex_def]
  rw [hu_up, hv_up, hu_lo, hv_lo]
  refine ⟨?_, ?_⟩ <;> rw [FareyVertex.pointwiseLE_def] <;> constructor <;>
    apply Int.ofNat_le.mp <;>
    simp only [FareyVertex.act_x, FareyVertex.act_y, toSL2Nat_00, toSL2Nat_01,
      toSL2Nat_10, toSL2Nat_11]
  · have := Int.ofNat_le.mpr h.2.1; have := Int.ofNat_le.mpr h.1.1; nlinarith
  · have := Int.ofNat_le.mpr h.2.2; have := Int.ofNat_le.mpr h.1.2; nlinarith
  · have := Int.ofNat_le.mpr h.2.1; have := Int.ofNat_le.mpr h.1.1; nlinarith
  · have := Int.ofNat_le.mpr h.2.2; have := Int.ofNat_le.mpr h.1.2; nlinarith

lemma FundLE.fibUpperShift {u v : PosRatPair} (h : u.FundLE v) (n : ℕ) :
    (u.fibUpperShift n).FundLE (v.fibUpperShift n) := by
  rw [fibUpperShift_def, fibUpperShift_def]; exact fundLE_act_right _ h

lemma FundLE.fibLowerShift {u v : PosRatPair} (h : u.FundLE v) (n : ℕ) :
    (u.fibLowerShift n).FundLE (v.fibLowerShift n) := by
  rw [fibLowerShift_def, fibLowerShift_def]; exact fundLE_act_right _ h

/-- Mother--father Fibonacci shift $a_{n+2} M(v) + a_{n+1} F(v)$ ((8.10), for
$v \ne \underline{1}$). -/
@[expose] noncomputable def fibMotherFatherShift (v : PosRatPair) (n : ℕ) : PosRatPair :=
  if v.cfSignBool = false then v.fibLowerShift n else v.fibUpperShift n

lemma fibMotherFatherShift_x {v : PosRatPair} (hv : v ≠ PosRatPair.one) (n : ℕ) :
    (v.fibMotherFatherShift n).x =
      Nat.fib (n + 2) * v.mother.x + Nat.fib (n + 1) * v.father.x := by
  cases hs : v.cfSignBool
  · obtain ⟨hf, hm⟩ := father_and_mother_of_cfSignBool_false hv hs
    simp only [fibMotherFatherShift, hs, ↓reduceIte]
    rw [fibLowerShift_x, hf, ← PosRatPair.toVertex_x, hm, add_comm]
  · obtain ⟨hf, hm⟩ := father_and_mother_of_cfSignBool_true hv hs
    simp only [fibMotherFatherShift, hs, Bool.true_eq_false, ↓reduceIte]
    rw [fibUpperShift_x, hf, ← PosRatPair.toVertex_x, hm]

lemma fibMotherFatherShift_y {v : PosRatPair} (hv : v ≠ PosRatPair.one) (n : ℕ) :
    (v.fibMotherFatherShift n).y =
      Nat.fib (n + 2) * v.mother.y + Nat.fib (n + 1) * v.father.y := by
  cases hs : v.cfSignBool
  · obtain ⟨hf, hm⟩ := father_and_mother_of_cfSignBool_false hv hs
    simp only [fibMotherFatherShift, hs, ↓reduceIte]
    rw [fibLowerShift_y, hf, ← PosRatPair.toVertex_y, hm, add_comm]
  · obtain ⟨hf, hm⟩ := father_and_mother_of_cfSignBool_true hv hs
    simp only [fibMotherFatherShift, hs, Bool.true_eq_false, ↓reduceIte]
    rw [fibUpperShift_y, hf, ← PosRatPair.toVertex_y, hm]

private lemma father_pointwiseLE_mother {v : PosRatPair} (hv : v ≠ PosRatPair.one) :
    v.father.PointwiseLE (v.mother : FareyVertex) := by
  have hm := v.mother.mediant_isFareyEdge_lower_upper
  have hmx := congrArg PosRatPair.x hm; have hmy := congrArg PosRatPair.y hm
  simp only [IsFareyEdge.mediant_x, IsFareyEdge.mediant_y] at hmx hmy
  rw [FareyVertex.pointwiseLE_def, PosRatPair.toVertex_x, PosRatPair.toVertex_y]
  cases hs : v.cfSignBool
  · have hvu : v.upperVertex = v.mother.upperVertex := by
      conv_lhs => rw [eq_upperChild_mother_of_ne_one hv hs]
      exact upperVertex_upperChild _
    rw [(father_and_mother_of_cfSignBool_false hv hs).1, hvu]; omega
  · have hvl : v.lowerVertex = v.mother.lowerVertex := by
      conv_lhs => rw [eq_lowerChild_mother_of_ne_one hv hs]
      exact lowerVertex_lowerChild _
    rw [(father_and_mother_of_cfSignBool_true hv hs).1, hvl]; omega

end PosRatPair

/-- Fibonacci norm $|v|_n := \sup\{|a_{n+2} v_+ + a_{n+1} v_-|, |a_{n+1} v_+ + a_{n+2} v_-|\}$
((8.10), matching (8.8) at $n = 1$). -/
@[expose] noncomputable def fibNorm (f : PosRatPair → ℝ) (n : ℕ) (v : PosRatPair) : ℝ :=
  max (f (v.fibUpperShift n)) (f (v.fibLowerShift n))

lemma fibNorm_def (f : PosRatPair → ℝ) (n : ℕ) (v : PosRatPair) :
    fibNorm f n v = max (f (v.fibUpperShift n)) (f (v.fibLowerShift n)) := rfl

@[simp] theorem fibNorm_zero (f : PosRatPair → ℝ) (v : PosRatPair) : fibNorm f 0 v = f v := by
  simp [fibNorm_def]

@[simp] theorem fibNorm_one (f : PosRatPair → ℝ) (v : PosRatPair) :
    fibNorm f 1 v = max (f v.upperChild) (f v.lowerChild) := by
  simp [fibNorm_def]

/-- Second equality of (8.10) (`fib.tex:3108--3112`) under `IsPointwiseMonotone f`:
for every $v \ne \underline{1}$, $|v|_n = |a_{n+2} M(v) + a_{n+1} F(v)|$. -/
theorem fibNorm_eq_mother_father_of_pointwiseMono {f : PosRatPair → ℝ}
    (hf : IsPointwiseMonotone f) (n : ℕ) {v : PosRatPair} (hv : v ≠ PosRatPair.one) :
    fibNorm f n v = f (v.fibMotherFatherShift n) := by
  have hfm := (FareyVertex.pointwiseLE_def _ _).mp (PosRatPair.father_pointwiseLE_mother hv)
  have hfib : Nat.fib (n + 1) ≤ Nat.fib (n + 2) := Nat.fib_mono (Nat.le_succ _)
  rw [fibNorm_def, PosRatPair.fibMotherFatherShift]
  cases hs : v.cfSignBool
  · obtain ⟨hfa, hmo⟩ := PosRatPair.father_and_mother_of_cfSignBool_false hv hs
    simp only [↓reduceIte, max_eq_right_iff]; apply hf
    rw [PosRatPair.pointwiseLE_def, PosRatPair.fibUpperShift_x, PosRatPair.fibUpperShift_y,
      PosRatPair.fibLowerShift_x, PosRatPair.fibLowerShift_y]
    rw [hfa, hmo] at hfm; exact ⟨by nlinarith, by nlinarith⟩
  · obtain ⟨hfa, hmo⟩ := PosRatPair.father_and_mother_of_cfSignBool_true hv hs
    simp only [Bool.true_eq_false, ↓reduceIte, max_eq_left_iff]; apply hf
    rw [PosRatPair.pointwiseLE_def, PosRatPair.fibUpperShift_x, PosRatPair.fibUpperShift_y,
      PosRatPair.fibLowerShift_x, PosRatPair.fibLowerShift_y]
    rw [hfa, hmo] at hfm; exact ⟨by nlinarith, by nlinarith⟩

/-- Exact $\Phi^n$-pullback norm defined inductively by $|v|_0^{\Phi} = |v|$ and
$|v|_{n+1}^{\Phi} = \max(|v + v_+|_n^{\Phi}, |v + v_-|_n^{\Phi})$. -/
@[expose] noncomputable def iterNorm (f : PosRatPair → ℝ) : ℕ → PosRatPair → ℝ
  | 0, v => f v
  | n + 1, v => max (iterNorm f n v.upperChild) (iterNorm f n v.lowerChild)

@[simp] theorem iterNorm_zero (f : PosRatPair → ℝ) (v : PosRatPair) : iterNorm f 0 v = f v := rfl

theorem iterNorm_succ (f : PosRatPair → ℝ) (n : ℕ) (v : PosRatPair) :
    iterNorm f (n + 1) v = max (iterNorm f n v.upperChild) (iterNorm f n v.lowerChild) := rfl

@[simp] theorem iterNorm_one (f : PosRatPair → ℝ) (v : PosRatPair) :
    iterNorm f 1 v = fibNorm f 1 v := by simp [iterNorm_succ, fibNorm_one]

/-- Fundamental monotonicity of `fibNorm f n` (`fib.tex:3113`). -/
theorem isFundMonotone_fibNorm {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (n : ℕ) :
    IsFundMonotone (fibNorm f n) := fun _ _ h ↦
  max_le_max (hf (h.fibUpperShift n)) (hf (h.fibLowerShift n))

/-- Fundamental monotonicity of `iterNorm f n`. -/
theorem isFundMonotone_iterNorm {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (n : ℕ) :
    IsFundMonotone (iterNorm f n) := by
  induction n with
  | zero => exact hf
  | succ _ ih =>
    intro _ _ h
    exact max_le_max (ih h.upperChild) (ih h.lowerChild)

theorem le_fibNorm {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (n : ℕ) (v : PosRatPair) :
    f v ≤ fibNorm f n v :=
  le_max_of_le_left (hf.of_treeLE (v.treeLE_fibUpperShift n))

theorem le_iterNorm {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (n : ℕ) (v : PosRatPair) :
    f v ≤ iterNorm f n v := by
  induction n generalizing v with
  | zero => exact le_rfl
  | succ n ih =>
    refine le_max_of_le_left ((hf.of_treeLE ?_).trans (ih v.upperChild))
    exact (PosRatPair.treeLE_def _ _).mpr ⟨1, PosRatPair.mother_upperChild v⟩

theorem fibNorm_le_iterNorm (f : PosRatPair → ℝ) (n : ℕ) (v : PosRatPair) :
    fibNorm f n v ≤ iterNorm f n v := by
  induction n generalizing v with
  | zero => simp [fibNorm_zero]
  | succ n ih =>
    rw [fibNorm_def, iterNorm_succ]
    refine max_le ?_ ?_
    · rw [← v.fibLowerShift_upperChild_succ n]
      exact (le_max_right _ _).trans ((ih v.upperChild).trans (le_max_left _ _))
    · rw [← v.fibUpperShift_lowerChild_succ n]
      exact (le_max_left _ _).trans ((ih v.lowerChild).trans (le_max_right _ _))

theorem finite_fibNorm {f : PosRatPair → ℝ} (hf : IsFundMonotone f) {R : ℝ}
    (hfin : Set.Finite {v : PosRatPair | f v ≤ R}) (n : ℕ) :
    Set.Finite {v : PosRatPair | fibNorm f n v ≤ R} :=
  hfin.subset fun v hv ↦ (le_fibNorm hf n v).trans hv

theorem finite_iterNorm {f : PosRatPair → ℝ} (hf : IsFundMonotone f) {R : ℝ}
    (hfin : Set.Finite {v : PosRatPair | f v ≤ R}) (n : ℕ) :
    Set.Finite {v : PosRatPair | iterNorm f n v ≤ R} :=
  hfin.subset fun v hv ↦ (le_iterNorm hf n v).trans hv

/-- Inductive recurrence `fibNorm f (n + 1) v = max (fibNorm f n v.upperChild)
(fibNorm f n v.lowerChild)` (`fib.tex:3122--3151`) when $f$ is pointwise monotone. -/
theorem fibNorm_succ_of_pointwiseMono {f : PosRatPair → ℝ} (hf : IsPointwiseMonotone f)
    (n : ℕ) (v : PosRatPair) :
    fibNorm f (n + 1) v = max (fibNorm f n v.upperChild) (fibNorm f n v.lowerChild) := by
  apply le_antisymm
  · rw [fibNorm_def]
    refine max_le ?_ ?_
    · rw [← v.fibLowerShift_upperChild_succ n]
      exact (le_max_right _ _).trans (le_max_left _ _)
    · rw [← v.fibUpperShift_lowerChild_succ n]
      exact (le_max_left _ _).trans (le_max_right _ _)
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · exact (hf (v.fibUpperShift_upperChild_pointwiseLE n)).trans (le_max_left _ _)
    · rw [v.fibLowerShift_upperChild_succ n]; exact le_max_left _ _
    · rw [v.fibUpperShift_lowerChild_succ n]; exact le_max_right _ _
    · exact (hf (v.fibLowerShift_lowerChild_pointwiseLE n)).trans (le_max_right _ _)

theorem iterNorm_eq_fibNorm_of_pointwiseMono {f : PosRatPair → ℝ} (hf : IsPointwiseMonotone f)
    (n : ℕ) (v : PosRatPair) : iterNorm f n v = fibNorm f n v := by
  induction n generalizing v with
  | zero => simp [fibNorm_zero]
  | succ n ih =>
    rw [iterNorm_succ, ih v.upperChild, ih v.lowerChild, fibNorm_succ_of_pointwiseMono hf n v]

/-- One-step $\Phi$-pullback identity ((8.8)):
$\Phi c(|\cdot| \le R) = c(|\cdot|_1 \le R)$. -/
theorem phiIdeal_fundIdeal {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (R : ℝ)
    (hfin : Set.Finite {v : PosRatPair | f v ≤ R}) :
    IdealSet.phiIdeal (isStarSet_fundIdeal hf R hfin) =
      fundIdeal (isFundMonotone_fibNorm hf 1) R (finite_fibNorm hf hfin 1) := by
  ext v
  simp only [IdealSet.mem_carrier, IdealSet.mem_phiIdeal, IdealSet.mem_Phi, mem_fundIdeal,
    fibNorm_one, max_le_iff]
  refine ⟨fun ⟨_, hup, hlo⟩ ↦ ⟨hup, hlo⟩, fun ⟨hup, hlo⟩ ↦ ⟨?_, hup, hlo⟩⟩
  exact (hf.of_treeLE ((PosRatPair.treeLE_def _ _).mpr ⟨1, PosRatPair.mother_upperChild v⟩)).trans
    hup

private lemma isIterStarSet_fundIdeal (n : ℕ) :
    ∀ {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (R : ℝ)
      (hfin : Set.Finite {v : PosRatPair | f v ≤ R}),
      (fundIdeal hf R hfin).IsIterStarSet n := by
  induction n with
  | zero => intro f hf R hfin; exact isStarSet_fundIdeal hf R hfin
  | succ n ih =>
    intro f hf R hfin
    rw [IdealSet.isIterStarSet_succ_iff]
    refine ⟨isStarSet_fundIdeal hf R hfin, ?_⟩
    rw [phiIdeal_fundIdeal hf R hfin]
    exact ih (isFundMonotone_fibNorm hf 1) R (finite_fibNorm hf hfin 1)

/-- **Theorem 1**: every finite sublevel ideal $c(|\cdot| \le R)$ of a
fundamentally monotone map is a corona. -/
theorem isCorona_fundIdeal {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (R : ℝ)
    (hfin : Set.Finite {v : PosRatPair | f v ≤ R}) :
    (fundIdeal hf R hfin).IsCorona := fun n ↦ isIterStarSet_fundIdeal n hf R hfin

/-- The corona $c(|\cdot| \le R) \in \mathcal{K}$ associated to a fundamentally monotone map
with finite $R$-sublevel set ((8.5)). -/
@[expose] noncomputable def fundCorona {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (R : ℝ)
    (hfin : Set.Finite {v : PosRatPair | f v ≤ R}) : IdealSet.Corona :=
  ⟨fundIdeal hf R hfin, isCorona_fundIdeal hf R hfin⟩

@[simp] theorem mem_fundCorona {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (R : ℝ)
    (hfin : Set.Finite {v : PosRatPair | f v ≤ R}) {v : PosRatPair} :
    v ∈ (fundCorona hf R hfin).1 ↔ f v ≤ R := mem_fundIdeal hf R hfin

theorem phiCorona_fundCorona {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (R : ℝ)
    (hfin : Set.Finite {v : PosRatPair | f v ≤ R}) :
    IdealSet.phiCorona (fundCorona hf R hfin) =
      fundCorona (isFundMonotone_fibNorm hf 1) R (finite_fibNorm hf hfin 1) := by
  apply Subtype.ext
  exact phiIdeal_fundIdeal hf R hfin

private lemma iterNorm_succ_eq_fibNorm_one (f : PosRatPair → ℝ) (n : ℕ) :
    iterNorm f (n + 1) = fibNorm (iterNorm f n) 1 := by
  funext v; simp [iterNorm_succ, fibNorm_one]

/-- Iterated $\Phi$-pullback on `fundCorona` in terms of `iterNorm`. -/
theorem iterate_phiCorona_fundCorona {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (R : ℝ)
    (hfin : Set.Finite {v : PosRatPair | f v ≤ R}) (n : ℕ) :
    IdealSet.phiCorona^[n] (fundCorona hf R hfin) =
      fundCorona (isFundMonotone_iterNorm hf n) R (finite_iterNorm hf hfin n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, phiCorona_fundCorona]
    apply Subtype.ext; ext v
    simp [mem_fundCorona, iterNorm_succ_eq_fibNorm_one]

/-- Unconditional inclusion $\Phi^n c(|\cdot| \le R) \subseteq c(|\cdot|_n \le R)$ for arbitrary
fundamentally monotone maps. -/
theorem iterate_phiCorona_subset_fibNorm {f : PosRatPair → ℝ} (hf : IsFundMonotone f) (R : ℝ)
    (hfin : Set.Finite {v : PosRatPair | f v ≤ R}) (n : ℕ) :
    (IdealSet.phiCorona^[n] (fundCorona hf R hfin)).1 ≤
      fundIdeal (isFundMonotone_fibNorm hf n) R (finite_fibNorm hf hfin n) := by
  intro v hv
  rw [iterate_phiCorona_fundCorona] at hv
  rw [IdealSet.mem_carrier, mem_fundCorona] at hv
  rw [IdealSet.mem_carrier, mem_fundIdeal]
  exact (fibNorm_le_iterNorm f n v).trans hv

/-- Repaired identity (8.11) under pointwise monotonicity:
$\Phi^n c(|\cdot| \le R) = c(|\cdot|_n \le R)$. -/
theorem iterate_phiCorona_fundCorona_of_pointwiseMono {f : PosRatPair → ℝ}
    (hf : IsPointwiseMonotone f) (R : ℝ) (hfin : Set.Finite {v : PosRatPair | f v ≤ R})
    (n : ℕ) :
    (IdealSet.phiCorona^[n] (fundCorona hf.isFundMonotone R hfin)).1 =
      fundIdeal (isFundMonotone_fibNorm hf.isFundMonotone n) R
        (finite_fibNorm hf.isFundMonotone hfin n) := by
  rw [iterate_phiCorona_fundCorona]
  ext v; simp [mem_fundCorona, mem_fundIdeal, iterNorm_eq_fibNorm_of_pointwiseMono hf n v]

theorem mem_iterate_phiCorona_fundCorona_of_pointwiseMono {f : PosRatPair → ℝ}
    (hf : IsPointwiseMonotone f) (R : ℝ) (hfin : Set.Finite {v : PosRatPair | f v ≤ R})
    (n : ℕ) {v : PosRatPair} :
    v ∈ (IdealSet.phiCorona^[n] (fundCorona hf.isFundMonotone R hfin)).1 ↔ fibNorm f n v ≤ R := by
  rw [iterate_phiCorona_fundCorona_of_pointwiseMono hf R hfin n, mem_fundIdeal]

private noncomputable def eq91CounterFun (u : PosRatPair) : ℝ :=
  max ((u.x : ℝ) + (u.y : ℝ)) (if 2 ≤ u.lowerVertex.y then 10 else 0)

private lemma isFundMonotone_eq91CounterFun : IsFundMonotone eq91CounterFun := by
  intro u v huv
  have hp := (PosRatPair.pointwiseLE_def _ _).mp huv.pointwiseLE
  have hly : u.lowerVertex.y ≤ v.lowerVertex.y :=
    ((FareyVertex.pointwiseLE_def _ _).mp ((PosRatPair.fundLE_def _ _).mp huv).2).2
  refine max_le_max (add_le_add (by exact_mod_cast hp.1) (by exact_mod_cast hp.2)) ?_
  split_ifs <;> first | exact le_rfl | omega | norm_num

private lemma finite_eq91CounterFun : Set.Finite {v : PosRatPair | eq91CounterFun v ≤ 5} := by
  refine (Set.finite_range (fun p : Fin 6 × Fin 6 ↦
    if h : 0 < p.1.1 ∧ 0 < p.2.1 ∧ Nat.Coprime p.1.1 p.2.1 then
      ⟨p.1.1, p.2.1, h.1, h.2.1, h.2.2⟩ else PosRatPair.one)).subset fun v hv ↦ ?_
  have hv' : eq91CounterFun v ≤ 5 := hv
  dsimp [eq91CounterFun] at hv'
  have hnat : v.x + v.y ≤ 5 := by exact_mod_cast (le_max_left _ _).trans hv'
  refine ⟨(⟨v.x, by omega⟩, ⟨v.y, by omega⟩), ?_⟩
  dsimp only; split_ifs with h
  · rfl
  · exact absurd ⟨v.x_pos, v.y_pos, v.coprime⟩ h

/-- Counterexample showing the mother--father equality of (8.10) fails at
$v = (1, 2) \ne \underline{1}$, $n = 1$ under mere `IsFundMonotone f` (with finite sublevel sets):
`fibNorm f 1 (1, 2) = 10 ≠ 5 = f ((1, 2).fibMotherFatherShift 1)`. -/
theorem eq90_mother_father_counterexample :
    ∃ (f : PosRatPair → ℝ) (_ : IsFundMonotone f) (_ : Set.Finite {v | f v ≤ 5}),
      let v := PosRatPair.one.upperChild
      v ≠ PosRatPair.one ∧ fibNorm f 1 v ≠ f (v.fibMotherFatherShift 1) := by
  refine ⟨eq91CounterFun, isFundMonotone_eq91CounterFun, finite_eq91CounterFun, ?_, ?_⟩
  · intro h; have := congrArg PosRatPair.y h; simp at this
  · let v := PosRatPair.one.upperChild
    have hv : v ≠ PosRatPair.one := fun h ↦ by have := congrArg PosRatPair.y h; simp [v] at this
    have hs : v.cfSignBool = false := by
      cases h : v.cfSignBool
      · rfl
      · have hlt := PosRatPair.l1Norm_lowerVertex_lt_upperVertex_of_cfSignBool_true hv h
        simp [v, PosRatPair.lowerVertex_upperChild, PosRatPair.upperVertex_upperChild] at hlt
    have hmf : v.fibMotherFatherShift 1 = v.lowerChild := by
      simp [PosRatPair.fibMotherFatherShift, hs]
    have hly_lo : v.lowerChild.lowerVertex.y = 1 := by
      rw [PosRatPair.lowerVertex_lowerChild, PosRatPair.lowerVertex_upperChild]; simp
    have hly_up : v.upperChild.lowerVertex.y = 2 := by
      rw [PosRatPair.lowerVertex_upperChild]; simp [v]
    have hf_lo : eq91CounterFun v.lowerChild = 5 := by
      dsimp [eq91CounterFun]; rw [hly_lo]; simp [v]; norm_num
    have hf_up : eq91CounterFun v.upperChild = 10 := by
      dsimp [eq91CounterFun]; rw [hly_up]; simp [v]; norm_num
    rw [hmf, fibNorm_one, hf_up, hf_lo]; norm_num

/-- Counterexample showing (8.11) fails at $n = 2$ when $f$ is merely fundamentally
monotone (not pointwise monotone): $f(v) = \max(v_x + v_y, 10 \cdot \mathbf{1}_{v_{-,y} \ge 2})$
at $R = 5$ has `PosRatPair.one` in $c(|\cdot|_2 \le 5)$ but not in
$\Phi^2 c(|\cdot| \le 5)$. -/
theorem eq91_counterexample :
    ∃ (f : PosRatPair → ℝ) (hf : IsFundMonotone f) (hfin : Set.Finite {v | f v ≤ 5}),
      PosRatPair.one ∈ fundIdeal (isFundMonotone_fibNorm hf 2) 5 (finite_fibNorm hf hfin 2) ∧
        PosRatPair.one ∉ (IdealSet.phiCorona^[2] (fundCorona hf 5 hfin)).1 ∧
        (IdealSet.phiCorona^[2] (fundCorona hf 5 hfin)).1 ≠
          fundIdeal (isFundMonotone_fibNorm hf 2) 5 (finite_fibNorm hf hfin 2) := by
  have h13_not : PosRatPair.one.upperChild.upperChild ∉
      fundIdeal isFundMonotone_eq91CounterFun 5 finite_eq91CounterFun := by
    rw [mem_fundIdeal]; have hy : PosRatPair.one.upperChild.upperChild.lowerVertex.y = 2 := by
      rw [PosRatPair.lowerVertex_upperChild]; simp
    have hge : (10 : ℝ) ≤ eq91CounterFun PosRatPair.one.upperChild.upperChild := by
      dsimp [eq91CounterFun]; split_ifs <;> [exact le_max_right _ _; omega]
    linarith
  have hnot_iter : PosRatPair.one ∉ (IdealSet.phiCorona^[2]
      (fundCorona isFundMonotone_eq91CounterFun 5 finite_eq91CounterFun)).1 :=
    fun hle ↦ by
      rw [iterate_phiCorona_fundCorona, mem_fundCorona, iterNorm_succ, iterNorm_succ,
        iterNorm_zero] at hle
      exact h13_not
        ((mem_fundIdeal _ 5 _).mpr ((le_max_left _ _).trans ((le_max_left _ _).trans hle)))
  have hmem_fib : PosRatPair.one ∈
      fundIdeal (isFundMonotone_fibNorm isFundMonotone_eq91CounterFun 2) 5
        (finite_fibNorm isFundMonotone_eq91CounterFun finite_eq91CounterFun 2) := by
    rw [mem_fundIdeal, fibNorm_def]
    have hf3 : Nat.fib 3 = 2 := by decide
    have hf4 : Nat.fib 4 = 3 := by decide
    have hu_eq : PosRatPair.one.fibUpperShift 2 = PosRatPair.one.upperChild.lowerChild := by
      ext <;> simp [hf3, hf4]
    have hl_eq : PosRatPair.one.fibLowerShift 2 = PosRatPair.one.lowerChild.upperChild := by
      ext <;> simp [hf3, hf4]
    have hly1 : PosRatPair.one.upperChild.lowerChild.lowerVertex.y = 1 := by
      rw [PosRatPair.lowerVertex_lowerChild, PosRatPair.lowerVertex_upperChild]; simp
    have hly2 : PosRatPair.one.lowerChild.upperChild.lowerVertex.y = 1 := by
      rw [PosRatPair.lowerVertex_upperChild]; simp
    have hfx1 : eq91CounterFun (PosRatPair.one.fibUpperShift 2) = 5 := by
      rw [hu_eq]; dsimp [eq91CounterFun]; rw [hly1]; simp; norm_num
    have hfx2 : eq91CounterFun (PosRatPair.one.fibLowerShift 2) = 5 := by
      rw [hl_eq]; dsimp [eq91CounterFun]; rw [hly2]; simp; norm_num
    rw [hfx1, hfx2]; norm_num
  exact ⟨eq91CounterFun, isFundMonotone_eq91CounterFun, finite_eq91CounterFun, hmem_fib, hnot_iter,
    fun h ↦ hnot_iter (h ▸ hmem_fib)⟩


end Papers.arxiv_2105_14537

end
