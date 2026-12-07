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

public import Papers.arxiv_2105_14537.FareyGraph

import Mathlib.Tactic

/-!
# The $\mathrm{SL}_2(\mathbb{N})$ Binary Tree and Commuting Involutions

Formalization of Section 3 ((3.1)--(3.7)) and the involutions of Remark 5.6
(Section 5) of Shai Haran, *Meditations on the Farey Fractal* (`arXiv:2105.14537v2`).

## Main declarations

- `Papers.arxiv_2105_14537.SL2NatSubmonoid`, `Papers.arxiv_2105_14537.SL2Nat`,
  `Papers.arxiv_2105_14537.sl2NatEquivFareyEdge`, `Papers.arxiv_2105_14537.FareyVertex.act`,
  `Papers.arxiv_2105_14537.fareySimpleGraph_adj_act`, `Papers.arxiv_2105_14537.PosRatPair.act`,
  `Papers.arxiv_2105_14537.gPlus`, `Papers.arxiv_2105_14537.gMinus`,
  `Papers.arxiv_2105_14537.freeMonoidBoolMulEquivSL2Nat`,
  `Papers.arxiv_2105_14537.sl2NatEquivPosRatPair`,
  `Papers.arxiv_2105_14537.PosRatPair.toSL2Nat`,
  `Papers.arxiv_2105_14537.PosRatPair.lowerVertex`,
  `Papers.arxiv_2105_14537.PosRatPair.upperVertex`,
  `Papers.arxiv_2105_14537.SL2Nat.actRealProd`,
  `Papers.arxiv_2105_14537.PosRatPair.image_actRealProd_triangle`: the monoid
  $\mathrm{SL}_2(\mathbb{N})$, free monoid isomorphism, bijection with $\underline{\mathbb{Q}}^+$,
  and triangle covariance.
- `Papers.arxiv_2105_14537.SL2Nat.starInv`, `Papers.arxiv_2105_14537.SL2Nat.transpose`,
  `Papers.arxiv_2105_14537.SL2Nat.transposeInv`,
  `Papers.arxiv_2105_14537.SL2Nat.transpose_starInv`,
  `Papers.arxiv_2105_14537.PosRatPair.starInv`,
  `Papers.arxiv_2105_14537.PosRatPair.transposeInv`,
  `Papers.arxiv_2105_14537.PosRatPair.toRat_starInv`,
  `Papers.arxiv_2105_14537.PosRatPair.toRat_transposeInv`: commuting involutions $g \mapsto
  g^\star$ and $g \mapsto g^t$.

## Source correspondence

- Equation (3.1): `Papers.arxiv_2105_14537.SL2NatSubmonoid`, `Papers.arxiv_2105_14537.SL2Nat`,
  `Papers.arxiv_2105_14537.sl2NatEquivFareyEdge`.
- Equation (3.2): `Papers.arxiv_2105_14537.FareyVertex.act`,
  `Papers.arxiv_2105_14537.PosRatPair.act`, `Papers.arxiv_2105_14537.FareyVertex.zero_act`,
  `Papers.arxiv_2105_14537.FareyVertex.infty_act`.
- Equation (3.3): `Papers.arxiv_2105_14537.IsFareyEdge.act`,
  `Papers.arxiv_2105_14537.fareySimpleGraph_adj_act`,
  `Papers.arxiv_2105_14537.SL2Nat.actRealProd`,
  `Papers.arxiv_2105_14537.PosRatPair.image_actRealProd_triangle`.
- Equation (3.4): `Papers.arxiv_2105_14537.SL2Nat.eq_mul_gPlus_or_eq_mul_gMinus`,
  `Papers.arxiv_2105_14537.SL2Nat.not_eq_mul_gPlus_and_eq_mul_gMinus`,
  `Papers.arxiv_2105_14537.SL2Nat.eq_gPlus_mul_or_eq_gMinus_mul`,
  `Papers.arxiv_2105_14537.SL2Nat.not_eq_gPlus_mul_and_eq_gMinus_mul`.
- Equation (3.5): `Papers.arxiv_2105_14537.gPlus`, `Papers.arxiv_2105_14537.gMinus`,
  `Papers.arxiv_2105_14537.freeMonoidBoolMulEquivSL2Nat`.
- Equation (3.7): `Papers.arxiv_2105_14537.sl2NatEquivPosRatPair`,
  `Papers.arxiv_2105_14537.PosRatPair.toSL2Nat`,
  `Papers.arxiv_2105_14537.PosRatPair.lowerVertex`,
  `Papers.arxiv_2105_14537.PosRatPair.upperVertex`,
  `Papers.arxiv_2105_14537.PosRatPair.mediant_isFareyEdge_lower_upper`.
- Remark 5.6: `Papers.arxiv_2105_14537.SL2Nat.starInv`,
  `Papers.arxiv_2105_14537.SL2Nat.transpose`, `Papers.arxiv_2105_14537.SL2Nat.transposeInv`,
  `Papers.arxiv_2105_14537.SL2Nat.transpose_starInv`,
  `Papers.arxiv_2105_14537.PosRatPair.starInv`,
  `Papers.arxiv_2105_14537.PosRatPair.transposeInv`,
  `Papers.arxiv_2105_14537.PosRatPair.toRat_starInv`,
  `Papers.arxiv_2105_14537.PosRatPair.toRat_transposeInv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_14537

/-! ### Part 3: $\mathrm{SL}_2(\mathbb{N})$, Free Monoid, and Binary Tree -/

/-- The submonoid $\mathrm{SL}_2(\mathbb{N}) \subseteq \mathrm{SL}_2(\mathbb{Z})$ of unimodular
matrices with nonnegative integer entries. -/
@[expose] def SL2NatSubmonoid : Submonoid (Matrix.SpecialLinearGroup (Fin 2) ℤ) where
  carrier := {g | ∀ i j, 0 ≤ g.1 i j}
  mul_mem' {a b} ha hb i j := by
    change 0 ≤ (a.1 * b.1) i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    exact add_nonneg (mul_nonneg (ha i 0) (hb 0 j)) (mul_nonneg (ha i 1) (hb 1 j))
  one_mem' i j := by
    change 0 ≤ (1 : Matrix (Fin 2) (Fin 2) ℤ) i j; fin_cases i <;> fin_cases j <;> decide

/-- The monoid $\mathrm{SL}_2(\mathbb{N})$ of $2 \times 2$ nonnegative integer matrices of
determinant $1$. -/
abbrev SL2Nat : Type := SL2NatSubmonoid

namespace SL2Nat

lemma mem_iff {g : Matrix.SpecialLinearGroup (Fin 2) ℤ} :
    g ∈ SL2NatSubmonoid ↔ ∀ i j, 0 ≤ g.1 i j := Iff.rfl
@[ext] lemma ext {g₁ g₂ : SL2Nat} (h : ∀ i j, g₁.1.1 i j = g₂.1.1 i j) : g₁ = g₂ :=
  Subtype.ext (Matrix.SpecialLinearGroup.ext _ _ h)
instance instDecidableEq : DecidableEq SL2Nat := Subtype.instDecidableEq
instance instCancelMonoid : CancelMonoid SL2Nat where
  mul_left_cancel _ _ _ h := Subtype.ext (mul_left_cancel (congrArg Subtype.val h))
  mul_right_cancel _ _ _ h := Subtype.ext (mul_right_cancel (congrArg Subtype.val h))

lemma nonneg (g : SL2Nat) (i j : Fin 2) : 0 ≤ g.1.1 i j := g.2 i j
lemma det_eq_one (g : SL2Nat) : g.1.1 0 0 * g.1.1 1 1 - g.1.1 0 1 * g.1.1 1 0 = 1 := by
  rw [← Matrix.det_fin_two]; exact g.1.2
@[simp, grind =] lemma coe_one_apply (i j : Fin 2) :
    (1 : SL2Nat).1.1 i j = (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := rfl
@[simp, grind =] lemma coe_mul_apply (g₁ g₂ : SL2Nat) (i j : Fin 2) :
    (g₁ * g₂).1.1 i j = (g₁.1.1 * g₂.1.1) i j := rfl

lemma coprime_row0 (g : SL2Nat) : Nat.Coprime (g.1.1 0 0).toNat (g.1.1 0 1).toNat := by
  rw [← Nat.isCoprime_iff_coprime]; refine ⟨(g.1.1 1 1).toNat, -(g.1.1 1 0).toNat, ?_⟩
  have hdet := g.det_eq_one
  rw [Int.toNat_of_nonneg (g.nonneg 0 0), Int.toNat_of_nonneg (g.nonneg 0 1),
    Int.toNat_of_nonneg (g.nonneg 1 0), Int.toNat_of_nonneg (g.nonneg 1 1)]
  linear_combination hdet

lemma coprime_row1 (g : SL2Nat) : Nat.Coprime (g.1.1 1 0).toNat (g.1.1 1 1).toNat := by
  rw [← Nat.isCoprime_iff_coprime]; refine ⟨-(g.1.1 0 1).toNat, (g.1.1 0 0).toNat, ?_⟩
  have hdet := g.det_eq_one
  rw [Int.toNat_of_nonneg (g.nonneg 0 0), Int.toNat_of_nonneg (g.nonneg 0 1),
    Int.toNat_of_nonneg (g.nonneg 1 0), Int.toNat_of_nonneg (g.nonneg 1 1)]
  linear_combination hdet

/-- Constructor for `SL2Nat` from four nonnegative integer entries with determinant $1$. -/
@[expose] def mkOfEntries (a b c d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hdet : a * d - b * c = 1) : SL2Nat :=
  ⟨⟨Matrix.of ![![a, b], ![c, d]], by rw [Matrix.det_fin_two]; exact hdet⟩, by
    intro i j; fin_cases i <;> fin_cases j <;> simp [ha, hb, hc, hd]⟩

@[simp, grind =] lemma mkOfEntries_00 (a b c d : ℤ) ha hb hc hd hdet :
    (mkOfEntries a b c d ha hb hc hd hdet).1.1 0 0 = a := rfl
@[simp, grind =] lemma mkOfEntries_01 (a b c d : ℤ) ha hb hc hd hdet :
    (mkOfEntries a b c d ha hb hc hd hdet).1.1 0 1 = b := rfl
@[simp, grind =] lemma mkOfEntries_10 (a b c d : ℤ) ha hb hc hd hdet :
    (mkOfEntries a b c d ha hb hc hd hdet).1.1 1 0 = c := rfl
@[simp, grind =] lemma mkOfEntries_11 (a b c d : ℤ) ha hb hc hd hdet :
    (mkOfEntries a b c d ha hb hc hd hdet).1.1 1 1 = d := rfl

end SL2Nat

/-- Bijection $\mathrm{SL}_2(\mathbb{N}) \simeq \mathcal{G}_1$ sending $g = \begin{pmatrix}
u \\ w \end{pmatrix}$ to the Farey edge $(u, w)$ formed by its rows. -/
@[expose] def sl2NatEquivFareyEdge : SL2Nat ≃ FareyEdge where
  toFun g :=
    ⟨(⟨(g.1.1 0 0).toNat, (g.1.1 0 1).toNat, SL2Nat.coprime_row0 g⟩,
      ⟨(g.1.1 1 0).toNat, (g.1.1 1 1).toNat, SL2Nat.coprime_row1 g⟩), by
      rw [isFareyEdge_iff]; simp only [Int.natCast_toNat_eq_self.mpr (g.nonneg _ _)]
      exact g.det_eq_one⟩
  invFun e :=
    SL2Nat.mkOfEntries (e.1.1.x : ℤ) (e.1.1.y : ℤ) (e.1.2.x : ℤ) (e.1.2.y : ℤ)
      (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _) (Int.natCast_nonneg _)
      (isFareyEdge_iff.mp e.2)
  left_inv g := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Int.toNat_of_nonneg (g.nonneg _ _)]
  right_inv e := by ext <;> simp

@[simp, grind =] lemma sl2NatEquivFareyEdge_apply_1_x (g : SL2Nat) :
    ((sl2NatEquivFareyEdge g).1.1.x : ℤ) = g.1.1 0 0 := Int.toNat_of_nonneg (g.nonneg 0 0)
@[simp, grind =] lemma sl2NatEquivFareyEdge_apply_1_y (g : SL2Nat) :
    ((sl2NatEquivFareyEdge g).1.1.y : ℤ) = g.1.1 0 1 := Int.toNat_of_nonneg (g.nonneg 0 1)
@[simp, grind =] lemma sl2NatEquivFareyEdge_apply_2_x (g : SL2Nat) :
    ((sl2NatEquivFareyEdge g).1.2.x : ℤ) = g.1.1 1 0 := Int.toNat_of_nonneg (g.nonneg 1 0)
@[simp, grind =] lemma sl2NatEquivFareyEdge_apply_2_y (g : SL2Nat) :
    ((sl2NatEquivFareyEdge g).1.2.y : ℤ) = g.1.1 1 1 := Int.toNat_of_nonneg (g.nonneg 1 1)
@[simp, grind =] lemma sl2NatEquivFareyEdge_symm_00 (e : FareyEdge) :
    (sl2NatEquivFareyEdge.symm e).1.1 0 0 = e.1.1.x := rfl
@[simp, grind =] lemma sl2NatEquivFareyEdge_symm_01 (e : FareyEdge) :
    (sl2NatEquivFareyEdge.symm e).1.1 0 1 = e.1.1.y := rfl
@[simp, grind =] lemma sl2NatEquivFareyEdge_symm_10 (e : FareyEdge) :
    (sl2NatEquivFareyEdge.symm e).1.1 1 0 = e.1.2.x := rfl
@[simp, grind =] lemma sl2NatEquivFareyEdge_symm_11 (e : FareyEdge) :
    (sl2NatEquivFareyEdge.symm e).1.1 1 1 = e.1.2.y := rfl

/-- Right action of $\mathrm{SL}_2(\mathbb{N})$ on Farey vertices $\mathcal{G}_0$. -/
@[expose] def FareyVertex.act (v : FareyVertex) (g : SL2Nat) : FareyVertex where
  x := v.x * (g.1.1 0 0).toNat + v.y * (g.1.1 1 0).toNat
  y := v.x * (g.1.1 0 1).toNat + v.y * (g.1.1 1 1).toNat
  coprime := by
    rw [← Nat.isCoprime_iff_coprime]
    rcases Nat.isCoprime_iff_coprime.mpr v.coprime with ⟨a, b, hab⟩
    have hdet := g.det_eq_one
    refine ⟨a * g.1.1 1 1 - b * g.1.1 0 1, -(a * g.1.1 1 0) + b * g.1.1 0 0, ?_⟩
    push_cast; rw [Int.toNat_of_nonneg (g.nonneg 0 0), Int.toNat_of_nonneg (g.nonneg 0 1),
      Int.toNat_of_nonneg (g.nonneg 1 0), Int.toNat_of_nonneg (g.nonneg 1 1)]
    linear_combination (a * (v.x : ℤ) + b * (v.y : ℤ)) * hdet + hab

lemma FareyVertex.act_def (v : FareyVertex) (g : SL2Nat) :
    (v.act g).x = v.x * (g.1.1 0 0).toNat + v.y * (g.1.1 1 0).toNat ∧
      (v.act g).y = v.x * (g.1.1 0 1).toNat + v.y * (g.1.1 1 1).toNat := ⟨rfl, rfl⟩
@[simp, grind =] lemma FareyVertex.act_x (v : FareyVertex) (g : SL2Nat) :
    ((v.act g).x : ℤ) = (v.x : ℤ) * g.1.1 0 0 + (v.y : ℤ) * g.1.1 1 0 := by
  change ((v.x * (g.1.1 0 0).toNat + v.y * (g.1.1 1 0).toNat : ℕ) : ℤ) = _
  push_cast; rw [Int.toNat_of_nonneg (g.nonneg 0 0), Int.toNat_of_nonneg (g.nonneg 1 0)]
@[simp, grind =] lemma FareyVertex.act_y (v : FareyVertex) (g : SL2Nat) :
    ((v.act g).y : ℤ) = (v.x : ℤ) * g.1.1 0 1 + (v.y : ℤ) * g.1.1 1 1 := by
  change ((v.x * (g.1.1 0 1).toNat + v.y * (g.1.1 1 1).toNat : ℕ) : ℤ) = _
  push_cast; rw [Int.toNat_of_nonneg (g.nonneg 0 1), Int.toNat_of_nonneg (g.nonneg 1 1)]
@[simp, grind =] lemma FareyVertex.act_one (v : FareyVertex) : v.act 1 = v := by
  ext <;> apply Int.ofNat_inj.mp <;> simp
@[simp, grind =] lemma FareyVertex.act_mul (v : FareyVertex) (g₁ g₂ : SL2Nat) :
    v.act (g₁ * g₂) = (v.act g₁).act g₂ := by
  ext <;> apply Int.ofNat_inj.mp <;>
    simp only [act_x, act_y, SL2Nat.coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
@[simp, grind =] lemma FareyVertex.zero_act (g : SL2Nat) :
    FareyVertex.zero.act g = (sl2NatEquivFareyEdge g).1.1 := by
  ext <;> apply Int.ofNat_inj.mp <;> simp
@[simp, grind =] lemma FareyVertex.infty_act (g : SL2Nat) :
    FareyVertex.infty.act g = (sl2NatEquivFareyEdge g).1.2 := by
  ext <;> apply Int.ofNat_inj.mp <;> simp

lemma FareyVertex.det_act (u w : FareyVertex) (g : SL2Nat) :
    (u.act g).det (w.act g) = u.det w := by
  simp only [FareyVertex.det_def, act_x, act_y]; have hdet := g.det_eq_one
  linear_combination ((u.x : ℤ) * (w.y : ℤ) - (u.y : ℤ) * (w.x : ℤ)) * hdet

lemma IsFareyEdge.act {u w : FareyVertex} (h : IsFareyEdge u w) (g : SL2Nat) :
    IsFareyEdge (u.act g) (w.act g) := by
  rw [isFareyEdge_def, FareyVertex.det_act, (isFareyEdge_def u w).mp h]

/-- Preservation of undirected Farey adjacency under the right action of
$\mathrm{SL}_2(\mathbb{N})$. -/
lemma fareySimpleGraph_adj_act {u w : FareyVertex} (h : fareySimpleGraph.Adj u w) (g : SL2Nat) :
    fareySimpleGraph.Adj (u.act g) (w.act g) := by
  rcases h with h | h
  · exact Or.inl (h.act g)
  · exact Or.inr (h.act g)

lemma FareyVertex.strictMono_act (g : SL2Nat) : StrictMono (fun u : FareyVertex ↦ u.act g) :=
  fun _ _ h ↦ FareyVertex.lt_iff_det_pos.mpr
    (by rw [FareyVertex.det_act]; exact FareyVertex.lt_iff_det_pos.mp h)

/-- Right action of $\mathrm{SL}_2(\mathbb{N})$ on reduced positive rational pairs
$\underline{\mathbb{Q}}^+$. -/
@[expose] def PosRatPair.act (v : PosRatPair) (g : SL2Nat) : PosRatPair where
  x := ((v : FareyVertex).act g).x
  y := ((v : FareyVertex).act g).y
  x_pos := by
    have hlt := FareyVertex.strictMono_act g v.toVertex_lt_infty; by_contra hx
    have hv : (v : FareyVertex).act g = FareyVertex.infty :=
      FareyVertex.x_eq_zero_iff.mp (by omega)
    have htop := hlt.trans_le (FareyVertex.le_infty _)
    change (v : FareyVertex).act g < FareyVertex.infty at htop
    rw [hv] at htop; exact lt_irrefl _ htop
  y_pos := by
    have hlt := FareyVertex.strictMono_act g v.zero_lt_toVertex; by_contra hy
    have hv : (v : FareyVertex).act g = FareyVertex.zero :=
      FareyVertex.y_eq_zero_iff.mp (by omega)
    have hbot := (FareyVertex.zero_le _).trans_lt hlt
    change FareyVertex.zero < (v : FareyVertex).act g at hbot
    rw [hv] at hbot; exact lt_irrefl _ hbot
  coprime := ((v : FareyVertex).act g).coprime

lemma PosRatPair.act_def (v : PosRatPair) (g : SL2Nat) :
    ((v.act g : PosRatPair) : FareyVertex) = (v : FareyVertex).act g := rfl
@[simp, grind =] lemma PosRatPair.toVertex_act (v : PosRatPair) (g : SL2Nat) :
    ((v.act g : PosRatPair) : FareyVertex) = (v : FareyVertex).act g := rfl
@[simp, grind =] lemma PosRatPair.act_x (v : PosRatPair) (g : SL2Nat) :
    ((v.act g).x : ℤ) = (v.x : ℤ) * g.1.1 0 0 + (v.y : ℤ) * g.1.1 1 0 :=
  FareyVertex.act_x (v : FareyVertex) g
@[simp, grind =] lemma PosRatPair.act_y (v : PosRatPair) (g : SL2Nat) :
    ((v.act g).y : ℤ) = (v.x : ℤ) * g.1.1 0 1 + (v.y : ℤ) * g.1.1 1 1 :=
  FareyVertex.act_y (v : FareyVertex) g
@[simp, grind =] lemma PosRatPair.act_one (v : PosRatPair) : v.act 1 = v :=
  PosRatPair.toVertex_injective (FareyVertex.act_one (v : FareyVertex))
@[simp, grind =] lemma PosRatPair.act_mul (v : PosRatPair) (g₁ g₂ : SL2Nat) :
    v.act (g₁ * g₂) = (v.act g₁).act g₂ :=
  PosRatPair.toVertex_injective (FareyVertex.act_mul (v : FareyVertex) g₁ g₂)
lemma PosRatPair.strictMono_act (g : SL2Nat) : StrictMono (fun v : PosRatPair ↦ v.act g) :=
  fun _ _ h ↦ FareyVertex.strictMono_act g h

/-- Generator $g_+ = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{N})$. -/
@[expose] def gPlus : SL2Nat :=
  SL2Nat.mkOfEntries 1 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Generator $g_- = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{N})$. -/
@[expose] def gMinus : SL2Nat :=
  SL2Nat.mkOfEntries 1 0 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)

lemma gPlus_def : gPlus =
    SL2Nat.mkOfEntries 1 1 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) := rfl
lemma gMinus_def : gMinus =
    SL2Nat.mkOfEntries 1 0 1 1 (by decide) (by decide) (by decide) (by decide) (by decide) := rfl
@[simp, grind =] lemma gPlus_00 : gPlus.1.1 0 0 = 1 := rfl
@[simp, grind =] lemma gPlus_01 : gPlus.1.1 0 1 = 1 := rfl
@[simp, grind =] lemma gPlus_10 : gPlus.1.1 1 0 = 0 := rfl
@[simp, grind =] lemma gPlus_11 : gPlus.1.1 1 1 = 1 := rfl
@[simp, grind =] lemma gMinus_00 : gMinus.1.1 0 0 = 1 := rfl
@[simp, grind =] lemma gMinus_01 : gMinus.1.1 0 1 = 0 := rfl
@[simp, grind =] lemma gMinus_10 : gMinus.1.1 1 0 = 1 := rfl
@[simp, grind =] lemma gMinus_11 : gMinus.1.1 1 1 = 1 := rfl

namespace SL2Nat

private def entrySum (g : SL2Nat) : ℕ :=
  (g.1.1 0 0 + g.1.1 0 1 + g.1.1 1 0 + g.1.1 1 1).toNat

private lemma entrySum_pos (g : SL2Nat) : 0 < entrySum g := by
  have := g.nonneg 0 0; have h01 := g.nonneg 0 1; have h10 := g.nonneg 1 0
  have := g.nonneg 1 1; have hdet := g.det_eq_one
  rw [entrySum]; by_contra h
  have ha0 : g.1.1 0 0 = 0 := by omega
  rw [ha0, zero_mul, zero_sub] at hdet; nlinarith

private lemma entrySum_mul_gPlus (h : SL2Nat) : entrySum h < entrySum (h * gPlus) := by
  have := h.nonneg 0 0; have := h.nonneg 0 1; have := h.nonneg 1 0; have := h.nonneg 1 1
  have hdet := h.det_eq_one
  have hac : 0 < h.1.1 0 0 + h.1.1 1 0 := by
    by_contra hle; have ha0 : h.1.1 0 0 = 0 := by omega
    have hc0 : h.1.1 1 0 = 0 := by omega
    rw [ha0, hc0] at hdet; norm_num at hdet
  simp only [entrySum, coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two, gPlus_00, gPlus_01,
    gPlus_10, gPlus_11, mul_one, mul_zero, add_zero]; omega

private lemma entrySum_mul_gMinus (h : SL2Nat) : entrySum h < entrySum (h * gMinus) := by
  have := h.nonneg 0 0; have := h.nonneg 0 1; have := h.nonneg 1 0; have := h.nonneg 1 1
  have hdet := h.det_eq_one
  have hbd : 0 < h.1.1 0 1 + h.1.1 1 1 := by
    by_contra hle; have hb0 : h.1.1 0 1 = 0 := by omega
    have hd0 : h.1.1 1 1 = 0 := by omega
    rw [hb0, hd0] at hdet; norm_num at hdet
  simp only [entrySum, coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two, gMinus_00, gMinus_01,
    gMinus_10, gMinus_11, mul_one, mul_zero, zero_add]; omega

private lemma eq_one_of_diag_mul_eq_one {g : SL2Nat} (hb : g.1.1 0 1 = 0)
    (hc : g.1.1 1 0 = 0) : g = 1 := by
  have ha := g.nonneg 0 0; have hd := g.nonneg 1 1; have hdet := g.det_eq_one
  rw [hb, hc, zero_mul, sub_zero] at hdet
  have ha1 : g.1.1 0 0 = 1 := by
    rcases lt_trichotomy (g.1.1 0 0) 1 with h0 | h1 | h2
    · rw [show g.1.1 0 0 = 0 by omega, zero_mul] at hdet; norm_num at hdet
    · exact h1
    · exfalso; have : 1 ≤ g.1.1 1 1 := by
        by_contra h0; rw [show g.1.1 1 1 = 0 by omega, mul_zero] at hdet; norm_num at hdet
      nlinarith
  have hd1 : g.1.1 1 1 = 1 := by rw [ha1, one_mul] at hdet; exact hdet
  ext i j; fin_cases i <;> fin_cases j <;> simp [hb, hc, ha1, hd1]

/-- Right decomposition of non-identity elements of $\mathrm{SL}_2(\mathbb{N})$: every
$g \ne 1$ factors either as $h g_+$ or as $h g_-$. -/
theorem eq_mul_gPlus_or_eq_mul_gMinus {g : SL2Nat} (hg : g ≠ 1) :
    (∃ h : SL2Nat, g = h * gPlus) ∨ (∃ h : SL2Nat, g = h * gMinus) := by
  have ha := g.nonneg 0 0; have hb := g.nonneg 0 1
  have hc := g.nonneg 1 0; have hd := g.nonneg 1 1; have hdet := g.det_eq_one
  rcases le_or_gt (g.1.1 0 0) (g.1.1 0 1) with hab | hba
  · have hcd : g.1.1 1 0 ≤ g.1.1 1 1 := by
      by_contra hdc; have := mul_le_mul hab (by omega : g.1.1 1 1 ≤ g.1.1 1 0) hd hb; linarith
    left; refine ⟨mkOfEntries (g.1.1 0 0) (g.1.1 0 1 - g.1.1 0 0) (g.1.1 1 0)
      (g.1.1 1 1 - g.1.1 1 0) ha (sub_nonneg.mpr hab) hc (sub_nonneg.mpr hcd)
      (by linear_combination hdet), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have hdc : g.1.1 1 1 ≤ g.1.1 1 0 := by
      by_contra hcd; have h1 : 1 ≤ g.1.1 0 0 - g.1.1 0 1 := by omega
      have h2 : 1 ≤ g.1.1 1 1 - g.1.1 1 0 := by omega
      rcases eq_or_lt_of_le hb with hb0 | hbpos
      · rcases eq_or_lt_of_le hc with hc0 | hcpos
        · exact hg (eq_one_of_diag_mul_eq_one hb0.symm hc0.symm)
        · have : g.1.1 0 1 * g.1.1 1 0 = 0 := by rw [← hb0, zero_mul]
          nlinarith
      · have : 1 ≤ g.1.1 0 1 * (g.1.1 1 1 - g.1.1 1 0) := by nlinarith
        have : 1 ≤ (g.1.1 0 0 - g.1.1 0 1) * g.1.1 1 1 := by nlinarith
        linarith
    right; refine ⟨mkOfEntries (g.1.1 0 0 - g.1.1 0 1) (g.1.1 0 1) (g.1.1 1 0 - g.1.1 1 1)
      (g.1.1 1 1) (sub_nonneg.mpr hba.le) hb (sub_nonneg.mpr hdc) hd
      (by linear_combination hdet), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Mutual exclusivity in the right decomposition of $\mathrm{SL}_2(\mathbb{N})$. -/
theorem not_eq_mul_gPlus_and_eq_mul_gMinus (g : SL2Nat) :
    ¬ ((∃ h : SL2Nat, g = h * gPlus) ∧ (∃ h : SL2Nat, g = h * gMinus)) := by
  rintro ⟨⟨h₁, rfl⟩, ⟨h₂, heq⟩⟩
  have h00 := congrArg (fun x : SL2Nat ↦ x.1.1 0 0) heq
  have h01 := congrArg (fun x : SL2Nat ↦ x.1.1 0 1) heq
  have h10 := congrArg (fun x : SL2Nat ↦ x.1.1 1 0) heq
  have h11 := congrArg (fun x : SL2Nat ↦ x.1.1 1 1) heq
  simp only [coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two, gPlus_00, gPlus_01, gPlus_10,
    gPlus_11, gMinus_00, gMinus_01, gMinus_10, gMinus_11, mul_one, mul_zero, add_zero,
    zero_add] at h00 h01 h10 h11
  have := h₁.nonneg 0 1; have := h₁.nonneg 1 1; have := h₂.nonneg 0 0; have := h₂.nonneg 1 0
  have hdet₂ := h₂.det_eq_one
  rw [show h₂.1.1 0 0 = 0 by linarith, show h₂.1.1 1 0 = 0 by linarith] at hdet₂; norm_num at hdet₂

/-- Left decomposition of non-identity elements of $\mathrm{SL}_2(\mathbb{N})$: every
$g \ne 1$ factors either as $g_+ h$ or as $g_- h$. -/
theorem eq_gPlus_mul_or_eq_gMinus_mul {g : SL2Nat} (hg : g ≠ 1) :
    (∃ h : SL2Nat, g = gPlus * h) ∨ (∃ h : SL2Nat, g = gMinus * h) := by
  have ha := g.nonneg 0 0; have hb := g.nonneg 0 1
  have hc := g.nonneg 1 0; have hd := g.nonneg 1 1; have hdet := g.det_eq_one
  rcases lt_or_ge (g.1.1 1 0) (g.1.1 0 0) with hca | hac
  · have hdb : g.1.1 1 1 ≤ g.1.1 0 1 := by
      by_contra hbd; have h1 : 1 ≤ g.1.1 0 0 - g.1.1 1 0 := by omega
      have h2 : 1 ≤ g.1.1 1 1 - g.1.1 0 1 := by omega
      rcases eq_or_lt_of_le hc with hc0 | hcpos
      · rcases eq_or_lt_of_le hb with hb0 | hbpos
        · exact hg (eq_one_of_diag_mul_eq_one hb0.symm hc0.symm)
        · have : g.1.1 0 1 * g.1.1 1 0 = 0 := by rw [← hc0, mul_zero]
          have : 1 ≤ g.1.1 0 0 * g.1.1 0 1 := by nlinarith
          nlinarith
      · have : 1 ≤ (g.1.1 0 0 - g.1.1 1 0) * g.1.1 1 1 := by nlinarith
        have : 1 ≤ g.1.1 1 0 * (g.1.1 1 1 - g.1.1 0 1) := by nlinarith
        linarith
    left; refine ⟨mkOfEntries (g.1.1 0 0 - g.1.1 1 0) (g.1.1 0 1 - g.1.1 1 1) (g.1.1 1 0)
      (g.1.1 1 1) (sub_nonneg.mpr hca.le) (sub_nonneg.mpr hdb) hc hd
      (by linear_combination hdet), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · have hbd : g.1.1 0 1 ≤ g.1.1 1 1 := by
      by_contra hdb; have := mul_le_mul hac (by omega : g.1.1 1 1 ≤ g.1.1 0 1) hd hc; linarith
    right; refine ⟨mkOfEntries (g.1.1 0 0) (g.1.1 0 1) (g.1.1 1 0 - g.1.1 0 0)
      (g.1.1 1 1 - g.1.1 0 1) ha hb (sub_nonneg.mpr hac) (sub_nonneg.mpr hbd)
      (by linear_combination hdet), ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Mutual exclusivity in the left decomposition of $\mathrm{SL}_2(\mathbb{N})$. -/
theorem not_eq_gPlus_mul_and_eq_gMinus_mul (g : SL2Nat) :
    ¬ ((∃ h : SL2Nat, g = gPlus * h) ∧ (∃ h : SL2Nat, g = gMinus * h)) := by
  rintro ⟨⟨h₁, rfl⟩, ⟨h₂, heq⟩⟩
  have h00 := congrArg (fun x : SL2Nat ↦ x.1.1 0 0) heq
  have h01 := congrArg (fun x : SL2Nat ↦ x.1.1 0 1) heq
  have h10 := congrArg (fun x : SL2Nat ↦ x.1.1 1 0) heq
  have h11 := congrArg (fun x : SL2Nat ↦ x.1.1 1 1) heq
  simp only [coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two, gPlus_00, gPlus_01, gPlus_10,
    gPlus_11, gMinus_00, gMinus_01, gMinus_10, gMinus_11, one_mul, zero_mul, add_zero,
    zero_add] at h00 h01 h10 h11
  have := h₁.nonneg 0 0; have := h₁.nonneg 0 1; have := h₂.nonneg 1 0; have := h₂.nonneg 1 1
  have hdet₂ := h₂.det_eq_one
  rw [show h₂.1.1 1 0 = 0 by omega, show h₂.1.1 1 1 = 0 by omega] at hdet₂; norm_num at hdet₂

end SL2Nat

/-- Monoid homomorphism `FreeMonoid Bool →* SL2Nat` sending `false ↦ gPlus` and `true ↦ gMinus`. -/
@[expose] def freeGenHom : FreeMonoid Bool →* SL2Nat :=
  FreeMonoid.lift (fun b ↦ if b then gMinus else gPlus)

@[simp] lemma freeGenHom_of_false : freeGenHom (FreeMonoid.of false) = gPlus := by simp [freeGenHom]
@[simp] lemma freeGenHom_of_true : freeGenHom (FreeMonoid.of true) = gMinus := by simp [freeGenHom]

private lemma not_gPlus_mul_eq_one (k : SL2Nat) : gPlus * k ≠ 1 := by
  intro hc; have heq := congrArg (fun x : SL2Nat ↦ x.1.1 0 1) hc
  simp only [SL2Nat.coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two, gPlus_00, gPlus_01,
    SL2Nat.coe_one_apply, Matrix.one_apply_ne, ne_eq, zero_ne_one, not_false_eq_true,
    one_mul] at heq
  have := k.nonneg 0 1; have := k.nonneg 1 1; have hdet := k.det_eq_one
  rw [show k.1.1 0 1 = 0 by omega, show k.1.1 1 1 = 0 by omega] at hdet; norm_num at hdet

private lemma not_gMinus_mul_eq_one (k : SL2Nat) : gMinus * k ≠ 1 := by
  intro hc; have heq := congrArg (fun x : SL2Nat ↦ x.1.1 1 0) hc
  simp only [SL2Nat.coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two, gMinus_10, gMinus_11,
    SL2Nat.coe_one_apply, Matrix.one_apply_ne, ne_eq, one_ne_zero, not_false_eq_true,
    one_mul] at heq
  have := k.nonneg 0 0; have := k.nonneg 1 0; have hdet := k.det_eq_one
  rw [show k.1.1 0 0 = 0 by omega, show k.1.1 1 0 = 0 by omega] at hdet; norm_num at hdet

lemma freeGenHom_surjective : Function.Surjective freeGenHom := by
  intro g
  have aux : ∀ n : ℕ, ∀ g : SL2Nat, SL2Nat.entrySum g ≤ n →
      ∃ w : FreeMonoid Bool, freeGenHom w = g := by
    intro n; induction n with
    | zero => intro g hg; exfalso; exact (SL2Nat.entrySum_pos g).not_ge hg
    | succ n ih =>
      intro g hg; by_cases h1 : g = 1
      · exact ⟨1, by simp [h1]⟩
      · rcases SL2Nat.eq_mul_gPlus_or_eq_mul_gMinus h1 with ⟨h, rfl⟩ | ⟨h, rfl⟩
        · obtain ⟨w, hw⟩ := ih h (Nat.lt_succ_iff.mp ((SL2Nat.entrySum_mul_gPlus h).trans_le hg))
          exact ⟨w * FreeMonoid.of false, by simp [hw]⟩
        · obtain ⟨w, hw⟩ := ih h (Nat.lt_succ_iff.mp ((SL2Nat.entrySum_mul_gMinus h).trans_le hg))
          exact ⟨w * FreeMonoid.of true, by simp [hw]⟩
  exact aux (SL2Nat.entrySum g) g le_rfl

lemma freeGenHom_injective : Function.Injective freeGenHom := by
  intro w₁ w₂ h
  have aux : ∀ l₁ l₂ : List Bool, freeGenHom (FreeMonoid.ofList l₁) =
      freeGenHom (FreeMonoid.ofList l₂) → l₁ = l₂ := by
    intro l₁; induction l₁ with
    | nil => intro l₂ h; cases l₂ with
      | nil => rfl
      | cons b₂ l₂ =>
        exfalso; rw [FreeMonoid.ofList_nil, FreeMonoid.ofList_cons, map_one, map_mul] at h
        cases b₂ <;> [exact not_gPlus_mul_eq_one _ (by simpa using h.symm);
          exact not_gMinus_mul_eq_one _ (by simpa using h.symm)]
    | cons b₁ l₁ ih => intro l₂ h; cases l₂ with
      | nil =>
        exfalso; rw [FreeMonoid.ofList_cons, FreeMonoid.ofList_nil, map_mul, map_one] at h
        cases b₁ <;> [exact not_gPlus_mul_eq_one _ (by simpa using h);
          exact not_gMinus_mul_eq_one _ (by simpa using h)]
      | cons b₂ l₂ =>
        rw [FreeMonoid.ofList_cons, FreeMonoid.ofList_cons, map_mul, map_mul] at h
        cases b₁ <;> cases b₂
        · rw [freeGenHom_of_false] at h; rw [ih l₂ (mul_left_cancel h)]
        · exfalso; rw [freeGenHom_of_false, freeGenHom_of_true] at h
          exact SL2Nat.not_eq_gPlus_mul_and_eq_gMinus_mul _
            ⟨⟨freeGenHom (FreeMonoid.ofList l₁), rfl⟩, ⟨freeGenHom (FreeMonoid.ofList l₂), h⟩⟩
        · exfalso; rw [freeGenHom_of_true, freeGenHom_of_false] at h
          exact SL2Nat.not_eq_gPlus_mul_and_eq_gMinus_mul _
            ⟨⟨freeGenHom (FreeMonoid.ofList l₂), rfl⟩, ⟨freeGenHom (FreeMonoid.ofList l₁), h.symm⟩⟩
        · rw [freeGenHom_of_true] at h; rw [ih l₂ (mul_left_cancel h)]
  rw [← FreeMonoid.ofList_toList w₁, ← FreeMonoid.ofList_toList w₂]; congr 1
  exact aux w₁.toList w₂.toList h

/-- Monoid isomorphism `FreeMonoid Bool ≃* SL2Nat` sending `false ↦ gPlus` and `true ↦ gMinus`. -/
@[expose] noncomputable def freeMonoidBoolMulEquivSL2Nat : FreeMonoid Bool ≃* SL2Nat :=
  MulEquiv.ofBijective freeGenHom ⟨freeGenHom_injective, freeGenHom_surjective⟩
@[simp, grind =] lemma freeMonoidBoolMulEquivSL2Nat_of_false :
    freeMonoidBoolMulEquivSL2Nat (FreeMonoid.of false) = gPlus := freeGenHom_of_false
@[simp, grind =] lemma freeMonoidBoolMulEquivSL2Nat_of_true :
    freeMonoidBoolMulEquivSL2Nat (FreeMonoid.of true) = gMinus := freeGenHom_of_true

lemma exists_sl2Nat_one_act (v : PosRatPair) : ∃ g : SL2Nat, PosRatPair.one.act g = v := by
  have aux : ∀ k : ℕ, ∀ v : PosRatPair, v.l1Norm ≤ k → ∃ g : SL2Nat, PosRatPair.one.act g = v := by
    intro k; induction k with
    | zero => intro v hv; exfalso; have := v.two_le_l1Norm; omega
    | succ k ih =>
      intro v hv; by_cases hxy : v.x = v.y
      · have hcop := v.coprime; rw [hxy, Nat.coprime_self] at hcop
        exact ⟨1, by simp [show v = PosRatPair.one by ext <;> simp [hxy, hcop]]⟩
      · rcases lt_or_gt_of_ne hxy with hlt | hgt
        · let v' : PosRatPair := ⟨v.x, v.y - v.x, v.x_pos, Nat.sub_pos_of_lt hlt, by
            rw [← Nat.isCoprime_iff_coprime]
            rcases Nat.isCoprime_iff_coprime.mpr v.coprime with ⟨a, b, hab⟩
            exact ⟨a + b, b, by push_cast [hlt.le]; linear_combination hab⟩⟩
          obtain ⟨h, hh⟩ := ih v' (by
            have hv_norm : v.x + v.y ≤ k + 1 := hv
            have hx_le : v.x ≤ v.y := hlt.le
            have hxp := v.x_pos
            change v.x + (v.y - v.x) ≤ k; omega)
          refine ⟨h * gPlus, ?_⟩; rw [PosRatPair.act_mul, hh]
          ext
          · apply Int.ofNat_inj.mp; simp [v']
          · apply Int.ofNat_inj.mp; simp [v']; omega
        · let v' : PosRatPair := ⟨v.x - v.y, v.y, Nat.sub_pos_of_lt hgt, v.y_pos, by
            rw [← Nat.isCoprime_iff_coprime]
            rcases Nat.isCoprime_iff_coprime.mpr v.coprime with ⟨a, b, hab⟩
            exact ⟨a, a + b, by push_cast [hgt.le]; linear_combination hab⟩⟩
          obtain ⟨h, hh⟩ := ih v' (by
            have hv_norm : v.x + v.y ≤ k + 1 := hv
            have hy_le : v.y ≤ v.x := hgt.le
            have hyp := v.y_pos
            change (v.x - v.y) + v.y ≤ k; omega)
          refine ⟨h * gMinus, ?_⟩; rw [PosRatPair.act_mul, hh]
          ext
          · apply Int.ofNat_inj.mp; simp [v']; omega
          · apply Int.ofNat_inj.mp; simp [v']
  exact aux v.l1Norm v le_rfl

private lemma act_one_mul_gPlus_lt (h : SL2Nat) :
    (PosRatPair.one.act (h * gPlus)).x < (PosRatPair.one.act (h * gPlus)).y := by
  have := h.nonneg 0 1; have := h.nonneg 1 1; have hdet := h.det_eq_one
  have hpos : 0 < h.1.1 0 1 + h.1.1 1 1 := by
    by_contra h0; rw [show h.1.1 0 1 = 0 by omega, show h.1.1 1 1 = 0 by omega] at hdet
    norm_num at hdet
  zify; simp only [PosRatPair.act_x, PosRatPair.act_y, PosRatPair.one_x, PosRatPair.one_y,
    Nat.cast_one, one_mul, SL2Nat.coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two, gPlus_00,
    gPlus_01, gPlus_10, gPlus_11, mul_one, mul_zero, add_zero]; linarith

private lemma act_one_mul_gMinus_lt (h : SL2Nat) :
    (PosRatPair.one.act (h * gMinus)).y < (PosRatPair.one.act (h * gMinus)).x := by
  have := h.nonneg 0 0; have := h.nonneg 1 0; have hdet := h.det_eq_one
  have hpos : 0 < h.1.1 0 0 + h.1.1 1 0 := by
    by_contra h0; rw [show h.1.1 0 0 = 0 by omega, show h.1.1 1 0 = 0 by omega] at hdet
    norm_num at hdet
  zify; simp only [PosRatPair.act_x, PosRatPair.act_y, PosRatPair.one_x, PosRatPair.one_y,
    Nat.cast_one, one_mul, SL2Nat.coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two, gMinus_00,
    gMinus_01, gMinus_10, gMinus_11, mul_one, mul_zero, zero_add]; linarith

lemma sl2Nat_one_act_injective : Function.Injective (fun g : SL2Nat ↦ PosRatPair.one.act g) := by
  have aux : ∀ n : ℕ, ∀ g₁ g₂ : SL2Nat, SL2Nat.entrySum g₁ + SL2Nat.entrySum g₂ ≤ n →
      PosRatPair.one.act g₁ = PosRatPair.one.act g₂ → g₁ = g₂ := by
    intro n; induction n with
    | zero => intro g₁ _ hn _; exfalso; have := SL2Nat.entrySum_pos g₁; omega
    | succ n ih =>
      intro g₁ g₂ hn heq; by_cases h1 : g₁ = 1
      · subst h1; by_contra h2
        rcases SL2Nat.eq_mul_gPlus_or_eq_mul_gMinus (Ne.symm h2) with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have h := act_one_mul_gPlus_lt k; rw [← heq] at h; simp at h
        · have h := act_one_mul_gMinus_lt k; rw [← heq] at h; simp at h
      · by_cases h2 : g₂ = 1
        · subst h2
          rcases SL2Nat.eq_mul_gPlus_or_eq_mul_gMinus h1 with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · have h := act_one_mul_gPlus_lt k; rw [heq] at h; simp at h
          · have h := act_one_mul_gMinus_lt k; rw [heq] at h; simp at h
        · rcases SL2Nat.eq_mul_gPlus_or_eq_mul_gMinus h1 with ⟨k₁, rfl⟩ | ⟨k₁, rfl⟩ <;>
            rcases SL2Nat.eq_mul_gPlus_or_eq_mul_gMinus h2 with ⟨k₂, rfl⟩ | ⟨k₂, rfl⟩
          · have hk : PosRatPair.one.act k₁ = PosRatPair.one.act k₂ := by
              have hx := congrArg (fun z : PosRatPair ↦ (z.x : ℤ)) heq
              have hy := congrArg (fun z : PosRatPair ↦ (z.y : ℤ)) heq
              simp only [PosRatPair.act_x, PosRatPair.act_y, PosRatPair.one_x, PosRatPair.one_y,
                Nat.cast_one, one_mul, SL2Nat.coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
                gPlus_00, gPlus_01, gPlus_10, gPlus_11, mul_one, mul_zero, add_zero] at hx hy
              ext <;> apply Int.ofNat_inj.mp <;> simp <;> linarith
            have hle : SL2Nat.entrySum k₁ + SL2Nat.entrySum k₂ ≤ n := by
              have := SL2Nat.entrySum_mul_gPlus k₁; have := SL2Nat.entrySum_mul_gPlus k₂; omega
            rw [ih k₁ k₂ hle hk]
          · exfalso; have hlt₁ := act_one_mul_gPlus_lt k₁; have hlt₂ := act_one_mul_gMinus_lt k₂
            rw [heq] at hlt₁; omega
          · exfalso; have hlt₁ := act_one_mul_gMinus_lt k₁; have hlt₂ := act_one_mul_gPlus_lt k₂
            rw [heq] at hlt₁; omega
          · have hk : PosRatPair.one.act k₁ = PosRatPair.one.act k₂ := by
              have hx := congrArg (fun z : PosRatPair ↦ (z.x : ℤ)) heq
              have hy := congrArg (fun z : PosRatPair ↦ (z.y : ℤ)) heq
              simp only [PosRatPair.act_x, PosRatPair.act_y, PosRatPair.one_x, PosRatPair.one_y,
                Nat.cast_one, one_mul, SL2Nat.coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
                gMinus_00, gMinus_01, gMinus_10, gMinus_11, mul_one, mul_zero, zero_add] at hx hy
              ext <;> apply Int.ofNat_inj.mp <;> simp <;> linarith
            have hle : SL2Nat.entrySum k₁ + SL2Nat.entrySum k₂ ≤ n := by
              have := SL2Nat.entrySum_mul_gMinus k₁; have := SL2Nat.entrySum_mul_gMinus k₂; omega
            rw [ih k₁ k₂ hle hk]
  exact fun g₁ g₂ heq ↦ aux (SL2Nat.entrySum g₁ + SL2Nat.entrySum g₂) g₁ g₂ le_rfl heq

/-- Bijection $\mathrm{SL}_2(\mathbb{N}) \simeq \underline{\mathbb{Q}}^+$ given by
$g \mapsto \underline{1} \cdot g = v_+ + v_-$. -/
@[expose] noncomputable def sl2NatEquivPosRatPair : SL2Nat ≃ PosRatPair :=
  Equiv.ofBijective (fun g : SL2Nat ↦ PosRatPair.one.act g)
    ⟨sl2Nat_one_act_injective, exists_sl2Nat_one_act⟩

@[simp, grind =] lemma sl2NatEquivPosRatPair_apply (g : SL2Nat) :
    sl2NatEquivPosRatPair g = PosRatPair.one.act g := rfl

namespace PosRatPair

/-- The unique matrix $g_v \in \mathrm{SL}_2(\mathbb{N})$ corresponding to $v \in
\underline{\mathbb{Q}}^+$. -/
@[expose] noncomputable def toSL2Nat (v : PosRatPair) : SL2Nat := sl2NatEquivPosRatPair.symm v
lemma toSL2Nat_def (v : PosRatPair) : v.toSL2Nat = sl2NatEquivPosRatPair.symm v := rfl
@[simp, grind =] lemma one_act_toSL2Nat (v : PosRatPair) : PosRatPair.one.act v.toSL2Nat = v :=
  sl2NatEquivPosRatPair.apply_symm_apply v
@[simp, grind =] lemma toSL2Nat_one_act (g : SL2Nat) : (PosRatPair.one.act g).toSL2Nat = g :=
  sl2NatEquivPosRatPair.symm_apply_apply g
@[simp, grind =] lemma toSL2Nat_one : PosRatPair.one.toSL2Nat = 1 := by
  simpa using toSL2Nat_one_act 1
lemma toSL2Nat_act (v : PosRatPair) (g : SL2Nat) : (v.act g).toSL2Nat = v.toSL2Nat * g := by
  apply sl2NatEquivPosRatPair.injective; simp [PosRatPair.act_mul]

/-- The lower Farey neighbor $v_- = \underline{0} \cdot g_v$ of $v \in \underline{\mathbb{Q}}^+$. -/
@[expose]
noncomputable def lowerVertex (v : PosRatPair) : FareyVertex := FareyVertex.zero.act v.toSL2Nat
/-- The upper Farey neighbor $v_+ = \underline{\infty} \cdot g_v$ of
$v \in \underline{\mathbb{Q}}^+$. -/
@[expose]
noncomputable def upperVertex (v : PosRatPair) : FareyVertex := FareyVertex.infty.act v.toSL2Nat
lemma lowerVertex_def (v : PosRatPair) : v.lowerVertex = FareyVertex.zero.act v.toSL2Nat := rfl
lemma upperVertex_def (v : PosRatPair) : v.upperVertex = FareyVertex.infty.act v.toSL2Nat := rfl

lemma isFareyEdge_lower_upper (v : PosRatPair) : IsFareyEdge v.lowerVertex v.upperVertex := by
  rw [lowerVertex_def, upperVertex_def]; exact isFareyEdge_zero_infty.act v.toSL2Nat

@[simp, grind =] lemma mediant_isFareyEdge_lower_upper (v : PosRatPair) :
    v.isFareyEdge_lower_upper.mediant = v := by
  have hv := one_act_toSL2Nat v
  have hx0 := congrArg (fun z : PosRatPair ↦ (z.x : ℤ)) hv
  have hy0 := congrArg (fun z : PosRatPair ↦ (z.y : ℤ)) hv
  have hlowx : (v.lowerVertex.x : ℤ) = v.toSL2Nat.1.1 0 0 := by simp [lowerVertex_def]
  have hlowy : (v.lowerVertex.y : ℤ) = v.toSL2Nat.1.1 0 1 := by simp [lowerVertex_def]
  have hupx : (v.upperVertex.x : ℤ) = v.toSL2Nat.1.1 1 0 := by simp [upperVertex_def]
  have hupy : (v.upperVertex.y : ℤ) = v.toSL2Nat.1.1 1 1 := by simp [upperVertex_def]
  simp only [act_x, act_y, one_x, one_y, Nat.cast_one, one_mul] at hx0 hy0
  ext <;> apply Int.ofNat_inj.mp
  · rw [show v.isFareyEdge_lower_upper.mediant.x = v.lowerVertex.x + v.upperVertex.x from rfl]
    push_cast; rw [hlowx, hupx, ← hx0]
  · rw [show v.isFareyEdge_lower_upper.mediant.y = v.lowerVertex.y + v.upperVertex.y from rfl]
    push_cast; rw [hlowy, hupy, ← hy0]

lemma one_act_gPlus_mul_toSL2Nat (v : PosRatPair) :
    (PosRatPair.one.act (gPlus * v.toSL2Nat)).x = v.x + v.upperVertex.x ∧
      (PosRatPair.one.act (gPlus * v.toSL2Nat)).y = v.y + v.upperVertex.y := by
  have hv := one_act_toSL2Nat v
  have hx0 := congrArg (fun z : PosRatPair ↦ (z.x : ℤ)) hv
  have hy0 := congrArg (fun z : PosRatPair ↦ (z.y : ℤ)) hv
  have hupx : (v.upperVertex.x : ℤ) = v.toSL2Nat.1.1 1 0 := by simp [upperVertex_def]
  have hupy : (v.upperVertex.y : ℤ) = v.toSL2Nat.1.1 1 1 := by simp [upperVertex_def]
  simp only [act_x, act_y, one_x, one_y, Nat.cast_one, one_mul] at hx0 hy0
  constructor <;> apply Int.ofNat_inj.mp <;> push_cast
  · simp only [act_x, one_x, one_y, Nat.cast_one, one_mul, SL2Nat.coe_mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, gPlus_00, gPlus_01, gPlus_10, gPlus_11, zero_mul]; rw [hupx, ← hx0]; ring
  · simp only [act_y, one_x, one_y, Nat.cast_one, one_mul, SL2Nat.coe_mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, gPlus_00, gPlus_01, gPlus_10, gPlus_11, zero_mul]; rw [hupy, ← hy0]; ring

lemma one_act_gMinus_mul_toSL2Nat (v : PosRatPair) :
    (PosRatPair.one.act (gMinus * v.toSL2Nat)).x = v.x + v.lowerVertex.x ∧
      (PosRatPair.one.act (gMinus * v.toSL2Nat)).y = v.y + v.lowerVertex.y := by
  have hv := one_act_toSL2Nat v
  have hx0 := congrArg (fun z : PosRatPair ↦ (z.x : ℤ)) hv
  have hy0 := congrArg (fun z : PosRatPair ↦ (z.y : ℤ)) hv
  have hlowx : (v.lowerVertex.x : ℤ) = v.toSL2Nat.1.1 0 0 := by simp [lowerVertex_def]
  have hlowy : (v.lowerVertex.y : ℤ) = v.toSL2Nat.1.1 0 1 := by simp [lowerVertex_def]
  simp only [act_x, act_y, one_x, one_y, Nat.cast_one, one_mul] at hx0 hy0
  constructor <;> apply Int.ofNat_inj.mp <;> push_cast
  · simp only [act_x, one_x, one_y, Nat.cast_one, one_mul, SL2Nat.coe_mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, gMinus_00, gMinus_01, gMinus_10, gMinus_11, zero_mul]
    rw [hlowx, ← hx0]; ring
  · simp only [act_y, one_x, one_y, Nat.cast_one, one_mul, SL2Nat.coe_mul_apply, Matrix.mul_apply,
      Fin.sum_univ_two, gMinus_00, gMinus_01, gMinus_10, gMinus_11, zero_mul]
    rw [hlowy, ← hy0]; ring

/-- The parallelogram $P_v$ associated to $v \in \underline{\mathbb{Q}}^+$. -/
@[expose] noncomputable def parallelogram (v : PosRatPair) : Set (ℝ × ℝ) :=
  fareyParallelogram v.lowerVertex v.upperVertex
/-- The triangle $\Delta_v$ associated to $v \in \underline{\mathbb{Q}}^+$. -/
@[expose] noncomputable def triangle (v : PosRatPair) : Set (ℝ × ℝ) :=
  fareyEdgeTriangle v.lowerVertex v.upperVertex
lemma parallelogram_def (v : PosRatPair) :
    v.parallelogram = fareyParallelogram v.lowerVertex v.upperVertex := rfl
lemma triangle_def (v : PosRatPair) :
    v.triangle = fareyEdgeTriangle v.lowerVertex v.upperVertex := rfl

end PosRatPair

/-- Right linear action of `g : SL2Nat` on the real plane `ℝ × ℝ`. -/
@[expose] def SL2Nat.actRealProd (g : SL2Nat) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * g.1.1 0 0 + p.2 * g.1.1 1 0, p.1 * g.1.1 0 1 + p.2 * g.1.1 1 1)
lemma SL2Nat.actRealProd_def (g : SL2Nat) (p : ℝ × ℝ) :
    g.actRealProd p = (p.1 * g.1.1 0 0 + p.2 * g.1.1 1 0, p.1 * g.1.1 0 1 + p.2 * g.1.1 1 1) := rfl
@[simp, grind =] lemma SL2Nat.actRealProd_one (p : ℝ × ℝ) : (1 : SL2Nat).actRealProd p = p := by
  simp [actRealProd_def]
@[simp, grind =] lemma SL2Nat.actRealProd_mul (g₁ g₂ : SL2Nat) (p : ℝ × ℝ) :
    (g₁ * g₂).actRealProd p = g₂.actRealProd (g₁.actRealProd p) := by
  simp only [actRealProd_def, coe_mul_apply, Matrix.mul_apply, Fin.sum_univ_two]; push_cast
  ext <;> ring

lemma SL2Nat.actRealProd_toRealProd (u : FareyVertex) (g : SL2Nat) :
    g.actRealProd u.toRealProd = (u.act g).toRealProd := by
  simp only [actRealProd_def, FareyVertex.toRealProd_def]
  have hx : ((u.act g).x : ℝ) = (u.x : ℝ) * g.1.1 0 0 + (u.y : ℝ) * g.1.1 1 0 := by
    exact_mod_cast FareyVertex.act_x u g
  have hy : ((u.act g).y : ℝ) = (u.x : ℝ) * g.1.1 0 1 + (u.y : ℝ) * g.1.1 1 1 := by
    exact_mod_cast FareyVertex.act_y u g
  exact Prod.ext hx.symm hy.symm

/-- Covariance $\Delta_v \cdot g = \Delta_{v g}$ of the Farey triangles under
$\mathrm{SL}_2(\mathbb{N})$. -/
theorem PosRatPair.image_actRealProd_triangle (v : PosRatPair) (g : SL2Nat) :
    g.actRealProd '' v.triangle = (v.act g).triangle := by
  have hlow : (v.act g).lowerVertex = v.lowerVertex.act g := by
    simp [lowerVertex_def, toSL2Nat_act, FareyVertex.act_mul]
  have hup : (v.act g).upperVertex = v.upperVertex.act g := by
    simp [upperVertex_def, toSL2Nat_act, FareyVertex.act_mul]
  have hx1 : ((v.lowerVertex.act g).x : ℝ) = (v.lowerVertex.x : ℝ) * g.1.1 0 0 +
      (v.lowerVertex.y : ℝ) * g.1.1 1 0 := by exact_mod_cast FareyVertex.act_x v.lowerVertex g
  have hy1 : ((v.lowerVertex.act g).y : ℝ) = (v.lowerVertex.x : ℝ) * g.1.1 0 1 +
      (v.lowerVertex.y : ℝ) * g.1.1 1 1 := by exact_mod_cast FareyVertex.act_y v.lowerVertex g
  have hx2 : ((v.upperVertex.act g).x : ℝ) = (v.upperVertex.x : ℝ) * g.1.1 0 0 +
      (v.upperVertex.y : ℝ) * g.1.1 1 0 := by exact_mod_cast FareyVertex.act_x v.upperVertex g
  have hy2 : ((v.upperVertex.act g).y : ℝ) = (v.upperVertex.x : ℝ) * g.1.1 0 1 +
      (v.upperVertex.y : ℝ) * g.1.1 1 1 := by exact_mod_cast FareyVertex.act_y v.upperVertex g
  rw [triangle_def, triangle_def, hlow, hup]; ext p
  simp only [Set.mem_image, fareyEdgeTriangle_def, Set.mem_ofPred_eq, SL2Nat.actRealProd_def]
  constructor
  · rintro ⟨q, ⟨t₁, ht₁, t₂, ht₂, hsum, rfl⟩, rfl⟩
    refine ⟨t₁, ht₁, t₂, ht₂, hsum, ?_⟩; rw [hx1, hy1, hx2, hy2]; ext <;> ring
  · rintro ⟨t₁, ht₁, t₂, ht₂, hsum, rfl⟩
    refine ⟨(t₁ * v.lowerVertex.x + t₂ * v.upperVertex.x,
      t₁ * v.lowerVertex.y + t₂ * v.upperVertex.y), ⟨t₁, ht₁, t₂, ht₂, hsum, rfl⟩, ?_⟩
    rw [hx1, hy1, hx2, hy2]; ext <;> ring


namespace SL2Nat

/-- The involutive monoid automorphism $g \mapsto g^\star = \begin{pmatrix} 0 & 1 \\ 1 & 0
\end{pmatrix} g \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ of $\mathrm{SL}_2(\mathbb{N})$. -/
@[expose] def starInv : SL2Nat ≃* SL2Nat where
  toFun g := mkOfEntries (g.1.1 1 1) (g.1.1 1 0) (g.1.1 0 1) (g.1.1 0 0)
    (g.nonneg 1 1) (g.nonneg 1 0) (g.nonneg 0 1) (g.nonneg 0 0) (by linear_combination g.det_eq_one)
  invFun g := mkOfEntries (g.1.1 1 1) (g.1.1 1 0) (g.1.1 0 1) (g.1.1 0 0)
    (g.nonneg 1 1) (g.nonneg 1 0) (g.nonneg 0 1) (g.nonneg 0 0) (by linear_combination g.det_eq_one)
  left_inv g := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv g := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' g₁ g₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp, grind =] lemma starInv_starInv (g : SL2Nat) : starInv (starInv g) = g := starInv.left_inv g
@[simp, grind =] lemma starInv_gPlus : starInv gPlus = gMinus := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp, grind =] lemma starInv_gMinus : starInv gMinus = gPlus := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- The transpose anti-involution $g \mapsto g^t$ on $\mathrm{SL}_2(\mathbb{N})$. -/
@[expose] def transpose (g : SL2Nat) : SL2Nat :=
  mkOfEntries (g.1.1 0 0) (g.1.1 1 0) (g.1.1 0 1) (g.1.1 1 1)
    (g.nonneg 0 0) (g.nonneg 1 0) (g.nonneg 0 1) (g.nonneg 1 1) (by linear_combination g.det_eq_one)

/-- Anti-isomorphism `SL2Nat ≃* (SL2Nat)ᵐᵒᵖ` induced by matrix transposition. -/
@[expose] def transposeInv : SL2Nat ≃* SL2Natᵐᵒᵖ where
  toFun g := MulOpposite.op (transpose g)
  invFun g := transpose g.unop
  left_inv g := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  right_inv g := by apply MulOpposite.unop_injective; ext i j; fin_cases i <;> fin_cases j <;> rfl
  map_mul' g₁ g₂ := by
    apply MulOpposite.unop_injective; ext i j; fin_cases i <;> fin_cases j <;>
      simp [transpose, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

@[simp, grind =] lemma transpose_transpose (g : SL2Nat) : transpose (transpose g) = g := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp, grind =] lemma transpose_mul (g₁ g₂ : SL2Nat) :
    transpose (g₁ * g₂) = transpose g₂ * transpose g₁ := by
  simpa [transposeInv] using congrArg MulOpposite.unop (transposeInv.map_mul g₁ g₂)
@[simp, grind =] lemma transpose_gPlus : transpose gPlus = gMinus := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
@[simp, grind =] lemma transpose_gMinus : transpose gMinus = gPlus := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl
lemma transpose_starInv (g : SL2Nat) : transpose (starInv g) = starInv (transpose g) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

end SL2Nat

namespace PosRatPair

/-- Involution $v^\star = (y, x)$ on $\underline{\mathbb{Q}}^+$ via `SL2Nat.starInv`. -/
@[expose] noncomputable def starInv (v : PosRatPair) : PosRatPair :=
  sl2NatEquivPosRatPair (SL2Nat.starInv v.toSL2Nat)
/-- Transpose involution $v^t$ on $\underline{\mathbb{Q}}^+$ via `SL2Nat.transpose`. -/
@[expose] noncomputable def transposeInv (v : PosRatPair) : PosRatPair :=
  sl2NatEquivPosRatPair (SL2Nat.transpose v.toSL2Nat)
lemma starInv_def (v : PosRatPair) :
    v.starInv = sl2NatEquivPosRatPair (SL2Nat.starInv v.toSL2Nat) := rfl
lemma transposeInv_def (v : PosRatPair) :
    v.transposeInv = sl2NatEquivPosRatPair (SL2Nat.transpose v.toSL2Nat) := rfl

@[simp, grind =] lemma starInv_x (v : PosRatPair) : v.starInv.x = v.y := by
  apply Int.ofNat_inj.mp
  have hy := congrArg (fun z : PosRatPair ↦ (z.y : ℤ)) (one_act_toSL2Nat v)
  simp only [act_y, one_x, one_y, Nat.cast_one, one_mul] at hy
  have h00 : (SL2Nat.starInv v.toSL2Nat).1.1 0 0 = v.toSL2Nat.1.1 1 1 := rfl
  have h10 : (SL2Nat.starInv v.toSL2Nat).1.1 1 0 = v.toSL2Nat.1.1 0 1 := rfl
  simp only [starInv_def, sl2NatEquivPosRatPair_apply, act_x, one_x, one_y, Nat.cast_one,
    one_mul, h00, h10]; linarith

@[simp, grind =] lemma starInv_y (v : PosRatPair) : v.starInv.y = v.x := by
  apply Int.ofNat_inj.mp
  have hx := congrArg (fun z : PosRatPair ↦ (z.x : ℤ)) (one_act_toSL2Nat v)
  simp only [act_x, one_x, one_y, Nat.cast_one, one_mul] at hx
  have h01 : (SL2Nat.starInv v.toSL2Nat).1.1 0 1 = v.toSL2Nat.1.1 1 0 := rfl
  have h11 : (SL2Nat.starInv v.toSL2Nat).1.1 1 1 = v.toSL2Nat.1.1 0 0 := rfl
  simp only [starInv_def, sl2NatEquivPosRatPair_apply, act_y, one_x, one_y, Nat.cast_one,
    one_mul, h01, h11]; linarith

@[simp, grind =] lemma starInv_starInv (v : PosRatPair) : v.starInv.starInv = v := by
  simp [starInv_def]
@[simp, grind =] lemma transposeInv_transposeInv (v : PosRatPair) :
    v.transposeInv.transposeInv = v := by
  simp [transposeInv_def]
lemma transposeInv_starInv (v : PosRatPair) : v.starInv.transposeInv = v.transposeInv.starInv := by
  simp [starInv_def, transposeInv_def, SL2Nat.transpose_starInv]

/-- On $\mathbb{Q}^+$, $v^\star = v^{-1}$. -/
theorem toRat_starInv (v : PosRatPair) : v.starInv.toRat = v.toRat⁻¹ := by simp [toRat_def]

/-- On $\mathbb{Q}^+$, $v^t = |v_+|_1 / |v_-|_1$. -/
theorem toRat_transposeInv (v : PosRatPair) :
    v.transposeInv.toRat = (v.upperVertex.l1Norm : ℚ) / (v.lowerVertex.l1Norm : ℚ) := by
  have hx : v.transposeInv.x = v.lowerVertex.l1Norm := by
    apply Int.ofNat_inj.mp
    have h00 : (SL2Nat.transpose v.toSL2Nat).1.1 0 0 = v.toSL2Nat.1.1 0 0 := rfl
    have h10 : (SL2Nat.transpose v.toSL2Nat).1.1 1 0 = v.toSL2Nat.1.1 0 1 := rfl
    have hlowx : (v.lowerVertex.x : ℤ) = v.toSL2Nat.1.1 0 0 := by
      simp [lowerVertex_def, FareyVertex.zero_act]
    have hlowy : (v.lowerVertex.y : ℤ) = v.toSL2Nat.1.1 0 1 := by
      simp [lowerVertex_def, FareyVertex.zero_act]
    simp only [transposeInv_def, sl2NatEquivPosRatPair_apply, act_x, one_x, one_y, Nat.cast_one,
      one_mul, h00, h10, FareyVertex.l1Norm_def]; push_cast; rw [hlowx, hlowy]
  have hy : v.transposeInv.y = v.upperVertex.l1Norm := by
    apply Int.ofNat_inj.mp
    have h01 : (SL2Nat.transpose v.toSL2Nat).1.1 0 1 = v.toSL2Nat.1.1 1 0 := rfl
    have h11 : (SL2Nat.transpose v.toSL2Nat).1.1 1 1 = v.toSL2Nat.1.1 1 1 := rfl
    have hupx : (v.upperVertex.x : ℤ) = v.toSL2Nat.1.1 1 0 := by
      simp [upperVertex_def, FareyVertex.infty_act]
    have hupy : (v.upperVertex.y : ℤ) = v.toSL2Nat.1.1 1 1 := by
      simp [upperVertex_def, FareyVertex.infty_act]
    simp only [transposeInv_def, sl2NatEquivPosRatPair_apply, act_y, one_x, one_y, Nat.cast_one,
      one_mul, h01, h11, FareyVertex.l1Norm_def]; push_cast; rw [hupx, hupy]
  rw [toRat_def, hx, hy]

end PosRatPair

end Papers.arxiv_2105_14537
