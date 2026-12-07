module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John A. Beachy, Mauricio Medina-Bárcenas,
   "The nilpotency of the prime radical of a Goldie module", arXiv:2109.14043,
   https://arxiv.org/abs/2109.14043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMul

import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Carrier and Ring for DCC Counterexamples (`arxiv-2109.14043`)

This module constructs the `ℚ`-vector space `DccVec` and the unital subring `DccRing` of
`Module.End ℚ DccVec` used in `Papers.arxiv_2109_14043.CounterexamplesDCC` to refute the unamended
DCC conclusions of Lemma 4.8 and Corollary 4.11 (right half) without `M^(Λ)`-projectivity.
-/

public section

namespace Papers.arxiv_2109_14043

/-! ### Part 1: Carrier `DccVec` -/

/-- Carrier vector space over `ℚ` for the DCC counterexample. -/
@[ext]
structure DccVec where
  /-- First top coordinate. -/
  top0 : ℚ
  /-- Second top coordinate. -/
  top1 : ℚ
  /-- Third top coordinate. -/
  top2 : ℚ
  /-- First bottom coordinate. -/
  u0 : ℚ
  /-- Second bottom coordinate. -/
  u1 : ℚ
  /-- Third bottom coordinate. -/
  u2 : ℚ
  /-- `ℕ`-indexed generator coordinates. -/
  v : ℕ →₀ ℚ
  /-- Pair-indexed cancelling coordinates (`i < k`). -/
  w : (ℕ × ℕ) →₀ ℚ
  /-- Pair-indexed blocking coordinates `g_{i,k}`. -/
  g : (ℕ × ℕ) →₀ ℚ
  /-- Pair-indexed blocking coordinates `h_{i,k}`. -/
  h : (ℕ × ℕ) →₀ ℚ

namespace DccVec

noncomputable instance : AddCommGroup DccVec where
  add x y :=
    ⟨x.top0 + y.top0, x.top1 + y.top1, x.top2 + y.top2,
     x.u0 + y.u0, x.u1 + y.u1, x.u2 + y.u2,
     x.v + y.v, x.w + y.w, x.g + y.g, x.h + y.h⟩
  zero := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
  neg x :=
    ⟨-x.top0, -x.top1, -x.top2, -x.u0, -x.u1, -x.u2, -x.v, -x.w, -x.g, -x.h⟩
  sub x y :=
    ⟨x.top0 - y.top0, x.top1 - y.top1, x.top2 - y.top2,
     x.u0 - y.u0, x.u1 - y.u1, x.u2 - y.u2,
     x.v - y.v, x.w - y.w, x.g - y.g, x.h - y.h⟩
  nsmul n x :=
    ⟨n • x.top0, n • x.top1, n • x.top2, n • x.u0, n • x.u1, n • x.u2,
     n • x.v, n • x.w, n • x.g, n • x.h⟩
  zsmul z x :=
    ⟨z • x.top0, z • x.top1, z • x.top2, z • x.u0, z • x.u1, z • x.u2,
     z • x.v, z • x.w, z • x.g, z • x.h⟩
  add_assoc x y z := by apply DccVec.ext <;> exact add_assoc _ _ _
  zero_add x := by apply DccVec.ext <;> exact zero_add _
  add_zero x := by apply DccVec.ext <;> exact add_zero _
  nsmul_zero x := by apply DccVec.ext <;> exact zero_smul ℕ _
  nsmul_succ n x := by apply DccVec.ext <;> exact succ_nsmul _ _
  zsmul_zero' x := by apply DccVec.ext <;> exact zero_smul ℤ _
  zsmul_succ' n x := by
    apply DccVec.ext
    · exact Nat.succ_eq_add_one n ▸ succ_nsmul _ _
    · exact Nat.succ_eq_add_one n ▸ succ_nsmul _ _
    · exact Nat.succ_eq_add_one n ▸ succ_nsmul _ _
    · exact Nat.succ_eq_add_one n ▸ succ_nsmul _ _
    · exact Nat.succ_eq_add_one n ▸ succ_nsmul _ _
    · exact Nat.succ_eq_add_one n ▸ succ_nsmul _ _
    · exact Nat.succ_eq_add_one n ▸ succ_nsmul _ _
    · exact Nat.succ_eq_add_one n ▸ succ_nsmul _ _
    · exact Nat.succ_eq_add_one n ▸ succ_nsmul _ _
    · exact Nat.succ_eq_add_one n ▸ succ_nsmul _ _
  zsmul_neg' n x := by
    apply DccVec.ext <;> exact SubNegMonoid.zsmul_neg' n _
  neg_add_cancel x := by apply DccVec.ext <;> exact neg_add_cancel _
  add_comm x y := by apply DccVec.ext <;> exact add_comm _ _
  sub_eq_add_neg x y := by apply DccVec.ext <;> exact sub_eq_add_neg _ _

noncomputable instance : Module ℚ DccVec where
  smul r x :=
    ⟨r * x.top0, r * x.top1, r * x.top2, r * x.u0, r * x.u1, r * x.u2,
     r • x.v, r • x.w, r • x.g, r • x.h⟩
  one_smul x := by apply DccVec.ext <;> first | exact one_mul _ | exact one_smul ℚ _
  mul_smul r s x := by
    apply DccVec.ext <;> first | exact mul_assoc _ _ _ | exact mul_smul r s _
  smul_zero r := by apply DccVec.ext <;> first | exact mul_zero _ | exact smul_zero r
  smul_add r x y := by
    apply DccVec.ext <;> first | exact mul_add _ _ _ | exact smul_add r _ _
  add_smul r s x := by
    apply DccVec.ext <;> first | exact add_mul _ _ _ | exact add_smul r s _
  zero_smul x := by apply DccVec.ext <;> first | exact zero_mul _ | exact zero_smul ℚ _

@[simp] lemma zero_top0 : (0 : DccVec).top0 = 0 := by rfl
@[simp] lemma zero_top1 : (0 : DccVec).top1 = 0 := by rfl
@[simp] lemma zero_top2 : (0 : DccVec).top2 = 0 := by rfl
@[simp] lemma zero_u0 : (0 : DccVec).u0 = 0 := by rfl
@[simp] lemma zero_u1 : (0 : DccVec).u1 = 0 := by rfl
@[simp] lemma zero_u2 : (0 : DccVec).u2 = 0 := by rfl
@[simp] lemma zero_v : (0 : DccVec).v = 0 := by rfl
@[simp] lemma zero_w : (0 : DccVec).w = 0 := by rfl
@[simp] lemma zero_g : (0 : DccVec).g = 0 := by rfl
@[simp] lemma zero_h : (0 : DccVec).h = 0 := by rfl

@[simp] lemma add_top0 (x y : DccVec) : (x + y).top0 = x.top0 + y.top0 := by rfl
@[simp] lemma add_top1 (x y : DccVec) : (x + y).top1 = x.top1 + y.top1 := by rfl
@[simp] lemma add_top2 (x y : DccVec) : (x + y).top2 = x.top2 + y.top2 := by rfl
@[simp] lemma add_u0 (x y : DccVec) : (x + y).u0 = x.u0 + y.u0 := by rfl
@[simp] lemma add_u1 (x y : DccVec) : (x + y).u1 = x.u1 + y.u1 := by rfl
@[simp] lemma add_u2 (x y : DccVec) : (x + y).u2 = x.u2 + y.u2 := by rfl
@[simp] lemma add_v (x y : DccVec) : (x + y).v = x.v + y.v := by rfl
@[simp] lemma add_w (x y : DccVec) : (x + y).w = x.w + y.w := by rfl
@[simp] lemma add_g (x y : DccVec) : (x + y).g = x.g + y.g := by rfl
@[simp] lemma add_h (x y : DccVec) : (x + y).h = x.h + y.h := by rfl

@[simp] lemma neg_top0 (x : DccVec) : (-x).top0 = -x.top0 := by rfl
@[simp] lemma neg_top1 (x : DccVec) : (-x).top1 = -x.top1 := by rfl
@[simp] lemma neg_top2 (x : DccVec) : (-x).top2 = -x.top2 := by rfl
@[simp] lemma neg_u0 (x : DccVec) : (-x).u0 = -x.u0 := by rfl
@[simp] lemma neg_u1 (x : DccVec) : (-x).u1 = -x.u1 := by rfl
@[simp] lemma neg_u2 (x : DccVec) : (-x).u2 = -x.u2 := by rfl
@[simp] lemma neg_v (x : DccVec) : (-x).v = -x.v := by rfl
@[simp] lemma neg_w (x : DccVec) : (-x).w = -x.w := by rfl
@[simp] lemma neg_g (x : DccVec) : (-x).g = -x.g := by rfl
@[simp] lemma neg_h (x : DccVec) : (-x).h = -x.h := by rfl

@[simp] lemma sub_top0 (x y : DccVec) : (x - y).top0 = x.top0 - y.top0 := by rfl
@[simp] lemma sub_top1 (x y : DccVec) : (x - y).top1 = x.top1 - y.top1 := by rfl
@[simp] lemma sub_top2 (x y : DccVec) : (x - y).top2 = x.top2 - y.top2 := by rfl
@[simp] lemma sub_u0 (x y : DccVec) : (x - y).u0 = x.u0 - y.u0 := by rfl
@[simp] lemma sub_u1 (x y : DccVec) : (x - y).u1 = x.u1 - y.u1 := by rfl
@[simp] lemma sub_u2 (x y : DccVec) : (x - y).u2 = x.u2 - y.u2 := by rfl
@[simp] lemma sub_v (x y : DccVec) : (x - y).v = x.v - y.v := by rfl
@[simp] lemma sub_w (x y : DccVec) : (x - y).w = x.w - y.w := by rfl
@[simp] lemma sub_g (x y : DccVec) : (x - y).g = x.g - y.g := by rfl
@[simp] lemma sub_h (x y : DccVec) : (x - y).h = x.h - y.h := by rfl

@[simp] lemma smul_top0 (r : ℚ) (x : DccVec) : (r • x).top0 = r * x.top0 := by rfl
@[simp] lemma smul_top1 (r : ℚ) (x : DccVec) : (r • x).top1 = r * x.top1 := by rfl
@[simp] lemma smul_top2 (r : ℚ) (x : DccVec) : (r • x).top2 = r * x.top2 := by rfl
@[simp] lemma smul_u0 (r : ℚ) (x : DccVec) : (r • x).u0 = r * x.u0 := by rfl
@[simp] lemma smul_u1 (r : ℚ) (x : DccVec) : (r • x).u1 = r * x.u1 := by rfl
@[simp] lemma smul_u2 (r : ℚ) (x : DccVec) : (r • x).u2 = r * x.u2 := by rfl
@[simp] lemma smul_v (r : ℚ) (x : DccVec) : (r • x).v = r • x.v := by rfl
@[simp] lemma smul_w (r : ℚ) (x : DccVec) : (r • x).w = r • x.w := by rfl
@[simp] lemma smul_g (r : ℚ) (x : DccVec) : (r • x).g = r • x.g := by rfl
@[simp] lemma smul_h (r : ℚ) (x : DccVec) : (r • x).h = r • x.h := by rfl

/-- First top basis vector. -/
def topBasis0 : DccVec := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- Second top basis vector. -/
def topBasis1 : DccVec := ⟨0, 1, 0, 0, 0, 0, 0, 0, 0, 0⟩
/-- Third top basis vector. -/
def topBasis2 : DccVec := ⟨0, 0, 1, 0, 0, 0, 0, 0, 0, 0⟩
/-- First bottom basis vector. -/
def uBasis0 : DccVec := ⟨0, 0, 0, 1, 0, 0, 0, 0, 0, 0⟩
/-- Second bottom basis vector. -/
def uBasis1 : DccVec := ⟨0, 0, 0, 0, 1, 0, 0, 0, 0, 0⟩
/-- Third bottom basis vector. -/
def uBasis2 : DccVec := ⟨0, 0, 0, 0, 0, 1, 0, 0, 0, 0⟩

/-- Basis vector `v_k`. -/
noncomputable def vBasis (k : ℕ) : DccVec :=
  ⟨0, 0, 0, 0, 0, 0, Finsupp.single k 1, 0, 0, 0⟩

/-- Basis vector `w_{i,k}`. -/
noncomputable def wBasis (ik : ℕ × ℕ) : DccVec :=
  ⟨0, 0, 0, 0, 0, 0, 0, Finsupp.single ik 1, 0, 0⟩

/-- Basis vector `g_{i,k}`. -/
noncomputable def gBasis (ik : ℕ × ℕ) : DccVec :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, Finsupp.single ik 1, 0⟩

/-- Basis vector `h_{i,k}`. -/
noncomputable def hBasis (ik : ℕ × ℕ) : DccVec :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, Finsupp.single ik 1⟩

@[simp] lemma topBasis0_top0 : topBasis0.top0 = 1 := by rfl
@[simp] lemma topBasis0_top1 : topBasis0.top1 = 0 := by rfl
@[simp] lemma topBasis0_top2 : topBasis0.top2 = 0 := by rfl
@[simp] lemma topBasis0_u0 : topBasis0.u0 = 0 := by rfl
@[simp] lemma topBasis0_u1 : topBasis0.u1 = 0 := by rfl
@[simp] lemma topBasis0_u2 : topBasis0.u2 = 0 := by rfl
@[simp] lemma topBasis0_v : topBasis0.v = 0 := by rfl
@[simp] lemma topBasis0_w : topBasis0.w = 0 := by rfl
@[simp] lemma topBasis0_g : topBasis0.g = 0 := by rfl
@[simp] lemma topBasis0_h : topBasis0.h = 0 := by rfl

@[simp] lemma topBasis1_top0 : topBasis1.top0 = 0 := by rfl
@[simp] lemma topBasis1_top1 : topBasis1.top1 = 1 := by rfl
@[simp] lemma topBasis1_top2 : topBasis1.top2 = 0 := by rfl
@[simp] lemma topBasis1_u0 : topBasis1.u0 = 0 := by rfl
@[simp] lemma topBasis1_u1 : topBasis1.u1 = 0 := by rfl
@[simp] lemma topBasis1_u2 : topBasis1.u2 = 0 := by rfl
@[simp] lemma topBasis1_v : topBasis1.v = 0 := by rfl
@[simp] lemma topBasis1_w : topBasis1.w = 0 := by rfl
@[simp] lemma topBasis1_g : topBasis1.g = 0 := by rfl
@[simp] lemma topBasis1_h : topBasis1.h = 0 := by rfl

@[simp] lemma topBasis2_top0 : topBasis2.top0 = 0 := by rfl
@[simp] lemma topBasis2_top1 : topBasis2.top1 = 0 := by rfl
@[simp] lemma topBasis2_top2 : topBasis2.top2 = 1 := by rfl
@[simp] lemma topBasis2_u0 : topBasis2.u0 = 0 := by rfl
@[simp] lemma topBasis2_u1 : topBasis2.u1 = 0 := by rfl
@[simp] lemma topBasis2_u2 : topBasis2.u2 = 0 := by rfl
@[simp] lemma topBasis2_v : topBasis2.v = 0 := by rfl
@[simp] lemma topBasis2_w : topBasis2.w = 0 := by rfl
@[simp] lemma topBasis2_g : topBasis2.g = 0 := by rfl
@[simp] lemma topBasis2_h : topBasis2.h = 0 := by rfl

@[simp] lemma uBasis0_top0 : uBasis0.top0 = 0 := by rfl
@[simp] lemma uBasis0_top1 : uBasis0.top1 = 0 := by rfl
@[simp] lemma uBasis0_top2 : uBasis0.top2 = 0 := by rfl
@[simp] lemma uBasis0_u0 : uBasis0.u0 = 1 := by rfl
@[simp] lemma uBasis0_u1 : uBasis0.u1 = 0 := by rfl
@[simp] lemma uBasis0_u2 : uBasis0.u2 = 0 := by rfl
@[simp] lemma uBasis0_v : uBasis0.v = 0 := by rfl
@[simp] lemma uBasis0_w : uBasis0.w = 0 := by rfl
@[simp] lemma uBasis0_g : uBasis0.g = 0 := by rfl
@[simp] lemma uBasis0_h : uBasis0.h = 0 := by rfl

@[simp] lemma uBasis1_top0 : uBasis1.top0 = 0 := by rfl
@[simp] lemma uBasis1_top1 : uBasis1.top1 = 0 := by rfl
@[simp] lemma uBasis1_top2 : uBasis1.top2 = 0 := by rfl
@[simp] lemma uBasis1_u0 : uBasis1.u0 = 0 := by rfl
@[simp] lemma uBasis1_u1 : uBasis1.u1 = 1 := by rfl
@[simp] lemma uBasis1_u2 : uBasis1.u2 = 0 := by rfl
@[simp] lemma uBasis1_v : uBasis1.v = 0 := by rfl
@[simp] lemma uBasis1_w : uBasis1.w = 0 := by rfl
@[simp] lemma uBasis1_g : uBasis1.g = 0 := by rfl
@[simp] lemma uBasis1_h : uBasis1.h = 0 := by rfl

@[simp] lemma uBasis2_top0 : uBasis2.top0 = 0 := by rfl
@[simp] lemma uBasis2_top1 : uBasis2.top1 = 0 := by rfl
@[simp] lemma uBasis2_top2 : uBasis2.top2 = 0 := by rfl
@[simp] lemma uBasis2_u0 : uBasis2.u0 = 0 := by rfl
@[simp] lemma uBasis2_u1 : uBasis2.u1 = 0 := by rfl
@[simp] lemma uBasis2_u2 : uBasis2.u2 = 1 := by rfl
@[simp] lemma uBasis2_v : uBasis2.v = 0 := by rfl
@[simp] lemma uBasis2_w : uBasis2.w = 0 := by rfl
@[simp] lemma uBasis2_g : uBasis2.g = 0 := by rfl
@[simp] lemma uBasis2_h : uBasis2.h = 0 := by rfl

@[simp] lemma vBasis_top0 (k : ℕ) : (vBasis k).top0 = 0 := by rfl
@[simp] lemma vBasis_top1 (k : ℕ) : (vBasis k).top1 = 0 := by rfl
@[simp] lemma vBasis_top2 (k : ℕ) : (vBasis k).top2 = 0 := by rfl
@[simp] lemma vBasis_u0 (k : ℕ) : (vBasis k).u0 = 0 := by rfl
@[simp] lemma vBasis_u1 (k : ℕ) : (vBasis k).u1 = 0 := by rfl
@[simp] lemma vBasis_u2 (k : ℕ) : (vBasis k).u2 = 0 := by rfl
@[simp] lemma vBasis_v (k : ℕ) : (vBasis k).v = Finsupp.single k 1 := by rfl
@[simp] lemma vBasis_w (k : ℕ) : (vBasis k).w = 0 := by rfl
@[simp] lemma vBasis_g (k : ℕ) : (vBasis k).g = 0 := by rfl
@[simp] lemma vBasis_h (k : ℕ) : (vBasis k).h = 0 := by rfl

@[simp] lemma wBasis_top0 (ik : ℕ × ℕ) : (wBasis ik).top0 = 0 := by rfl
@[simp] lemma wBasis_top1 (ik : ℕ × ℕ) : (wBasis ik).top1 = 0 := by rfl
@[simp] lemma wBasis_top2 (ik : ℕ × ℕ) : (wBasis ik).top2 = 0 := by rfl
@[simp] lemma wBasis_u0 (ik : ℕ × ℕ) : (wBasis ik).u0 = 0 := by rfl
@[simp] lemma wBasis_u1 (ik : ℕ × ℕ) : (wBasis ik).u1 = 0 := by rfl
@[simp] lemma wBasis_u2 (ik : ℕ × ℕ) : (wBasis ik).u2 = 0 := by rfl
@[simp] lemma wBasis_v (ik : ℕ × ℕ) : (wBasis ik).v = 0 := by rfl
@[simp] lemma wBasis_w (ik : ℕ × ℕ) : (wBasis ik).w = Finsupp.single ik 1 := by rfl
@[simp] lemma wBasis_g (ik : ℕ × ℕ) : (wBasis ik).g = 0 := by rfl
@[simp] lemma wBasis_h (ik : ℕ × ℕ) : (wBasis ik).h = 0 := by rfl

@[simp] lemma gBasis_top0 (ik : ℕ × ℕ) : (gBasis ik).top0 = 0 := by rfl
@[simp] lemma gBasis_top1 (ik : ℕ × ℕ) : (gBasis ik).top1 = 0 := by rfl
@[simp] lemma gBasis_top2 (ik : ℕ × ℕ) : (gBasis ik).top2 = 0 := by rfl
@[simp] lemma gBasis_u0 (ik : ℕ × ℕ) : (gBasis ik).u0 = 0 := by rfl
@[simp] lemma gBasis_u1 (ik : ℕ × ℕ) : (gBasis ik).u1 = 0 := by rfl
@[simp] lemma gBasis_u2 (ik : ℕ × ℕ) : (gBasis ik).u2 = 0 := by rfl
@[simp] lemma gBasis_v (ik : ℕ × ℕ) : (gBasis ik).v = 0 := by rfl
@[simp] lemma gBasis_w (ik : ℕ × ℕ) : (gBasis ik).w = 0 := by rfl
@[simp] lemma gBasis_g (ik : ℕ × ℕ) : (gBasis ik).g = Finsupp.single ik 1 := by rfl
@[simp] lemma gBasis_h (ik : ℕ × ℕ) : (gBasis ik).h = 0 := by rfl

@[simp] lemma hBasis_top0 (ik : ℕ × ℕ) : (hBasis ik).top0 = 0 := by rfl
@[simp] lemma hBasis_top1 (ik : ℕ × ℕ) : (hBasis ik).top1 = 0 := by rfl
@[simp] lemma hBasis_top2 (ik : ℕ × ℕ) : (hBasis ik).top2 = 0 := by rfl
@[simp] lemma hBasis_u0 (ik : ℕ × ℕ) : (hBasis ik).u0 = 0 := by rfl
@[simp] lemma hBasis_u1 (ik : ℕ × ℕ) : (hBasis ik).u1 = 0 := by rfl
@[simp] lemma hBasis_u2 (ik : ℕ × ℕ) : (hBasis ik).u2 = 0 := by rfl
@[simp] lemma hBasis_v (ik : ℕ × ℕ) : (hBasis ik).v = 0 := by rfl
@[simp] lemma hBasis_w (ik : ℕ × ℕ) : (hBasis ik).w = 0 := by rfl
@[simp] lemma hBasis_g (ik : ℕ × ℕ) : (hBasis ik).g = 0 := by rfl
@[simp] lemma hBasis_h (ik : ℕ × ℕ) : (hBasis ik).h = Finsupp.single ik 1 := by rfl

/-- First nilpotent endomorphism generator `opX`. -/
noncomputable def opX : Module.End ℚ DccVec where
  toFun m := ⟨0, 0, 0, m.top0, m.top2, 0, 0, 0, 0, 0⟩
  map_add' _ _ := by apply DccVec.ext <;> simp
  map_smul' _ _ := by apply DccVec.ext <;> simp

/-- Second nilpotent endomorphism generator `opY`. -/
noncomputable def opY : Module.End ℚ DccVec where
  toFun m := ⟨0, 0, 0, m.top1, 0, m.top2, 0, 0, 0, 0⟩
  map_add' _ _ := by apply DccVec.ext <;> simp
  map_smul' _ _ := by apply DccVec.ext <;> simp

@[simp] lemma opX_top0 (m : DccVec) : (opX m).top0 = 0 := by rfl
@[simp] lemma opX_top1 (m : DccVec) : (opX m).top1 = 0 := by rfl
@[simp] lemma opX_top2 (m : DccVec) : (opX m).top2 = 0 := by rfl
@[simp] lemma opX_u0 (m : DccVec) : (opX m).u0 = m.top0 := by rfl
@[simp] lemma opX_u1 (m : DccVec) : (opX m).u1 = m.top2 := by rfl
@[simp] lemma opX_u2 (m : DccVec) : (opX m).u2 = 0 := by rfl
@[simp] lemma opX_v (m : DccVec) : (opX m).v = 0 := by rfl
@[simp] lemma opX_w (m : DccVec) : (opX m).w = 0 := by rfl
@[simp] lemma opX_g (m : DccVec) : (opX m).g = 0 := by rfl
@[simp] lemma opX_h (m : DccVec) : (opX m).h = 0 := by rfl

@[simp] lemma opY_top0 (m : DccVec) : (opY m).top0 = 0 := by rfl
@[simp] lemma opY_top1 (m : DccVec) : (opY m).top1 = 0 := by rfl
@[simp] lemma opY_top2 (m : DccVec) : (opY m).top2 = 0 := by rfl
@[simp] lemma opY_u0 (m : DccVec) : (opY m).u0 = m.top1 := by rfl
@[simp] lemma opY_u1 (m : DccVec) : (opY m).u1 = 0 := by rfl
@[simp] lemma opY_u2 (m : DccVec) : (opY m).u2 = m.top2 := by rfl
@[simp] lemma opY_v (m : DccVec) : (opY m).v = 0 := by rfl
@[simp] lemma opY_w (m : DccVec) : (opY m).w = 0 := by rfl
@[simp] lemma opY_g (m : DccVec) : (opY m).g = 0 := by rfl
@[simp] lemma opY_h (m : DccVec) : (opY m).h = 0 := by rfl

end DccVec

/-! ### Part 2: Parameters and Subring `DccRing` -/

/-- Parameter record specifying an operator in `DccRing`. -/
structure DccParam where
  /-- Diagonal scalar on `top0`, `u0`, `g`, `h`. -/
  d0 : ℚ := 0
  /-- Diagonal scalar on `top1`, `u1`. -/
  d1 : ℚ := 0
  /-- Diagonal scalar on `top2`, `u2`. -/
  d2 : ℚ := 0
  /-- Scalar acting on the `w` coordinates. -/
  lw : ℚ := 0
  /-- Scalar acting on the `v` coordinates. -/
  lv : ℚ := 0
  /-- Map from `top0` to `u0`. -/
  c00 : ℚ := 0
  /-- Map from `top1` to `u0`. -/
  c01 : ℚ := 0
  /-- Map from `top2` to `u0`. -/
  c02 : ℚ := 0
  /-- Map from `top0` to `u1`. -/
  c10 : ℚ := 0
  /-- Map from `top1` to `u1`. -/
  c11 : ℚ := 0
  /-- Map from `top2` to `u1`. -/
  c12 : ℚ := 0
  /-- Map from `top0` to `u2`. -/
  c20 : ℚ := 0
  /-- Map from `top1` to `u2`. -/
  c21 : ℚ := 0
  /-- Map from `top2` to `u2`. -/
  c22 : ℚ := 0
  /-- Linear functional from `v` to `u0`. -/
  qv : ℕ →₀ ℚ := 0
  /-- Linear functional from `w` to `u0`. -/
  qw : (ℕ × ℕ) →₀ ℚ := 0
  /-- Linear functional from `g` to `u0`. -/
  qg : (ℕ × ℕ) →₀ ℚ := 0
  /-- Linear functional from `h` to `u0`. -/
  qh : (ℕ × ℕ) →₀ ℚ := 0
  /-- Map from `v_k` to `u1 + k u2` (`δ_k`). -/
  delta : ℕ →₀ ℚ := 0
  /-- Map from `v_k` to `g_{i,k}` (`α_{i,k}`). -/
  alpha : (ℕ × ℕ) →₀ ℚ := 0
  /-- Map from `w_{i,k}` to `g_{i,k}` (`β_{i,k}`). -/
  beta : (ℕ × ℕ) →₀ ℚ := 0

/-- Linear term sending `v_k` to `∑_{i < k} α_{i,k} g_{i,k}`. -/
noncomputable def vToG (α : (ℕ × ℕ) →₀ ℚ) (v : ℕ →₀ ℚ) : (ℕ × ℕ) →₀ ℚ :=
  α.sum fun ik c ↦ if ik.1 < ik.2 then Finsupp.single ik (c * v ik.2) else 0

/-- Linear term sending `w_{i,k}` to `-β_{i,k} g_{i,k}` (`i < k`). -/
noncomputable def wToG (β : (ℕ × ℕ) →₀ ℚ) (w : (ℕ × ℕ) →₀ ℚ) : (ℕ × ℕ) →₀ ℚ :=
  β.sum fun ik c ↦ if ik.1 < ik.2 then Finsupp.single ik (-(c * w ik)) else 0

/-- Linear term sending `w_{i,k}` to `δ_k h_{i,k}` (`i < k`). -/
noncomputable def wToH (δ : ℕ →₀ ℚ) (w : (ℕ × ℕ) →₀ ℚ) : (ℕ × ℕ) →₀ ℚ :=
  w.sum fun ik r ↦ if ik.1 < ik.2 then Finsupp.single ik (δ ik.2 * r) else 0

@[simp]
lemma vToG_apply (α : (ℕ × ℕ) →₀ ℚ) (v : ℕ →₀ ℚ) (ik : ℕ × ℕ) :
    vToG α v ik = if ik.1 < ik.2 then α ik * v ik.2 else 0 := by
  classical
  rw [vToG, Finsupp.sum_apply]
  trans α.sum (fun p c ↦ if p = ik then (if ik.1 < ik.2 then c * v ik.2 else 0) else 0)
  · refine Finsupp.sum_congr fun p _ ↦ ?_
    by_cases hp1 : p.1 < p.2 <;> by_cases hp2 : p = ik
    · subst hp2; simp [hp1]
    · simp [hp1, hp2, Finsupp.single_eq_of_ne (Ne.symm hp2)]
    · subst hp2; simp [hp1]
    · simp [hp1, hp2]
  · by_cases hmem : ik ∈ α.support
    · rw [Finsupp.sum_eq_single ik (fun _ _ hne ↦ by simp [hne]) (fun _ ↦ by simp)]
      simp
    · have h0 : α ik = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0, zero_mul]
      simp only [ite_self, Finsupp.sum]
      exact Finset.sum_eq_zero fun p hp ↦ by
        have hne : p ≠ ik := fun heq ↦ hmem (heq ▸ hp)
        simp [hne]

@[simp]
lemma wToG_apply (β w : (ℕ × ℕ) →₀ ℚ) (ik : ℕ × ℕ) :
    wToG β w ik = if ik.1 < ik.2 then -(β ik * w ik) else 0 := by
  classical
  rw [wToG, Finsupp.sum_apply]
  trans β.sum (fun p c ↦ if p = ik then (if ik.1 < ik.2 then -(c * w ik) else 0) else 0)
  · refine Finsupp.sum_congr fun p _ ↦ ?_
    by_cases hp1 : p.1 < p.2 <;> by_cases hp2 : p = ik
    · subst hp2; simp [hp1]
    · simp [hp1, hp2, Finsupp.single_eq_of_ne (Ne.symm hp2)]
    · subst hp2; simp [hp1]
    · simp [hp1, hp2]
  · by_cases hmem : ik ∈ β.support
    · rw [Finsupp.sum_eq_single ik (fun _ _ hne ↦ by simp [hne]) (fun _ ↦ by simp)]
      simp
    · have h0 : β ik = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0, zero_mul, neg_zero]
      simp only [ite_self, Finsupp.sum]
      exact Finset.sum_eq_zero fun p hp ↦ by
        have hne : p ≠ ik := fun heq ↦ hmem (heq ▸ hp)
        simp [hne]

@[simp]
lemma wToH_apply (δ : ℕ →₀ ℚ) (w : (ℕ × ℕ) →₀ ℚ) (ik : ℕ × ℕ) :
    wToH δ w ik = if ik.1 < ik.2 then δ ik.2 * w ik else 0 := by
  classical
  rw [wToH, Finsupp.sum_apply]
  trans w.sum (fun p r ↦ if p = ik then (if ik.1 < ik.2 then δ ik.2 * r else 0) else 0)
  · refine Finsupp.sum_congr fun p _ ↦ ?_
    by_cases hp1 : p.1 < p.2 <;> by_cases hp2 : p = ik
    · subst hp2; simp [hp1]
    · simp [hp1, hp2, Finsupp.single_eq_of_ne (Ne.symm hp2)]
    · subst hp2; simp [hp1]
    · simp [hp1, hp2]
  · by_cases hmem : ik ∈ w.support
    · rw [Finsupp.sum_eq_single ik (fun _ _ hne ↦ by simp [hne]) (fun _ ↦ by simp)]
      simp
    · have h0 : w ik = 0 := Finsupp.notMem_support_iff.mp hmem
      rw [h0, mul_zero]
      simp only [ite_self, Finsupp.sum]
      exact Finset.sum_eq_zero fun p hp ↦ by
        have hne : p ≠ ik := fun heq ↦ hmem (heq ▸ hp)
        simp [hne]

@[simp]
lemma vToG_zero (v : ℕ →₀ ℚ) : vToG 0 v = 0 := by
  ext ik; simp

@[simp]
lemma wToG_zero (w : (ℕ × ℕ) →₀ ℚ) : wToG 0 w = 0 := by
  ext ik; simp

@[simp]
lemma wToH_zero (w : (ℕ × ℕ) →₀ ℚ) : wToH 0 w = 0 := by
  ext ik; simp

@[simp]
lemma vToG_zero_right (α : (ℕ × ℕ) →₀ ℚ) : vToG α 0 = 0 := by
  ext ik; simp

@[simp]
lemma wToG_zero_right (β : (ℕ × ℕ) →₀ ℚ) : wToG β 0 = 0 := by
  ext ik; simp

@[simp]
lemma wToH_zero_right (δ : ℕ →₀ ℚ) : wToH δ 0 = 0 := by
  ext ik; simp

private lemma vToG_add_right (α : (ℕ × ℕ) →₀ ℚ) (v₁ v₂ : ℕ →₀ ℚ) :
    vToG α (v₁ + v₂) = vToG α v₁ + vToG α v₂ := by
  ext ik
  simp only [Finsupp.coe_add, Pi.add_apply, vToG_apply]
  split_ifs <;> ring

private lemma vToG_smul_right (α : (ℕ × ℕ) →₀ ℚ) (r : ℚ) (v : ℕ →₀ ℚ) :
    vToG α (r • v) = r • vToG α v := by
  ext ik
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, vToG_apply]
  split_ifs <;> ring

private lemma wToG_add_right (β w₁ w₂ : (ℕ × ℕ) →₀ ℚ) :
    wToG β (w₁ + w₂) = wToG β w₁ + wToG β w₂ := by
  ext ik
  simp only [Finsupp.coe_add, Pi.add_apply, wToG_apply]
  split_ifs <;> ring

private lemma wToG_smul_right (β : (ℕ × ℕ) →₀ ℚ) (r : ℚ) (w : (ℕ × ℕ) →₀ ℚ) :
    wToG β (r • w) = r • wToG β w := by
  ext ik
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, wToG_apply]
  split_ifs <;> ring

private lemma wToH_add_right (δ : ℕ →₀ ℚ) (w₁ w₂ : (ℕ × ℕ) →₀ ℚ) :
    wToH δ (w₁ + w₂) = wToH δ w₁ + wToH δ w₂ := by
  ext ik
  simp only [Finsupp.coe_add, Pi.add_apply, wToH_apply]
  split_ifs <;> ring

private lemma wToH_smul_right (δ : ℕ →₀ ℚ) (r : ℚ) (w : (ℕ × ℕ) →₀ ℚ) :
    wToH δ (r • w) = r • wToH δ w := by
  ext ik
  simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, wToH_apply]
  split_ifs <;> ring

/-- Action of a parameter record `p : DccParam` on `DccVec` as a `ℚ`-linear endomorphism. -/
noncomputable def evalParam (p : DccParam) : Module.End ℚ DccVec where
  toFun m :=
    { top0 := p.d0 * m.top0 + p.d1 * m.top2
      top1 := p.d0 * m.top1 + p.d2 * m.top2
      top2 := p.lw * m.top2
      u0 := p.c00 * m.top0 + p.c01 * m.top1 + p.c02 * m.top2 +
        p.d0 * m.u0 + p.d1 * m.u1 + p.d2 * m.u2 +
        p.qv.sum (fun k c ↦ c * m.v k) +
        p.qw.sum (fun ik c ↦ c * m.w ik) +
        p.qg.sum (fun ik c ↦ c * m.g ik) +
        p.qh.sum (fun ik c ↦ c * m.h ik)
      u1 := p.c10 * m.top0 + p.c11 * m.top1 + p.c12 * m.top2 +
        p.lw * m.u1 +
        p.delta.sum (fun k c ↦ c * m.v k) +
        p.beta.sum (fun ik c ↦ if ik.1 < ik.2 then c * m.w ik else 0)
      u2 := p.c20 * m.top0 + p.c21 * m.top1 + p.c22 * m.top2 +
        p.lw * m.u2 +
        p.delta.sum (fun k c ↦ (k : ℚ) * c * m.v k) +
        p.beta.sum (fun ik c ↦ if ik.1 < ik.2 then (ik.1 : ℚ) * c * m.w ik else 0)
      v := p.lv • m.v
      w := p.lv • m.w
      g := p.lw • m.g + vToG p.alpha m.v + wToG p.beta m.w
      h := p.lw • m.h + wToH p.delta m.w }
  map_add' x y := by
    apply DccVec.ext
    · simp; ring
    · simp; ring
    · simp; ring
    · simp [mul_add]
      ring
    · simp only [DccVec.add_top0, DccVec.add_top1, DccVec.add_top2, DccVec.add_u1, DccVec.add_v,
        DccVec.add_w, Finsupp.coe_add, Pi.add_apply]
      have h1 : (p.delta.sum fun k c ↦ c * (x.v k + y.v k)) =
          (p.delta.sum fun k c ↦ c * x.v k) + (p.delta.sum fun k c ↦ c * y.v k) := by
        rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun k _ ↦ mul_add _ _ _
      have h2 : (p.beta.sum fun ik c ↦ if ik.1 < ik.2 then c * (x.w ik + y.w ik) else 0) =
          (p.beta.sum fun ik c ↦ if ik.1 < ik.2 then c * x.w ik else 0) +
            (p.beta.sum fun ik c ↦ if ik.1 < ik.2 then c * y.w ik else 0) := by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun ik _ ↦ by split_ifs <;> ring
      rw [h1, h2]
      ring
    · simp only [DccVec.add_top0, DccVec.add_top1, DccVec.add_top2, DccVec.add_u2, DccVec.add_v,
        DccVec.add_w, Finsupp.coe_add, Pi.add_apply]
      have h1 : (p.delta.sum fun k c ↦ (k : ℚ) * c * (x.v k + y.v k)) =
          (p.delta.sum fun k c ↦ (k : ℚ) * c * x.v k) +
            (p.delta.sum fun k c ↦ (k : ℚ) * c * y.v k) := by
        rw [← Finsupp.sum_add]; exact Finsupp.sum_congr fun k _ ↦ by ring
      have h2 : (p.beta.sum fun ik c ↦
            if ik.1 < ik.2 then (ik.1 : ℚ) * c * (x.w ik + y.w ik) else 0) =
          (p.beta.sum fun ik c ↦ if ik.1 < ik.2 then (ik.1 : ℚ) * c * x.w ik else 0) +
            (p.beta.sum fun ik c ↦ if ik.1 < ik.2 then (ik.1 : ℚ) * c * y.w ik else 0) := by
        rw [← Finsupp.sum_add]
        exact Finsupp.sum_congr fun ik _ ↦ by split_ifs <;> ring
      rw [h1, h2]
      ring
    · simp [smul_add]
    · simp [smul_add]
    · simp [smul_add, vToG_add_right, wToG_add_right]; abel
    · simp [smul_add, wToH_add_right]; abel
  map_smul' r x := by
    apply DccVec.ext
    · simp; ring
    · simp; ring
    · simp; ring
    · simp only [DccVec.smul_top0, DccVec.smul_top1, DccVec.smul_top2, DccVec.smul_u0,
        DccVec.smul_u1, DccVec.smul_u2, DccVec.smul_v, DccVec.smul_w, DccVec.smul_g,
        DccVec.smul_h, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
      have h1 : (p.qv.sum fun k c ↦ c * (r * x.v k)) = r * (p.qv.sum fun k c ↦ c * x.v k) := by
        rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun k _ ↦ by ring
      have h2 : (p.qw.sum fun ik c ↦ c * (r * x.w ik)) = r * (p.qw.sum fun ik c ↦ c * x.w ik) := by
        rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun ik _ ↦ by ring
      have h3 : (p.qg.sum fun ik c ↦ c * (r * x.g ik)) = r * (p.qg.sum fun ik c ↦ c * x.g ik) := by
        rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun ik _ ↦ by ring
      have h4 : (p.qh.sum fun ik c ↦ c * (r * x.h ik)) = r * (p.qh.sum fun ik c ↦ c * x.h ik) := by
        rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun ik _ ↦ by ring
      rw [h1, h2, h3, h4]
      ring
    · simp only [DccVec.smul_top0, DccVec.smul_top1, DccVec.smul_top2, DccVec.smul_u1,
        DccVec.smul_v, DccVec.smul_w, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      have h1 : (p.delta.sum fun k c ↦ c * (r * x.v k)) =
          r * (p.delta.sum fun k c ↦ c * x.v k) := by
        rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun k _ ↦ by ring
      have h2 : (p.beta.sum fun ik c ↦ if ik.1 < ik.2 then c * (r * x.w ik) else 0) =
          r * (p.beta.sum fun ik c ↦ if ik.1 < ik.2 then c * x.w ik else 0) := by
        rw [Finsupp.mul_sum]
        exact Finsupp.sum_congr fun ik _ ↦ by split_ifs <;> ring
      rw [h1, h2]
      ring
    · simp only [DccVec.smul_top0, DccVec.smul_top1, DccVec.smul_top2, DccVec.smul_u2,
        DccVec.smul_v, DccVec.smul_w, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply]
      have h1 : (p.delta.sum fun k c ↦ (k : ℚ) * c * (r * x.v k)) =
          r * (p.delta.sum fun k c ↦ (k : ℚ) * c * x.v k) := by
        rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun k _ ↦ by ring
      have h2 : (p.beta.sum fun ik c ↦
            if ik.1 < ik.2 then (ik.1 : ℚ) * c * (r * x.w ik) else 0) =
          r * (p.beta.sum fun ik c ↦ if ik.1 < ik.2 then (ik.1 : ℚ) * c * x.w ik else 0) := by
        rw [Finsupp.mul_sum]
        exact Finsupp.sum_congr fun ik _ ↦ by split_ifs <;> ring
      rw [h1, h2]
      ring
    · simp [smul_smul, mul_comm]
    · simp [smul_smul, mul_comm]
    · simp [smul_add, smul_smul, mul_comm, vToG_smul_right, wToG_smul_right]
    · simp [smul_add, smul_smul, mul_comm, wToH_smul_right]

@[simp] lemma evalParam_top0 (p : DccParam) (m : DccVec) :
    (evalParam p m).top0 = p.d0 * m.top0 + p.d1 * m.top2 := by rfl
@[simp] lemma evalParam_top1 (p : DccParam) (m : DccVec) :
    (evalParam p m).top1 = p.d0 * m.top1 + p.d2 * m.top2 := by rfl
@[simp] lemma evalParam_top2 (p : DccParam) (m : DccVec) :
    (evalParam p m).top2 = p.lw * m.top2 := by rfl
@[simp] lemma evalParam_u0 (p : DccParam) (m : DccVec) :
    (evalParam p m).u0 = p.c00 * m.top0 + p.c01 * m.top1 + p.c02 * m.top2 +
      p.d0 * m.u0 + p.d1 * m.u1 + p.d2 * m.u2 +
      p.qv.sum (fun k c ↦ c * m.v k) +
      p.qw.sum (fun ik c ↦ c * m.w ik) +
      p.qg.sum (fun ik c ↦ c * m.g ik) +
      p.qh.sum (fun ik c ↦ c * m.h ik) := by rfl
@[simp] lemma evalParam_u1 (p : DccParam) (m : DccVec) :
    (evalParam p m).u1 = p.c10 * m.top0 + p.c11 * m.top1 + p.c12 * m.top2 +
      p.lw * m.u1 +
      p.delta.sum (fun k c ↦ c * m.v k) +
      p.beta.sum (fun ik c ↦ if ik.1 < ik.2 then c * m.w ik else 0) := by rfl
@[simp] lemma evalParam_u2 (p : DccParam) (m : DccVec) :
    (evalParam p m).u2 = p.c20 * m.top0 + p.c21 * m.top1 + p.c22 * m.top2 +
      p.lw * m.u2 +
      p.delta.sum (fun k c ↦ (k : ℚ) * c * m.v k) +
      p.beta.sum (fun ik c ↦ if ik.1 < ik.2 then (ik.1 : ℚ) * c * m.w ik else 0) := by rfl
@[simp] lemma evalParam_v (p : DccParam) (m : DccVec) :
    (evalParam p m).v = p.lv • m.v := by rfl
@[simp] lemma evalParam_w (p : DccParam) (m : DccVec) :
    (evalParam p m).w = p.lv • m.w := by rfl
@[simp] lemma evalParam_g (p : DccParam) (m : DccVec) :
    (evalParam p m).g = p.lw • m.g + vToG p.alpha m.v + wToG p.beta m.w := by rfl
@[simp] lemma evalParam_h (p : DccParam) (m : DccVec) :
    (evalParam p m).h = p.lw • m.h + wToH p.delta m.w := by rfl

private noncomputable def oneParam : DccParam :=
  { d0 := 1, lw := 1, lv := 1 }

private lemma evalParam_one : evalParam oneParam = 1 := by
  apply LinearMap.ext
  intro m
  apply DccVec.ext <;> simp [oneParam]

private noncomputable def negParam (p : DccParam) : DccParam :=
  { d0 := -p.d0, d1 := -p.d1, d2 := -p.d2, lw := -p.lw, lv := -p.lv
    c00 := -p.c00, c01 := -p.c01, c02 := -p.c02
    c10 := -p.c10, c11 := -p.c11, c12 := -p.c12
    c20 := -p.c20, c21 := -p.c21, c22 := -p.c22
    qv := -p.qv, qw := -p.qw, qg := -p.qg, qh := -p.qh
    delta := -p.delta, alpha := -p.alpha, beta := -p.beta }

private lemma evalParam_neg (p : DccParam) : evalParam (negParam p) = -evalParam p := by
  apply LinearMap.ext
  intro m
  apply DccVec.ext
  · simp [negParam]; ring
  · simp [negParam]; ring
  · simp [negParam]
  · simp only [LinearMap.neg_apply, DccVec.neg_u0, evalParam_u0, negParam]
    rw [Finsupp.sum_neg_index, Finsupp.sum_neg_index, Finsupp.sum_neg_index,
      Finsupp.sum_neg_index]
    · simp only [neg_mul, Finsupp.sum_neg]
      ring
    all_goals (intro _; ring)
  · simp only [LinearMap.neg_apply, DccVec.neg_u1, evalParam_u1, negParam]
    rw [Finsupp.sum_neg_index, Finsupp.sum_neg_index]
    · simp only [neg_mul]
      have h1 : (p.delta.sum fun k c ↦ -(c * m.v k)) = -(p.delta.sum fun k c ↦ c * m.v k) := by
        rw [← Finsupp.sum_neg]
      have h2 : (p.beta.sum fun ik c ↦ if ik.1 < ik.2 then -(c * m.w ik) else 0) =
          -(p.beta.sum fun ik c ↦ if ik.1 < ik.2 then c * m.w ik else 0) := by
        rw [← Finsupp.sum_neg]
        exact Finsupp.sum_congr fun ik _ ↦ by split_ifs <;> ring
      rw [h1, h2]
      ring
    all_goals (intro _; first | (split_ifs <;> ring) | ring)
  · simp only [LinearMap.neg_apply, DccVec.neg_u2, evalParam_u2, negParam]
    rw [Finsupp.sum_neg_index, Finsupp.sum_neg_index]
    · have h1 : (p.delta.sum fun k c ↦ (k : ℚ) * -c * m.v k) =
          -(p.delta.sum fun k c ↦ (k : ℚ) * c * m.v k) := by
        rw [← Finsupp.sum_neg]
        exact Finsupp.sum_congr fun k _ ↦ by ring
      have h2 : (p.beta.sum fun ik c ↦ if ik.1 < ik.2 then (ik.1 : ℚ) * -c * m.w ik else 0) =
          -(p.beta.sum fun ik c ↦ if ik.1 < ik.2 then (ik.1 : ℚ) * c * m.w ik else 0) := by
        rw [← Finsupp.sum_neg]
        exact Finsupp.sum_congr fun ik _ ↦ by split_ifs <;> ring
      rw [h1, h2]
      ring
    all_goals (intro _; first | (split_ifs <;> ring) | ring)
  · ext k; simp [negParam]
  · ext ik; simp [negParam]
  · rw [LinearMap.neg_apply, DccVec.neg_g]
    ext ik
    simp only [evalParam_g, negParam, Finsupp.coe_neg, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, vToG_apply, wToG_apply]
    split_ifs <;> ring
  · rw [LinearMap.neg_apply, DccVec.neg_h]
    ext ik
    simp only [evalParam_h, negParam, Finsupp.coe_neg, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, wToH_apply]
    split_ifs <;> ring

private noncomputable def addParam (p p' : DccParam) : DccParam :=
  { d0 := p.d0 + p'.d0, d1 := p.d1 + p'.d1, d2 := p.d2 + p'.d2
    lw := p.lw + p'.lw, lv := p.lv + p'.lv
    c00 := p.c00 + p'.c00, c01 := p.c01 + p'.c01, c02 := p.c02 + p'.c02
    c10 := p.c10 + p'.c10, c11 := p.c11 + p'.c11, c12 := p.c12 + p'.c12
    c20 := p.c20 + p'.c20, c21 := p.c21 + p'.c21, c22 := p.c22 + p'.c22
    qv := p.qv + p'.qv, qw := p.qw + p'.qw, qg := p.qg + p'.qg, qh := p.qh + p'.qh
    delta := p.delta + p'.delta, alpha := p.alpha + p'.alpha, beta := p.beta + p'.beta }

private lemma evalParam_add (p p' : DccParam) :
    evalParam (addParam p p') = evalParam p + evalParam p' := by
  apply LinearMap.ext
  intro m
  apply DccVec.ext
  · simp [addParam]; ring
  · simp [addParam]; ring
  · simp [addParam]; ring
  · simp only [LinearMap.add_apply, DccVec.add_u0, evalParam_u0, addParam]
    rw [Finsupp.sum_add_index, Finsupp.sum_add_index, Finsupp.sum_add_index,
      Finsupp.sum_add_index]
    · ring
    all_goals (intros; ring)
  · simp only [LinearMap.add_apply, DccVec.add_u1, evalParam_u1, addParam]
    rw [Finsupp.sum_add_index, Finsupp.sum_add_index]
    · ring
    all_goals (intros; first | (split_ifs <;> ring) | ring)
  · simp only [LinearMap.add_apply, DccVec.add_u2, evalParam_u2, addParam]
    rw [Finsupp.sum_add_index, Finsupp.sum_add_index]
    · ring
    all_goals (intros; first | (split_ifs <;> ring) | ring)
  · ext k; simp [addParam, add_smul]
  · ext ik; simp [addParam, add_smul]
  · rw [LinearMap.add_apply, DccVec.add_g]
    ext ik
    simp only [evalParam_g, addParam, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, vToG_apply, wToG_apply]
    split_ifs <;> ring
  · rw [LinearMap.add_apply, DccVec.add_h]
    ext ik
    simp only [evalParam_h, addParam, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, wToH_apply]
    split_ifs <;> ring

private noncomputable def mulParam (p p' : DccParam) : DccParam :=
  { d0 := p.d0 * p'.d0
    d1 := p.d0 * p'.d1 + p.d1 * p'.lw
    d2 := p.d0 * p'.d2 + p.d2 * p'.lw
    lw := p.lw * p'.lw
    lv := p.lv * p'.lv
    c00 := p.c00 * p'.d0 + p.d0 * p'.c00 + p.d1 * p'.c10 + p.d2 * p'.c20
    c01 := p.c01 * p'.d0 + p.d0 * p'.c01 + p.d1 * p'.c11 + p.d2 * p'.c21
    c02 := p.c00 * p'.d1 + p.c01 * p'.d2 + p.c02 * p'.lw +
      p.d0 * p'.c02 + p.d1 * p'.c12 + p.d2 * p'.c22
    c10 := p.c10 * p'.d0 + p.lw * p'.c10
    c11 := p.c11 * p'.d0 + p.lw * p'.c11
    c12 := p.c10 * p'.d1 + p.c11 * p'.d2 + p.c12 * p'.lw + p.lw * p'.c12
    c20 := p.c20 * p'.d0 + p.lw * p'.c20
    c21 := p.c21 * p'.d0 + p.lw * p'.c21
    c22 := p.c20 * p'.d1 + p.c21 * p'.d2 + p.c22 * p'.lw + p.lw * p'.c22
    qg := p.d0 • p'.qg + p'.lw • p.qg
    qh := p.d0 • p'.qh + p'.lw • p.qh
    delta := p.lw • p'.delta + p'.lv • p.delta
    alpha := p.lw • p'.alpha + p'.lv • p.alpha
    beta := p.lw • p'.beta + p'.lv • p.beta
    qv := p.d0 • p'.qv + p.d1 • p'.delta +
      (p'.delta.sum fun k c ↦ Finsupp.single k (p.d2 * (k : ℚ) * c)) +
      (p.qg.sum fun ik c ↦ if ik.1 < ik.2 then Finsupp.single ik.2 (c * p'.alpha ik) else 0) +
      p'.lv • p.qv
    qw := p.d0 • p'.qw +
      (p'.beta.sum fun ik c ↦
        if ik.1 < ik.2 then Finsupp.single ik ((p.d1 + (ik.1 : ℚ) * p.d2) * c) else 0) +
      (p.qg.sum fun ik c ↦ if ik.1 < ik.2 then Finsupp.single ik (-(c * p'.beta ik)) else 0) +
      (p.qh.sum fun ik c ↦ if ik.1 < ik.2 then Finsupp.single ik (c * p'.delta ik.2) else 0) +
      p'.lv • p.qw }

private lemma evalParam_mul (p p' : DccParam) :
    evalParam (mulParam p p') = evalParam p * evalParam p' := by
  apply LinearMap.ext
  intro m
  apply DccVec.ext
  · simp [mul_apply_eq_comp, mulParam]; ring
  · simp [mul_apply_eq_comp, mulParam]; ring
  · simp [mul_apply_eq_comp, mulParam]; ring
  · simp only [mul_apply_eq_comp]
    simp only [evalParam_u0, evalParam_top0, evalParam_top1, evalParam_top2, evalParam_u1,
      evalParam_u2, evalParam_v, evalParam_w, evalParam_g, evalParam_h, mulParam,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hqv : ((p.d0 • p'.qv + p.d1 • p'.delta +
          (p'.delta.sum fun k c ↦ Finsupp.single k (p.d2 * (k : ℚ) * c)) +
          (p.qg.sum fun ik c ↦ if ik.1 < ik.2 then Finsupp.single ik.2 (c * p'.alpha ik) else 0) +
          p'.lv • p.qv).sum fun k c ↦ c * m.v k) =
        p.d0 * (p'.qv.sum fun k c ↦ c * m.v k) +
        p.d1 * (p'.delta.sum fun k c ↦ c * m.v k) +
        p.d2 * (p'.delta.sum fun k c ↦ (k : ℚ) * c * m.v k) +
        (p.qg.sum fun ik c ↦ c * vToG p'.alpha m.v ik) +
        (p.qv.sum fun k c ↦ c * (p'.lv * m.v k)) := by
      rw [Finsupp.sum_add_index, Finsupp.sum_add_index, Finsupp.sum_add_index,
        Finsupp.sum_add_index]
      · rw [Finsupp.sum_smul_index (h := fun k c ↦ c * m.v k),
          Finsupp.sum_smul_index (h := fun k c ↦ c * m.v k),
          Finsupp.sum_smul_index (h := fun k c ↦ c * m.v k),
          Finsupp.sum_sum_index, Finsupp.sum_sum_index]
        · have s2 : (p'.delta.sum fun k c ↦
              (Finsupp.single k (p.d2 * (k : ℚ) * c)).sum fun k_1 c_1 ↦ c_1 * m.v k_1) =
              p.d2 * (p'.delta.sum fun k c ↦ (k : ℚ) * c * m.v k) := by
            rw [Finsupp.mul_sum]
            refine Finsupp.sum_congr fun k _ ↦ ?_
            rw [Finsupp.sum_single_index (by ring)]
            ring
          have s3 : (p.qg.sum fun ik c ↦
              (if ik.1 < ik.2 then Finsupp.single ik.2 (c * p'.alpha ik) else 0).sum
                fun k c_1 ↦ c_1 * m.v k) =
              (p.qg.sum fun ik c ↦ c * vToG p'.alpha m.v ik) := by
            refine Finsupp.sum_congr fun ik _ ↦ ?_
            rw [vToG_apply]
            split_ifs
            · rw [Finsupp.sum_single_index (by ring)]; ring
            · simp
          rw [s2, s3]
          have a1 : (p'.qv.sum fun x x_1 ↦ p.d0 * x_1 * m.v x) =
              p.d0 * (p'.qv.sum fun k c ↦ c * m.v k) := by
            rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun _ _ ↦ by ring
          have a2 : (p'.delta.sum fun x x_1 ↦ p.d1 * x_1 * m.v x) =
              p.d1 * (p'.delta.sum fun k c ↦ c * m.v k) := by
            rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun _ _ ↦ by ring
          have a3 : (p.qv.sum fun x x_1 ↦ p'.lv * x_1 * m.v x) =
              (p.qv.sum fun k c ↦ c * (p'.lv * m.v k)) :=
            Finsupp.sum_congr fun _ _ ↦ by ring
          rw [a1, a2, a3]
        all_goals (intros; ring)
      all_goals (intros; ring)
    have hqw : ((p.d0 • p'.qw +
          (p'.beta.sum fun ik c ↦
            if ik.1 < ik.2 then Finsupp.single ik ((p.d1 + (ik.1 : ℚ) * p.d2) * c) else 0) +
          (p.qg.sum fun ik c ↦ if ik.1 < ik.2 then Finsupp.single ik (-(c * p'.beta ik)) else 0) +
          (p.qh.sum fun ik c ↦ if ik.1 < ik.2 then Finsupp.single ik (c * p'.delta ik.2) else 0) +
          p'.lv • p.qw).sum fun ik c ↦ c * m.w ik) =
        p.d0 * (p'.qw.sum fun ik c ↦ c * m.w ik) +
        p.d1 * (p'.beta.sum fun ik c ↦ if ik.1 < ik.2 then c * m.w ik else 0) +
        p.d2 * (p'.beta.sum fun ik c ↦ if ik.1 < ik.2 then (ik.1 : ℚ) * c * m.w ik else 0) +
        (p.qg.sum fun ik c ↦ c * wToG p'.beta m.w ik) +
        (p.qh.sum fun ik c ↦ c * wToH p'.delta m.w ik) +
        (p.qw.sum fun ik c ↦ c * (p'.lv * m.w ik)) := by
      rw [Finsupp.sum_add_index, Finsupp.sum_add_index, Finsupp.sum_add_index,
        Finsupp.sum_add_index]
      · rw [Finsupp.sum_smul_index (h := fun ik c ↦ c * m.w ik),
          Finsupp.sum_smul_index (h := fun ik c ↦ c * m.w ik),
          Finsupp.sum_sum_index, Finsupp.sum_sum_index, Finsupp.sum_sum_index]
        · have t1 : (p'.beta.sum fun ik c ↦
              (if ik.1 < ik.2 then Finsupp.single ik ((p.d1 + (ik.1 : ℚ) * p.d2) * c) else 0).sum
                fun ik_1 c_1 ↦ c_1 * m.w ik_1) =
              p.d1 * (p'.beta.sum fun ik c ↦ if ik.1 < ik.2 then c * m.w ik else 0) +
              p.d2 * (p'.beta.sum fun ik c ↦
                if ik.1 < ik.2 then (ik.1 : ℚ) * c * m.w ik else 0) := by
            rw [Finsupp.mul_sum, Finsupp.mul_sum, ← Finsupp.sum_add]
            refine Finsupp.sum_congr fun ik _ ↦ ?_
            split_ifs
            · rw [Finsupp.sum_single_index (by ring)]; ring
            · simp
          have t2 : (p.qg.sum fun ik c ↦
              (if ik.1 < ik.2 then Finsupp.single ik (-(c * p'.beta ik)) else 0).sum
                fun ik_1 c_1 ↦ c_1 * m.w ik_1) =
              (p.qg.sum fun ik c ↦ c * wToG p'.beta m.w ik) := by
            refine Finsupp.sum_congr fun ik _ ↦ ?_
            rw [wToG_apply]
            split_ifs
            · rw [Finsupp.sum_single_index (by ring)]; ring
            · simp
          have t3 : (p.qh.sum fun ik c ↦
              (if ik.1 < ik.2 then Finsupp.single ik (c * p'.delta ik.2) else 0).sum
                fun ik_1 c_1 ↦ c_1 * m.w ik_1) =
              (p.qh.sum fun ik c ↦ c * wToH p'.delta m.w ik) := by
            refine Finsupp.sum_congr fun ik _ ↦ ?_
            rw [wToH_apply]
            split_ifs
            · rw [Finsupp.sum_single_index (by ring)]; ring
            · simp
          rw [t1, t2, t3]
          have a1 : (p'.qw.sum fun x x_1 ↦ p.d0 * x_1 * m.w x) =
              p.d0 * (p'.qw.sum fun ik c ↦ c * m.w ik) := by
            rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun _ _ ↦ by ring
          have a2 : (p.qw.sum fun x x_1 ↦ p'.lv * x_1 * m.w x) =
              (p.qw.sum fun ik c ↦ c * (p'.lv * m.w ik)) :=
            Finsupp.sum_congr fun _ _ ↦ by ring
          rw [a1, a2]
          ring
        all_goals (intros; ring)
      all_goals (intros; ring)
    have hqg : ((p.d0 • p'.qg + p'.lw • p.qg).sum fun ik c ↦ c * m.g ik) =
        p.d0 * (p'.qg.sum fun ik c ↦ c * m.g ik) +
        (p.qg.sum fun ik c ↦ c * (p'.lw * m.g ik)) := by
      rw [Finsupp.sum_add_index]
      · rw [Finsupp.sum_smul_index (h := fun ik c ↦ c * m.g ik),
          Finsupp.sum_smul_index (h := fun ik c ↦ c * m.g ik)]
        · congr 1
          · rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun _ _ ↦ by ring
          · exact Finsupp.sum_congr fun _ _ ↦ by ring
        all_goals (intros; ring)
      all_goals (intros; ring)
    have hqh : ((p.d0 • p'.qh + p'.lw • p.qh).sum fun ik c ↦ c * m.h ik) =
        p.d0 * (p'.qh.sum fun ik c ↦ c * m.h ik) +
        (p.qh.sum fun ik c ↦ c * (p'.lw * m.h ik)) := by
      rw [Finsupp.sum_add_index]
      · rw [Finsupp.sum_smul_index (h := fun ik c ↦ c * m.h ik),
          Finsupp.sum_smul_index (h := fun ik c ↦ c * m.h ik)]
        · congr 1
          · rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun _ _ ↦ by ring
          · exact Finsupp.sum_congr fun _ _ ↦ by ring
        all_goals (intros; ring)
      all_goals (intros; ring)
    have hsum_qg : (p.qg.sum fun ik c ↦ c * (p'.lw * m.g ik + vToG p'.alpha m.v ik +
          wToG p'.beta m.w ik)) =
        (p.qg.sum fun ik c ↦ c * (p'.lw * m.g ik)) +
        (p.qg.sum fun ik c ↦ c * vToG p'.alpha m.v ik) +
        (p.qg.sum fun ik c ↦ c * wToG p'.beta m.w ik) := by
      rw [← Finsupp.sum_add, ← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ ↦ by ring
    have hsum_qh : (p.qh.sum fun ik c ↦ c * (p'.lw * m.h ik + wToH p'.delta m.w ik)) =
        (p.qh.sum fun ik c ↦ c * (p'.lw * m.h ik)) +
        (p.qh.sum fun ik c ↦ c * wToH p'.delta m.w ik) := by
      rw [← Finsupp.sum_add]
      exact Finsupp.sum_congr fun _ _ ↦ by ring
    rw [hqv, hqw, hqg, hqh, hsum_qg, hsum_qh]
    ring
  · simp only [mul_apply_eq_comp]
    simp only [evalParam_u1, evalParam_top0, evalParam_top1, evalParam_top2, evalParam_v,
      evalParam_w, mulParam, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hd : ((p.lw • p'.delta + p'.lv • p.delta).sum fun k c ↦ c * m.v k) =
        p.lw * (p'.delta.sum fun k c ↦ c * m.v k) +
        (p.delta.sum fun k c ↦ c * (p'.lv * m.v k)) := by
      rw [Finsupp.sum_add_index]
      · rw [Finsupp.sum_smul_index (h := fun k c ↦ c * m.v k),
          Finsupp.sum_smul_index (h := fun k c ↦ c * m.v k)]
        · congr 1
          · rw [Finsupp.mul_sum]; exact Finsupp.sum_congr fun _ _ ↦ by ring
          · exact Finsupp.sum_congr fun _ _ ↦ by ring
        all_goals (intros; ring)
      all_goals (intros; ring)
    have hb : ((p.lw • p'.beta + p'.lv • p.beta).sum fun ik c ↦
          if ik.1 < ik.2 then c * m.w ik else 0) =
        p.lw * (p'.beta.sum fun ik c ↦ if ik.1 < ik.2 then c * m.w ik else 0) +
        (p.beta.sum fun ik c ↦ if ik.1 < ik.2 then c * (p'.lv * m.w ik) else 0) := by
      rw [Finsupp.sum_add_index]
      · rw [Finsupp.sum_smul_index (h := fun ik c ↦ if ik.1 < ik.2 then c * m.w ik else 0),
          Finsupp.sum_smul_index (h := fun ik c ↦ if ik.1 < ik.2 then c * m.w ik else 0),
          Finsupp.mul_sum]
        · congr 1
          · exact Finsupp.sum_congr fun _ _ ↦ by split_ifs <;> ring
          · exact Finsupp.sum_congr fun _ _ ↦ by split_ifs <;> ring
        all_goals (intros; split_ifs <;> ring)
      all_goals (intros; split_ifs <;> ring)
    rw [hd, hb]
    ring
  · simp only [mul_apply_eq_comp]
    simp only [evalParam_u2, evalParam_top0, evalParam_top1, evalParam_top2, evalParam_v,
      evalParam_w, mulParam, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hd : ((p.lw • p'.delta + p'.lv • p.delta).sum fun k c ↦ (k : ℚ) * c * m.v k) =
        p.lw * (p'.delta.sum fun k c ↦ (k : ℚ) * c * m.v k) +
        (p.delta.sum fun k c ↦ (k : ℚ) * c * (p'.lv * m.v k)) := by
      rw [Finsupp.sum_add_index]
      · rw [Finsupp.sum_smul_index (h := fun (k : ℕ) (c : ℚ) ↦ (k : ℚ) * c * m.v k),
          Finsupp.sum_smul_index (h := fun (k : ℕ) (c : ℚ) ↦ (k : ℚ) * c * m.v k),
          Finsupp.mul_sum]
        · congr 1
          · exact Finsupp.sum_congr fun _ _ ↦ by ring
          · exact Finsupp.sum_congr fun _ _ ↦ by ring
        all_goals (intros; ring)
      all_goals (intros; ring)
    have hb : ((p.lw • p'.beta + p'.lv • p.beta).sum fun ik c ↦
          if ik.1 < ik.2 then (ik.1 : ℚ) * c * m.w ik else 0) =
        p.lw * (p'.beta.sum fun ik c ↦ if ik.1 < ik.2 then (ik.1 : ℚ) * c * m.w ik else 0) +
        (p.beta.sum fun ik c ↦ if ik.1 < ik.2 then (ik.1 : ℚ) * c * (p'.lv * m.w ik) else 0) := by
      rw [Finsupp.sum_add_index]
      · rw [Finsupp.sum_smul_index
            (h := fun (ik : ℕ × ℕ) (c : ℚ) ↦ if ik.1 < ik.2 then (ik.1 : ℚ) * c * m.w ik else 0),
          Finsupp.sum_smul_index
            (h := fun (ik : ℕ × ℕ) (c : ℚ) ↦ if ik.1 < ik.2 then (ik.1 : ℚ) * c * m.w ik else 0),
          Finsupp.mul_sum]
        · congr 1
          · exact Finsupp.sum_congr fun _ _ ↦ by split_ifs <;> ring
          · exact Finsupp.sum_congr fun _ _ ↦ by split_ifs <;> ring
        all_goals (intros; split_ifs <;> ring)
      all_goals (intros; split_ifs <;> ring)
    rw [hd, hb]
    ring
  · ext k; simp [mul_apply_eq_comp, mulParam, mul_assoc]
  · ext ik; simp [mul_apply_eq_comp, mulParam, mul_assoc]
  · rw [mul_apply_eq_comp]
    ext ik
    simp only [evalParam_g, evalParam_v, evalParam_w, mulParam, Finsupp.coe_add, Finsupp.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, vToG_apply, wToG_apply]
    split_ifs <;> ring
  · rw [mul_apply_eq_comp]
    ext ik
    simp only [evalParam_h, evalParam_w, mulParam, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, wToH_apply]
    split_ifs <;> ring

/-- Unital subring of `Module.End ℚ DccVec` consisting of all operators `evalParam p`. -/
noncomputable def dccSubring : Subring (Module.End ℚ DccVec) where
  carrier := {T | ∃ p : DccParam, T = evalParam p}
  mul_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨p', rfl⟩
    exact ⟨mulParam p p', (evalParam_mul p p').symm⟩
  one_mem' := ⟨oneParam, evalParam_one.symm⟩
  add_mem' := by
    rintro _ _ ⟨p, rfl⟩ ⟨p', rfl⟩
    exact ⟨addParam p p', (evalParam_add p p').symm⟩
  zero_mem' := ⟨{}, by apply LinearMap.ext; intro m; apply DccVec.ext <;> simp [evalParam]⟩
  neg_mem' := by
    rintro _ ⟨p, rfl⟩
    exact ⟨negParam p, (evalParam_neg p).symm⟩

/-- The ring `DccRing` acting on `DccVec`. -/
def DccRing : Type := ↥dccSubring

noncomputable instance : Ring DccRing :=
  inferInstanceAs (Ring ↥dccSubring)

noncomputable instance : SMul DccRing DccVec :=
  inferInstanceAs (SMul ↥dccSubring DccVec)

noncomputable instance : Module DccRing DccVec :=
  inferInstanceAs (Module ↥dccSubring DccVec)

/-- Canonical element of `DccRing` represented by `p : DccParam`. -/
noncomputable def rOf (p : DccParam) : DccRing :=
  (⟨evalParam p, p, rfl⟩ : ↥dccSubring)

@[simp]
lemma rOf_smul (p : DccParam) (m : DccVec) : rOf p • m = evalParam p m := by
  change (⟨evalParam p, p, rfl⟩ : ↥dccSubring) • m = evalParam p m
  rw [Subring.smul_def]
  rfl

lemma dccRing_eq_rOf (s : DccRing) : ∃ p : DccParam, s = rOf p := by
  rcases s with ⟨_, p, rfl⟩
  exact ⟨p, rfl⟩

end Papers.arxiv_2109_14043
