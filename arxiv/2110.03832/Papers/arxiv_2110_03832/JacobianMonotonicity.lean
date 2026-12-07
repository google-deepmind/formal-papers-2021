module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Priyadarshan N. Patil, Rydell Walthall,
   Stephen D. Boyles, "Budget-constrained rail electrification modeling using symmetric traffic
   assignment -- a North American case study", arXiv:2110.03832,
   https://arxiv.org/abs/2110.03832, DOI: https://doi.org/10.1061/(ASCE)IS.1943-555X.0000682.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2110_03832.NetworkModel

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Jacobian Symmetry, Positive Semidefiniteness, and Monotonicity

Formalizes the partitioned pairwise-interacting link cost system, the symmetry of the
Jacobian matrix for parallel diesel-electric link pairs via the chain rule (Section 5), the
positive semidefiniteness of the cost Jacobian, and
the monotonicity / strict monotonicity of the BPR-based rail link performance functions
(Section 2.3, and Section 4.2).

## Main declarations

- `PairwiseLinkSystem`, `fullCost`, `dieselElectricSystem`,
  `dieselElectricWithSeparableSystem`: partitioned arc set `A = A₁ ⊔ A₂ ⊔ A₃` with bijection
  `A₁ ≃ A₂` and specializations to parallel diesel-electric link pairs (with or without
  additional separable links `S`).
- `hasDerivAt_dieselCost_electric`, `hasDerivAt_electricCost_diesel`: cross-partial
  derivatives `∂c_D/∂x_E = (c')'(x_D + x_E) = ∂c_E/∂x_D` via the chain rule.
- `dieselElectricJacobian`, `dieselElectricJacobian_isSymm`: symmetry of the full cost
  Jacobian matrix.
- `twoByTwoSymmetricBlock`, `twoByTwoSymmetricBlock_posSemidef`,
  `dieselElectricJacobian_posSemidef`: positive semidefiniteness of the `2 × 2` pair
  blocks and the full network Jacobian.
- `hasDerivAt_bprDelayNat`, `bprDelayNat_monotoneOn`, `bprDelayNat_strictMonoOn`,
  `dieselElectric_operator_monotone`, `dieselElectric_operator_strictMono`,
  `tap_vi_solution_unique`: derivative, monotonicity, strict monotonicity, and variational
  inequality uniqueness properties of the rail link cost operator.

## Source correspondence

`Revised_manuscript_v1.tex` (`arXiv:2110.03832v2`), Sections 2.3, 4.2, and 5.

## Formalization Notes

See `README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2110_03832

/-- Partitioned link cost system `A = A₁ ⊔ A₂ ⊔ A₃` with a bijection `A₁ ≃ A₂` between
counterpart pairs and separable costs on `A₃` (Section 5). -/
structure PairwiseLinkSystem (I A₁ A₂ A₃ : Type*) where
  /-- Decomposition of the link set `I` into coupled sets `A₁, A₂` and separable set `A₃`. -/
  partition : I ≃ (A₁ ⊕ A₂) ⊕ A₃
  /-- Bijection `j(i)` pairing each link `i ∈ A₁` with its counterpart `j ∈ A₂`. -/
  pairEquiv : A₁ ≃ A₂
  /-- Cost `c_i(x_i, x_{j(i)})` for `i ∈ A₁` (own flow first, counterpart flow second). -/
  cost₁ : A₁ → ℝ → ℝ → ℝ
  /-- Cost `c_j(x_j, x_{i(j)})` for `j ∈ A₂` (own flow first, counterpart flow second). -/
  cost₂ : A₂ → ℝ → ℝ → ℝ
  /-- Separable cost `c_k(x_k)` for `k ∈ A₃`. -/
  cost₃ : A₃ → ℝ → ℝ

/-- Vector of link generalized costs `C(x) ∈ ℝ^I` induced by a `PairwiseLinkSystem`. -/
def fullCost {I A₁ A₂ A₃ : Type*} (sys : PairwiseLinkSystem I A₁ A₂ A₃)
    (x : I → ℝ) (a : I) : ℝ :=
  match sys.partition a with
  | .inl (.inl i) =>
      sys.cost₁ i (x a) (x (sys.partition.symm (.inl (.inr (sys.pairEquiv i)))))
  | .inl (.inr j) =>
      sys.cost₂ j (x a) (x (sys.partition.symm (.inl (.inl (sys.pairEquiv.symm j)))))
  | .inr k =>
      sys.cost₃ k (x a)

@[simp]
theorem fullCost_inl_inl {I A₁ A₂ A₃ : Type*} (sys : PairwiseLinkSystem I A₁ A₂ A₃)
    (x : I → ℝ) (i : A₁) :
    fullCost sys x (sys.partition.symm (.inl (.inl i))) =
      sys.cost₁ i (x (sys.partition.symm (.inl (.inl i))))
        (x (sys.partition.symm (.inl (.inr (sys.pairEquiv i))))) := by
  simp [fullCost, sys.partition.apply_symm_apply]

@[simp]
theorem fullCost_inl_inr {I A₁ A₂ A₃ : Type*} (sys : PairwiseLinkSystem I A₁ A₂ A₃)
    (x : I → ℝ) (j : A₂) :
    fullCost sys x (sys.partition.symm (.inl (.inr j))) =
      sys.cost₂ j (x (sys.partition.symm (.inl (.inr j))))
        (x (sys.partition.symm (.inl (.inl (sys.pairEquiv.symm j))))) := by
  simp [fullCost, sys.partition.apply_symm_apply]

@[simp]
theorem fullCost_inr {I A₁ A₂ A₃ : Type*} (sys : PairwiseLinkSystem I A₁ A₂ A₃)
    (x : I → ℝ) (k : A₃) :
    fullCost sys x (sys.partition.symm (.inr k)) =
      sys.cost₃ k (x (sys.partition.symm (.inr k))) := by
  simp [fullCost, sys.partition.apply_symm_apply]

/-- Equivalence splitting `SplitLink A = A × SublinkMode` into `(A ⊕ A) ⊕ Empty`. -/
def splitLinkPartitionEquiv (A : Type*) : SplitLink A ≃ (A ⊕ A) ⊕ Empty where
  toFun
    | (i, .diesel) => .inl (.inl i)
    | (i, .electric) => .inl (.inr i)
  invFun
    | .inl (.inl i) => (i, .diesel)
    | .inl (.inr i) => (i, .electric)
    | .inr e => Empty.elim e
  left_inv := by
    rintro ⟨i, _ | _⟩ <;> rfl
  right_inv := by
    rintro ((i | i) | e)
    · rfl
    · rfl
    · cases e

/-- Specialization of `PairwiseLinkSystem` to parallel diesel-electric sub-links
`(i, .diesel)` and `(i, .electric)` with shared congestion cost `c'_i(x_D + x_E)` and
separate fuel/resistance costs `c''_{Di}(x_D)` and `c''_{Ei}(x_E)`. -/
def dieselElectricSystem {A : Type*}
    (cShared cDiesel cElec : A → ℝ → ℝ) :
    PairwiseLinkSystem (SplitLink A) A A Empty where
  partition := splitLinkPartitionEquiv A
  pairEquiv := Equiv.refl A
  cost₁ i xD xE := dieselSublinkCost (cShared i) (cDiesel i) xD xE
  cost₂ i xE xD := electricSublinkCost (cShared i) (cElec i) xE xD
  cost₃ k := Empty.elim k

@[simp]
theorem dieselElectricSystem_pairEquiv {A : Type*}
    (cShared cDiesel cElec : A → ℝ → ℝ) :
    (dieselElectricSystem cShared cDiesel cElec).pairEquiv = Equiv.refl A := by rfl

@[simp]
theorem dieselElectricSystem_cost₁ {A : Type*}
    (cShared cDiesel cElec : A → ℝ → ℝ) (i : A) (xD xE : ℝ) :
    (dieselElectricSystem cShared cDiesel cElec).cost₁ i xD xE =
      dieselSublinkCost (cShared i) (cDiesel i) xD xE := by rfl

@[simp]
theorem dieselElectricSystem_cost₂ {A : Type*}
    (cShared cDiesel cElec : A → ℝ → ℝ) (i : A) (xE xD : ℝ) :
    (dieselElectricSystem cShared cDiesel cElec).cost₂ i xE xD =
      electricSublinkCost (cShared i) (cElec i) xE xD := by rfl

theorem fullCost_dieselElectricSystem_diesel {A : Type*}
    (cShared cDiesel cElec : A → ℝ → ℝ) (x : SplitLink A → ℝ) (i : A) :
    fullCost (dieselElectricSystem cShared cDiesel cElec) x (dieselLink i) =
      dieselSublinkCost (cShared i) (cDiesel i)
        (x (dieselLink i)) (x (electricLink i)) := by
  simp [fullCost, dieselElectricSystem, splitLinkPartitionEquiv]

theorem fullCost_dieselElectricSystem_electric {A : Type*}
    (cShared cDiesel cElec : A → ℝ → ℝ) (x : SplitLink A → ℝ) (i : A) :
    fullCost (dieselElectricSystem cShared cDiesel cElec) x (electricLink i) =
      electricSublinkCost (cShared i) (cElec i)
        (x (electricLink i)) (x (dieselLink i)) := by
  simp [fullCost, dieselElectricSystem, splitLinkPartitionEquiv]

/-- Equivalence splitting `SplitLink A ⊕ S` into `(A ⊕ A) ⊕ S`, modeling parallel
diesel-electric link pairs together with separable links `S` (e.g., mode-switching links). -/
def splitLinkSeparablePartitionEquiv (A S : Type*) : SplitLink A ⊕ S ≃ (A ⊕ A) ⊕ S where
  toFun
    | .inl (i, .diesel) => .inl (.inl i)
    | .inl (i, .electric) => .inl (.inr i)
    | .inr k => .inr k
  invFun
    | .inl (.inl i) => .inl (i, .diesel)
    | .inl (.inr i) => .inl (i, .electric)
    | .inr k => .inr k
  left_inv := by
    rintro (⟨i, _ | _⟩ | k) <;> rfl
  right_inv := by
    rintro ((i | i) | k) <;> rfl

/-- Generalization of `dieselElectricSystem` supporting arbitrary separable links `k : S`
in `A₃` (e.g., yard mode-switching links) alongside coupled parallel diesel-electric pairs. -/
def dieselElectricWithSeparableSystem {A S : Type*}
    (cShared cDiesel cElec : A → ℝ → ℝ) (cSep : S → ℝ → ℝ) :
    PairwiseLinkSystem (SplitLink A ⊕ S) A A S where
  partition := splitLinkSeparablePartitionEquiv A S
  pairEquiv := Equiv.refl A
  cost₁ i xD xE := dieselSublinkCost (cShared i) (cDiesel i) xD xE
  cost₂ i xE xD := electricSublinkCost (cShared i) (cElec i) xE xD
  cost₃ k xk := cSep k xk

@[simp]
theorem dieselElectricWithSeparableSystem_pairEquiv {A S : Type*}
    (cShared cDiesel cElec : A → ℝ → ℝ) (cSep : S → ℝ → ℝ) :
    (dieselElectricWithSeparableSystem cShared cDiesel cElec cSep).pairEquiv =
      Equiv.refl A := by rfl

@[simp]
theorem dieselElectricWithSeparableSystem_cost₁ {A S : Type*}
    (cShared cDiesel cElec : A → ℝ → ℝ) (cSep : S → ℝ → ℝ) (i : A) (xD xE : ℝ) :
    (dieselElectricWithSeparableSystem cShared cDiesel cElec cSep).cost₁ i xD xE =
      dieselSublinkCost (cShared i) (cDiesel i) xD xE := by rfl

@[simp]
theorem dieselElectricWithSeparableSystem_cost₂ {A S : Type*}
    (cShared cDiesel cElec : A → ℝ → ℝ) (cSep : S → ℝ → ℝ) (i : A) (xE xD : ℝ) :
    (dieselElectricWithSeparableSystem cShared cDiesel cElec cSep).cost₂ i xE xD =
      electricSublinkCost (cShared i) (cElec i) xE xD := by rfl

@[simp]
theorem dieselElectricWithSeparableSystem_cost₃ {A S : Type*}
    (cShared cDiesel cElec : A → ℝ → ℝ) (cSep : S → ℝ → ℝ) (k : S) (xk : ℝ) :
    (dieselElectricWithSeparableSystem cShared cDiesel cElec cSep).cost₃ k xk =
      cSep k xk := by rfl

theorem fullCost_dieselElectricWithSeparableSystem_diesel {A S : Type*}
    (cShared cDiesel cElec : A → ℝ → ℝ) (cSep : S → ℝ → ℝ)
    (x : SplitLink A ⊕ S → ℝ) (i : A) :
    fullCost (dieselElectricWithSeparableSystem cShared cDiesel cElec cSep)
        x (.inl (dieselLink i)) =
      dieselSublinkCost (cShared i) (cDiesel i)
        (x (.inl (dieselLink i))) (x (.inl (electricLink i))) := by
  simp [fullCost, dieselElectricWithSeparableSystem, splitLinkSeparablePartitionEquiv]

theorem fullCost_dieselElectricWithSeparableSystem_electric {A S : Type*}
    (cShared cDiesel cElec : A → ℝ → ℝ) (cSep : S → ℝ → ℝ)
    (x : SplitLink A ⊕ S → ℝ) (i : A) :
    fullCost (dieselElectricWithSeparableSystem cShared cDiesel cElec cSep)
        x (.inl (electricLink i)) =
      electricSublinkCost (cShared i) (cElec i)
        (x (.inl (electricLink i))) (x (.inl (dieselLink i))) := by
  simp [fullCost, dieselElectricWithSeparableSystem, splitLinkSeparablePartitionEquiv]

theorem fullCost_dieselElectricWithSeparableSystem_sep {A S : Type*}
    (cShared cDiesel cElec : A → ℝ → ℝ) (cSep : S → ℝ → ℝ)
    (x : SplitLink A ⊕ S → ℝ) (k : S) :
    fullCost (dieselElectricWithSeparableSystem cShared cDiesel cElec cSep) x (.inr k) =
      cSep k (x (.inr k)) := by
  simp [fullCost, dieselElectricWithSeparableSystem, splitLinkSeparablePartitionEquiv]

/-- Cross-partial derivative of the diesel sub-link cost with respect to electric flow
equals `(c'_i)'(x_{Di} + x_{Ei})` by the chain rule. -/
theorem hasDerivAt_dieselCost_electric {cShared cDiesel : ℝ → ℝ}
    {xD xE dc : ℝ} (hc : HasDerivAt cShared dc (xD + xE)) :
    HasDerivAt (fun t ↦ dieselSublinkCost cShared cDiesel xD t) dc xE := by
  have hsum : HasDerivAt (fun t ↦ xD + t) 1 xE := (hasDerivAt_id' xE).const_add xD
  have hcomp : HasDerivAt (fun t ↦ cShared (xD + t)) dc xE := by
    simpa only [Function.comp_def, mul_one] using hc.comp xE hsum
  have hfn : (fun t ↦ dieselSublinkCost cShared cDiesel xD t) =
      fun t ↦ cShared (xD + t) + cDiesel xD :=
    funext fun t ↦ dieselSublinkCost_def cShared cDiesel xD t
  rw [hfn]
  exact hcomp.add_const (cDiesel xD)

/-- Cross-partial derivative of the electric sub-link cost with respect to diesel flow
equals `(c'_i)'(x_{Di} + x_{Ei})` by the chain rule. -/
theorem hasDerivAt_electricCost_diesel {cShared cElec : ℝ → ℝ}
    {xD xE dc : ℝ} (hc : HasDerivAt cShared dc (xD + xE)) :
    HasDerivAt (fun t ↦ electricSublinkCost cShared cElec xE t) dc xD := by
  have hsum : HasDerivAt (fun t ↦ t + xE) 1 xD := (hasDerivAt_id' xD).add_const xE
  have hcomp : HasDerivAt (fun t ↦ cShared (t + xE)) dc xD := by
    simpa only [Function.comp_def, mul_one] using hc.comp xD hsum
  have hfn : (fun t ↦ electricSublinkCost cShared cElec xE t) =
      fun t ↦ cShared (t + xE) + cElec xE :=
    funext fun t ↦ electricSublinkCost_def cShared cElec xE t
  rw [hfn]
  exact hcomp.add_const (cElec xE)

/-- Diagonal partial derivative of the diesel sub-link cost with respect to diesel flow
equals `(c'_i)'(x_{Di} + x_{Ei}) + (c''_{Di})'(x_{Di})`. -/
theorem hasDerivAt_dieselCost_diesel {cShared cDiesel : ℝ → ℝ}
    {xD xE dc dd : ℝ} (hc : HasDerivAt cShared dc (xD + xE))
    (hd : HasDerivAt cDiesel dd xD) :
    HasDerivAt (fun t ↦ dieselSublinkCost cShared cDiesel t xE) (dc + dd) xD := by
  have hsum : HasDerivAt (fun t ↦ t + xE) 1 xD := (hasDerivAt_id' xD).add_const xE
  have hcomp : HasDerivAt (fun t ↦ cShared (t + xE)) dc xD := by
    simpa only [Function.comp_def, mul_one] using hc.comp xD hsum
  have hfn : (fun t ↦ dieselSublinkCost cShared cDiesel t xE) =
      fun t ↦ cShared (t + xE) + cDiesel t :=
    funext fun t ↦ dieselSublinkCost_def cShared cDiesel t xE
  rw [hfn]
  exact hcomp.add hd

/-- Diagonal partial derivative of the electric sub-link cost with respect to electric flow
equals `(c'_i)'(x_{Di} + x_{Ei}) + (c''_{Ei})'(x_{Ei})`. -/
theorem hasDerivAt_electricCost_electric {cShared cElec : ℝ → ℝ}
    {xD xE dc de : ℝ} (hc : HasDerivAt cShared dc (xD + xE))
    (he : HasDerivAt cElec de xE) :
    HasDerivAt (fun t ↦ electricSublinkCost cShared cElec t xD) (dc + de) xE := by
  have hsum : HasDerivAt (fun t ↦ xD + t) 1 xE := (hasDerivAt_id' xE).const_add xD
  have hcomp : HasDerivAt (fun t ↦ cShared (xD + t)) dc xE := by
    simpa only [Function.comp_def, mul_one] using hc.comp xE hsum
  have hfn : (fun t ↦ electricSublinkCost cShared cElec t xD) =
      fun t ↦ cShared (xD + t) + cElec t :=
    funext fun t ↦ electricSublinkCost_def cShared cElec t xD
  rw [hfn]
  exact hcomp.add he

/-- Off-pair partial derivatives vanish: changing flow on any sub-link of physical link
`j ≠ i` leaves the cost on both sub-links of physical link `i` constant. -/
theorem hasDerivAt_cost_offPair_eq_zero {A : Type*} [DecidableEq A]
    (cShared cDiesel cElec : A → ℝ → ℝ) (x : SplitLink A → ℝ)
    (a b : SplitLink A) (hne : a.1 ≠ b.1) :
    HasDerivAt
      (fun t ↦ fullCost (dieselElectricSystem cShared cDiesel cElec)
        (Function.update x a t) b)
      0 (x a) := by
  obtain ⟨i, ma⟩ := a
  obtain ⟨j, mb⟩ := b
  dsimp only at hne
  cases mb
  · have hconst : (fun t ↦ fullCost (dieselElectricSystem cShared cDiesel cElec)
        (Function.update x (i, ma) t) (j, .diesel)) =
        fun _ ↦ dieselSublinkCost (cShared j) (cDiesel j)
          (x (dieselLink j)) (x (electricLink j)) := by
      ext t
      rw [← dieselLink_def j, fullCost_dieselElectricSystem_diesel]
      simp [Function.update, hne.symm]
    rw [hconst]
    exact hasDerivAt_const _ _
  · have hconst : (fun t ↦ fullCost (dieselElectricSystem cShared cDiesel cElec)
        (Function.update x (i, ma) t) (j, .electric)) =
        fun _ ↦ electricSublinkCost (cShared j) (cElec j)
          (x (electricLink j)) (x (dieselLink j)) := by
      ext t
      rw [← electricLink_def j, fullCost_dieselElectricSystem_electric]
      simp [Function.update, hne.symm]
    rw [hconst]
    exact hasDerivAt_const _ _

/-- Jacobian matrix `J(x)_{a, b} = ∂c_b(x)/∂x_a` of the parallel diesel-electric link
cost mapping. -/
def dieselElectricJacobian {A : Type*} [DecidableEq A]
    (dcShared dcDiesel dcElec : A → ℝ → ℝ) (x : SplitLink A → ℝ) :
    Matrix (SplitLink A) (SplitLink A) ℝ :=
  Matrix.of fun a b ↦
    if a.1 = b.1 then
      let α := dcShared a.1 (physicalLinkFlow x a.1)
      match a.2, b.2 with
      | .diesel, .diesel => α + dcDiesel a.1 (x (dieselLink a.1))
      | .diesel, .electric => α
      | .electric, .diesel => α
      | .electric, .electric => α + dcElec a.1 (x (electricLink a.1))
    else
      0

/-- Symmetry of the Jacobian matrix `J(x)ᵀ = J(x)` for parallel diesel-electric link
interactions. -/
theorem dieselElectricJacobian_isSymm {A : Type*} [DecidableEq A]
    (dcShared dcDiesel dcElec : A → ℝ → ℝ) (x : SplitLink A → ℝ) :
    (dieselElectricJacobian dcShared dcDiesel dcElec x).IsSymm := by
  ext ⟨i, mi⟩ ⟨j, mj⟩
  simp only [Matrix.transpose_apply, dieselElectricJacobian, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij
    cases mi <;> cases mj <;> simp
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

/-- A `2 × 2` symmetric pair block `[[α + β, α], [α, α + γ]]` arising from a parallel
diesel-electric link pair. -/
def twoByTwoSymmetricBlock (α β γ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => α + β
    | 0, 1 => α
    | 1, 0 => α
    | _, _ => α + γ

/-- Every `2 × 2` block `[[α + β, α], [α, α + γ]]` with `α, β, γ ≥ 0` is symmetric and
positive semidefinite, with quadratic form `α (v₀ + v₁)² + β v₀² + γ v₁² ≥ 0`. -/
theorem twoByTwoSymmetricBlock_posSemidef {α β γ : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    (twoByTwoSymmetricBlock α β γ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [twoByTwoSymmetricBlock]
  · intro v
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      twoByTwoSymmetricBlock, Matrix.of_apply, Fin.val_zero, Fin.val_one]
    have hquad :
        v 0 * ((α + β) * v 0 + α * v 1) + v 1 * (α * v 0 + (α + γ) * v 1) =
          α * (v 0 + v 1) ^ 2 + β * v 0 ^ 2 + γ * v 1 ^ 2 := by
      ring
    rw [hquad]
    have h1 : 0 ≤ α * (v 0 + v 1) ^ 2 := mul_nonneg hα (sq_nonneg _)
    have h2 : 0 ≤ β * v 0 ^ 2 := mul_nonneg hβ (sq_nonneg _)
    have h3 : 0 ≤ γ * v 1 ^ 2 := mul_nonneg hγ (sq_nonneg _)
    linarith

/-- Positive semidefiniteness of the full parallel diesel-electric cost Jacobian whenever
the marginal congestion and fuel/resistance costs are non-negative. -/
theorem dieselElectricJacobian_posSemidef {A : Type*} [Finite A] [DecidableEq A]
    (dcShared dcDiesel dcElec : A → ℝ → ℝ) (x : SplitLink A → ℝ)
    (hShared : ∀ i : A, 0 ≤ dcShared i (physicalLinkFlow x i))
    (hDiesel : ∀ i : A, 0 ≤ dcDiesel i (x (dieselLink i)))
    (hElec : ∀ i : A, 0 ≤ dcElec i (x (electricLink i))) :
    (dieselElectricJacobian dcShared dcDiesel dcElec x).PosSemidef := by
  have := Fintype.ofFinite A
  have huniv : (Finset.univ : Finset SublinkMode) = {.diesel, .electric} := rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial]
    exact (dieselElectricJacobian_isSymm dcShared dcDiesel dcElec x).apply a b
  · intro v
    simp only [star_trivial, dotProduct, Matrix.mulVec]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hinner : ∀ m : SublinkMode,
        ∑ b : SplitLink A,
          dieselElectricJacobian dcShared dcDiesel dcElec x (i, m) b * v b =
        match m with
        | .diesel =>
            (dcShared i (physicalLinkFlow x i) + dcDiesel i (x (dieselLink i))) *
                v (dieselLink i) +
              dcShared i (physicalLinkFlow x i) * v (electricLink i)
        | .electric =>
            dcShared i (physicalLinkFlow x i) * v (dieselLink i) +
              (dcShared i (physicalLinkFlow x i) + dcElec i (x (electricLink i))) *
                v (electricLink i) := by
      intro m
      rw [Fintype.sum_prod_type, Finset.sum_eq_single i]
      · rw [huniv, Finset.sum_pair (by decide)]
        cases m <;>
          simp [dieselElectricJacobian, dieselLink_def, electricLink_def]
      · intro j _ hji
        have hij : i ≠ j := Ne.symm hji
        simp [dieselElectricJacobian, hij]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    have hpair : ∑ m : SublinkMode,
        v (i, m) * ∑ b : SplitLink A,
          dieselElectricJacobian dcShared dcDiesel dcElec x (i, m) b * v b =
        dcShared i (physicalLinkFlow x i) * (v (dieselLink i) + v (electricLink i)) ^ 2 +
          dcDiesel i (x (dieselLink i)) * v (dieselLink i) ^ 2 +
          dcElec i (x (electricLink i)) * v (electricLink i) ^ 2 := by
      rw [huniv, Finset.sum_pair (by decide), hinner .diesel, hinner .electric]
      simp only [dieselLink_def, electricLink_def]
      ring
    rw [hpair]
    have h1 : 0 ≤ dcShared i (physicalLinkFlow x i) *
        (v (dieselLink i) + v (electricLink i)) ^ 2 :=
      mul_nonneg (hShared i) (sq_nonneg _)
    have h2 : 0 ≤ dcDiesel i (x (dieselLink i)) * v (dieselLink i) ^ 2 :=
      mul_nonneg (hDiesel i) (sq_nonneg _)
    have h3 : 0 ≤ dcElec i (x (electricLink i)) * v (electricLink i) ^ 2 :=
      mul_nonneg (hElec i) (sq_nonneg _)
    linarith

/-- Derivative of the polynomial-exponent BPR rail link delay function
`t_i(x) = t_i^0 (1 + (x / u_i)^β)` for `β ≥ 1`. -/
theorem hasDerivAt_bprDelayNat (t₀ u : ℝ) (β : ℕ) (x : ℝ) :
    HasDerivAt (bprDelayNat t₀ u β)
      (t₀ * ((β : ℝ) * (x / u) ^ (β - 1) * u⁻¹)) x := by
  have hdiv : HasDerivAt (fun s ↦ s / u) u⁻¹ x := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id x).mul_const u⁻¹
  have hpow : HasDerivAt (fun s ↦ (s / u) ^ β) ((β : ℝ) * (x / u) ^ (β - 1) * u⁻¹) x :=
    hdiv.pow β
  have hone : HasDerivAt (fun s ↦ 1 + (s / u) ^ β)
      ((β : ℝ) * (x / u) ^ (β - 1) * u⁻¹) x := by
    simpa using hpow.const_add 1
  have hfn : bprDelayNat t₀ u β = fun s ↦ t₀ * (1 + (s / u) ^ β) :=
    funext fun s ↦ bprDelayNat_def t₀ u β s
  rw [hfn]
  exact hone.const_mul t₀

/-- Non-negativity of the BPR delay derivative on `[0, ∞)` when `0 ≤ t₀`, `0 < u`. -/
theorem bprDelayNat_deriv_nonneg {t₀ u x : ℝ} {β : ℕ}
    (ht₀ : 0 ≤ t₀) (hu : 0 < u) (hx : 0 ≤ x) :
    0 ≤ t₀ * ((β : ℝ) * (x / u) ^ (β - 1) * u⁻¹) := by
  refine mul_nonneg ht₀ (mul_nonneg (mul_nonneg (Nat.cast_nonneg β) ?_) (inv_nonneg.mpr hu.le))
  exact pow_nonneg (div_nonneg hx hu.le) _

/-- Strict positivity of the BPR delay derivative on `(0, ∞)` when `0 < t₀`, `0 < u`, `1 ≤ β`. -/
theorem bprDelayNat_deriv_pos {t₀ u x : ℝ} {β : ℕ}
    (ht₀ : 0 < t₀) (hu : 0 < u) (hβ : 1 ≤ β) (hx : 0 < x) :
    0 < t₀ * ((β : ℝ) * (x / u) ^ (β - 1) * u⁻¹) := by
  have hβpos : (0 : ℝ) < β := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hβ)
  refine mul_pos ht₀ (mul_pos (mul_pos hβpos ?_) (inv_pos.mpr hu))
  exact pow_pos (div_pos hx hu) _

/-- Monotonicity of the BPR rail link delay function on `[0, ∞)`. -/
theorem bprDelayNat_monotoneOn {t₀ u : ℝ} {β : ℕ} (ht₀ : 0 ≤ t₀) (hu : 0 < u) :
    MonotoneOn (bprDelayNat t₀ u β) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [bprDelayNat_def]
  refine mul_le_mul_of_nonneg_left ?_ ht₀
  gcongr
  exact div_nonneg hx hu.le

/-- Strict monotonicity of the BPR rail link delay function on `[0, ∞)` when `0 < t₀`, `0 < u`,
and `1 ≤ β`. -/
theorem bprDelayNat_strictMonoOn {t₀ u : ℝ} {β : ℕ}
    (ht₀ : 0 < t₀) (hu : 0 < u) (hβ : 1 ≤ β) :
    StrictMonoOn (bprDelayNat t₀ u β) (Set.Ici 0) := by
  intro x hx y hy hxy
  simp only [bprDelayNat_def]
  refine mul_lt_mul_of_pos_left ?_ ht₀
  have hdiv : x / u < y / u := div_lt_div_of_pos_right hxy hu
  have hnonneg : 0 ≤ x / u := div_nonneg hx hu.le
  have hpow : (x / u) ^ β < (y / u) ^ β := pow_lt_pow_left₀ hdiv hnonneg (by omega)
  linarith

/-- Pairwise monotonicity of a single diesel-electric link pair on `[0, ∞)²` whenever
`cShared`, `cDiesel`, and `cElec` are monotone on `[0, ∞)`. -/
theorem dieselElectric_pair_monotone {cShared cDiesel cElec : ℝ → ℝ}
    (hShared : MonotoneOn cShared (Set.Ici 0))
    (hDiesel : MonotoneOn cDiesel (Set.Ici 0))
    (hElec : MonotoneOn cElec (Set.Ici 0))
    {xD xE yD yE : ℝ} (hxD : 0 ≤ xD) (hxE : 0 ≤ xE) (hyD : 0 ≤ yD) (hyE : 0 ≤ yE) :
    0 ≤ (dieselSublinkCost cShared cDiesel xD xE - dieselSublinkCost cShared cDiesel yD yE) *
          (xD - yD) +
        (electricSublinkCost cShared cElec xE xD - electricSublinkCost cShared cElec yE yD) *
          (xE - yE) := by
  have hid :
      (dieselSublinkCost cShared cDiesel xD xE - dieselSublinkCost cShared cDiesel yD yE) *
          (xD - yD) +
        (electricSublinkCost cShared cElec xE xD - electricSublinkCost cShared cElec yE yD) *
          (xE - yE) =
      (cShared (xD + xE) - cShared (yD + yE)) * ((xD + xE) - (yD + yE)) +
        (cDiesel xD - cDiesel yD) * (xD - yD) +
        (cElec xE - cElec yE) * (xE - yE) := by
    simp only [dieselSublinkCost_def, electricSublinkCost_def]
    ring
  rw [hid]
  have h1 : 0 ≤ (cShared (xD + xE) - cShared (yD + yE)) * ((xD + xE) - (yD + yE)) := by
    rcases le_total (xD + xE) (yD + yE) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hShared (add_nonneg hxD hxE) (add_nonneg hyD hyE) hle))
        (sub_nonpos.mpr hle)
    · exact mul_nonneg
        (sub_nonneg.mpr (hShared (add_nonneg hyD hyE) (add_nonneg hxD hxE) hle))
        (sub_nonneg.mpr hle)
  have h2 : 0 ≤ (cDiesel xD - cDiesel yD) * (xD - yD) := by
    rcases le_total xD yD with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hDiesel hxD hyD hle)) (sub_nonpos.mpr hle)
    · exact mul_nonneg
        (sub_nonneg.mpr (hDiesel hyD hxD hle)) (sub_nonneg.mpr hle)
  have h3 : 0 ≤ (cElec xE - cElec yE) * (xE - yE) := by
    rcases le_total xE yE with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hElec hxE hyE hle)) (sub_nonpos.mpr hle)
    · exact mul_nonneg
        (sub_nonneg.mpr (hElec hyE hxE hle)) (sub_nonneg.mpr hle)
  linarith

/-- Full operator monotonicity `⟨C(x) - C(y), x - y⟩ ≥ 0` on non-negative network flows
`x, y ≥ 0`. -/
theorem dieselElectric_operator_monotone {A : Type*} [Fintype A]
    (cShared cDiesel cElec : A → ℝ → ℝ)
    (hShared : ∀ i, MonotoneOn (cShared i) (Set.Ici 0))
    (hDiesel : ∀ i, MonotoneOn (cDiesel i) (Set.Ici 0))
    (hElec : ∀ i, MonotoneOn (cElec i) (Set.Ici 0))
    {x y : SplitLink A → ℝ} (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a) :
    0 ≤ ∑ a : SplitLink A,
      (fullCost (dieselElectricSystem cShared cDiesel cElec) x a -
        fullCost (dieselElectricSystem cShared cDiesel cElec) y a) * (x a - y a) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have huniv : (Finset.univ : Finset SublinkMode) = {.diesel, .electric} := rfl
  rw [huniv, Finset.sum_pair (by decide)]
  rw [← dieselLink_def i, ← electricLink_def i,
    fullCost_dieselElectricSystem_diesel, fullCost_dieselElectricSystem_diesel,
    fullCost_dieselElectricSystem_electric, fullCost_dieselElectricSystem_electric]
  exact dieselElectric_pair_monotone (hShared i) (hDiesel i) (hElec i)
    (hx (dieselLink i)) (hx (electricLink i)) (hy (dieselLink i)) (hy (electricLink i))

/-- Strict monotonicity of a single diesel-electric link pair on `[0, ∞)²` when `cShared` is
monotone and `cDiesel`, `cElec` are strictly monotone on `[0, ∞)`. -/
theorem dieselElectric_pair_strictMono {cShared cDiesel cElec : ℝ → ℝ}
    (hShared : MonotoneOn cShared (Set.Ici 0))
    (hDiesel : StrictMonoOn cDiesel (Set.Ici 0))
    (hElec : StrictMonoOn cElec (Set.Ici 0))
    {xD xE yD yE : ℝ} (hxD : 0 ≤ xD) (hxE : 0 ≤ xE) (hyD : 0 ≤ yD) (hyE : 0 ≤ yE)
    (hne : xD ≠ yD ∨ xE ≠ yE) :
    0 < (dieselSublinkCost cShared cDiesel xD xE - dieselSublinkCost cShared cDiesel yD yE) *
          (xD - yD) +
        (electricSublinkCost cShared cElec xE xD - electricSublinkCost cShared cElec yE yD) *
          (xE - yE) := by
  have hid :
      (dieselSublinkCost cShared cDiesel xD xE - dieselSublinkCost cShared cDiesel yD yE) *
          (xD - yD) +
        (electricSublinkCost cShared cElec xE xD - electricSublinkCost cShared cElec yE yD) *
          (xE - yE) =
      (cShared (xD + xE) - cShared (yD + yE)) * ((xD + xE) - (yD + yE)) +
        (cDiesel xD - cDiesel yD) * (xD - yD) +
        (cElec xE - cElec yE) * (xE - yE) := by
    simp only [dieselSublinkCost_def, electricSublinkCost_def]
    ring
  rw [hid]
  have h1 : 0 ≤ (cShared (xD + xE) - cShared (yD + yE)) * ((xD + xE) - (yD + yE)) := by
    rcases le_total (xD + xE) (yD + yE) with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hShared (add_nonneg hxD hxE) (add_nonneg hyD hyE) hle))
        (sub_nonpos.mpr hle)
    · exact mul_nonneg
        (sub_nonneg.mpr (hShared (add_nonneg hyD hyE) (add_nonneg hxD hxE) hle))
        (sub_nonneg.mpr hle)
  have h2 : 0 ≤ (cDiesel xD - cDiesel yD) * (xD - yD) := by
    rcases le_total xD yD with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hDiesel.monotoneOn hxD hyD hle)) (sub_nonpos.mpr hle)
    · exact mul_nonneg
        (sub_nonneg.mpr (hDiesel.monotoneOn hyD hxD hle)) (sub_nonneg.mpr hle)
  have h3 : 0 ≤ (cElec xE - cElec yE) * (xE - yE) := by
    rcases le_total xE yE with hle | hle
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hElec.monotoneOn hxE hyE hle)) (sub_nonpos.mpr hle)
    · exact mul_nonneg
        (sub_nonneg.mpr (hElec.monotoneOn hyE hxE hle)) (sub_nonneg.mpr hle)
  rcases hne with hneD | hneE
  · have h2pos : 0 < (cDiesel xD - cDiesel yD) * (xD - yD) := by
      rcases lt_or_gt_of_ne hneD with hlt | hgt
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hDiesel hxD hyD hlt)) (sub_neg.mpr hlt)
      · exact mul_pos (sub_pos.mpr (hDiesel hyD hxD hgt)) (sub_pos.mpr hgt)
    linarith
  · have h3pos : 0 < (cElec xE - cElec yE) * (xE - yE) := by
      rcases lt_or_gt_of_ne hneE with hlt | hgt
      · exact mul_pos_of_neg_of_neg (sub_neg.mpr (hElec hxE hyE hlt)) (sub_neg.mpr hlt)
      · exact mul_pos (sub_pos.mpr (hElec hyE hxE hgt)) (sub_pos.mpr hgt)
    linarith

/-- Full strict operator monotonicity `⟨C(x) - C(y), x - y⟩ > 0` for distinct non-negative
network flows `x ≠ y`. -/
theorem dieselElectric_operator_strictMono {A : Type*} [Fintype A]
    (cShared cDiesel cElec : A → ℝ → ℝ)
    (hShared : ∀ i, MonotoneOn (cShared i) (Set.Ici 0))
    (hDiesel : ∀ i, StrictMonoOn (cDiesel i) (Set.Ici 0))
    (hElec : ∀ i, StrictMonoOn (cElec i) (Set.Ici 0))
    {x y : SplitLink A → ℝ} (hx : ∀ a, 0 ≤ x a) (hy : ∀ a, 0 ≤ y a) (hne : x ≠ y) :
    0 < ∑ a : SplitLink A,
      (fullCost (dieselElectricSystem cShared cDiesel cElec) x a -
        fullCost (dieselElectricSystem cShared cDiesel cElec) y a) * (x a - y a) := by
  have huniv : (Finset.univ : Finset SublinkMode) = {.diesel, .electric} := rfl
  have hterm_nonneg : ∀ i : A,
      0 ≤ ∑ m : SublinkMode,
        (fullCost (dieselElectricSystem cShared cDiesel cElec) x (i, m) -
          fullCost (dieselElectricSystem cShared cDiesel cElec) y (i, m)) *
          (x (i, m) - y (i, m)) := by
    intro i
    rw [huniv, Finset.sum_pair (by decide), ← dieselLink_def i, ← electricLink_def i,
      fullCost_dieselElectricSystem_diesel, fullCost_dieselElectricSystem_diesel,
      fullCost_dieselElectricSystem_electric, fullCost_dieselElectricSystem_electric]
    exact dieselElectric_pair_monotone (hShared i)
      (fun u hu v hv huv ↦ (hDiesel i).monotoneOn hu hv huv)
      (fun u hu v hv huv ↦ (hElec i).monotoneOn hu hv huv)
      (hx (dieselLink i)) (hx (electricLink i)) (hy (dieselLink i)) (hy (electricLink i))
  obtain ⟨⟨i₀, m₀⟩, hm₀⟩ := Function.ne_iff.mp hne
  rw [Fintype.sum_prod_type]
  refine Finset.sum_pos' (fun i _ ↦ hterm_nonneg i) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  rw [huniv, Finset.sum_pair (by decide), ← dieselLink_def i₀, ← electricLink_def i₀,
    fullCost_dieselElectricSystem_diesel, fullCost_dieselElectricSystem_diesel,
    fullCost_dieselElectricSystem_electric, fullCost_dieselElectricSystem_electric]
  refine dieselElectric_pair_strictMono (hShared i₀) (hDiesel i₀) (hElec i₀)
    (hx (dieselLink i₀)) (hx (electricLink i₀)) (hy (dieselLink i₀)) (hy (electricLink i₀)) ?_
  cases m₀
  · exact Or.inl (by simpa [dieselLink_def] using hm₀)
  · exact Or.inr (by simpa [electricLink_def] using hm₀)

/-- Uniqueness of static traffic assignment equilibrium flows: if the link cost operator `C`
is strictly monotone on the feasible set `Ω`, then at most one flow vector `x ∈ Ω` satisfies
the Wardrop variational inequality `⟨C(x), z - x⟩ ≥ 0` for all `z ∈ Ω`. -/
theorem tap_vi_solution_unique {I : Type*} [Fintype I]
    (C : (I → ℝ) → (I → ℝ)) (Ω : Set (I → ℝ))
    (hStrict : ∀ x ∈ Ω, ∀ y ∈ Ω, x ≠ y → 0 < ∑ a : I, (C x a - C y a) * (x a - y a))
    {x y : I → ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hvi_x : ∀ z ∈ Ω, 0 ≤ ∑ a : I, C x a * (z a - x a))
    (hvi_y : ∀ z ∈ Ω, 0 ≤ ∑ a : I, C y a * (z a - y a)) :
    x = y := by
  by_contra hne
  have hpos := hStrict x hx y hy hne
  have hx_le := hvi_x y hy
  have hy_le := hvi_y x hx
  have hsum :
      (∑ a : I, (C x a - C y a) * (x a - y a)) +
        (∑ a : I, C x a * (y a - x a)) +
        (∑ a : I, C y a * (x a - y a)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    ring
  linarith

end Papers.arxiv_2110_03832
