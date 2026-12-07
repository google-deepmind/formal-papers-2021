module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Hou, Yunhe Sheng, "Reynolds $n$-Lie
   algebras and NS-$n$-Lie algebras", arXiv:2108.04407 (v2), https://arxiv.org/abs/2108.04407,
   DOI: https://doi.org/10.1080/00927872.2022.2113403. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.FilippovAlgebra.DeterminantThreeLie
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Finiteness.Basic
public import Papers.arxiv_2108_04407.TraceConstructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Determinant Constructions of Reynolds Three-Lie Algebras

Formalization of Section 4.2 (`main.tex`, lines 1061–1171) of
Shuai Hou and Yunhe Sheng, *Reynolds $n$-Lie algebras and NS-$n$-Lie algebras*,
`arXiv:2108.04407v2`, under standard Lean axioms.

From a Reynolds operator `R` on a commutative associative `K`-algebra `A`, we analyze the three
classical determinant constructions of `3`-Lie (ternary Filippov) algebras on `A`:

1. **Trace–derivation `3`-Lie algebras** (`FilippovAlgebra.TraceDerivationThreeLie`): `R` lifts to
   a binary Reynolds operator on the Witt-type Lie algebra `FilippovAlgebra.DerivationLieAlgebra`
   whenever `D ∘ R = R ∘ D`, and lifts further to the trace-extended `3`-Lie algebra
   `det[f; D; id]` if and only if `R` annihilates every determinant `det[f(u); D(R u); R u]`.
2. **Determinant Reynolds identity**: for any `3 × 3` matrix with columns `x, y, z : Fin 3 → A`,
   `det [R x, R y, R z]` equals `R (det [R x, R y, z] + c.p.) - 2 • R (det [R x, R y, R z])`, so
   the scaled operator `(2 : K) • R` satisfies the single-subtraction determinant identity.
3. **Wronskian and Jacobian `3`-Lie algebras** (`FilippovAlgebra.WronskianThreeLie` and
   `NambuJacobian`): when commuting derivations commute with `R`, `(2 : K) • R` is unconditionally
   a `3`-Lie Reynolds operator, whereas `R` itself is a `3`-Lie Reynolds operator if and only if
   `R` annihilates the bracket of `R`-images.

## Main declarations
- `Papers.arxiv_2108_04407.IsAssocReynolds`,
  `Papers.arxiv_2108_04407.isAssocReynolds_iff_turbulence`,
  `Papers.arxiv_2108_04407.IsAssocReynolds.mul_three_eq`
- `Papers.arxiv_2108_04407.derivationLieLinearMap`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_derivationLieAlgebra`,
  `Papers.arxiv_2108_04407.traceDerivationLinearMap`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_traceDerivation_iff`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_traceDerivationThreeLie_iff`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_traceDerivationThreeLie_of_det_eq_zero`
- `Papers.arxiv_2108_04407.det_map_reynolds_eq`,
  `Papers.arxiv_2108_04407.det_map_two_smul_reynolds_eq`,
  `Papers.arxiv_2108_04407.threeRowDetBracket_comp_reynolds_eq`,
  `Papers.arxiv_2108_04407.lemma47_printed_counterexample`
- `Papers.arxiv_2108_04407.wronskianLinearMap`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_two_smul_wronskianThreeLie`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_wronskianThreeLie_iff`
- `Papers.arxiv_2108_04407.jacobianLinearMap`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_two_smul_jacobianThreeLie`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_jacobianThreeLie_iff`
- `Papers.arxiv_2108_04407.TruncPoly3`, `Papers.arxiv_2108_04407.TruncBivar`,
  `Papers.arxiv_2108_04407.TruncTrivar`,
  `Papers.arxiv_2108_04407.prop46_printed_necessity_counterexample`,
  `Papers.arxiv_2108_04407.prop49_printed_counterexample`,
  `Papers.arxiv_2108_04407.prop411_printed_counterexample`,
  `Papers.arxiv_2108_04407.exists_nonScalar_wronskian_reynolds`,
  `Papers.arxiv_2108_04407.exists_nonScalar_jacobian_reynolds`

## Source correspondence
- Associative Reynolds identity (``, `main.tex` L336–340 & L1063–1066):
  `IsAssocReynolds`, `isAssocReynolds_iff_turbulence`, `isAssocReynolds_id`,
  `isAssocReynolds_zero`.
- Lemma 4.5 & Proposition 4.6 (``, ``,
  ``, `main.tex` L1067–1100): connected to
  `FilippovAlgebra.DerivationLieAlgebra` and `FilippovAlgebra.TraceDerivationThreeLie`;
  `isReynoldsOperator_derivationLieAlgebra`, `isReynoldsOperator_traceDerivation_iff`,
  `isReynoldsOperator_traceDerivationThreeLie_iff`,
  `isReynoldsOperator_traceDerivationThreeLie_of_det_eq_zero`,
  `isReynoldsOperator_traceDerivationThreeLie_iff_det_of_injective`,
  `prop46_printed_necessity_counterexample`.
- Lemma 4.7 (``, `main.tex` L1110–1125): `IsAssocReynolds.mul_three_eq`,
  `det_map_reynolds_eq`, `det_map_two_smul_reynolds_eq`, `threeRowDetBracket_comp_reynolds_eq`,
  `lemma47_printed_counterexample`.
- Lemma 4.8 & Proposition 4.9 (``, ``,
  ``, `main.tex` L1126–1151): connected to `FilippovAlgebra.WronskianThreeLie`;
  `isReynoldsOperator_two_smul_wronskianThreeLie`, `isReynoldsOperator_wronskianThreeLie_iff`,
  `prop49_printed_counterexample`, `exists_nonScalar_wronskian_reynolds`.
- Lemma 4.10 & Proposition 4.11 (``, ``,
  `main.tex` L1155–1170): connected to `NambuJacobian`;
  `isReynoldsOperator_two_smul_jacobianThreeLie`, `isReynoldsOperator_jacobianThreeLie_iff`,
  `prop411_printed_counterexample`, `exists_nonScalar_jacobian_reynolds`.

## Formalization Notes
- Proposition 4.6 (``, `main.tex` L1077–1100, `arXiv:2108.04407v2`):
  Applying Theorem 4.2 (``) to the Lie algebra `(\mathfrak{g}, [-,-]_D)` yields
  the condition `R(\det[f(u); D(Ru); Ru]) = 0` rather than the bare determinant condition
  `\det[f(u); D(Ru); Ru] = 0` printed in `\eqref{eq:Reynolds-1-operator}` (the outer `R` from
  `\eqref{n+1Reynold-equation}` is dropped in the last line of the proof). The bare determinant
  condition is sufficient (`isReynoldsOperator_traceDerivationThreeLie_of_det_eq_zero`) and
  equivalent when `R` is injective
  (`isReynoldsOperator_traceDerivationThreeLie_iff_det_of_injective`), but not necessary in
  general (`prop46_printed_necessity_counterexample` on `ℝ[s, t]/(s³, t³)`).
- Lemma 4.7 (``, `main.tex` L1110–1125, `arXiv:2108.04407v2`):
  Iterating the binary associative Reynolds identity on a triple product `Ra \cdot Rb \cdot Rc`
  gives `R(Ra \cdot Rb \cdot c + Ra \cdot b \cdot Rc + a \cdot Rb \cdot Rc) -
  2 R(Ra \cdot Rb \cdot Rc)` with coefficient `-2` rather than `-1`
  (`IsAssocReynolds.mul_three_eq`, `det_map_reynolds_eq`). On `A = ℝ` with `R = \mathrm{id}` and
  the standard basis of `ℝ³`, the printed formula gives `1 = 3 - 1 = 2`
  (`lemma47_printed_counterexample`). Scaling to `2R` restores the `-1` coefficient
  (`det_map_two_smul_reynolds_eq`).
- Propositions 4.9 and 4.11 (``, `main.tex` L1135–1170, `arXiv:2108.04407v2`):
  Because their proofs invoke Lemma 4.7 directly, `2R` is unconditionally a `3`-Lie Reynolds
  operator on the Wronskian and Jacobian `3`-Lie algebras
  (`isReynoldsOperator_two_smul_wronskianThreeLie`,
  `isReynoldsOperator_two_smul_jacobianThreeLie`),
  whereas `R` itself is a `3`-Lie Reynolds operator if and only if
  `R(\llbracket Rx, Ry, Rz\rrbracket) = 0` (`isReynoldsOperator_wronskianThreeLie_iff`,
  `isReynoldsOperator_jacobianThreeLie_iff`), which need not hold for `R = \mathrm{id}`
  (`prop49_printed_counterexample`, `prop411_printed_counterexample`).
-/

public section

namespace Papers.arxiv_2108_04407

open Algebra PaperLib
open scoped Matrix

/-! ### 1. Associative Reynolds Operators (``) -/

section AssocReynolds
variable (K : Type*) {A : Type*} [CommRing K] [Ring A] [Module K A]

/-- A `K`-linear endomorphism `R : A →ₗ[K] A` on an associative ring `A` is an associative
Reynolds operator if `R x * R y = R (R x * y + x * R y - R x * R y)` for all `x, y : A`. -/
def IsAssocReynolds (R : A →ₗ[K] A) : Prop :=
  ∀ x y : A, R x * R y = R (R x * y + x * R y - R x * R y)

/-- Definitional unfolding of `IsAssocReynolds`. -/
theorem isAssocReynolds_def (R : A →ₗ[K] A) :
    IsAssocReynolds K R = ∀ x y : A, R x * R y = R (R x * y + x * R y - R x * R y) := by rfl

@[simp, grind =]
theorem isAssocReynolds_iff {R : A →ₗ[K] A} :
    IsAssocReynolds K R ↔ ∀ x y : A, R x * R y = R (R x * y + x * R y - R x * R y) := Iff.rfl

variable {K}

/-- Equivalence between `R x * R y = R (R x * y + x * R y - R x * R y)` and O. Reynolds'
turbulence-fluctuation identity `R (x * y) = R x * R y + R ((x - R x) * (y - R y))`. -/
theorem isAssocReynolds_iff_turbulence {R : A →ₗ[K] A} :
    IsAssocReynolds K R ↔ ∀ x y : A, R (x * y) = R x * R y + R ((x - R x) * (y - R y)) := by
  rw [isAssocReynolds_iff]
  refine forall₂_congr fun x y ↦ ?_
  have hexp : (x - R x) * (y - R y) = x * y - (R x * y + x * R y - R x * R y) := by
    simp only [sub_mul, mul_sub]
    abel
  constructor <;> intro h
  · rw [hexp, map_sub, ← h]
    abel
  · rw [hexp, map_sub] at h
    refine sub_eq_zero.mp ?_
    calc
      R x * R y - R (R x * y + x * R y - R x * R y)
        = R x * R y + (R (x * y) - R (R x * y + x * R y - R x * R y)) - R (x * y) := by abel
      _ = 0 := by rw [← h, sub_self]

/-- The identity linear map is an associative Reynolds operator on any `K`-module ring `A`. -/
theorem isAssocReynolds_id : IsAssocReynolds K (LinearMap.id : A →ₗ[K] A) := by
  intro x y
  simp

/-- The zero linear map is an associative Reynolds operator on any `K`-module ring `A`. -/
theorem isAssocReynolds_zero : IsAssocReynolds K (0 : A →ₗ[K] A) := by
  intro x y
  simp

/-- Ternary associative Reynolds identity: iterating the binary Reynolds identity on
`R a * R b * R c` yields `R (R a * R b * c + R a * b * R c + a * R b * R c) -
(2 : K) • R (R a * R b * R c)`. -/
theorem IsAssocReynolds.mul_three_eq {R : A →ₗ[K] A} (hR : IsAssocReynolds K R) (a b c : A) :
    R a * R b * R c =
      R (R a * R b * c + R a * b * R c + a * R b * R c) -
        (2 : K) • R (R a * R b * R c) := by
  set u : A := R a * b + a * R b - R a * R b
  have hu : R u = R a * R b := (hR a b).symm
  calc
    R a * R b * R c = R u * R c := by rw [hu]
    _ = R (R u * c + u * R c - R u * R c) := hR u c
    _ = R ((R a * R b * c + R a * b * R c + a * R b * R c) -
          (R a * R b * R c + R a * R b * R c)) := by
        rw [hu]
        congr 1
        dsimp only [u]
        simp only [sub_mul, add_mul]
        abel
    _ = R (R a * R b * c + R a * b * R c + a * R b * R c) -
          (2 : K) • R (R a * R b * R c) := by
        rw [map_sub, ← two_smul K (R a * R b * R c), map_smul]

end AssocReynolds

/-! ### 2. Trace–Derivation Three-Lie Algebras (``,
``) -/

section TraceDerivation
variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Lift a `K`-linear endomorphism `R : A →ₗ[K] A` to
`FilippovAlgebra.DerivationLieAlgebra K A D`. -/
def derivationLieLinearMap (D : Derivation K A A) (R : A →ₗ[K] A) :
    FilippovAlgebra.DerivationLieAlgebra K A D →ₗ[K]
      FilippovAlgebra.DerivationLieAlgebra K A D where
  toFun a := ⟨R a.val⟩
  map_add' a b := FilippovAlgebra.DerivationLieAlgebra.ext (map_add R a.val b.val)
  map_smul' c a := FilippovAlgebra.DerivationLieAlgebra.ext (map_smul R c a.val)

/-- Unapplied formula for `derivationLieLinearMap`. -/
theorem derivationLieLinearMap_def (D : Derivation K A A) (R : A →ₗ[K] A) :
    ⇑(derivationLieLinearMap D R) = fun a ↦ ⟨R a.val⟩ := by rfl

@[simp, grind =]
theorem derivationLieLinearMap_apply (D : Derivation K A A) (R : A →ₗ[K] A)
    (a : FilippovAlgebra.DerivationLieAlgebra K A D) :
    derivationLieLinearMap D R a = ⟨R a.val⟩ := by rfl

/-- Underlying value of `derivationLieLinearMap D R a` in `A`. -/
theorem val_derivationLieLinearMap (D : Derivation K A A) (R : A →ₗ[K] A)
    (a : FilippovAlgebra.DerivationLieAlgebra K A D) :
    (derivationLieLinearMap D R a).val = R a.val := by rfl

/-- An associative Reynolds operator `R` on a commutative `K`-algebra `A` that commutes with a
derivation `D` lifts to a binary Reynolds operator on the Witt-type Lie algebra
`FilippovAlgebra.DerivationLieAlgebra K A D` (`[x, y]_D = D x * y - D y * x`). -/
theorem isReynoldsOperator_derivationLieAlgebra {D : Derivation K A A} {R : A →ₗ[K] A}
    (hR : IsAssocReynolds K R) (hDR : D.toLinearMap ∘ₗ R = R ∘ₗ D.toLinearMap) :
    IsReynoldsOperator K 2 (derivationLieLinearMap D R) := by
  rw [isReynoldsOperator_iff_update]
  intro x
  apply FilippovAlgebra.DerivationLieAlgebra.ext
  rw [Fin.sum_univ_two]
  simp only [FilippovAlgebra.DerivationLieAlgebra.val_sub,
    FilippovAlgebra.DerivationLieAlgebra.val_add,
    FilippovAlgebra.DerivationLieAlgebra.val_bracket, Function.comp_apply, Fin.isValue,
    Function.update_self, Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), derivationLieLinearMap_apply,
    FilippovAlgebra.derivationLieBracket_apply]
  set a : A := (x 0).val
  set b : A := (x 1).val
  have hDa : D (R a) = R (D a) := LinearMap.congr_fun hDR a
  have hDb : D (R b) = R (D b) := LinearMap.congr_fun hDR b
  calc
    D (R a) * R b - D (R b) * R a
      = R (D a) * R b - R (D b) * R a := by rw [hDa, hDb]
    _ = R (R (D a) * b + D a * R b - R (D a) * R b) -
          R (R (D b) * a + D b * R a - R (D b) * R a) :=
        congrArg₂ (· - ·) (hR (D a) b) (hR (D b) a)
    _ = R (D (R a) * b + D a * R b - D (R a) * R b) -
          R (D (R b) * a + D b * R a - D (R b) * R a) := by
        rw [hDa, hDb]
    _ = R (D a * R b - D (R b) * a) + R (D (R a) * b - D b * R a) -
          R (D (R a) * R b - D (R b) * R a) := by
        simp only [← map_add, ← map_sub]
        congr 1
        ring

/-- Lift a `K`-linear endomorphism `R : A →ₗ[K] A` to
`FilippovAlgebra.TraceDerivationThreeLie K A D f`. -/
def traceDerivationLinearMap (D : Derivation K A A) (f : A →ₗ[K] K) (R : A →ₗ[K] A) :
    FilippovAlgebra.TraceDerivationThreeLie K A D f →ₗ[K]
      FilippovAlgebra.TraceDerivationThreeLie K A D f where
  toFun a := ⟨R a.val⟩
  map_add' a b := FilippovAlgebra.TraceDerivationThreeLie.ext (map_add R a.val b.val)
  map_smul' c a := FilippovAlgebra.TraceDerivationThreeLie.ext (map_smul R c a.val)

/-- Unapplied formula for `traceDerivationLinearMap`. -/
theorem traceDerivationLinearMap_def (D : Derivation K A A) (f : A →ₗ[K] K) (R : A →ₗ[K] A) :
    ⇑(traceDerivationLinearMap D f R) = fun a ↦ ⟨R a.val⟩ := by rfl

@[simp, grind =]
theorem traceDerivationLinearMap_apply (D : Derivation K A A) (f : A →ₗ[K] K) (R : A →ₗ[K] A)
    (a : FilippovAlgebra.TraceDerivationThreeLie K A D f) :
    traceDerivationLinearMap D f R a = ⟨R a.val⟩ := by rfl

/-- Underlying value of `traceDerivationLinearMap D f R a` in `A`. -/
theorem val_traceDerivationLinearMap (D : Derivation K A A) (f : A →ₗ[K] K) (R : A →ₗ[K] A)
    (a : FilippovAlgebra.TraceDerivationThreeLie K A D f) :
    (traceDerivationLinearMap D f R a).val = R a.val := by rfl

private theorem traceDeriv_val_add {D : Derivation K A A} {f : A →ₗ[K] K}
    (a b : FilippovAlgebra.TraceDerivationThreeLie K A D f) :
    (a + b).val = a.val + b.val := by rfl

private theorem traceDeriv_val_sub {D : Derivation K A A} {f : A →ₗ[K] K}
    (a b : FilippovAlgebra.TraceDerivationThreeLie K A D f) :
    (a - b).val = a.val - b.val := by rfl

/-- Equivalence between `IsReynoldsOperator K 3 (traceDerivationLinearMap D f R)` on
`FilippovAlgebra.TraceDerivationThreeLie K A D f` and the slot-update Reynolds equation for
`FilippovAlgebra.traceDerivationBracket D f` on `A`. -/
theorem isReynoldsOperator_traceDerivationThreeLie_iff_raw (D : Derivation K A A) (f : A →ₗ[K] K)
    [Fact (FilippovAlgebra.IsDerivationTrace D f)] (R : A →ₗ[K] A) :
    IsReynoldsOperator K 3 (traceDerivationLinearMap D f R) ↔
      ∀ x : Fin 3 → A,
        FilippovAlgebra.traceDerivationBracket D f (R ∘ x) =
          ∑ i : Fin 3,
            R (FilippovAlgebra.traceDerivationBracket D f (Function.update (R ∘ x) i (x i))) -
            R (FilippovAlgebra.traceDerivationBracket D f (R ∘ x)) := by
  rw [isReynoldsOperator_iff_update]
  constructor
  · intro h x
    have hx := congrArg FilippovAlgebra.TraceDerivationThreeLie.val (h fun i ↦ ⟨x i⟩)
    rw [Fin.sum_univ_three] at hx ⊢
    simp only [traceDeriv_val_sub, traceDeriv_val_add, val_traceDerivationLinearMap,
      FilippovAlgebra.TraceDerivationThreeLie.val_bracket] at hx
    have hcomp : FilippovAlgebra.TraceDerivationThreeLie.val ∘
        (traceDerivationLinearMap D f R ∘ fun i ↦
          (⟨x i⟩ : FilippovAlgebra.TraceDerivationThreeLie K A D f)) = R ∘ x := by
      ext i; rfl
    have hupd : ∀ i : Fin 3,
        FilippovAlgebra.TraceDerivationThreeLie.val ∘
          Function.update (traceDerivationLinearMap D f R ∘ fun j ↦
            (⟨x j⟩ : FilippovAlgebra.TraceDerivationThreeLie K A D f)) i ⟨x i⟩ =
          Function.update (R ∘ x) i (x i) := by
      intro i; ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
    simp only [hcomp, hupd] at hx
    exact hx
  · intro h y
    apply FilippovAlgebra.TraceDerivationThreeLie.ext
    have hy := h (FilippovAlgebra.TraceDerivationThreeLie.val ∘ y)
    rw [Fin.sum_univ_three] at hy ⊢
    simp only [traceDeriv_val_sub, traceDeriv_val_add, val_traceDerivationLinearMap,
      FilippovAlgebra.TraceDerivationThreeLie.val_bracket]
    have hcomp : FilippovAlgebra.TraceDerivationThreeLie.val ∘
        (traceDerivationLinearMap D f R ∘ y) =
        R ∘ (FilippovAlgebra.TraceDerivationThreeLie.val ∘ y) := by
      ext i; rfl
    have hupd : ∀ i : Fin 3,
        FilippovAlgebra.TraceDerivationThreeLie.val ∘
          Function.update (traceDerivationLinearMap D f R ∘ y) i (y i) =
          Function.update (R ∘ (FilippovAlgebra.TraceDerivationThreeLie.val ∘ y)) i
            (y i).val := by
      intro i; ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
    simp only [hcomp, hupd]
    exact hy

/-- Sharp characterization of when an associative Reynolds operator `R` commuting with `D` defines
a `3`-Lie Reynolds operator on `FilippovAlgebra.TraceDerivationThreeLie K A D f`: `R` satisfies
the `3`-Lie Reynolds identity on `det[f; D; id]` if and only if
`R (det[f(u); D(R u); R u]) = 0` for all `x, y, z : A`. -/
theorem isReynoldsOperator_traceDerivationThreeLie_iff (D : Derivation K A A) (f : A →ₗ[K] K)
    [hf : Fact (FilippovAlgebra.IsDerivationTrace D f)] {R : A →ₗ[K] A}
    (hR : IsAssocReynolds K R) (hDR : D.toLinearMap ∘ₗ R = R ∘ₗ D.toLinearMap) :
    IsReynoldsOperator K 3 (traceDerivationLinearMap D f R) ↔
      ∀ x y z : A,
        R (FilippovAlgebra.threeRowDetBracket ((Algebra.linearMap K A).comp f)
          (D.toLinearMap ∘ₗ R) R ![x, y, z]) = 0 := by
  let f' : FilippovAlgebra.DerivationLieAlgebra K A D →ₗ[K] K :=
    f.comp (FilippovAlgebra.DerivationLieAlgebra.linearEquiv K A D).symm.toLinearMap
  have hf' : FilippovAlgebra.IsBracketTrace K 2 f' := hf.out.isBracketTrace
  have hR_lie : IsReynoldsOperator K 2 (derivationLieLinearMap D R) :=
    isReynoldsOperator_derivationLieAlgebra hR hDR
  have hbridge : IsReynoldsOperator K 3 (traceDerivationLinearMap D f R) ↔
      @IsReynoldsOperator K 3 (FilippovAlgebra.DerivationLieAlgebra K A D) _ _ _
        (FilippovAlgebra.traceExtendedFilippovAlgebra hf') (derivationLieLinearMap D R) := by
    let _ : FilippovAlgebra K 3 (FilippovAlgebra.DerivationLieAlgebra K A D) :=
      FilippovAlgebra.traceExtendedFilippovAlgebra hf'
    rw [isReynoldsOperator_traceDerivationThreeLie_iff_raw, isReynoldsOperator_iff_update]
    constructor
    · intro h u
      apply FilippovAlgebra.DerivationLieAlgebra.ext
      have hu := h (FilippovAlgebra.DerivationLieAlgebra.val ∘ u)
      rw [Fin.sum_univ_three] at hu ⊢
      simp only [FilippovAlgebra.traceExtendedFilippovAlgebra_bracket_apply hf',
        FilippovAlgebra.DerivationLieAlgebra.val_sub,
        FilippovAlgebra.DerivationLieAlgebra.val_add, val_derivationLieLinearMap]
      have hcomp : (FilippovAlgebra.DerivationLieAlgebra.ofAlgebra (R := K) (D := D) ∘
          (R ∘ (FilippovAlgebra.DerivationLieAlgebra.val ∘ u))) =
          derivationLieLinearMap D R ∘ u := by ext i; rfl
      have hupd : ∀ i : Fin 3,
          (FilippovAlgebra.DerivationLieAlgebra.ofAlgebra (R := K) (D := D) ∘
            Function.update (R ∘ (FilippovAlgebra.DerivationLieAlgebra.val ∘ u)) i (u i).val) =
            Function.update (derivationLieLinearMap D R ∘ u) i (u i) := by
        intro i; ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
      simp only [FilippovAlgebra.traceDerivationBracket_eq_traceExtension D f,
        Function.comp_apply, hcomp, hupd] at hu
      exact hu
    · intro h x
      have hx := congrArg FilippovAlgebra.DerivationLieAlgebra.val
        (h (FilippovAlgebra.DerivationLieAlgebra.ofAlgebra ∘ x))
      rw [Fin.sum_univ_three] at hx ⊢
      simp only [FilippovAlgebra.traceExtendedFilippovAlgebra_bracket_apply hf',
        FilippovAlgebra.DerivationLieAlgebra.val_sub,
        FilippovAlgebra.DerivationLieAlgebra.val_add, val_derivationLieLinearMap] at hx
      have hcomp : (derivationLieLinearMap D R ∘
          (FilippovAlgebra.DerivationLieAlgebra.ofAlgebra ∘ x)) =
          FilippovAlgebra.DerivationLieAlgebra.ofAlgebra ∘ (R ∘ x) := by ext i; rfl
      have hupd : ∀ i : Fin 3,
          Function.update (derivationLieLinearMap D R ∘
            (FilippovAlgebra.DerivationLieAlgebra.ofAlgebra ∘ x)) i ⟨x i⟩ =
            FilippovAlgebra.DerivationLieAlgebra.ofAlgebra ∘ Function.update (R ∘ x) i (x i) := by
        intro i; ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
      simp only [FilippovAlgebra.traceDerivationBracket_eq_traceExtension D f, ← hcomp, ← hupd]
      exact hx
  rw [hbridge, isReynoldsOperator_traceExtension_iff_alt hR_lie hf']
  have hterm : ∀ x y z : A,
      (∑ i : Fin 3,
        (-1 : K) ^ i.val •
          (f' ((FilippovAlgebra.DerivationLieAlgebra.ofAlgebra ∘ ![x, y, z]) i) •
            derivationLieLinearMap D R
              (FilippovAlgebra.bracket K
                (i.removeNth (derivationLieLinearMap D R ∘
                  (FilippovAlgebra.DerivationLieAlgebra.ofAlgebra ∘ ![x, y, z])))))).val =
        R (FilippovAlgebra.threeRowDetBracket ((Algebra.linearMap K A).comp f)
          (D.toLinearMap ∘ₗ R) R ![x, y, z]) := by
    intro x y z
    rw [Fin.sum_univ_three, FilippovAlgebra.threeRowDetBracket_triple]
    simp only [f', Fin.isValue, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
      neg_one_smul, Fin.val_two, Even.neg_one_pow (by decide : Even 2),
      FilippovAlgebra.DerivationLieAlgebra.val_add,
      FilippovAlgebra.DerivationLieAlgebra.val_neg,
      FilippovAlgebra.DerivationLieAlgebra.val_smul, val_derivationLieLinearMap,
      FilippovAlgebra.DerivationLieAlgebra.val_bracket, LinearMap.comp_apply,
      LinearEquiv.coe_coe, FilippovAlgebra.DerivationLieAlgebra.linearEquiv_symm_apply,
      Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Fin.removeNth, Fin.succAbove, Fin.lt_def, Fin.val_castSucc,
      FilippovAlgebra.derivationLieBracket_apply, Derivation.coeFn_coe,
      Algebra.linearMap_apply, map_add, map_sub]
    norm_num
    simp only [← Algebra.smul_def, map_smul, map_add, map_neg, sub_eq_add_neg]
  constructor
  · intro h x y z
    rw [← hterm x y z, h (FilippovAlgebra.DerivationLieAlgebra.ofAlgebra ∘ ![x, y, z]),
      FilippovAlgebra.DerivationLieAlgebra.val_zero]
  · intro h u
    apply FilippovAlgebra.DerivationLieAlgebra.ext
    have hu : u = FilippovAlgebra.DerivationLieAlgebra.ofAlgebra ∘
        ![(u 0).val, (u 1).val, (u 2).val] := by
      ext i; fin_cases i <;> rfl
    rw [hu, hterm (u 0).val (u 1).val (u 2).val, h,
      FilippovAlgebra.DerivationLieAlgebra.val_zero]

/-- Bare-bracket form of `isReynoldsOperator_traceDerivationThreeLie_iff` directly in terms of
`FilippovAlgebra.traceDerivationBracket D f` without a `Fact` typeclass binder. -/
theorem isReynoldsOperator_traceDerivation_iff {D : Derivation K A A} {f : A →ₗ[K] K}
    (hf : FilippovAlgebra.IsDerivationTrace D f) {R : A →ₗ[K] A}
    (hR : IsAssocReynolds K R) (hDR : D.toLinearMap ∘ₗ R = R ∘ₗ D.toLinearMap) :
    (∀ x : Fin 3 → A,
      FilippovAlgebra.traceDerivationBracket D f (R ∘ x) =
        ∑ i : Fin 3,
          R (FilippovAlgebra.traceDerivationBracket D f (Function.update (R ∘ x) i (x i))) -
          R (FilippovAlgebra.traceDerivationBracket D f (R ∘ x))) ↔
      ∀ x y z : A,
        R (FilippovAlgebra.threeRowDetBracket ((Algebra.linearMap K A).comp f)
          (D.toLinearMap ∘ₗ R) R ![x, y, z]) = 0 := by
  let _ : Fact (FilippovAlgebra.IsDerivationTrace D f) := ⟨hf⟩
  rw [← isReynoldsOperator_traceDerivationThreeLie_iff_raw D f R,
    isReynoldsOperator_traceDerivationThreeLie_iff D f hR hDR]

/-- Sufficiency of the bare determinant condition `det[f(u); D(R u); R u] = 0` for `R` to be a
`3`-Lie Reynolds operator on `FilippovAlgebra.TraceDerivationThreeLie K A D f`. -/
theorem isReynoldsOperator_traceDerivationThreeLie_of_det_eq_zero (D : Derivation K A A)
    (f : A →ₗ[K] K) [Fact (FilippovAlgebra.IsDerivationTrace D f)] {R : A →ₗ[K] A}
    (hR : IsAssocReynolds K R) (hDR : D.toLinearMap ∘ₗ R = R ∘ₗ D.toLinearMap)
    (hdet : ∀ x y z : A,
      FilippovAlgebra.threeRowDetBracket ((Algebra.linearMap K A).comp f)
        (D.toLinearMap ∘ₗ R) R ![x, y, z] = 0) :
    IsReynoldsOperator K 3 (traceDerivationLinearMap D f R) := by
  rw [isReynoldsOperator_traceDerivationThreeLie_iff D f hR hDR]
  intro x y z
  rw [hdet x y z, map_zero]

/-- When `R` is injective, `R` is a `3`-Lie Reynolds operator on
`FilippovAlgebra.TraceDerivationThreeLie K A D f` if and only if the bare determinant
`det[f(u); D(R u); R u]` vanishes identically. -/
theorem isReynoldsOperator_traceDerivationThreeLie_iff_det_of_injective (D : Derivation K A A)
    (f : A →ₗ[K] K) [Fact (FilippovAlgebra.IsDerivationTrace D f)] {R : A →ₗ[K] A}
    (hR : IsAssocReynolds K R) (hDR : D.toLinearMap ∘ₗ R = R ∘ₗ D.toLinearMap)
    (hinj : Function.Injective R) :
    IsReynoldsOperator K 3 (traceDerivationLinearMap D f R) ↔
      ∀ x y z : A,
        FilippovAlgebra.threeRowDetBracket ((Algebra.linearMap K A).comp f)
          (D.toLinearMap ∘ₗ R) R ![x, y, z] = 0 := by
  rw [isReynoldsOperator_traceDerivationThreeLie_iff D f hR hDR]
  refine forall₃_congr fun x y z ↦ ?_
  exact ⟨fun h ↦ hinj (h.trans (map_zero R).symm), fun h ↦ by rw [h, map_zero]⟩

end TraceDerivation

/-! ### 3. Determinant Identity for Associative Reynolds Operators (``) -/

section DetReynoldsIdentity
variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Sharp `3 × 3` column-matrix determinant identity for an associative Reynolds operator `R` on a
commutative `K`-algebra `A`: `det [R x, R y, R z]` equals
`R (det [R x, R y, z] + det [R y, R z, x] + det [R z, R x, y]) -
(2 : K) • R (det [R x, R y, R z])`. -/
theorem det_map_reynolds_eq {R : A →ₗ[K] A} (hR : IsAssocReynolds K R)
    (x y z : Fin 3 → A) :
    Matrix.det (Matrix.of ![R ∘ x, R ∘ y, R ∘ z])ᵀ =
      R (Matrix.det (Matrix.of ![R ∘ x, R ∘ y, z])ᵀ +
          Matrix.det (Matrix.of ![R ∘ y, R ∘ z, x])ᵀ +
          Matrix.det (Matrix.of ![R ∘ z, R ∘ x, y])ᵀ) -
        (2 : K) • R (Matrix.det (Matrix.of ![R ∘ x, R ∘ y, R ∘ z])ᵀ) := by
  have hmul : ∀ i j k : Fin 3,
      R (x i) * R (y j) * R (z k) =
        R (R (x i) * R (y j) * z k + R (x i) * y j * R (z k) + x i * R (y j) * R (z k)) -
          (2 : K) • R (R (x i) * R (y j) * R (z k)) := fun i j k ↦
    hR.mul_three_eq (x i) (y j) (z k)
  have hLHS : Matrix.det (Matrix.of ![R ∘ x, R ∘ y, R ∘ z])ᵀ =
      R (x 0) * R (y 1) * R (z 2) - R (x 0) * R (y 2) * R (z 1) -
        R (x 1) * R (y 0) * R (z 2) + R (x 1) * R (y 2) * R (z 0) +
        R (x 2) * R (y 0) * R (z 1) - R (x 2) * R (y 1) * R (z 0) := by
    simp only [Matrix.det_transpose, Matrix.det_fin_three, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Function.comp_apply]
  have hre : ∀ a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : A,
      (a₁ - (2 : K) • b₁) - (a₂ - (2 : K) • b₂) - (a₃ - (2 : K) • b₃) +
          (a₄ - (2 : K) • b₄) + (a₅ - (2 : K) • b₅) - (a₆ - (2 : K) • b₆) =
        (a₁ - a₂ - a₃ + a₄ + a₅ - a₆) - (2 : K) • (b₁ - b₂ - b₃ + b₄ + b₅ - b₆) := by
    intro a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆
    simp only [two_smul]
    abel
  calc
    Matrix.det (Matrix.of ![R ∘ x, R ∘ y, R ∘ z])ᵀ
      = R (x 0) * R (y 1) * R (z 2) - R (x 0) * R (y 2) * R (z 1) -
          R (x 1) * R (y 0) * R (z 2) + R (x 1) * R (y 2) * R (z 0) +
          R (x 2) * R (y 0) * R (z 1) - R (x 2) * R (y 1) * R (z 0) := hLHS
    _ = R (Matrix.det (Matrix.of ![R ∘ x, R ∘ y, z])ᵀ +
            Matrix.det (Matrix.of ![R ∘ y, R ∘ z, x])ᵀ +
            Matrix.det (Matrix.of ![R ∘ z, R ∘ x, y])ᵀ) -
          (2 : K) • R (Matrix.det (Matrix.of ![R ∘ x, R ∘ y, R ∘ z])ᵀ) := by
        rw [hmul 0 1 2, hmul 0 2 1, hmul 1 0 2, hmul 1 2 0, hmul 2 0 1, hmul 2 1 0, hre]
        simp only [← map_add, ← map_sub]
        congr 1
        · congr 1
          simp only [Matrix.det_transpose, Matrix.det_fin_three, Matrix.of_apply, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
            Matrix.tail_cons, Function.comp_apply]
          ring
        · exact congrArg ((2 : K) • R ·) hLHS.symm

/-- Scaled determinant identity for `R₂ := (2 : K) • R`: multiplying `R` by `2` absorbs the
factor of `2` and yields the single-subtraction Reynolds determinant formula
`det [R₂ x, R₂ y, R₂ z] = R₂ (det [R₂ x, R₂ y, z] + c.p.) - R₂ (det [R₂ x, R₂ y, R₂ z])`. -/
theorem det_map_two_smul_reynolds_eq {R : A →ₗ[K] A} (hR : IsAssocReynolds K R)
    (x y z : Fin 3 → A) :
    let R₂ : A →ₗ[K] A := (2 : K) • R
    Matrix.det (Matrix.of ![R₂ ∘ x, R₂ ∘ y, R₂ ∘ z])ᵀ =
      R₂ (Matrix.det (Matrix.of ![R₂ ∘ x, R₂ ∘ y, z])ᵀ +
          Matrix.det (Matrix.of ![R₂ ∘ y, R₂ ∘ z, x])ᵀ +
          Matrix.det (Matrix.of ![R₂ ∘ z, R₂ ∘ x, y])ᵀ) -
        R₂ (Matrix.det (Matrix.of ![R₂ ∘ x, R₂ ∘ y, R₂ ∘ z])ᵀ) := by
  intro R₂
  have hbase := congrArg ((8 : K) • ·) (det_map_reynolds_eq hR x y z)
  have hR₂ (a : A) : R₂ a = (2 : A) * R a := by
    change ((2 : K) • R) a = (2 : A) * R a
    rw [LinearMap.smul_apply, Algebra.smul_def, map_ofNat]
  have hLHS : Matrix.det (Matrix.of ![R₂ ∘ x, R₂ ∘ y, R₂ ∘ z])ᵀ =
      (8 : K) • Matrix.det (Matrix.of ![R ∘ x, R ∘ y, R ∘ z])ᵀ := by
    simp only [Matrix.det_transpose, Matrix.det_fin_three, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Function.comp_apply, hR₂, Algebra.smul_def, map_ofNat]
    ring
  have hcp : R₂ (Matrix.det (Matrix.of ![R₂ ∘ x, R₂ ∘ y, z])ᵀ +
        Matrix.det (Matrix.of ![R₂ ∘ y, R₂ ∘ z, x])ᵀ +
        Matrix.det (Matrix.of ![R₂ ∘ z, R₂ ∘ x, y])ᵀ) =
      (8 : K) • R (Matrix.det (Matrix.of ![R ∘ x, R ∘ y, z])ᵀ +
        Matrix.det (Matrix.of ![R ∘ y, R ∘ z, x])ᵀ +
        Matrix.det (Matrix.of ![R ∘ z, R ∘ x, y])ᵀ) := by
    have hin : Matrix.det (Matrix.of ![R₂ ∘ x, R₂ ∘ y, z])ᵀ +
          Matrix.det (Matrix.of ![R₂ ∘ y, R₂ ∘ z, x])ᵀ +
          Matrix.det (Matrix.of ![R₂ ∘ z, R₂ ∘ x, y])ᵀ =
        (4 : K) • (Matrix.det (Matrix.of ![R ∘ x, R ∘ y, z])ᵀ +
          Matrix.det (Matrix.of ![R ∘ y, R ∘ z, x])ᵀ +
          Matrix.det (Matrix.of ![R ∘ z, R ∘ x, y])ᵀ) := by
      simp only [Matrix.det_transpose, Matrix.det_fin_three, Matrix.of_apply, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Function.comp_apply, hR₂, Algebra.smul_def, map_ofNat]
      ring
    rw [hin]
    simp only [R₂, LinearMap.smul_apply, map_smul, smul_smul]
    norm_num
  have hlast : R₂ (Matrix.det (Matrix.of ![R₂ ∘ x, R₂ ∘ y, R₂ ∘ z])ᵀ) =
      (8 : K) • ((2 : K) • R (Matrix.det (Matrix.of ![R ∘ x, R ∘ y, R ∘ z])ᵀ)) := by
    rw [hLHS]; simp only [R₂, LinearMap.smul_apply, map_smul, smul_smul]
  rw [hLHS, hcp, hlast, ← smul_sub] at *
  exact hbase

private theorem threeRowDetBracket_col_identities {φ₀ φ₁ φ₂ S : A →ₗ[K] A}
    (h₀ : S ∘ₗ φ₀ = φ₀ ∘ₗ S) (h₁ : S ∘ₗ φ₁ = φ₁ ∘ₗ S) (h₂ : S ∘ₗ φ₂ = φ₂ ∘ₗ S)
    (u : Fin 3 → A) :
    let col : Fin 3 → Fin 3 → A := fun s ↦ ![φ₀ (u s), φ₁ (u s), φ₂ (u s)]
    FilippovAlgebra.threeRowDetBracket φ₀ φ₁ φ₂ (S ∘ u) =
        Matrix.det (Matrix.of ![S ∘ col 0, S ∘ col 1, S ∘ col 2])ᵀ ∧
      (∑ i : Fin 3,
          S (FilippovAlgebra.threeRowDetBracket φ₀ φ₁ φ₂ (Function.update (S ∘ u) i (u i)))) =
        S (Matrix.det (Matrix.of ![S ∘ col 0, S ∘ col 1, col 2])ᵀ +
          Matrix.det (Matrix.of ![S ∘ col 1, S ∘ col 2, col 0])ᵀ +
          Matrix.det (Matrix.of ![S ∘ col 2, S ∘ col 0, col 1])ᵀ) := by
  intro col
  have h0 (a : A) : φ₀ (S a) = S (φ₀ a) := (LinearMap.congr_fun h₀ a).symm
  have h1 (a : A) : φ₁ (S a) = S (φ₁ a) := (LinearMap.congr_fun h₁ a).symm
  have h2 (a : A) : φ₂ (S a) = S (φ₂ a) := (LinearMap.congr_fun h₂ a).symm
  refine ⟨?_, ?_⟩
  · rw [FilippovAlgebra.threeRowDetBracket_apply]
    congr 1; ext r s; fin_cases r <;> fin_cases s <;> simp [col, h0, h1, h2]
  · rw [Fin.sum_univ_three, ← map_add, ← map_add]
    congr 1
    simp only [FilippovAlgebra.threeRowDetBracket_apply_expanded, Matrix.det_transpose,
      Matrix.det_fin_three, col, Matrix.of_apply, Fin.isValue, Function.update_self,
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 0),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 2),
      Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Function.comp_apply, h0, h1, h2]
    ring

/-- Row-bracket form of `det_map_reynolds_eq` for `FilippovAlgebra.threeRowDetBracket φ₀ φ₁ φ₂`
whenever `R` is an associative Reynolds operator commuting with `φ₀, φ₁, φ₂`. -/
theorem threeRowDetBracket_comp_reynolds_eq {φ₀ φ₁ φ₂ R : A →ₗ[K] A}
    (hR : IsAssocReynolds K R)
    (h₀ : R ∘ₗ φ₀ = φ₀ ∘ₗ R) (h₁ : R ∘ₗ φ₁ = φ₁ ∘ₗ R) (h₂ : R ∘ₗ φ₂ = φ₂ ∘ₗ R)
    (u : Fin 3 → A) :
    FilippovAlgebra.threeRowDetBracket φ₀ φ₁ φ₂ (R ∘ u) =
      ∑ i : Fin 3,
        R (FilippovAlgebra.threeRowDetBracket φ₀ φ₁ φ₂ (Function.update (R ∘ u) i (u i))) -
        (2 : K) • R (FilippovAlgebra.threeRowDetBracket φ₀ φ₁ φ₂ (R ∘ u)) := by
  obtain ⟨hall, hsum⟩ := threeRowDetBracket_col_identities h₀ h₁ h₂ u
  rw [hall, hsum]
  exact det_map_reynolds_eq hR _ _ _

/-- Scaled row-bracket Reynolds identity for `R₂ := (2 : K) • R` on
`FilippovAlgebra.threeRowDetBracket φ₀ φ₁ φ₂`. -/
theorem threeRowDetBracket_comp_two_smul_reynolds_eq {φ₀ φ₁ φ₂ R : A →ₗ[K] A}
    (hR : IsAssocReynolds K R)
    (h₀ : R ∘ₗ φ₀ = φ₀ ∘ₗ R) (h₁ : R ∘ₗ φ₁ = φ₁ ∘ₗ R) (h₂ : R ∘ₗ φ₂ = φ₂ ∘ₗ R)
    (u : Fin 3 → A) :
    let R₂ : A →ₗ[K] A := (2 : K) • R
    FilippovAlgebra.threeRowDetBracket φ₀ φ₁ φ₂ (R₂ ∘ u) =
      ∑ i : Fin 3,
        R₂ (FilippovAlgebra.threeRowDetBracket φ₀ φ₁ φ₂ (Function.update (R₂ ∘ u) i (u i))) -
        R₂ (FilippovAlgebra.threeRowDetBracket φ₀ φ₁ φ₂ (R₂ ∘ u)) := by
  intro R₂
  have hcomm (φ : A →ₗ[K] A) (hφ : R ∘ₗ φ = φ ∘ₗ R) : R₂ ∘ₗ φ = φ ∘ₗ R₂ := by
    ext a
    have h : R (φ a) = φ (R a) := LinearMap.congr_fun hφ a
    change (2 : K) • R (φ a) = φ ((2 : K) • R a)
    rw [map_smul, h]
  obtain ⟨hall, hsum⟩ :=
    threeRowDetBracket_col_identities (hcomm φ₀ h₀) (hcomm φ₁ h₁) (hcomm φ₂ h₂) u
  rw [hall, hsum]
  exact det_map_two_smul_reynolds_eq hR _ _ _

/-- Concrete counterexample on `A = ℝ` with `R = LinearMap.id` and the standard basis of `ℝ³`
showing that the printed `-1` coefficient in the determinant identity evaluates to `2` rather
than `1`. -/
theorem lemma47_printed_counterexample :
    let R : ℝ →ₗ[ℝ] ℝ := LinearMap.id
    let e₀ : Fin 3 → ℝ := ![1, 0, 0]
    let e₁ : Fin 3 → ℝ := ![0, 1, 0]
    let e₂ : Fin 3 → ℝ := ![0, 0, 1]
    IsAssocReynolds ℝ R ∧
      Matrix.det (Matrix.of ![R ∘ e₀, R ∘ e₁, R ∘ e₂])ᵀ = 1 ∧
      R (Matrix.det (Matrix.of ![R ∘ e₀, R ∘ e₁, e₂])ᵀ +
          Matrix.det (Matrix.of ![R ∘ e₁, R ∘ e₂, e₀])ᵀ +
          Matrix.det (Matrix.of ![R ∘ e₂, R ∘ e₀, e₁])ᵀ) -
        R (Matrix.det (Matrix.of ![R ∘ e₀, R ∘ e₁, R ∘ e₂])ᵀ) = 2 ∧
      Matrix.det (Matrix.of ![R ∘ e₀, R ∘ e₁, R ∘ e₂])ᵀ ≠
        R (Matrix.det (Matrix.of ![R ∘ e₀, R ∘ e₁, e₂])ᵀ +
            Matrix.det (Matrix.of ![R ∘ e₁, R ∘ e₂, e₀])ᵀ +
            Matrix.det (Matrix.of ![R ∘ e₂, R ∘ e₀, e₁])ᵀ) -
          R (Matrix.det (Matrix.of ![R ∘ e₀, R ∘ e₁, R ∘ e₂])ᵀ) := by
  refine ⟨isAssocReynolds_id, ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_three]
  · simp only [Matrix.det_transpose, Matrix.det_fin_three, Matrix.of_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Function.comp_apply]
    norm_num
  · simp only [Matrix.det_transpose, Matrix.det_fin_three, Matrix.of_apply,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Function.comp_apply]
    norm_num

end DetReynoldsIdentity

/-! ### 4. Wronskian Two-Derivation Three-Lie Algebras (``,
``) -/

section WronskianReynolds
variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Lift a `K`-linear endomorphism `R : A →ₗ[K] A` to
`FilippovAlgebra.WronskianThreeLie K A D₁ D₂`. -/
def wronskianLinearMap (D₁ D₂ : Derivation K A A) (R : A →ₗ[K] A) :
    FilippovAlgebra.WronskianThreeLie K A D₁ D₂ →ₗ[K]
      FilippovAlgebra.WronskianThreeLie K A D₁ D₂ where
  toFun a := ⟨R a.val⟩
  map_add' a b := FilippovAlgebra.WronskianThreeLie.ext (map_add R a.val b.val)
  map_smul' c a := FilippovAlgebra.WronskianThreeLie.ext (map_smul R c a.val)

/-- Unapplied formula for `wronskianLinearMap`. -/
theorem wronskianLinearMap_def (D₁ D₂ : Derivation K A A) (R : A →ₗ[K] A) :
    ⇑(wronskianLinearMap D₁ D₂ R) = fun a ↦ ⟨R a.val⟩ := by rfl

@[simp, grind =]
theorem wronskianLinearMap_apply (D₁ D₂ : Derivation K A A) (R : A →ₗ[K] A)
    (a : FilippovAlgebra.WronskianThreeLie K A D₁ D₂) :
    wronskianLinearMap D₁ D₂ R a = ⟨R a.val⟩ := by rfl

/-- Underlying value of `wronskianLinearMap D₁ D₂ R a` in `A`. -/
theorem val_wronskianLinearMap (D₁ D₂ : Derivation K A A) (R : A →ₗ[K] A)
    (a : FilippovAlgebra.WronskianThreeLie K A D₁ D₂) :
    (wronskianLinearMap D₁ D₂ R a).val = R a.val := by rfl

private theorem wronskian_val_add {D₁ D₂ : Derivation K A A}
    (a b : FilippovAlgebra.WronskianThreeLie K A D₁ D₂) :
    (a + b).val = a.val + b.val := by rfl

private theorem wronskian_val_sub {D₁ D₂ : Derivation K A A}
    (a b : FilippovAlgebra.WronskianThreeLie K A D₁ D₂) :
    (a - b).val = a.val - b.val := by rfl

/-- Equivalence between `IsReynoldsOperator K 3 (wronskianLinearMap D₁ D₂ R)` and the slot-update
Reynolds equation for `FilippovAlgebra.wronskianThreeLieBracket D₁ D₂` on `A`. -/
theorem isReynoldsOperator_wronskianThreeLie_iff_raw (D₁ D₂ : Derivation K A A)
    [Fact (Commute D₁.toLinearMap D₂.toLinearMap)] (R : A →ₗ[K] A) :
    IsReynoldsOperator K 3 (wronskianLinearMap D₁ D₂ R) ↔
      ∀ x : Fin 3 → A,
        FilippovAlgebra.wronskianThreeLieBracket D₁ D₂ (R ∘ x) =
          ∑ i : Fin 3,
            R (FilippovAlgebra.wronskianThreeLieBracket D₁ D₂ (Function.update (R ∘ x) i (x i))) -
            R (FilippovAlgebra.wronskianThreeLieBracket D₁ D₂ (R ∘ x)) := by
  rw [isReynoldsOperator_iff_update]
  constructor
  · intro h x
    have hx := congrArg FilippovAlgebra.WronskianThreeLie.val (h fun i ↦ ⟨x i⟩)
    rw [Fin.sum_univ_three] at hx ⊢
    simp only [wronskian_val_sub, wronskian_val_add, val_wronskianLinearMap,
      FilippovAlgebra.WronskianThreeLie.val_bracket] at hx
    have hcomp : FilippovAlgebra.WronskianThreeLie.val ∘
        (wronskianLinearMap D₁ D₂ R ∘ fun i ↦
          (⟨x i⟩ : FilippovAlgebra.WronskianThreeLie K A D₁ D₂)) = R ∘ x := by ext i; rfl
    have hupd : ∀ i : Fin 3,
        FilippovAlgebra.WronskianThreeLie.val ∘
          Function.update (wronskianLinearMap D₁ D₂ R ∘ fun j ↦
            (⟨x j⟩ : FilippovAlgebra.WronskianThreeLie K A D₁ D₂)) i ⟨x i⟩ =
          Function.update (R ∘ x) i (x i) := by
      intro i; ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
    simp only [hcomp, hupd] at hx
    exact hx
  · intro h y
    apply FilippovAlgebra.WronskianThreeLie.ext
    have hy := h (FilippovAlgebra.WronskianThreeLie.val ∘ y)
    rw [Fin.sum_univ_three] at hy ⊢
    simp only [wronskian_val_sub, wronskian_val_add, val_wronskianLinearMap,
      FilippovAlgebra.WronskianThreeLie.val_bracket]
    have hcomp : FilippovAlgebra.WronskianThreeLie.val ∘ (wronskianLinearMap D₁ D₂ R ∘ y) =
        R ∘ (FilippovAlgebra.WronskianThreeLie.val ∘ y) := by ext i; rfl
    have hupd : ∀ i : Fin 3,
        FilippovAlgebra.WronskianThreeLie.val ∘
          Function.update (wronskianLinearMap D₁ D₂ R ∘ y) i (y i) =
          Function.update (R ∘ (FilippovAlgebra.WronskianThreeLie.val ∘ y)) i (y i).val := by
      intro i; ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
    simp only [hcomp, hupd]
    exact hy

/-- When `R` is an associative Reynolds operator commuting with two commuting derivations
`D₁, D₂`, the scaled operator `(2 : K) • R` is unconditionally a `3`-Lie Reynolds operator on
`FilippovAlgebra.WronskianThreeLie K A D₁ D₂`. -/
theorem isReynoldsOperator_two_smul_wronskianThreeLie (D₁ D₂ : Derivation K A A)
    [Fact (Commute D₁.toLinearMap D₂.toLinearMap)] {R : A →ₗ[K] A}
    (hR : IsAssocReynolds K R)
    (hR₁ : R ∘ₗ D₁.toLinearMap = D₁.toLinearMap ∘ₗ R)
    (hR₂ : R ∘ₗ D₂.toLinearMap = D₂.toLinearMap ∘ₗ R) :
    IsReynoldsOperator K 3 (wronskianLinearMap D₁ D₂ ((2 : K) • R)) := by
  rw [isReynoldsOperator_wronskianThreeLie_iff_raw]
  intro x
  simp only [FilippovAlgebra.wronskianThreeLieBracket_def]
  exact threeRowDetBracket_comp_two_smul_reynolds_eq hR (φ₀ := LinearMap.id) rfl hR₁ hR₂ x

/-- Sharp characterization for `R` itself on `FilippovAlgebra.WronskianThreeLie K A D₁ D₂`: under
`IsAssocReynolds K R` and `R` commuting with `D₁, D₂`, `R` is a `3`-Lie Reynolds operator if and
only if `R (wronskianThreeLieBracket D₁ D₂ (R ∘ x)) = 0` for all `x : Fin 3 → A`. -/
theorem isReynoldsOperator_wronskianThreeLie_iff (D₁ D₂ : Derivation K A A)
    [Fact (Commute D₁.toLinearMap D₂.toLinearMap)] {R : A →ₗ[K] A}
    (hR : IsAssocReynolds K R)
    (hR₁ : R ∘ₗ D₁.toLinearMap = D₁.toLinearMap ∘ₗ R)
    (hR₂ : R ∘ₗ D₂.toLinearMap = D₂.toLinearMap ∘ₗ R) :
    IsReynoldsOperator K 3 (wronskianLinearMap D₁ D₂ R) ↔
      ∀ x : Fin 3 → A, R (FilippovAlgebra.wronskianThreeLieBracket D₁ D₂ (R ∘ x)) = 0 := by
  rw [isReynoldsOperator_wronskianThreeLie_iff_raw]
  refine forall_congr' fun x ↦ ?_
  have hdet := threeRowDetBracket_comp_reynolds_eq hR (φ₀ := LinearMap.id) rfl hR₁ hR₂ x
  rw [← FilippovAlgebra.wronskianThreeLieBracket_def D₁ D₂] at hdet
  set S : A :=
    ∑ i : Fin 3,
      R (FilippovAlgebra.wronskianThreeLieBracket D₁ D₂ (Function.update (R ∘ x) i (x i)))
  set w : A := R (FilippovAlgebra.wronskianThreeLieBracket D₁ D₂ (R ∘ x))
  have hdet' : FilippovAlgebra.wronskianThreeLieBracket D₁ D₂ (R ∘ x) = S - (w + w) := by
    simpa [S, w, two_smul] using hdet
  constructor <;> intro h
  · have heq : S - (w + w) = S - w := hdet'.symm.trans h
    refine sub_eq_zero.mp ?_
    calc
      w - 0 = (S - w) - (S - (w + w)) := by abel
      _ = 0 := by rw [heq, sub_self]
  · rw [hdet', h, add_zero]

end WronskianReynolds

/-! ### 5. Jacobian Three-Derivation Three-Lie Algebras (``) -/

section JacobianReynolds
variable {K A : Type*} [CommRing K] [CommRing A] [Algebra K A]

/-- Lift a `K`-linear endomorphism `R : A →ₗ[K] A` to `NambuJacobian D₁ D₂ D₃`. -/
def jacobianLinearMap (D₁ D₂ D₃ : Derivation K A A) (R : A →ₗ[K] A) :
    NambuJacobian D₁ D₂ D₃ →ₗ[K] NambuJacobian D₁ D₂ D₃ where
  toFun a := NambuJacobian.ofVal (R a.toVal)
  map_add' a b := NambuJacobian.ext (map_add R a.toVal b.toVal)
  map_smul' c a := NambuJacobian.ext (map_smul R c a.toVal)

/-- Unapplied formula for `jacobianLinearMap`. -/
theorem jacobianLinearMap_def (D₁ D₂ D₃ : Derivation K A A) (R : A →ₗ[K] A) :
    ⇑(jacobianLinearMap D₁ D₂ D₃ R) = fun a ↦ NambuJacobian.ofVal (R a.toVal) := by rfl

@[simp, grind =]
theorem jacobianLinearMap_apply (D₁ D₂ D₃ : Derivation K A A) (R : A →ₗ[K] A)
    (a : NambuJacobian D₁ D₂ D₃) :
    jacobianLinearMap D₁ D₂ D₃ R a = NambuJacobian.ofVal (R a.toVal) := by rfl

/-- Underlying value of `jacobianLinearMap D₁ D₂ D₃ R a` in `A`. -/
theorem toVal_jacobianLinearMap (D₁ D₂ D₃ : Derivation K A A) (R : A →ₗ[K] A)
    (a : NambuJacobian D₁ D₂ D₃) :
    (jacobianLinearMap D₁ D₂ D₃ R a).toVal = R a.toVal := by rfl

private theorem jacobian_toVal_add {D₁ D₂ D₃ : Derivation K A A}
    (a b : NambuJacobian D₁ D₂ D₃) :
    (a + b).toVal = a.toVal + b.toVal := by rfl

private theorem jacobian_toVal_sub {D₁ D₂ D₃ : Derivation K A A}
    (a b : NambuJacobian D₁ D₂ D₃) :
    (a - b).toVal = a.toVal - b.toVal := by rfl

/-- Equivalence between `IsReynoldsOperator K 3 (jacobianLinearMap D₁ D₂ D₃ R)` and the
slot-update Reynolds equation for `FilippovAlgebra.jacobianThreeLieBracket D₁ D₂ D₃` on `A`. -/
theorem isReynoldsOperator_jacobianThreeLie_iff_raw (D₁ D₂ D₃ : Derivation K A A)
    [Derivation.IsPairwiseCommuting3 D₁ D₂ D₃] (R : A →ₗ[K] A) :
    IsReynoldsOperator K 3 (jacobianLinearMap D₁ D₂ D₃ R) ↔
      ∀ x : Fin 3 → A,
        FilippovAlgebra.jacobianThreeLieBracket D₁ D₂ D₃ (R ∘ x) =
          ∑ i : Fin 3,
            R (FilippovAlgebra.jacobianThreeLieBracket D₁ D₂ D₃
              (Function.update (R ∘ x) i (x i))) -
            R (FilippovAlgebra.jacobianThreeLieBracket D₁ D₂ D₃ (R ∘ x)) := by
  rw [isReynoldsOperator_iff_update]
  constructor
  · intro h x
    have hx := congrArg NambuJacobian.toVal (h fun i ↦ NambuJacobian.ofVal (x i))
    rw [Fin.sum_univ_three] at hx ⊢
    simp only [jacobian_toVal_sub, jacobian_toVal_add, toVal_jacobianLinearMap,
      NambuJacobian.toVal_filippovBracket] at hx
    have hcomp : NambuJacobian.toVal ∘
        (jacobianLinearMap D₁ D₂ D₃ R ∘ fun i ↦
          (NambuJacobian.ofVal (x i) : NambuJacobian D₁ D₂ D₃)) = R ∘ x := by ext i; rfl
    have hupd : ∀ i : Fin 3,
        NambuJacobian.toVal ∘
          Function.update (jacobianLinearMap D₁ D₂ D₃ R ∘ fun j ↦
            (NambuJacobian.ofVal (x j) : NambuJacobian D₁ D₂ D₃)) i
              (NambuJacobian.ofVal (x i)) =
          Function.update (R ∘ x) i (x i) := by
      intro i; ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
    simp only [hcomp, hupd] at hx
    exact hx
  · intro h y
    apply NambuJacobian.ext
    have hy := h (NambuJacobian.toVal ∘ y)
    rw [Fin.sum_univ_three] at hy ⊢
    simp only [jacobian_toVal_sub, jacobian_toVal_add, toVal_jacobianLinearMap,
      NambuJacobian.toVal_filippovBracket]
    have hcomp : NambuJacobian.toVal ∘ (jacobianLinearMap D₁ D₂ D₃ R ∘ y) =
        R ∘ (NambuJacobian.toVal ∘ y) := by ext i; rfl
    have hupd : ∀ i : Fin 3,
        NambuJacobian.toVal ∘
          Function.update (jacobianLinearMap D₁ D₂ D₃ R ∘ y) i (y i) =
          Function.update (R ∘ (NambuJacobian.toVal ∘ y)) i (y i).toVal := by
      intro i; ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
    simp only [hcomp, hupd]
    exact hy

/-- When `R` is an associative Reynolds operator commuting with three pairwise commuting
derivations `D₁, D₂, D₃`, the scaled operator `(2 : K) • R` is unconditionally a `3`-Lie Reynolds
operator on `NambuJacobian D₁ D₂ D₃`. -/
theorem isReynoldsOperator_two_smul_jacobianThreeLie (D₁ D₂ D₃ : Derivation K A A)
    [Derivation.IsPairwiseCommuting3 D₁ D₂ D₃] {R : A →ₗ[K] A}
    (hR : IsAssocReynolds K R)
    (hR₁ : R ∘ₗ D₁.toLinearMap = D₁.toLinearMap ∘ₗ R)
    (hR₂ : R ∘ₗ D₂.toLinearMap = D₂.toLinearMap ∘ₗ R)
    (hR₃ : R ∘ₗ D₃.toLinearMap = D₃.toLinearMap ∘ₗ R) :
    IsReynoldsOperator K 3 (jacobianLinearMap D₁ D₂ D₃ ((2 : K) • R)) := by
  rw [isReynoldsOperator_jacobianThreeLie_iff_raw]
  intro x
  simp only [FilippovAlgebra.jacobianThreeLieBracket_def]
  exact threeRowDetBracket_comp_two_smul_reynolds_eq hR hR₁ hR₂ hR₃ x

/-- Sharp characterization for `R` itself on `NambuJacobian D₁ D₂ D₃`: under
`IsAssocReynolds K R` and `R` commuting with `D₁, D₂, D₃`, `R` is a `3`-Lie Reynolds operator if
and only if `R (jacobianThreeLieBracket D₁ D₂ D₃ (R ∘ x)) = 0` for all `x : Fin 3 → A`. -/
theorem isReynoldsOperator_jacobianThreeLie_iff (D₁ D₂ D₃ : Derivation K A A)
    [Derivation.IsPairwiseCommuting3 D₁ D₂ D₃] {R : A →ₗ[K] A}
    (hR : IsAssocReynolds K R)
    (hR₁ : R ∘ₗ D₁.toLinearMap = D₁.toLinearMap ∘ₗ R)
    (hR₂ : R ∘ₗ D₂.toLinearMap = D₂.toLinearMap ∘ₗ R)
    (hR₃ : R ∘ₗ D₃.toLinearMap = D₃.toLinearMap ∘ₗ R) :
    IsReynoldsOperator K 3 (jacobianLinearMap D₁ D₂ D₃ R) ↔
      ∀ x : Fin 3 → A, R (FilippovAlgebra.jacobianThreeLieBracket D₁ D₂ D₃ (R ∘ x)) = 0 := by
  rw [isReynoldsOperator_jacobianThreeLie_iff_raw]
  refine forall_congr' fun x ↦ ?_
  have hdet := threeRowDetBracket_comp_reynolds_eq hR hR₁ hR₂ hR₃ x
  rw [← FilippovAlgebra.jacobianThreeLieBracket_def D₁ D₂ D₃] at hdet
  set S : A :=
    ∑ i : Fin 3,
      R (FilippovAlgebra.jacobianThreeLieBracket D₁ D₂ D₃ (Function.update (R ∘ x) i (x i)))
  set w : A := R (FilippovAlgebra.jacobianThreeLieBracket D₁ D₂ D₃ (R ∘ x))
  have hdet' : FilippovAlgebra.jacobianThreeLieBracket D₁ D₂ D₃ (R ∘ x) = S - (w + w) := by
    simpa [S, w, two_smul] using hdet
  constructor <;> intro h
  · have heq : S - (w + w) = S - w := hdet'.symm.trans h
    refine sub_eq_zero.mp ?_
    calc
      w - 0 = (S - w) - (S - (w + w)) := by abel
      _ = 0 := by rw [heq, sub_self]
  · rw [hdet', h, add_zero]

end JacobianReynolds

/-! ### 6. Finite-Dimensional Commutative Algebra Realizations, Counterexamples, and Witnesses -/

/-- The truncated cubic polynomial algebra `A[ε] / (ε³)` over a commutative ring `A`, represented
by its three coefficient coordinates `c0, c1, c2 : A`. Iterating `TruncPoly3` produces the
`9`-dimensional bivariate algebra `TruncBivar K = K[s, t]/(s³, t³)` and the `27`-dimensional
trivariate algebra `TruncTrivar K = K[x, y, z]/(x³, y³, z³)`. -/
structure TruncPoly3 (A : Type*) where
  /-- Constant coefficient (degree `0`). -/
  c0 : A
  /-- Linear coefficient (degree `1`). -/
  c1 : A
  /-- Quadratic coefficient (degree `2`). -/
  c2 : A

/-- The `9`-dimensional finite-dimensional commutative algebra `K[s, t] / (s³, t³)`. -/
abbrev TruncBivar (K : Type*) := TruncPoly3 (TruncPoly3 K)

/-- The `27`-dimensional finite-dimensional commutative algebra `K[x, y, z] / (x³, y³, z³)`. -/
abbrev TruncTrivar (K : Type*) := TruncPoly3 (TruncPoly3 (TruncPoly3 K))

namespace TruncPoly3
section RingAndAlgebra
variable {K A : Type*}

@[ext]
theorem ext {a b : TruncPoly3 A} (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2) :
    a = b := by
  cases a; cases b; congr

/-- Zero element of `TruncPoly3 A`. -/
instance [CommRing A] : Zero (TruncPoly3 A) := ⟨⟨0, 0, 0⟩⟩
/-- Multiplicative identity element of `TruncPoly3 A`. -/
instance [CommRing A] : One (TruncPoly3 A) := ⟨⟨1, 0, 0⟩⟩
/-- Coefficientwise addition on `TruncPoly3 A`. -/
instance [CommRing A] : Add (TruncPoly3 A) :=
  ⟨fun a b ↦ ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2⟩⟩
/-- Coefficientwise negation on `TruncPoly3 A`. -/
instance [CommRing A] : Neg (TruncPoly3 A) := ⟨fun a ↦ ⟨-a.c0, -a.c1, -a.c2⟩⟩
/-- Coefficientwise subtraction on `TruncPoly3 A`. -/
instance [CommRing A] : Sub (TruncPoly3 A) :=
  ⟨fun a b ↦ ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2⟩⟩
/-- Truncated polynomial multiplication modulo `ε³` on `TruncPoly3 A`. -/
instance [CommRing A] : Mul (TruncPoly3 A) :=
  ⟨fun a b ↦ ⟨a.c0 * b.c0, a.c0 * b.c1 + a.c1 * b.c0, a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0⟩⟩

@[simp] theorem c0_zero [CommRing A] : (0 : TruncPoly3 A).c0 = 0 := rfl
@[simp] theorem c1_zero [CommRing A] : (0 : TruncPoly3 A).c1 = 0 := rfl
@[simp] theorem c2_zero [CommRing A] : (0 : TruncPoly3 A).c2 = 0 := rfl
@[simp] theorem c0_one [CommRing A] : (1 : TruncPoly3 A).c0 = 1 := rfl
@[simp] theorem c1_one [CommRing A] : (1 : TruncPoly3 A).c1 = 0 := rfl
@[simp] theorem c2_one [CommRing A] : (1 : TruncPoly3 A).c2 = 0 := rfl
@[simp] theorem c0_add [CommRing A] (a b : TruncPoly3 A) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem c1_add [CommRing A] (a b : TruncPoly3 A) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem c2_add [CommRing A] (a b : TruncPoly3 A) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem c0_neg [CommRing A] (a : TruncPoly3 A) : (-a).c0 = -a.c0 := rfl
@[simp] theorem c1_neg [CommRing A] (a : TruncPoly3 A) : (-a).c1 = -a.c1 := rfl
@[simp] theorem c2_neg [CommRing A] (a : TruncPoly3 A) : (-a).c2 = -a.c2 := rfl
@[simp] theorem c0_sub [CommRing A] (a b : TruncPoly3 A) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem c1_sub [CommRing A] (a b : TruncPoly3 A) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem c2_sub [CommRing A] (a b : TruncPoly3 A) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] theorem c0_mul [CommRing A] (a b : TruncPoly3 A) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] theorem c1_mul [CommRing A] (a b : TruncPoly3 A) :
    (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] theorem c2_mul [CommRing A] (a b : TruncPoly3 A) :
    (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 := rfl

/-- Commutative associative unital ring structure on `A[ε] / (ε³)`. -/
instance [CommRing A] : CommRing (TruncPoly3 A) where
  add_assoc _ _ _ := by ext <;> simp [add_assoc]
  zero_add _ := by ext <;> simp
  add_zero _ := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := by ext <;> simp
  sub_eq_add_neg _ _ := by ext <;> simp [sub_eq_add_neg]
  add_comm _ _ := by ext <;> simp [add_comm]
  left_distrib _ _ _ := by ext <;> simp <;> ring
  right_distrib _ _ _ := by ext <;> simp <;> ring
  zero_mul _ := by ext <;> simp
  mul_zero _ := by ext <;> simp
  mul_assoc _ _ _ := by ext <;> simp <;> ring
  one_mul _ := by ext <;> simp
  mul_one _ := by ext <;> simp
  mul_comm _ _ := by ext <;> simp <;> ring

/-- Canonical `K`-algebra structure on `TruncPoly3 A` induced by `[Algebra K A]`. -/
instance [CommRing K] [CommRing A] [Algebra K A] : Algebra K (TruncPoly3 A) :=
  RingHom.toAlgebra
    { toFun := fun c ↦ ⟨algebraMap K A c, 0, 0⟩
      map_one' := ext (map_one _) rfl rfl
      map_mul' := fun x y ↦ ext (map_mul _ _ _) (by simp) (by simp)
      map_zero' := ext (map_zero _) rfl rfl
      map_add' := fun x y ↦ ext (map_add _ _ _) (by simp) (by simp) }

@[simp] theorem c0_algebraMap [CommRing K] [CommRing A] [Algebra K A] (c : K) :
    (algebraMap K (TruncPoly3 A) c).c0 = algebraMap K A c := by rfl
@[simp] theorem c1_algebraMap [CommRing K] [CommRing A] [Algebra K A] (c : K) :
    (algebraMap K (TruncPoly3 A) c).c1 = 0 := by rfl
@[simp] theorem c2_algebraMap [CommRing K] [CommRing A] [Algebra K A] (c : K) :
    (algebraMap K (TruncPoly3 A) c).c2 = 0 := by rfl

@[simp] theorem c0_smul [CommRing K] [CommRing A] [Algebra K A] (c : K) (a : TruncPoly3 A) :
    (c • a).c0 = c • a.c0 := by simp [Algebra.smul_def]
@[simp] theorem c1_smul [CommRing K] [CommRing A] [Algebra K A] (c : K) (a : TruncPoly3 A) :
    (c • a).c1 = c • a.c1 := by simp [Algebra.smul_def]
@[simp] theorem c2_smul [CommRing K] [CommRing A] [Algebra K A] (c : K) (a : TruncPoly3 A) :
    (c • a).c2 = c • a.c2 := by simp [Algebra.smul_def]

/-- Coordinatewise `K`-linear equivalence `TruncPoly3 A ≃ₗ[K] (Fin 3 → A)`. -/
def linearEquiv (K A : Type*) [CommRing K] [CommRing A] [Algebra K A] :
    TruncPoly3 A ≃ₗ[K] (Fin 3 → A) where
  toFun a := ![a.c0, a.c1, a.c2]
  invFun v := ⟨v 0, v 1, v 2⟩
  left_inv _ := rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl
  map_smul' _ _ := by ext i; fin_cases i <;> simp

/-- `TruncPoly3 A` is a finite `K`-module whenever `A` is a finite `K`-module. -/
instance [CommRing K] [CommRing A] [Algebra K A] [Module.Finite K A] :
    Module.Finite K (TruncPoly3 A) :=
  Module.Finite.equiv (linearEquiv K A).symm

/-- Lift any `K`-linear endomorphism `T : A →ₗ[K] A` coefficientwise to `TruncPoly3 A`. -/
def mapLin [CommRing K] [CommRing A] [Algebra K A] (T : A →ₗ[K] A) :
    TruncPoly3 A →ₗ[K] TruncPoly3 A where
  toFun a := ⟨T a.c0, T a.c1, T a.c2⟩
  map_add' _ _ := ext (map_add T _ _) (map_add T _ _) (map_add T _ _)
  map_smul' _ _ := ext (by simp) (by simp) (by simp)

@[simp] theorem mapLin_apply [CommRing K] [CommRing A] [Algebra K A] (T : A →ₗ[K] A)
    (a : TruncPoly3 A) : mapLin T a = ⟨T a.c0, T a.c1, T a.c2⟩ := by rfl

/-- Coefficientwise lift preserves associative Reynolds operators. -/
theorem isAssocReynolds_mapLin [CommRing K] [CommRing A] [Algebra K A] {R : A →ₗ[K] A}
    (hR : IsAssocReynolds K R) : IsAssocReynolds K (mapLin R) := by
  intro a b
  ext
  · simp only [mapLin_apply, c0_mul, c0_add, c0_sub]
    exact hR a.c0 b.c0
  · simp only [mapLin_apply, c1_mul, c0_mul, c1_add, c1_sub, c0_add, c0_sub]
    conv_lhs => rw [hR a.c0 b.c1, hR a.c1 b.c0, ← map_add]
    congr 1; ring
  · simp only [mapLin_apply, c2_mul, c1_mul, c0_mul, c2_add, c2_sub, c1_add, c1_sub,
      c0_add, c0_sub]
    conv_lhs => rw [hR a.c0 b.c2, hR a.c1 b.c1, hR a.c2 b.c0, ← map_add, ← map_add]
    congr 1; ring

/-- Lift a derivation `D : Derivation K A A` coefficientwise to `TruncPoly3 A`. -/
def mapDeriv [CommRing K] [CommRing A] [Algebra K A] (D : Derivation K A A) :
    Derivation K (TruncPoly3 A) (TruncPoly3 A) where
  toLinearMap := mapLin D.toLinearMap
  map_one_eq_zero' := ext (D.map_one_eq_zero) (map_zero D) (map_zero D)
  leibniz' a b := by
    ext <;> simp [Derivation.leibniz, smul_eq_mul] <;> ring

@[simp] theorem mapDeriv_apply [CommRing K] [CommRing A] [Algebra K A] (D : Derivation K A A)
    (a : TruncPoly3 A) : mapDeriv D a = ⟨D a.c0, D a.c1, D a.c2⟩ := by rfl

/-- Outer nilpotent derivation `ε² ∂/∂ε : ⟨a₀, a₁, a₂⟩ ↦ ⟨0, 0, a₁⟩` on `TruncPoly3 A`. -/
def sqDerivOuter [CommRing K] [CommRing A] [Algebra K A] :
    Derivation K (TruncPoly3 A) (TruncPoly3 A) where
  toFun a := ⟨0, 0, a.c1⟩
  map_add' _ _ := ext (by simp) (by simp) rfl
  map_smul' _ _ := ext (by simp) (by simp) (by simp)
  map_one_eq_zero' := rfl
  leibniz' _ _ := ext (by simp) (by simp) (by simp [smul_eq_mul]; ring)

@[simp] theorem sqDerivOuter_apply [CommRing K] [CommRing A] [Algebra K A] (a : TruncPoly3 A) :
    sqDerivOuter (K := K) a = ⟨0, 0, a.c1⟩ := by rfl

/-- Outer Euler derivation `ε ∂/∂ε : ⟨a₀, a₁, a₂⟩ ↦ ⟨0, a₁, 2 • a₂⟩` on `TruncPoly3 A`. -/
def eulerDerivOuter [CommRing K] [CommRing A] [Algebra K A] :
    Derivation K (TruncPoly3 A) (TruncPoly3 A) where
  toFun a := ⟨0, a.c1, (2 : K) • a.c2⟩
  map_add' _ _ := ext (by simp) rfl (smul_add _ _ _)
  map_smul' _ _ := ext (by simp) (by simp) (by simp only [c2_smul]; exact smul_comm _ _ _)
  map_one_eq_zero' := ext rfl rfl (smul_zero _)
  leibniz' _ _ := ext (by simp) (by dsimp; simp; ring) (by
    dsimp; simp only [two_smul]; ring)

@[simp] theorem eulerDerivOuter_apply [CommRing K] [CommRing A] [Algebra K A] (a : TruncPoly3 A) :
    eulerDerivOuter (K := K) a = ⟨0, a.c1, (2 : K) • a.c2⟩ := by rfl

/-- Integration Reynolds operator `∫₀^ε : ⟨a₀, a₁, a₂⟩ ↦ ⟨0, a₀, (2 : ℝ)⁻¹ • a₁⟩` on
`TruncPoly3 A` over an `ℝ`-algebra `A`. -/
noncomputable def intReynolds [CommRing A] [Algebra ℝ A] : TruncPoly3 A →ₗ[ℝ] TruncPoly3 A where
  toFun a := ⟨0, a.c0, (2 : ℝ)⁻¹ • a.c1⟩
  map_add' _ _ := ext (by simp) rfl (smul_add _ _ _)
  map_smul' _ _ :=
    ext (by simp) (by simp) (by simp only [c1_smul, c2_smul]; exact smul_comm _ _ _)

@[simp] theorem intReynolds_apply [CommRing A] [Algebra ℝ A] (a : TruncPoly3 A) :
    intReynolds a = ⟨0, a.c0, (2 : ℝ)⁻¹ • a.c1⟩ := by rfl

/-- `intReynolds` is an associative Reynolds operator on `TruncPoly3 A`. -/
theorem isAssocReynolds_intReynolds [CommRing A] [Algebra ℝ A] :
    IsAssocReynolds ℝ (intReynolds (A := A)) := by
  intro a b
  ext
  · simp
  · simp
  · simp only [intReynolds_apply, c2_mul, c1_sub, c1_add, c1_mul, c0_mul, c0_sub, c0_add,
      zero_mul, mul_zero, zero_add, add_zero, sub_zero, Algebra.smul_def]
    have h2 : (algebraMap ℝ A) (2 : ℝ)⁻¹ * (a.c0 * b.c0 + a.c0 * b.c0) = a.c0 * b.c0 := by
      have hmul : (algebraMap ℝ A) (2 : ℝ)⁻¹ * (algebraMap ℝ A) 2 = 1 := by
        rw [← map_mul]; norm_num
      calc
        (algebraMap ℝ A) (2 : ℝ)⁻¹ * (a.c0 * b.c0 + a.c0 * b.c0)
          = ((algebraMap ℝ A) (2 : ℝ)⁻¹ * (algebraMap ℝ A) 2) * (a.c0 * b.c0) := by
              rw [map_ofNat]; ring
        _ = a.c0 * b.c0 := by rw [hmul, one_mul]
    exact h2.symm

/-- Degree-averaging associative Reynolds operator `⟨a₀, a₁, a₂⟩ ↦ ⟨a₀, (1/2) a₁, (1/3) a₂⟩` on
`TruncPoly3 ℝ`. -/
noncomputable def avgReynolds1 : TruncPoly3 ℝ →ₗ[ℝ] TruncPoly3 ℝ where
  toFun a := ⟨a.c0, (2 : ℝ)⁻¹ * a.c1, (3 : ℝ)⁻¹ * a.c2⟩
  map_add' _ _ := ext rfl (mul_add _ _ _) (mul_add _ _ _)
  map_smul' _ _ := ext rfl (by simp [mul_left_comm]) (by simp [mul_left_comm])

@[simp] theorem avgReynolds1_apply (a : TruncPoly3 ℝ) :
    avgReynolds1 a = ⟨a.c0, (2 : ℝ)⁻¹ * a.c1, (3 : ℝ)⁻¹ * a.c2⟩ := by rfl

/-- `avgReynolds1` is a non-scalar associative Reynolds operator on `TruncPoly3 ℝ`. -/
theorem isAssocReynolds_avgReynolds1 : IsAssocReynolds ℝ avgReynolds1 := by
  intro a b
  ext <;> simp <;> ring

end RingAndAlgebra
end TruncPoly3

section ConcreteCounterexamplesAndWitnesses

/-- Concrete counterexample on the `9`-dimensional commutative `ℝ`-algebra `TruncBivar ℝ`
(`ℝ[s, t]/(s³, t³)`) showing that vanishing of the bare determinant `det[f(u); D(R u); R u]` is
not necessary for `R` to be a `3`-Lie Reynolds operator on `TraceDerivationThreeLie`: with
`D = s² ∂/∂s`, `R = ∫₀^t`, and `f(u) = (u.c1).c0`, all hypotheses hold and `R` is a `3`-Lie
Reynolds operator on the non-abelian `TraceDerivationThreeLie`, yet at `(t, 1, s)` the bare
determinant equals `-s² t² ≠ 0`. -/
theorem prop46_printed_necessity_counterexample :
    ∃ (D : Derivation ℝ (TruncBivar ℝ) (TruncBivar ℝ))
      (f : TruncBivar ℝ →ₗ[ℝ] ℝ)
      (R : TruncBivar ℝ →ₗ[ℝ] TruncBivar ℝ)
      (hf : FilippovAlgebra.IsDerivationTrace D f),
      let _ : Fact (FilippovAlgebra.IsDerivationTrace D f) := ⟨hf⟩
      IsAssocReynolds ℝ R ∧
        D.toLinearMap ∘ₗ R = R ∘ₗ D.toLinearMap ∧
        (∃ u : Fin 3 → TruncBivar ℝ, FilippovAlgebra.traceDerivationBracket D f u ≠ 0) ∧
        IsReynoldsOperator ℝ 3 (traceDerivationLinearMap D f R) ∧
        ∃ x y z : TruncBivar ℝ,
          FilippovAlgebra.threeRowDetBracket ((Algebra.linearMap ℝ (TruncBivar ℝ)).comp f)
            (D.toLinearMap ∘ₗ R) R ![x, y, z] ≠ 0 := by
  let D : Derivation ℝ (TruncBivar ℝ) (TruncBivar ℝ) :=
    TruncPoly3.mapDeriv TruncPoly3.sqDerivOuter
  let f : TruncBivar ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun a ↦ a.c1.c0
      map_add' := fun _ _ ↦ by simp
      map_smul' := fun _ _ ↦ by simp }
  let R : TruncBivar ℝ →ₗ[ℝ] TruncBivar ℝ := TruncPoly3.intReynolds
  have hf : FilippovAlgebra.IsDerivationTrace D f := by
    rw [FilippovAlgebra.isDerivationTrace_iff]
    intro a b; change (D a * b).c1.c0 = (a * D b).c1.c0; simp [D]
  have hDR : D.toLinearMap ∘ₗ R = R ∘ₗ D.toLinearMap := by
    ext a <;> simp [D, R]
  let _ : Fact (FilippovAlgebra.IsDerivationTrace D f) := ⟨hf⟩
  let t : TruncBivar ℝ := ⟨0, 1, 0⟩
  let s : TruncBivar ℝ := ⟨⟨0, 1, 0⟩, 0, 0⟩
  refine ⟨D, f, R, hf, TruncPoly3.isAssocReynolds_intReynolds, hDR, ?_, ?_, ?_⟩
  · refine ⟨![t, 1, s], fun h ↦ ?_⟩
    have hc := congrArg (fun a : TruncBivar ℝ ↦ a.c0.c2) h
    rw [FilippovAlgebra.traceDerivationBracket_triple] at hc
    simp [D, f, t, s] at hc
  · rw [isReynoldsOperator_traceDerivationThreeLie_iff D f TruncPoly3.isAssocReynolds_intReynolds
      hDR]
    intro x y z
    have hR0 : ∀ u v : TruncBivar ℝ,
        TruncPoly3.intReynolds (D (TruncPoly3.intReynolds u) * TruncPoly3.intReynolds v) = 0 := by
      intro u v; ext <;> simp [D]
    rw [FilippovAlgebra.threeRowDetBracket_triple]
    simp only [LinearMap.comp_apply, Algebra.linearMap_apply, Derivation.coeFn_coe,
      ← Algebra.smul_def, map_add, map_sub, map_smul, hR0, sub_zero, smul_zero, add_zero]
  · refine ⟨t, 1, s, fun h ↦ ?_⟩
    have hc := congrArg (fun a : TruncBivar ℝ ↦ a.c2.c2) h
    rw [FilippovAlgebra.threeRowDetBracket_triple] at hc
    simp [D, f, R, t, s] at hc

/-- Concrete counterexample on the `9`-dimensional commutative `ℝ`-algebra `TruncBivar ℝ`
(`ℝ[x, y]/(x³, y³)`) showing that an unscaled associative Reynolds operator commuting with two
commuting derivations need not be a `3`-Lie Reynolds operator on `WronskianThreeLie`: with
`R = LinearMap.id`, `D₁ = x² ∂/∂x`, and `D₂ = y² ∂/∂y`, all hypotheses hold and
`⟦1, x, y⟧ = x² y² ≠ 0`, yet `R` fails the `3`-Lie Reynolds identity. -/
theorem prop49_printed_counterexample :
    let D₁ : Derivation ℝ (TruncBivar ℝ) (TruncBivar ℝ) :=
      TruncPoly3.mapDeriv TruncPoly3.sqDerivOuter
    let D₂ : Derivation ℝ (TruncBivar ℝ) (TruncBivar ℝ) := TruncPoly3.sqDerivOuter
    let R : TruncBivar ℝ →ₗ[ℝ] TruncBivar ℝ := LinearMap.id
    let hcomm : Commute D₁.toLinearMap D₂.toLinearMap := by
      ext a <;> simp [D₁, D₂]
    let _ : Fact (Commute D₁.toLinearMap D₂.toLinearMap) := ⟨hcomm⟩
    IsAssocReynolds ℝ R ∧
      R ∘ₗ D₁.toLinearMap = D₁.toLinearMap ∘ₗ R ∧
      R ∘ₗ D₂.toLinearMap = D₂.toLinearMap ∘ₗ R ∧
      FilippovAlgebra.wronskianThreeLieBracket D₁ D₂
        ![1, ⟨⟨0, 1, 0⟩, 0, 0⟩, ⟨0, 1, 0⟩] ≠ 0 ∧
      ¬ IsReynoldsOperator ℝ 3 (wronskianLinearMap D₁ D₂ R) := by
  let D₁ : Derivation ℝ (TruncBivar ℝ) (TruncBivar ℝ) :=
    TruncPoly3.mapDeriv TruncPoly3.sqDerivOuter
  let D₂ : Derivation ℝ (TruncBivar ℝ) (TruncBivar ℝ) := TruncPoly3.sqDerivOuter
  let R : TruncBivar ℝ →ₗ[ℝ] TruncBivar ℝ := LinearMap.id
  have hcomm : Commute D₁.toLinearMap D₂.toLinearMap := by ext a <;> simp [D₁, D₂]
  let _ : Fact (Commute D₁.toLinearMap D₂.toLinearMap) := ⟨hcomm⟩
  have hbr : FilippovAlgebra.wronskianThreeLieBracket D₁ D₂
      ![1, ⟨⟨0, 1, 0⟩, 0, 0⟩, ⟨0, 1, 0⟩] ≠ 0 := by
    intro h
    have hc := congrArg (fun a : TruncBivar ℝ ↦ a.c2.c2) h
    rw [FilippovAlgebra.wronskianThreeLieBracket_triple] at hc
    simp [D₁, D₂] at hc
  refine ⟨isAssocReynolds_id, rfl, rfl, hbr, fun hrey ↦ ?_⟩
  rw [isReynoldsOperator_wronskianThreeLie_iff D₁ D₂ isAssocReynolds_id rfl rfl] at hrey
  exact hbr (hrey ![1, ⟨⟨0, 1, 0⟩, 0, 0⟩, ⟨0, 1, 0⟩])

/-- Concrete counterexample on the `27`-dimensional commutative `ℝ`-algebra `TruncTrivar ℝ`
(`ℝ[x, y, z]/(x³, y³, z³)`) showing that an unscaled associative Reynolds operator commuting with
three pairwise commuting derivations need not be a `3`-Lie Reynolds operator on `NambuJacobian`:
with `R = LinearMap.id` and `D₁ = x² ∂/∂x, D₂ = y² ∂/∂y, D₃ = z² ∂/∂z`, all hypotheses hold and
`⟦x, y, z⟧ = x² y² z² ≠ 0`, yet `R` fails the `3`-Lie Reynolds identity. -/
theorem prop411_printed_counterexample :
    let D₁ : Derivation ℝ (TruncTrivar ℝ) (TruncTrivar ℝ) :=
      TruncPoly3.mapDeriv (TruncPoly3.mapDeriv TruncPoly3.sqDerivOuter)
    let D₂ : Derivation ℝ (TruncTrivar ℝ) (TruncTrivar ℝ) :=
      TruncPoly3.mapDeriv TruncPoly3.sqDerivOuter
    let D₃ : Derivation ℝ (TruncTrivar ℝ) (TruncTrivar ℝ) := TruncPoly3.sqDerivOuter
    let R : TruncTrivar ℝ →ₗ[ℝ] TruncTrivar ℝ := LinearMap.id
    let hcomm : Derivation.IsPairwiseCommuting3 D₁ D₂ D₃ :=
      FilippovAlgebra.isPairwiseCommuting3_of_commute
        (by ext a <;> simp [D₁, D₂]) (by ext a <;> simp [D₁, D₃]) (by ext a <;> simp [D₂, D₃])
    let _ : Derivation.IsPairwiseCommuting3 D₁ D₂ D₃ := hcomm
    IsAssocReynolds ℝ R ∧
      R ∘ₗ D₁.toLinearMap = D₁.toLinearMap ∘ₗ R ∧
      R ∘ₗ D₂.toLinearMap = D₂.toLinearMap ∘ₗ R ∧
      R ∘ₗ D₃.toLinearMap = D₃.toLinearMap ∘ₗ R ∧
      FilippovAlgebra.jacobianThreeLieBracket D₁ D₂ D₃
        ![⟨⟨⟨0, 1, 0⟩, 0, 0⟩, 0, 0⟩, ⟨⟨0, 1, 0⟩, 0, 0⟩, ⟨0, 1, 0⟩] ≠ 0 ∧
      ¬ IsReynoldsOperator ℝ 3 (jacobianLinearMap D₁ D₂ D₃ R) := by
  let D₁ : Derivation ℝ (TruncTrivar ℝ) (TruncTrivar ℝ) :=
    TruncPoly3.mapDeriv (TruncPoly3.mapDeriv TruncPoly3.sqDerivOuter)
  let D₂ : Derivation ℝ (TruncTrivar ℝ) (TruncTrivar ℝ) :=
    TruncPoly3.mapDeriv TruncPoly3.sqDerivOuter
  let D₃ : Derivation ℝ (TruncTrivar ℝ) (TruncTrivar ℝ) := TruncPoly3.sqDerivOuter
  let R : TruncTrivar ℝ →ₗ[ℝ] TruncTrivar ℝ := LinearMap.id
  have hcomm : Derivation.IsPairwiseCommuting3 D₁ D₂ D₃ :=
    FilippovAlgebra.isPairwiseCommuting3_of_commute
      (by ext a <;> simp [D₁, D₂]) (by ext a <;> simp [D₁, D₃]) (by ext a <;> simp [D₂, D₃])
  let _ : Derivation.IsPairwiseCommuting3 D₁ D₂ D₃ := hcomm
  have hbr : FilippovAlgebra.jacobianThreeLieBracket D₁ D₂ D₃
      ![⟨⟨⟨0, 1, 0⟩, 0, 0⟩, 0, 0⟩, ⟨⟨0, 1, 0⟩, 0, 0⟩, ⟨0, 1, 0⟩] ≠ 0 := by
    intro h
    have hc := congrArg (fun a : TruncTrivar ℝ ↦ a.c2.c2.c2) h
    rw [FilippovAlgebra.jacobianThreeLieBracket_triple] at hc
    simp [D₁, D₂, D₃] at hc
  refine ⟨isAssocReynolds_id, rfl, rfl, rfl, hbr, fun hrey ↦ ?_⟩
  rw [isReynoldsOperator_jacobianThreeLie_iff D₁ D₂ D₃ isAssocReynolds_id rfl rfl rfl] at hrey
  exact hbr (hrey ![⟨⟨⟨0, 1, 0⟩, 0, 0⟩, 0, 0⟩, ⟨⟨0, 1, 0⟩, 0, 0⟩, ⟨0, 1, 0⟩])

/-- Genuine non-scalar intended-domain witness for the scaled Wronskian construction: on
`TruncBivar ℝ` with commuting Euler derivations `D₁ = s ∂/∂s` and `D₂ = t ∂/∂t`, the scaled
operator `2 • mapLin avgReynolds1` is a non-scalar, non-zero `3`-Lie Reynolds operator on the
non-abelian Wronskian `3`-Lie algebra `WronskianThreeLie ℝ (TruncBivar ℝ) D₁ D₂`. -/
theorem exists_nonScalar_wronskian_reynolds :
    let D₁ : Derivation ℝ (TruncBivar ℝ) (TruncBivar ℝ) :=
      TruncPoly3.mapDeriv TruncPoly3.eulerDerivOuter
    let D₂ : Derivation ℝ (TruncBivar ℝ) (TruncBivar ℝ) := TruncPoly3.eulerDerivOuter
    let R : TruncBivar ℝ →ₗ[ℝ] TruncBivar ℝ := TruncPoly3.mapLin TruncPoly3.avgReynolds1
    let R₂ : TruncBivar ℝ →ₗ[ℝ] TruncBivar ℝ := (2 : ℝ) • R
    let hcomm : Commute D₁.toLinearMap D₂.toLinearMap := by ext a <;> simp [D₁, D₂]
    let _ : Fact (Commute D₁.toLinearMap D₂.toLinearMap) := ⟨hcomm⟩
    IsAssocReynolds ℝ R ∧
      IsReynoldsOperator ℝ 3 (wronskianLinearMap D₁ D₂ R₂) ∧
      (∀ c : ℝ, R₂ ≠ c • LinearMap.id) ∧
      FilippovAlgebra.wronskianThreeLieBracket D₁ D₂
        ![1, ⟨⟨0, 1, 0⟩, 0, 0⟩, ⟨0, 1, 0⟩] ≠ 0 := by
  let D₁ : Derivation ℝ (TruncBivar ℝ) (TruncBivar ℝ) :=
    TruncPoly3.mapDeriv TruncPoly3.eulerDerivOuter
  let D₂ : Derivation ℝ (TruncBivar ℝ) (TruncBivar ℝ) := TruncPoly3.eulerDerivOuter
  let R : TruncBivar ℝ →ₗ[ℝ] TruncBivar ℝ := TruncPoly3.mapLin TruncPoly3.avgReynolds1
  let R₂ : TruncBivar ℝ →ₗ[ℝ] TruncBivar ℝ := (2 : ℝ) • R
  have hcomm : Commute D₁.toLinearMap D₂.toLinearMap := by ext a <;> simp [D₁, D₂]
  let _ : Fact (Commute D₁.toLinearMap D₂.toLinearMap) := ⟨hcomm⟩
  have hR : IsAssocReynolds ℝ R :=
    TruncPoly3.isAssocReynolds_mapLin TruncPoly3.isAssocReynolds_avgReynolds1
  have hR₁ : R ∘ₗ D₁.toLinearMap = D₁.toLinearMap ∘ₗ R := by ext a <;> simp [D₁, R] <;> ring
  have hR₂ : R ∘ₗ D₂.toLinearMap = D₂.toLinearMap ∘ₗ R := by ext a <;> simp [D₂, R]
  refine ⟨hR, isReynoldsOperator_two_smul_wronskianThreeLie D₁ D₂ hR hR₁ hR₂, ?_, ?_⟩
  · intro c hc
    have h0 := congrArg (fun T : TruncBivar ℝ →ₗ[ℝ] TruncBivar ℝ ↦ (T 1).c0.c0) hc
    have h1 := congrArg (fun T : TruncBivar ℝ →ₗ[ℝ] TruncBivar ℝ ↦
      (T ⟨⟨0, 1, 0⟩, 0, 0⟩).c0.c1) hc
    simp only [LinearMap.smul_apply, LinearMap.id_apply, TruncPoly3.c0_smul,
      TruncPoly3.mapLin_apply, TruncPoly3.c0_one, TruncPoly3.avgReynolds1_apply, smul_eq_mul,
      mul_one] at h0
    simp only [LinearMap.smul_apply, LinearMap.id_apply, TruncPoly3.c0_smul, TruncPoly3.c1_smul,
      TruncPoly3.mapLin_apply, TruncPoly3.avgReynolds1_apply, smul_eq_mul, mul_one] at h1
    rw [← h0] at h1
    norm_num at h1
  · intro h
    have hc := congrArg (fun a : TruncBivar ℝ ↦ a.c1.c1) h
    rw [FilippovAlgebra.wronskianThreeLieBracket_triple] at hc
    simp at hc

/-- Genuine non-scalar intended-domain witness for the scaled Jacobian construction: on
`TruncTrivar ℝ` with pairwise commuting Euler derivations `x ∂/∂x, y ∂/∂y, z ∂/∂z`, the scaled
operator `2 • mapLin (mapLin avgReynolds1)` is a non-scalar, non-zero `3`-Lie Reynolds operator
on the non-abelian Jacobian `3`-Lie algebra `NambuJacobian D₁ D₂ D₃`. -/
theorem exists_nonScalar_jacobian_reynolds :
    let D₁ : Derivation ℝ (TruncTrivar ℝ) (TruncTrivar ℝ) :=
      TruncPoly3.mapDeriv (TruncPoly3.mapDeriv TruncPoly3.eulerDerivOuter)
    let D₂ : Derivation ℝ (TruncTrivar ℝ) (TruncTrivar ℝ) :=
      TruncPoly3.mapDeriv TruncPoly3.eulerDerivOuter
    let D₃ : Derivation ℝ (TruncTrivar ℝ) (TruncTrivar ℝ) := TruncPoly3.eulerDerivOuter
    let R : TruncTrivar ℝ →ₗ[ℝ] TruncTrivar ℝ :=
      TruncPoly3.mapLin (TruncPoly3.mapLin TruncPoly3.avgReynolds1)
    let R₂ : TruncTrivar ℝ →ₗ[ℝ] TruncTrivar ℝ := (2 : ℝ) • R
    let hcomm : Derivation.IsPairwiseCommuting3 D₁ D₂ D₃ :=
      FilippovAlgebra.isPairwiseCommuting3_of_commute
        (by ext a <;> simp [D₁, D₂]) (by ext a <;> simp [D₁, D₃]) (by ext a <;> simp [D₂, D₃])
    let _ : Derivation.IsPairwiseCommuting3 D₁ D₂ D₃ := hcomm
    IsAssocReynolds ℝ R ∧
      IsReynoldsOperator ℝ 3 (jacobianLinearMap D₁ D₂ D₃ R₂) ∧
      (∀ c : ℝ, R₂ ≠ c • LinearMap.id) ∧
      FilippovAlgebra.jacobianThreeLieBracket D₁ D₂ D₃
        ![⟨⟨⟨0, 1, 0⟩, 0, 0⟩, 0, 0⟩, ⟨⟨0, 1, 0⟩, 0, 0⟩, ⟨0, 1, 0⟩] ≠ 0 := by
  let D₁ : Derivation ℝ (TruncTrivar ℝ) (TruncTrivar ℝ) :=
    TruncPoly3.mapDeriv (TruncPoly3.mapDeriv TruncPoly3.eulerDerivOuter)
  let D₂ : Derivation ℝ (TruncTrivar ℝ) (TruncTrivar ℝ) :=
    TruncPoly3.mapDeriv TruncPoly3.eulerDerivOuter
  let D₃ : Derivation ℝ (TruncTrivar ℝ) (TruncTrivar ℝ) := TruncPoly3.eulerDerivOuter
  let R : TruncTrivar ℝ →ₗ[ℝ] TruncTrivar ℝ :=
    TruncPoly3.mapLin (TruncPoly3.mapLin TruncPoly3.avgReynolds1)
  let R₂ : TruncTrivar ℝ →ₗ[ℝ] TruncTrivar ℝ := (2 : ℝ) • R
  have hcomm : Derivation.IsPairwiseCommuting3 D₁ D₂ D₃ :=
    FilippovAlgebra.isPairwiseCommuting3_of_commute
      (by ext a <;> simp [D₁, D₂]) (by ext a <;> simp [D₁, D₃]) (by ext a <;> simp [D₂, D₃])
  let _ : Derivation.IsPairwiseCommuting3 D₁ D₂ D₃ := hcomm
  have hR : IsAssocReynolds ℝ R :=
    TruncPoly3.isAssocReynolds_mapLin
      (TruncPoly3.isAssocReynolds_mapLin TruncPoly3.isAssocReynolds_avgReynolds1)
  have hR₁ : R ∘ₗ D₁.toLinearMap = D₁.toLinearMap ∘ₗ R := by ext a <;> simp [D₁, R] <;> ring
  have hR₂ : R ∘ₗ D₂.toLinearMap = D₂.toLinearMap ∘ₗ R := by ext a <;> simp [D₂, R]
  have hR₃ : R ∘ₗ D₃.toLinearMap = D₃.toLinearMap ∘ₗ R := by ext a <;> simp [D₃, R]
  refine ⟨hR, isReynoldsOperator_two_smul_jacobianThreeLie D₁ D₂ D₃ hR hR₁ hR₂ hR₃, ?_, ?_⟩
  · intro c hc
    have h0 := congrArg (fun T : TruncTrivar ℝ →ₗ[ℝ] TruncTrivar ℝ ↦ (T 1).c0.c0.c0) hc
    have h1 := congrArg (fun T : TruncTrivar ℝ →ₗ[ℝ] TruncTrivar ℝ ↦
      (T ⟨⟨⟨0, 1, 0⟩, 0, 0⟩, 0, 0⟩).c0.c0.c1) hc
    simp only [LinearMap.smul_apply, LinearMap.id_apply, TruncPoly3.c0_smul,
      TruncPoly3.mapLin_apply, TruncPoly3.c0_one, TruncPoly3.avgReynolds1_apply, smul_eq_mul,
      mul_one] at h0
    simp only [LinearMap.smul_apply, LinearMap.id_apply, TruncPoly3.c0_smul, TruncPoly3.c1_smul,
      TruncPoly3.mapLin_apply, TruncPoly3.avgReynolds1_apply, smul_eq_mul, mul_one] at h1
    rw [← h0] at h1
    norm_num at h1
  · intro h
    have hc := congrArg (fun a : TruncTrivar ℝ ↦ a.c1.c1.c1) h
    rw [FilippovAlgebra.jacobianThreeLieBracket_triple] at hc
    simp at hc

end ConcreteCounterexamplesAndWitnesses

end Papers.arxiv_2108_04407
