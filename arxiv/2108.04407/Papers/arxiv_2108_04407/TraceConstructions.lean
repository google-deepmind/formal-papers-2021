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

public import PaperLib.Algebra.Lie.FilippovAlgebra.TraceExtension
public import Papers.arxiv_2108_04407.ReynoldsOperator
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Trace Extensions of Reynolds Filippov Algebras

Formalization of Section 4.1 (`main.tex`, lines 940–1060) of
Shuai Hou and Yunhe Sheng, *Reynolds $n$-Lie algebras and NS-$n$-Lie algebras*,
`arXiv:2108.04407v2`, under standard Lean axioms.

Given an $n$-ary Reynolds Filippov ($n$-Lie) algebra `(L, [-, …, -], R)` over a commutative ring
`K` and a bracket-annihilating linear form `f : L →ₗ[K] K`
(`FilippovAlgebra.IsBracketTrace K n f`), we characterize when `R` is simultaneously a Reynolds
operator on the `(n + 1)`-ary trace-extended Filippov algebra `L_f`
(`FilippovAlgebra.traceExtendedFilippovAlgebra` and
`FilippovAlgebra.TraceExtendedFilippov`), expand the resulting induced `(n + 1)`-ary Filippov
bracket `{- , …, -}_R` explicitly in terms of `f`, `R`, and the original `n`-ary bracket, and work
out the complete polynomial system and two-branch matrix classification for the 3-dimensional
non-abelian Lie algebra of Example 4.4.

## Main declarations
- `Papers.arxiv_2108_04407.traceExtendedLinearMap`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_traceExtendedFilippov_iff_raw`
- `Papers.arxiv_2108_04407.traceExtension_reynolds_defect_eq`,
  `Papers.arxiv_2108_04407.traceExtension_reynolds_defect_eq_signed`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_traceExtension_iff`,
  `Papers.arxiv_2108_04407.isReynoldsOperator_traceExtendedFilippov_iff`,
  `Papers.arxiv_2108_04407.traceExtendedReynoldsFilippovAlgebra`
- `Papers.arxiv_2108_04407.snocDoubleRemoveNth`,
  `Papers.arxiv_2108_04407.reynoldsInducedBracket_traceExtension_eq_update`,
  `Papers.arxiv_2108_04407.reynoldsInducedBracket_traceExtension_eq_doubleRemove`,
  `Papers.arxiv_2108_04407.traceExtendedInducedReynoldsFilippovAlgebra`
- `Papers.arxiv_2108_04407.cor43PrintedBracket`,
  `Papers.arxiv_2108_04407.cor43PrintedBracket_not_alternating`
- `Papers.arxiv_2108_04407.Example44Lie`, `Papers.arxiv_2108_04407.example44Trace`,
  `Papers.arxiv_2108_04407.example44LinMap`,
  `Papers.arxiv_2108_04407.example44_isReynolds_lie_iff`,
  `Papers.arxiv_2108_04407.example44_isReynolds_threeLie_iff`,
  `Papers.arxiv_2108_04407.example44_simultaneous_reynolds_iff`,
  `Papers.arxiv_2108_04407.example44Matrix1`, `Papers.arxiv_2108_04407.example44Matrix2`

## Source correspondence
- Lemma 4.1 (``, ``, `main.tex` L946–952):
  connected directly to `FilippovAlgebra.IsBracketTrace`,
  `FilippovAlgebra.traceExtensionBracket`, `FilippovAlgebra.traceExtendedFilippovAlgebra`, and
  `FilippovAlgebra.TraceExtendedFilippov`, together with `traceExtendedLinearMap`,
  `val_traceExtendedFilippov_bracket_eq`, and `isReynoldsOperator_traceExtendedFilippov_iff_raw`.
- Theorem 4.2 (``, ``, `main.tex` L955–973):
  `traceExtension_reynolds_defect_eq`, `traceExtension_reynolds_defect_eq_signed`,
  `isReynoldsOperator_traceExtension_iff`, `isReynoldsOperator_traceExtension_iff_alt`,
  `isReynoldsOperator_traceExtendedFilippov_iff`, `traceExtendedReynoldsFilippovAlgebra`.
- Corollary 4.3 (``, `main.tex` L975–981):
  `traceExtendedInducedReynoldsFilippovAlgebra`,
  `reynoldsInducedBracket_traceExtension_eq_update`,
  `reynoldsInducedBracket_traceExtension_eq_doubleRemove` (repaired explicit expansion), and
  `cor43PrintedBracket` / `cor43PrintedBracket_not_alternating` (counterexample to the printed
  display formula).
- Example 4.4 (`main.tex` L983–1059): `Example44Lie`, `example44Trace`,
  `isBracketTrace_example44Trace`, `traceExtensionBracket_example44_basis`, `example44LinMap`,
  `example44_isReynolds_lie_iff`, `example44_isReynolds_threeLie_iff`,
  `example44_simultaneous_reynolds_iff`, `example44Matrix1`, `example44Matrix2`,
  `isSimultaneousReynolds_example44Matrix1`, `isSimultaneousReynolds_example44Matrix2`.

## Formalization Notes
- Corollary 4.3 (``, `main.tex` L978–979, `arXiv:2108.04407v2`):
  In the displayed expansion of the induced `(n + 1)`-Lie bracket `\{x_1, \dots, x_{n+1}\}_R`, the
  printed formula omits the sum `\sum_{i=1}^{n+1} (-1)^{i-1} f(x_i) [Rx_1, \dots, \widehat{Rx_i},
  \dots, Rx_{n+1}]`, writes `+` instead of `-` before `\sum_{j=1}^{n+1} (-1)^{j-1} f(Rx_j)
  [Rx_1, \dots, \widehat{Rx_j}, \dots, Rx_{n+1}]`, and uses a single exponent `(-1)^{n - i + j}`
  across both `j < i` and `j > i` rather than `(-1)^{n - i + j}` for `j < i` and
  `(-1)^{n - i + j - 1}` for `j > i`. On the 3-dimensional Lie algebra of Example 4.4 over `ℝ`
  with its trace `f` and simultaneous Reynolds operator `R` from Example 4.4's first family
  (`a_{11} = a_{21} = a_{13} = a_{23} = 1`, all other entries `0`), the printed expression sends
  `(e_1, e_1, e_1)` to `2 e_2 \neq 0` and so is not alternating
  (`cor43PrintedBracket_not_alternating`). The sharp repaired expansion is proved in
  `reynoldsInducedBracket_traceExtension_eq_update` and
  `reynoldsInducedBracket_traceExtension_eq_doubleRemove`.
-/

public section

namespace Papers.arxiv_2108_04407

open Algebra
open scoped Matrix

/-! ### 1. Lemma 4.1 Bridge and Lifted Endomorphisms on `TraceExtendedFilippov` -/

section TraceBridge
variable {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]

/-- Lift a `K`-linear endomorphism `R : L →ₗ[K] L` across the canonical linear equivalence to
`FilippovAlgebra.TraceExtendedFilippov K n L f`. -/
def traceExtendedLinearMap (f : L →ₗ[K] K) (R : L →ₗ[K] L) :
    FilippovAlgebra.TraceExtendedFilippov K n L f →ₗ[K]
      FilippovAlgebra.TraceExtendedFilippov K n L f where
  toFun a := ⟨R a.val⟩
  map_add' a b := FilippovAlgebra.TraceExtendedFilippov.ext (map_add R a.val b.val)
  map_smul' c a := FilippovAlgebra.TraceExtendedFilippov.ext (map_smul R c a.val)

/-- Unapplied formula for `traceExtendedLinearMap`. -/
theorem traceExtendedLinearMap_def (f : L →ₗ[K] K) (R : L →ₗ[K] L) :
    ⇑(traceExtendedLinearMap (n := n) f R) = fun a ↦ ⟨R a.val⟩ := by rfl

@[simp, grind =]
theorem traceExtendedLinearMap_apply (f : L →ₗ[K] K) (R : L →ₗ[K] L)
    (a : FilippovAlgebra.TraceExtendedFilippov K n L f) :
    traceExtendedLinearMap (n := n) f R a = ⟨R a.val⟩ := by rfl

/-- Underlying value of `traceExtendedLinearMap` applied to an element. -/
theorem val_traceExtendedLinearMap (f : L →ₗ[K] K) (R : L →ₗ[K] L)
    (a : FilippovAlgebra.TraceExtendedFilippov K n L f) :
    (traceExtendedLinearMap (n := n) f R a).val = R a.val := by rfl

variable (K n) in
/-- When `f` is a bracket trace on an `n`-ary Filippov algebra `L`, the `(n + 1)`-ary bracket on
`FilippovAlgebra.TraceExtendedFilippov K n L f` expands via the Laplace-type formula
`∑ i, (-1)^i • f (x i) • [x₀, …, x̂ᵢ, …, xₙ]`. -/
theorem val_traceExtendedFilippov_bracket_eq [FilippovAlgebra K n L] (f : L →ₗ[K] K)
    [Fact (FilippovAlgebra.IsBracketTrace K n f)]
    (x : Fin (n + 1) → FilippovAlgebra.TraceExtendedFilippov K n L f) :
    (FilippovAlgebra.bracket K x).val =
      ∑ i : Fin (n + 1),
        (-1 : K) ^ i.val •
          (f (x i).val •
            FilippovAlgebra.bracket K
              (i.removeNth (FilippovAlgebra.TraceExtendedFilippov.val ∘ x))) := by
  rw [FilippovAlgebra.TraceExtendedFilippov.val_bracket,
    FilippovAlgebra.traceExtensionBracket_apply]
  rfl

variable (K n) in
/-- Equivalence between `IsReynoldsOperator` on the type wrapper
`FilippovAlgebra.TraceExtendedFilippov K n L f` and `IsReynoldsOperator` on `L` equipped with
`FilippovAlgebra.traceExtendedFilippovAlgebra`. -/
theorem isReynoldsOperator_traceExtendedFilippov_iff_raw [FilippovAlgebra K n L]
    (f : L →ₗ[K] K) [hf : Fact (FilippovAlgebra.IsBracketTrace K n f)] {R : L →ₗ[K] L} :
    IsReynoldsOperator K (n + 1) (traceExtendedLinearMap (n := n) f R) ↔
      @IsReynoldsOperator K (n + 1) L _ _ _
        (FilippovAlgebra.traceExtendedFilippovAlgebra hf.out) R := by
  let _ : FilippovAlgebra K (n + 1) L := FilippovAlgebra.traceExtendedFilippovAlgebra hf.out
  have hsum : ∀ (g : Fin (n + 1) → FilippovAlgebra.TraceExtendedFilippov K n L f)
      (s : Finset (Fin (n + 1))), (∑ i ∈ s, g i).val = ∑ i ∈ s, (g i).val := by
    intro g s
    simpa only [FilippovAlgebra.TraceExtendedFilippov.linearEquiv_symm_apply] using
      map_sum (FilippovAlgebra.TraceExtendedFilippov.linearEquiv K n L f).symm g s
  rw [isReynoldsOperator_iff_update, isReynoldsOperator_iff_update]
  constructor
  · intro h x
    let y : Fin (n + 1) → FilippovAlgebra.TraceExtendedFilippov K n L f := fun i ↦ ⟨x i⟩
    have hy := congrArg FilippovAlgebra.TraceExtendedFilippov.val (h y)
    simp only [FilippovAlgebra.TraceExtendedFilippov.val_bracket,
      FilippovAlgebra.TraceExtendedFilippov.val_sub, val_traceExtendedLinearMap, hsum] at hy
    have hcomp : FilippovAlgebra.TraceExtendedFilippov.val ∘
        traceExtendedLinearMap (n := n) f R ∘ y = R ∘ x := by ext i; rfl
    have hupd : ∀ i : Fin (n + 1),
        FilippovAlgebra.TraceExtendedFilippov.val ∘
          Function.update (traceExtendedLinearMap (n := n) f R ∘ y) i (y i) =
        Function.update (R ∘ x) i (x i) := by
      intro i; ext j; rcases eq_or_ne j i with rfl | hji <;> simp [y, *]
    simp only [hcomp, hupd] at hy
    simpa only [FilippovAlgebra.traceExtendedFilippovAlgebra_bracket_apply hf.out] using hy
  · intro h y
    ext
    have hx := h (FilippovAlgebra.TraceExtendedFilippov.val ∘ y)
    simp only [FilippovAlgebra.traceExtendedFilippovAlgebra_bracket_apply hf.out] at hx
    simp only [FilippovAlgebra.TraceExtendedFilippov.val_bracket,
      FilippovAlgebra.TraceExtendedFilippov.val_sub, val_traceExtendedLinearMap, hsum]
    have hcomp : FilippovAlgebra.TraceExtendedFilippov.val ∘
        traceExtendedLinearMap (n := n) f R ∘ y =
        R ∘ (FilippovAlgebra.TraceExtendedFilippov.val ∘ y) := by ext i; rfl
    have hupd : ∀ i : Fin (n + 1),
        FilippovAlgebra.TraceExtendedFilippov.val ∘
          Function.update (traceExtendedLinearMap (n := n) f R ∘ y) i (y i) =
        Function.update (R ∘ (FilippovAlgebra.TraceExtendedFilippov.val ∘ y)) i (y i).val := by
      intro i; ext j; rcases eq_or_ne j i with rfl | hji <;> simp [*]
    simp only [hcomp, hupd]
    exact hx

end TraceBridge

/-! ### 2. Theorem 4.2: Simultaneous Reynolds Condition on Trace Extensions
(``, ``) -/

section Theorem42
variable {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  [FilippovAlgebra K n L]

private theorem removeNth_update_succAbove_eq {α : Type*} (j : Fin (n + 1)) (s : Fin n)
    (u : Fin (n + 1) → α) (v : α) :
    j.removeNth (Function.update u (j.succAbove s) v) =
      Function.update (j.removeNth u) s v := by
  ext r
  rcases eq_or_ne r s with rfl | hrs
  · simp [Fin.removeNth]
  · have hne : j.succAbove r ≠ j.succAbove s := Fin.succAbove_right_injective.ne hrs
    simp [Fin.removeNth, Function.update_of_ne hne, Function.update_of_ne hrs]

private theorem sum_erase_eq_sum_succAbove {M : Type*} [AddCommMonoid M] (j : Fin (n + 1))
    (g : Fin (n + 1) → M) :
    ∑ i ∈ Finset.univ.erase j, g i = ∑ s : Fin n, g (j.succAbove s) := by
  symm
  refine Finset.sum_bij (fun (s : Fin n) _ ↦ j.succAbove s) ?_ ?_ ?_ ?_
  · intro s _
    exact Finset.mem_erase.mpr ⟨Fin.succAbove_ne j s, Finset.mem_univ _⟩
  · intro s₁ _ s₂ _ h
    exact Fin.succAbove_right_injective h
  · intro i hi
    obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq (Finset.ne_of_mem_erase hi)
    exact ⟨s, Finset.mem_univ s, rfl⟩
  · intro _ _; rfl

/-- Core expansion of `∑ i, traceExtensionBracket (Function.update (R ∘ x) i (x i)) -
traceExtensionBracket (R ∘ x)` into double-slot, single-`f (x i)`, and single-`f (R (x j))` sums.
This algebraic identity underlies both the compatibility criterion and the induced-bracket
expansion on a trace-extended Filippov algebra. -/
private theorem sum_traceExtensionBracket_update_sub (f : L →ₗ[K] K) (R : L →ₗ[K] L)
    (x : Fin (n + 1) → L) :
    (∑ i : Fin (n + 1),
        FilippovAlgebra.traceExtensionBracket K n f (Function.update (R ∘ x) i (x i)) -
      FilippovAlgebra.traceExtensionBracket K n f (R ∘ x)) =
      (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i,
          (-1 : K) ^ j.val •
            (f (R (x j)) •
              FilippovAlgebra.bracket K (j.removeNth (Function.update (R ∘ x) i (x i))))) +
        (∑ i : Fin (n + 1),
          (-1 : K) ^ i.val • (f (x i) • FilippovAlgebra.bracket K (i.removeNth (R ∘ x)))) -
        ∑ j : Fin (n + 1),
          (-1 : K) ^ j.val • (f (R (x j)) • FilippovAlgebra.bracket K (j.removeNth (R ∘ x))) := by
  have hsplit : ∀ i : Fin (n + 1),
      FilippovAlgebra.traceExtensionBracket K n f (Function.update (R ∘ x) i (x i)) =
        (-1 : K) ^ i.val • (f (x i) • FilippovAlgebra.bracket K (i.removeNth (R ∘ x))) +
          ∑ j ∈ Finset.univ.erase i,
            (-1 : K) ^ j.val •
              (f (R (x j)) •
                FilippovAlgebra.bracket K (j.removeNth (Function.update (R ∘ x) i (x i)))) := by
    intro i
    rw [FilippovAlgebra.traceExtensionBracket_apply,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    congr 1
    · simp
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hji : j ≠ i := Finset.ne_of_mem_erase hj
      simp [Function.update_of_ne hji]
  rw [Finset.sum_congr rfl fun i _ ↦ hsplit i, FilippovAlgebra.traceExtensionBracket_apply,
    Finset.sum_add_distrib, add_comm]
  rfl

/-- Defect identity for `R` on the `(n + 1)`-ary trace-extended bracket: when `R` is a Reynolds
operator on the `n`-ary Filippov algebra `L`, the `(n + 1)`-ary Reynolds defect of `R` on
`traceExtensionBracket K n f` simplifies to
`∑ i, (-1)^i • f (x i) • R [R x₀, …, R x̂ᵢ, …, R xₙ]`. -/
theorem traceExtension_reynolds_defect_eq {R : L →ₗ[K] L} (hR : IsReynoldsOperator K n R)
    (f : L →ₗ[K] K) (x : Fin (n + 1) → L) :
    (∑ i : Fin (n + 1),
        (-1 : K) ^ (n - i.val) •
          R (FilippovAlgebra.traceExtensionBracket K n f
            (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i))) -
      R (FilippovAlgebra.traceExtensionBracket K n f (R ∘ x))) -
      FilippovAlgebra.traceExtensionBracket K n f (R ∘ x) =
      ∑ i : Fin (n + 1),
        (-1 : K) ^ i.val •
          (f (x i) • R (FilippovAlgebra.bracket K (i.removeNth (R ∘ x)))) := by
  have hsnoc : (∑ i : Fin (n + 1),
      (-1 : K) ^ (n - i.val) •
        R (FilippovAlgebra.traceExtensionBracket K n f
          (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i)))) =
      R (∑ i : Fin (n + 1),
        FilippovAlgebra.traceExtensionBracket K n f (Function.update (R ∘ x) i (x i))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← map_smul, ← (FilippovAlgebra.traceExtensionBracket K n f).smul_map_snocRemoveNth i
      (R ∘ x) (x i)]
    rfl
  rw [hsnoc, ← map_sub, sum_traceExtensionBracket_update_sub, map_sub, map_add]
  have hswap : (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i,
        (-1 : K) ^ j.val •
          (f (R (x j)) •
            FilippovAlgebra.bracket K (j.removeNth (Function.update (R ∘ x) i (x i))))) =
      ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.erase j,
        (-1 : K) ^ j.val •
          (f (R (x j)) •
            FilippovAlgebra.bracket K (j.removeNth (Function.update (R ∘ x) i (x i)))) := by
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_comm]
  have hcancel : R (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i,
        (-1 : K) ^ j.val •
          (f (R (x j)) •
            FilippovAlgebra.bracket K (j.removeNth (Function.update (R ∘ x) i (x i))))) -
      R (∑ j : Fin (n + 1),
        (-1 : K) ^ j.val •
          (f (R (x j)) • FilippovAlgebra.bracket K (j.removeNth (R ∘ x)))) =
      FilippovAlgebra.traceExtensionBracket K n f (R ∘ x) := by
    rw [hswap, map_sum, map_sum, ← Finset.sum_sub_distrib,
      FilippovAlgebra.traceExtensionBracket_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hrem : R ∘ j.removeNth x = j.removeNth (R ∘ x) := by ext s; rfl
    have hrey := hR.bracket_comp_eq_update (j.removeNth x)
    rw [hrem] at hrey
    have hsum_s : (∑ i ∈ Finset.univ.erase j,
          (-1 : K) ^ j.val •
            (f (R (x j)) •
              FilippovAlgebra.bracket K (j.removeNth (Function.update (R ∘ x) i (x i))))) =
        (-1 : K) ^ j.val •
          (f (R (x j)) •
            ∑ s : Fin n,
              FilippovAlgebra.bracket K
                (Function.update (j.removeNth (R ∘ x)) s (j.removeNth x s))) := by
      rw [sum_erase_eq_sum_succAbove j, Finset.smul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [removeNth_update_succAbove_eq]
      rfl
    rw [hsum_s, map_smul, map_smul, map_smul, map_smul, ← smul_sub, ← smul_sub, map_sum, ← hrey]
    rfl
  have hRmid : R (∑ i : Fin (n + 1),
        (-1 : K) ^ i.val • (f (x i) • FilippovAlgebra.bracket K (i.removeNth (R ∘ x)))) =
      ∑ i : Fin (n + 1),
        (-1 : K) ^ i.val • (f (x i) • R (FilippovAlgebra.bracket K (i.removeNth (R ∘ x)))) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by simp [map_smul]
  have hrew : ∀ a b c d : L, (a + b - c) - d = (a - c - d) + b := fun _ _ _ _ ↦ by abel
  rw [hRmid, hrew, hcancel, sub_self, zero_add]

/-- Equivalent `(-1)^n`-factored form of `traceExtension_reynolds_defect_eq` written with the
exponents `(-1)^(n - i)`. -/
theorem traceExtension_reynolds_defect_eq_signed {R : L →ₗ[K] L} (hR : IsReynoldsOperator K n R)
    (f : L →ₗ[K] K) (x : Fin (n + 1) → L) :
    (∑ i : Fin (n + 1),
        (-1 : K) ^ (n - i.val) •
          R (FilippovAlgebra.traceExtensionBracket K n f
            (FilippovAlgebra.snocRemoveNth i (R ∘ x) (x i))) -
      R (FilippovAlgebra.traceExtensionBracket K n f (R ∘ x))) -
      FilippovAlgebra.traceExtensionBracket K n f (R ∘ x) =
      (-1 : K) ^ n •
        ∑ i : Fin (n + 1),
          (-1 : K) ^ (n - i.val) •
            (f (x i) • R (FilippovAlgebra.bracket K (i.removeNth (R ∘ x)))) := by
  rw [traceExtension_reynolds_defect_eq hR f x, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : n + (n - i.val) + i.val = 2 * n := by
    have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
    omega
  have hsign : (-1 : K) ^ (n + (n - i.val)) = (-1 : K) ^ i.val := by
    calc
      (-1 : K) ^ (n + (n - i.val))
        = (-1 : K) ^ (n + (n - i.val)) * ((-1 : K) ^ i.val * (-1 : K) ^ i.val) := by
          rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), mul_one]
      _ = (-1 : K) ^ (n + (n - i.val) + i.val) * (-1 : K) ^ i.val := by
          rw [← mul_assoc, ← pow_add]
      _ = (-1 : K) ^ i.val := by
          rw [hexp, Even.neg_one_pow (even_two_mul _), one_mul]
  symm
  rw [smul_smul, ← pow_add, hsign]

/-- A Reynolds operator `R` on an `n`-ary Filippov algebra `L` is also a Reynolds operator on the
`(n + 1)`-ary trace-extended Filippov algebra `(L, traceExtensionBracket K n f)` if and only if
`∑ i : Fin (n + 1), (-1)^(n - i) • f (x i) • R [R x₀, …, R x̂ᵢ, …, R xₙ] = 0` for all
`x : Fin (n + 1) → L`. -/
theorem isReynoldsOperator_traceExtension_iff {R : L →ₗ[K] L} (hR : IsReynoldsOperator K n R)
    {f : L →ₗ[K] K} (hf : FilippovAlgebra.IsBracketTrace K n f) :
    @IsReynoldsOperator K (n + 1) L _ _ _ (FilippovAlgebra.traceExtendedFilippovAlgebra hf) R ↔
      ∀ x : Fin (n + 1) → L,
        ∑ i : Fin (n + 1),
          (-1 : K) ^ (n - i.val) •
            (f (x i) • R (FilippovAlgebra.bracket K (i.removeNth (R ∘ x)))) = 0 := by
  let _ : FilippovAlgebra K (n + 1) L := FilippovAlgebra.traceExtendedFilippovAlgebra hf
  rw [isReynoldsOperator_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [FilippovAlgebra.traceExtendedFilippovAlgebra_bracket_apply hf, Nat.add_sub_cancel]
  rw [eq_comm, ← sub_eq_zero, traceExtension_reynolds_defect_eq_signed hR f x]
  constructor
  · intro hx
    calc
      (∑ i : Fin (n + 1),
          (-1 : K) ^ (n - i.val) •
            (f (x i) • R (FilippovAlgebra.bracket K (i.removeNth (R ∘ x)))))
        = (-1 : K) ^ n • ((-1 : K) ^ n •
            ∑ i : Fin (n + 1),
              (-1 : K) ^ (n - i.val) •
                (f (x i) • R (FilippovAlgebra.bracket K (i.removeNth (R ∘ x))))) := by
          rw [smul_smul, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _), one_smul]
      _ = 0 := by rw [hx, smul_zero]
  · intro hx
    rw [hx, smul_zero]

/-- Equivalent `(-1)^i`-signed criterion for `R` to be a Reynolds operator on
`FilippovAlgebra.traceExtendedFilippovAlgebra hf`. -/
theorem isReynoldsOperator_traceExtension_iff_alt {R : L →ₗ[K] L}
    (hR : IsReynoldsOperator K n R) {f : L →ₗ[K] K} (hf : FilippovAlgebra.IsBracketTrace K n f) :
    @IsReynoldsOperator K (n + 1) L _ _ _ (FilippovAlgebra.traceExtendedFilippovAlgebra hf) R ↔
      ∀ x : Fin (n + 1) → L,
        ∑ i : Fin (n + 1),
          (-1 : K) ^ i.val •
            (f (x i) • R (FilippovAlgebra.bracket K (i.removeNth (R ∘ x)))) = 0 := by
  let _ : FilippovAlgebra K (n + 1) L := FilippovAlgebra.traceExtendedFilippovAlgebra hf
  rw [isReynoldsOperator_iff]
  refine forall_congr' fun x ↦ ?_
  simp only [FilippovAlgebra.traceExtendedFilippovAlgebra_bracket_apply hf, Nat.add_sub_cancel]
  rw [eq_comm, ← sub_eq_zero, traceExtension_reynolds_defect_eq hR f x]

/-- Type-wrapper version of the trace-extension Reynolds criterion on
`FilippovAlgebra.TraceExtendedFilippov K n L f`. -/
theorem isReynoldsOperator_traceExtendedFilippov_iff {R : L →ₗ[K] L}
    (hR : IsReynoldsOperator K n R) {f : L →ₗ[K] K}
    [hf : Fact (FilippovAlgebra.IsBracketTrace K n f)] :
    IsReynoldsOperator K (n + 1) (traceExtendedLinearMap (n := n) f R) ↔
      ∀ x : Fin (n + 1) → L,
        ∑ i : Fin (n + 1),
          (-1 : K) ^ (n - i.val) •
            (f (x i) • R (FilippovAlgebra.bracket K (i.removeNth (R ∘ x)))) = 0 := by
  rw [isReynoldsOperator_traceExtendedFilippov_iff_raw,
    isReynoldsOperator_traceExtension_iff hR hf.out]

/-- Bundled `(n + 1)`-ary `ReynoldsFilippovAlgebra` obtained by extending an `n`-ary Reynolds
Filippov algebra along a compatible bracket trace `f`. -/
def traceExtendedReynoldsFilippovAlgebra {R : L →ₗ[K] L} (hR : IsReynoldsOperator K n R)
    {f : L →ₗ[K] K} (hf : FilippovAlgebra.IsBracketTrace K n f)
    (hRf : ∀ x : Fin (n + 1) → L,
      ∑ i : Fin (n + 1),
        (-1 : K) ^ (n - i.val) •
          (f (x i) • R (FilippovAlgebra.bracket K (i.removeNth (R ∘ x)))) = 0) :
    ReynoldsFilippovAlgebra K (n + 1) L where
  toFilippovAlgebra := FilippovAlgebra.traceExtendedFilippovAlgebra hf
  reynolds := R
  isReynolds := (isReynoldsOperator_traceExtension_iff hR hf).mpr hRf

end Theorem42

/-! ### 3. Corollary 4.3: Induced `(n + 1)`-Ary Reynolds Bracket & Counterexample
(``) -/

section Corollary43
variable {K : Type*} {n : ℕ} {L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
  [FilippovAlgebra K n L]

/-- Delete two slots `i` and `j` from `u : Fin (m + 1) → α` (when `j ≠ i`, keeping the remaining
`m - 1` entries in strictly increasing index order) and append `v` in the final slot. -/
def snocDoubleRemoveNth {m : ℕ} {α : Type*} (i j : Fin (m + 1))
    (u : Fin (m + 1) → α) (v : α) : Fin m → α :=
  match m with
  | 0 => Fin.elim0
  | p + 1 =>
    let s : Fin (p + 1) :=
      if h : i.val < j.val then ⟨i.val, by have := j.isLt; omega⟩
      else ⟨i.val - 1, by have := i.isLt; omega⟩
    FilippovAlgebra.snocRemoveNth s (j.removeNth u) v

/-- Unapplied formula for `snocDoubleRemoveNth` at positive arity `p + 1`. -/
theorem snocDoubleRemoveNth_succ {p : ℕ} {α : Type*} (i j : Fin (p + 2))
    (u : Fin (p + 2) → α) (v : α) :
    snocDoubleRemoveNth i j u v =
      FilippovAlgebra.snocRemoveNth
        (if h : i.val < j.val then (⟨i.val, by have := j.isLt; omega⟩ : Fin (p + 1))
         else ⟨i.val - 1, by have := i.isLt; omega⟩)
        (j.removeNth u) v := by rfl

private theorem succAbove_doubleIdx {p : ℕ} (i j : Fin (p + 2)) (hji : j ≠ i) :
    j.succAbove
      (if h : i.val < j.val then (⟨i.val, by have := j.isLt; omega⟩ : Fin (p + 1))
       else ⟨i.val - 1, by have := i.isLt; omega⟩) = i := by
  split_ifs with hij
  · ext
    dsimp only [Fin.succAbove]
    split_ifs with h
    · rfl
    · simp only [Fin.lt_def, Fin.val_castSucc] at h
      omega
  · have hlt : j.val < i.val := by
      have : j.val ≠ i.val := Fin.val_ne_of_ne hji
      omega
    ext
    dsimp only [Fin.succAbove]
    split_ifs with h
    · simp only [Fin.lt_def, Fin.val_castSucc] at h
      omega
    · simp only [Fin.val_succ]
      omega

private theorem bracket_removeNth_update_eq_snocDoubleRemoveNth (i j : Fin (n + 1))
    (hji : j ≠ i) (u : Fin (n + 1) → L) (v : L) :
    (-1 : K) ^ j.val • FilippovAlgebra.bracket K (j.removeNth (Function.update u i v)) =
      (if j < i then ((-1 : ℤˣ) ^ ((n : ℤ) - i.val + j.val)).val
       else ((-1 : ℤˣ) ^ ((n : ℤ) - i.val + j.val - 1)).val) •
        FilippovAlgebra.bracket K (snocDoubleRemoveNth i j u v) := by
  rcases n with _ | p
  · exfalso
    exact hji (Fin.ext (by have := j.isLt; have := i.isLt; omega))
  let s : Fin (p + 1) :=
    if h : i.val < j.val then ⟨i.val, by have := j.isLt; omega⟩
    else ⟨i.val - 1, by have := i.isLt; omega⟩
  have hjs : j.succAbove s = i := succAbove_doubleIdx i j hji
  have hrem : j.removeNth (Function.update u i v) = Function.update (j.removeNth u) s v := by
    rw [← hjs, removeNth_update_succAbove_eq]
  rw [hrem, ← FilippovAlgebra.smul_bracket_snocRemoveNth K s (j.removeNth u) v,
    snocDoubleRemoveNth_succ]
  change (-1 : K) ^ j.val • ((-1 : K) ^ (p - s.val) •
      FilippovAlgebra.bracket K (FilippovAlgebra.snocRemoveNth s (j.removeNth u) v)) = _
  rw [smul_smul, ← pow_add, ← Int.cast_one, ← Int.cast_neg, ← Int.cast_pow,
    Int.cast_smul_eq_zsmul]
  congr 1
  split_ifs with hji_lt
  · have hn_lt : ¬ i.val < j.val := not_lt_of_gt hji_lt
    have hs_val : s.val = i.val - 1 := by simp [s, hn_lt]
    have hi_le : i.val ≤ p + 1 := Nat.lt_succ_iff.mp i.isLt
    have hj_lt : j.val < i.val := hji_lt
    have hexp : ((p + 1 : ℕ) : ℤ) - i.val + j.val = ((j.val + (p - s.val) : ℕ) : ℤ) := by omega
    rw [hexp, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  · have hij_lt : i.val < j.val := by
      have : j.val ≠ i.val := Fin.val_ne_of_ne hji
      have : ¬ j.val < i.val := hji_lt
      omega
    have hs_val : s.val = i.val := by simp [s, hij_lt]
    have hj_le : j.val ≤ p + 1 := Nat.lt_succ_iff.mp j.isLt
    have hexp : ((p + 1 : ℕ) : ℤ) - i.val + j.val - 1 = ((j.val + (p - s.val) : ℕ) : ℤ) := by
      omega
    rw [hexp, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]

/-- When `R` is compatible with the trace extension `f`, applying the induced-bracket construction
to `(L, traceExtensionBracket K n f, R)` yields a bundled `(n + 1)`-ary `ReynoldsFilippovAlgebra`
`(L, {- , …, -}_R, R)`. -/
def traceExtendedInducedReynoldsFilippovAlgebra {R : L →ₗ[K] L}
    (hR : IsReynoldsOperator K n R) {f : L →ₗ[K] K} (hf : FilippovAlgebra.IsBracketTrace K n f)
    (hRf : ∀ x : Fin (n + 1) → L,
      ∑ i : Fin (n + 1),
        (-1 : K) ^ (n - i.val) •
          (f (x i) • R (FilippovAlgebra.bracket K (i.removeNth (R ∘ x)))) = 0) :
    ReynoldsFilippovAlgebra K (n + 1) L :=
  (traceExtendedReynoldsFilippovAlgebra hR hf hRf).induced

/-- Clean `Function.update` expansion of the Reynolds-induced `(n + 1)`-ary Filippov bracket on a
trace-extended Filippov algebra in terms of `f`, `R`, and the original `n`-ary bracket. -/
theorem reynoldsInducedBracket_traceExtension_eq_update {f : L →ₗ[K] K}
    (hf : FilippovAlgebra.IsBracketTrace K n f) (R : L →ₗ[K] L) (x : Fin (n + 1) → L) :
    @reynoldsInducedBracket K (n + 1) L _ _ _
        (FilippovAlgebra.traceExtendedFilippovAlgebra hf) R x =
      (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i,
          (-1 : K) ^ j.val •
            (f (R (x j)) •
              FilippovAlgebra.bracket K (j.removeNth (Function.update (R ∘ x) i (x i))))) +
        (∑ i : Fin (n + 1),
          (-1 : K) ^ i.val • (f (x i) • FilippovAlgebra.bracket K (i.removeNth (R ∘ x)))) -
        ∑ j : Fin (n + 1),
          (-1 : K) ^ j.val • (f (R (x j)) • FilippovAlgebra.bracket K (j.removeNth (R ∘ x))) := by
  let _ : FilippovAlgebra K (n + 1) L := FilippovAlgebra.traceExtendedFilippovAlgebra hf
  rw [reynoldsInducedBracket_apply_update]
  simp only [FilippovAlgebra.traceExtendedFilippovAlgebra_bracket_apply hf]
  exact sum_traceExtensionBracket_update_sub f R x

/-- Omitted-slot double-removal expansion of the Reynolds-induced `(n + 1)`-ary Filippov bracket
on a trace-extended Filippov algebra, splitting the double sum into `j < i` (with sign
`(-1)^(n - i + j)`) and `i < j` (with sign `(-1)^(n - i + j - 1)`), plus the `f (x i)` sum and
minus the `f (R (x j))` sum. -/
theorem reynoldsInducedBracket_traceExtension_eq_doubleRemove {f : L →ₗ[K] K}
    (hf : FilippovAlgebra.IsBracketTrace K n f) (R : L →ₗ[K] L) (x : Fin (n + 1) → L) :
    @reynoldsInducedBracket K (n + 1) L _ _ _
        (FilippovAlgebra.traceExtendedFilippovAlgebra hf) R x =
      (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i,
          (if j < i then ((-1 : ℤˣ) ^ ((n : ℤ) - i.val + j.val)).val
           else ((-1 : ℤˣ) ^ ((n : ℤ) - i.val + j.val - 1)).val) •
            (f (R (x j)) •
              FilippovAlgebra.bracket K (snocDoubleRemoveNth i j (R ∘ x) (x i)))) +
        (∑ i : Fin (n + 1),
          (-1 : K) ^ i.val • (f (x i) • FilippovAlgebra.bracket K (i.removeNth (R ∘ x)))) -
        ∑ j : Fin (n + 1),
          (-1 : K) ^ j.val • (f (R (x j)) • FilippovAlgebra.bracket K (j.removeNth (R ∘ x))) := by
  rw [reynoldsInducedBracket_traceExtension_eq_update hf R x]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [smul_comm ((-1 : K) ^ j.val) (f (R (x j))),
    bracket_removeNth_update_eq_snocDoubleRemoveNth i j (Finset.ne_of_mem_erase hj)
      (R ∘ x) (x i),
    smul_comm]

/-- Verbatim transcription of the printed display formula for the induced `(n + 1)`-ary bracket on
a trace-extended Filippov algebra (retaining the uniform exponent `n - (i + 1) + (j + 1)`,
omitting the `f (x i)` sum, and adding rather than subtracting the `f (R (x j))` sum). -/
def cor43PrintedBracket (f : L →ₗ[K] K) (R : L →ₗ[K] L) (x : Fin (n + 1) → L) : L :=
  (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i,
      ((-1 : ℤˣ) ^ ((n : ℤ) - (i.val + 1 : ℤ) + (j.val + 1 : ℤ))).val •
        (f (R (x j)) •
          FilippovAlgebra.bracket K (snocDoubleRemoveNth i j (R ∘ x) (x i)))) +
    ∑ j : Fin (n + 1),
      (-1 : K) ^ j.val • (f (R (x j)) • FilippovAlgebra.bracket K (j.removeNth (R ∘ x)))

/-- Definitional unfolding of `cor43PrintedBracket`. -/
theorem cor43PrintedBracket_def (f : L →ₗ[K] K) (R : L →ₗ[K] L) :
    cor43PrintedBracket f R = fun x : Fin (n + 1) → L ↦
      (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i,
          ((-1 : ℤˣ) ^ ((n : ℤ) - (i.val + 1 : ℤ) + (j.val + 1 : ℤ))).val •
            (f (R (x j)) •
              FilippovAlgebra.bracket K (snocDoubleRemoveNth i j (R ∘ x) (x i)))) +
        ∑ j : Fin (n + 1),
          (-1 : K) ^ j.val •
            (f (R (x j)) • FilippovAlgebra.bracket K (j.removeNth (R ∘ x))) := by rfl

@[simp, grind =]
theorem cor43PrintedBracket_apply (f : L →ₗ[K] K) (R : L →ₗ[K] L) (x : Fin (n + 1) → L) :
    cor43PrintedBracket f R x =
      (∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.erase i,
          ((-1 : ℤˣ) ^ ((n : ℤ) - (i.val + 1 : ℤ) + (j.val + 1 : ℤ))).val •
            (f (R (x j)) •
              FilippovAlgebra.bracket K (snocDoubleRemoveNth i j (R ∘ x) (x i)))) +
        ∑ j : Fin (n + 1),
          (-1 : K) ^ j.val •
            (f (R (x j)) • FilippovAlgebra.bracket K (j.removeNth (R ∘ x))) := by rfl

end Corollary43

/-! ### 4. Example 4.4: Complete 3-Dimensional Lie & 3-Lie Reynolds Classification -/

section Example44

/-- The 3-dimensional non-abelian `K`-Lie algebra with basis `e₀, e₁, e₂` and sole nonzero basis
commutator `⁅e₀, e₁⁆ = e₁` (`⁅e₁, e₀⁆ = -e₁`). -/
structure Example44Lie (K : Type*) where
  /-- Construct an element of `Example44Lie K` from its coordinates `Fin 3 → K`. -/
  ofCoords ::
  /-- Coordinate tuple `Fin 3 → K` with respect to `e₀, e₁, e₂`. -/
  val : Fin 3 → K

namespace Example44Lie

@[ext]
theorem ext {K : Type*} {u v : Example44Lie K} (h : ∀ i : Fin 3, u.val i = v.val i) : u = v := by
  cases u; cases v; exact congrArg ofCoords (funext h)

section AlgebraStructure
variable {K : Type*} [CommRing K]

/-- Additive commutative group structure on `Example44Lie K`. -/
instance : AddCommGroup (Example44Lie K) :=
  { add := fun u v ↦ ⟨u.val + v.val⟩, zero := ⟨0⟩, neg := fun u ↦ ⟨-u.val⟩,
    sub := fun u v ↦ ⟨u.val - v.val⟩, nsmul := fun k u ↦ ⟨k • u.val⟩,
    zsmul := fun k u ↦ ⟨k • u.val⟩,
    add_assoc := fun _ _ _ ↦ congrArg ofCoords (add_assoc _ _ _),
    zero_add := fun _ ↦ congrArg ofCoords (zero_add _),
    add_zero := fun _ ↦ congrArg ofCoords (add_zero _),
    nsmul_zero := fun _ ↦ congrArg ofCoords (zero_smul ℕ _),
    nsmul_succ := fun _ _ ↦ congrArg ofCoords (succ_nsmul _ _),
    zsmul_zero' := fun _ ↦ congrArg ofCoords (zero_smul ℤ _),
    zsmul_succ' := fun _ _ ↦ congrArg ofCoords (SubNegMonoid.zsmul_succ' _ _),
    zsmul_neg' := fun _ _ ↦ congrArg ofCoords (SubNegMonoid.zsmul_neg' _ _),
    neg_add_cancel := fun _ ↦ congrArg ofCoords (neg_add_cancel _),
    sub_eq_add_neg := fun _ _ ↦ congrArg ofCoords (sub_eq_add_neg _ _),
    add_comm := fun _ _ ↦ congrArg ofCoords (add_comm _ _) }

/-- `K`-module structure on `Example44Lie K`. -/
instance : Module K (Example44Lie K) :=
  { smul := fun c u ↦ ⟨c • u.val⟩, one_smul := fun _ ↦ congrArg ofCoords (one_smul K _),
    mul_smul := fun _ _ _ ↦ congrArg ofCoords (mul_smul _ _ _),
    smul_zero := fun _ ↦ congrArg ofCoords (smul_zero _),
    smul_add := fun _ _ _ ↦ congrArg ofCoords (smul_add _ _ _),
    add_smul := fun _ _ _ ↦ congrArg ofCoords (add_smul _ _ _),
    zero_smul := fun _ ↦ congrArg ofCoords (zero_smul K _) }

@[simp] theorem val_zero (i : Fin 3) : (0 : Example44Lie K).val i = 0 := by rfl
@[simp] theorem val_add (u v : Example44Lie K) (i : Fin 3) :
    (u + v).val i = u.val i + v.val i := by rfl
@[simp] theorem val_neg (u : Example44Lie K) (i : Fin 3) : (-u).val i = -u.val i := by rfl
@[simp] theorem val_sub (u v : Example44Lie K) (i : Fin 3) :
    (u - v).val i = u.val i - v.val i := by rfl
@[simp] theorem val_smul (c : K) (u : Example44Lie K) (i : Fin 3) :
    (c • u).val i = c * u.val i := smul_eq_mul c (u.val i)
@[simp] theorem val_zsmul (c : ℤ) (u : Example44Lie K) (i : Fin 3) :
    (c • u).val i = c • u.val i := by rfl

variable (K) in
/-- Coordinate `K`-linear equivalence `Example44Lie K ≃ₗ[K] (Fin 3 → K)`. -/
def toPi : Example44Lie K ≃ₗ[K] (Fin 3 → K) :=
  { toFun := val, invFun := ofCoords, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

@[simp] theorem toPi_apply (u : Example44Lie K) : toPi K u = u.val := by rfl
@[simp] theorem toPi_symm_apply (v : Fin 3 → K) : (toPi K).symm v = ⟨v⟩ := by rfl

@[simp]
theorem val_sum {ι : Type*} (s : Finset ι) (g : ι → Example44Lie K) (i : Fin 3) :
    (∑ a ∈ s, g a).val i = ∑ a ∈ s, (g a).val i := by
  simpa only [toPi_apply, Finset.sum_apply] using congrFun (map_sum (toPi K) g s) i

variable (K) in
/-- First standard basis vector `e₀ = (1, 0, 0)` of `Example44Lie K`. -/
def e₀ : Example44Lie K := ⟨![1, 0, 0]⟩
variable (K) in
/-- Second standard basis vector `e₁ = (0, 1, 0)` of `Example44Lie K`. -/
def e₁ : Example44Lie K := ⟨![0, 1, 0]⟩
variable (K) in
/-- Third standard basis vector `e₂ = (0, 0, 1)` of `Example44Lie K`. -/
def e₂ : Example44Lie K := ⟨![0, 0, 1]⟩

/-- Expansion of any element of `Example44Lie K` along `e₀, e₁, e₂`. -/
theorem eq_smul_basis (u : Example44Lie K) :
    u = u.val 0 • e₀ K + u.val 1 • e₁ K + u.val 2 • e₂ K := by
  ext i; fin_cases i <;> simp [e₀, e₁, e₂]

/-- Lie bracket `⁅u, v⁆ = (u₀ v₁ - u₁ v₀) • e₁` on `Example44Lie K`. -/
instance : Bracket (Example44Lie K) (Example44Lie K) where
  bracket u v := ⟨![0, u.val 0 * v.val 1 - u.val 1 * v.val 0, 0]⟩

@[simp, grind =]
theorem val_lie (u v : Example44Lie K) :
    ⁅u, v⁆.val = ![0, u.val 0 * v.val 1 - u.val 1 * v.val 0, 0] := by rfl

/-- `LieRing` instance on `Example44Lie K`. -/
instance : LieRing (Example44Lie K) where
  add_lie x y z := by ext i; fin_cases i <;> simp; ring
  lie_add x y z := by ext i; fin_cases i <;> simp; ring
  lie_self x := by ext i; fin_cases i <;> simp; ring
  leibniz_lie x y z := by ext i; fin_cases i <;> simp; ring

/-- `LieAlgebra K` instance on `Example44Lie K`. -/
instance : LieAlgebra K (Example44Lie K) where
  lie_smul c x y := by ext i; fin_cases i <;> simp; ring

/-- Binary `FilippovAlgebra K 2` instance on `Example44Lie K` induced by its `LieAlgebra`
structure. -/
instance : FilippovAlgebra K 2 (Example44Lie K) := FilippovAlgebra.ofLieAlgebra K (Example44Lie K)

@[simp, grind =]
theorem bracket_apply (x : Fin 2 → Example44Lie K) : FilippovAlgebra.bracket K x = ⁅x 0, x 1⁆ :=
  FilippovAlgebra.ofLieAlgebra_bracket_apply K (Example44Lie K) x

@[simp] theorem lie_e₀_e₁ : ⁅e₀ K, e₁ K⁆ = e₁ K := by ext i; fin_cases i <;> simp [e₀, e₁]
@[simp] theorem lie_e₁_e₀ : ⁅e₁ K, e₀ K⁆ = -e₁ K := by ext i; fin_cases i <;> simp [e₀, e₁]
@[simp] theorem lie_e₀_e₂ : ⁅e₀ K, e₂ K⁆ = 0 := by ext i; fin_cases i <;> simp [e₀, e₂]
@[simp] theorem lie_e₁_e₂ : ⁅e₁ K, e₂ K⁆ = 0 := by ext i; fin_cases i <;> simp [e₁, e₂]

end AlgebraStructure
end Example44Lie

section Example44Classification
variable {K : Type*} [CommRing K]

variable (K) in
/-- Linear functional `f : Example44Lie K →ₗ[K] K` given by `f(e₀) = 1`, `f(e₁) = 0`,
`f(e₂) = 1`. -/
def example44Trace : Example44Lie K →ₗ[K] K where
  toFun u := u.val 0 + u.val 2
  map_add' u v := by simp; ring
  map_smul' c u := by simp; ring

/-- Unapplied formula for `example44Trace`. -/
theorem example44Trace_def :
    ⇑(example44Trace K) = fun u : Example44Lie K ↦ u.val 0 + u.val 2 := by rfl

@[simp, grind =]
theorem example44Trace_apply (u : Example44Lie K) :
    example44Trace K u = u.val 0 + u.val 2 := by rfl

/-- Evaluation of `example44Trace` on `e₀`. -/
theorem example44Trace_e₀ : example44Trace K (Example44Lie.e₀ K) = 1 := by simp [Example44Lie.e₀]
/-- Evaluation of `example44Trace` on `e₁`. -/
theorem example44Trace_e₁ : example44Trace K (Example44Lie.e₁ K) = 0 := by simp [Example44Lie.e₁]
/-- Evaluation of `example44Trace` on `e₂`. -/
theorem example44Trace_e₂ : example44Trace K (Example44Lie.e₂ K) = 1 := by simp [Example44Lie.e₂]

variable (K) in
/-- The linear form `example44Trace K` vanishes on all binary brackets in `Example44Lie K`. -/
theorem isBracketTrace_example44Trace :
    FilippovAlgebra.IsBracketTrace K 2 (example44Trace K) := by
  rw [FilippovAlgebra.isBracketTrace_iff]; intro x; simp

/-- The trace-extended `3`-Lie bracket on `Example44Lie K` satisfies `{e₀, e₁, e₂}_f = e₁`. -/
theorem traceExtensionBracket_example44_basis :
    FilippovAlgebra.traceExtensionBracket K 2 (example44Trace K)
      ![Example44Lie.e₀ K, Example44Lie.e₁ K, Example44Lie.e₂ K] =
      Example44Lie.e₁ K := by
  ext k
  rw [FilippovAlgebra.traceExtensionBracket_apply, Example44Lie.val_sum, Fin.sum_univ_three]
  fin_cases k <;>
    simp [Fin.removeNth, Fin.succAbove, Fin.lt_def,
      Example44Lie.e₀, Example44Lie.e₁, Example44Lie.e₂]

/-- `K`-linear endomorphism of `Example44Lie K` represented in the basis `e₀, e₁, e₂` by a
`3 × 3` matrix `A` (`R e_j = ∑ i, A i j • e_i`). -/
def example44LinMap (A : Matrix (Fin 3) (Fin 3) K) : Example44Lie K →ₗ[K] Example44Lie K where
  toFun u := ⟨A *ᵥ u.val⟩
  map_add' u v := congrArg Example44Lie.ofCoords (Matrix.mulVec_add A u.val v.val)
  map_smul' c u := congrArg Example44Lie.ofCoords (Matrix.mulVec_smul A c u.val)

/-- Unapplied formula for `example44LinMap`. -/
theorem example44LinMap_def (A : Matrix (Fin 3) (Fin 3) K) :
    ⇑(example44LinMap A) = fun u : Example44Lie K ↦ ⟨A *ᵥ u.val⟩ := by rfl

@[simp, grind =]
theorem example44LinMap_apply (A : Matrix (Fin 3) (Fin 3) K) (u : Example44Lie K) :
    example44LinMap A u = ⟨A *ᵥ u.val⟩ := by rfl

/-- Coordinate expansion of `example44LinMap A u` in slot `i : Fin 3`. -/
theorem val_example44LinMap (A : Matrix (Fin 3) (Fin 3) K) (u : Example44Lie K) (i : Fin 3) :
    (example44LinMap A u).val i =
      A i 0 * u.val 0 + A i 1 * u.val 1 + A i 2 * u.val 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Exact 9-equation polynomial characterization for `example44LinMap A` to be a binary Reynolds
operator on `Example44Lie K`. -/
theorem example44_isReynolds_lie_iff (A : Matrix (Fin 3) (Fin 3) K) :
    IsReynoldsOperator K 2 (example44LinMap A) ↔
      (A 1 0 * A 0 2 - A 0 0 * A 1 2 + A 1 2) * A 0 1 = 0 ∧
      (A 1 1 * A 0 2 - A 0 1 * A 1 2 - A 0 2) * A 0 1 = 0 ∧
      (A 1 0 * A 0 2 - A 0 0 * A 1 2 + A 1 2) * A 2 1 = 0 ∧
      (A 1 1 * A 0 2 - A 0 1 * A 1 2 - A 0 2) * A 2 1 = 0 ∧
      (A 0 0 + A 1 1 - A 0 0 * A 1 1 + A 1 0 * A 0 1) * A 0 1 = 0 ∧
      (A 0 0 + A 1 1 - A 0 0 * A 1 1 + A 1 0 * A 0 1) * A 2 1 = 0 ∧
      (A 0 0 * A 1 2 - A 1 0 * A 0 2) * (A 1 1 + 1) = A 1 2 * A 1 1 ∧
      (A 1 1 * A 0 2 - A 0 1 * A 1 2) * (A 1 1 + 1) = A 0 2 * A 1 1 ∧
      (A 0 0 + A 1 1 - A 0 0 * A 1 1 + A 1 0 * A 0 1) * A 1 1 =
        A 0 0 * A 1 1 - A 1 0 * A 0 1 := by
  rw [isReynoldsOperator_iff_update]
  constructor
  · intro h
    have h01 := h ![Example44Lie.e₀ K, Example44Lie.e₁ K]
    have h02 := h ![Example44Lie.e₀ K, Example44Lie.e₂ K]
    have h12 := h ![Example44Lie.e₁ K, Example44Lie.e₂ K]
    have c01_0 := congrArg (fun u ↦ u.val 0) h01; have c01_1 := congrArg (fun u ↦ u.val 1) h01
    have c01_2 := congrArg (fun u ↦ u.val 2) h01; have c02_0 := congrArg (fun u ↦ u.val 0) h02
    have c02_1 := congrArg (fun u ↦ u.val 1) h02; have c02_2 := congrArg (fun u ↦ u.val 2) h02
    have c12_0 := congrArg (fun u ↦ u.val 0) h12; have c12_1 := congrArg (fun u ↦ u.val 1) h12
    have c12_2 := congrArg (fun u ↦ u.val 2) h12
    simp only [Fin.sum_univ_two, Example44Lie.val_sub, Example44Lie.val_add,
      Example44Lie.bracket_apply, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      val_example44LinMap, Example44Lie.val_lie,
      Example44Lie.e₀, Example44Lie.e₁, Example44Lie.e₂] at c01_0 c01_1 c01_2 c02_0 c02_1 c02_2
    simp only [Fin.sum_univ_two, Example44Lie.val_sub, Example44Lie.val_add,
      Example44Lie.bracket_apply, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      val_example44LinMap, Example44Lie.val_lie,
      Example44Lie.e₁, Example44Lie.e₂] at c12_0 c12_1 c12_2
    exact ⟨by linear_combination -c02_0, by linear_combination -c12_0,
      by linear_combination -c02_2, by linear_combination -c12_2,
      by linear_combination -c01_0, by linear_combination -c01_2,
      by linear_combination c02_1, by linear_combination -c12_1,
      by linear_combination -c01_1⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ x
    refine Example44Lie.ext ?_
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Fin.sum_univ_two, Example44Lie.val_sub,
      Example44Lie.val_add, Example44Lie.bracket_apply, Function.comp_apply, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1),
      Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0),
      val_example44LinMap, Example44Lie.val_lie, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    refine ⟨?_, ?_, ?_⟩
    · linear_combination (-(x 0).val 0 * (x 1).val 1 * h5 + (x 0).val 1 * (x 1).val 0 * h5 -
        (x 0).val 0 * (x 1).val 2 * h1 + (x 0).val 2 * (x 1).val 0 * h1 -
        (x 0).val 1 * (x 1).val 2 * h2 + (x 0).val 2 * (x 1).val 1 * h2)
    · linear_combination (-((x 0).val 0 * (x 1).val 1 - (x 0).val 1 * (x 1).val 0) * h9 +
        ((x 0).val 0 * (x 1).val 2 - (x 0).val 2 * (x 1).val 0) * h7 -
        ((x 0).val 1 * (x 1).val 2 - (x 0).val 2 * (x 1).val 1) * h8)
    · linear_combination (-(x 0).val 0 * (x 1).val 1 * h6 + (x 0).val 1 * (x 1).val 0 * h6 -
        (x 0).val 0 * (x 1).val 2 * h3 + (x 0).val 2 * (x 1).val 0 * h3 -
        (x 0).val 1 * (x 1).val 2 * h4 + (x 0).val 2 * (x 1).val 1 * h4)

/-- Assuming `example44LinMap A` is a Reynolds operator on `Example44Lie K`, it is also a Reynolds
operator on the trace-extended `3`-Lie algebra if and only if the 3 compatibility equations
hold. -/
theorem example44_isReynolds_threeLie_iff {A : Matrix (Fin 3) (Fin 3) K}
    (hR : IsReynoldsOperator K 2 (example44LinMap A)) :
    @IsReynoldsOperator K 3 (Example44Lie K) _ _ _
        (FilippovAlgebra.traceExtendedFilippovAlgebra (isBracketTrace_example44Trace K))
        (example44LinMap A) ↔
      (A 0 1 * A 1 2 - A 1 1 * A 0 2 + A 0 0 * A 1 1 - A 1 0 * A 0 1) * A 0 1 = 0 ∧
      (A 0 1 * A 1 2 - A 1 1 * A 0 2 + A 0 0 * A 1 1 - A 1 0 * A 0 1) * A 1 1 = 0 ∧
      (A 0 1 * A 1 2 - A 1 1 * A 0 2 + A 0 0 * A 1 1 - A 1 0 * A 0 1) * A 2 1 = 0 := by
  rw [isReynoldsOperator_traceExtension_iff hR (isBracketTrace_example44Trace K)]
  have hrem0 : ∀ g : Fin 3 → Example44Lie K,
      FilippovAlgebra.bracket K ((0 : Fin 3).removeNth g) = ⁅g 1, g 2⁆ := fun _ ↦
    Example44Lie.bracket_apply _
  have hrem1 : ∀ g : Fin 3 → Example44Lie K,
      FilippovAlgebra.bracket K ((1 : Fin 3).removeNth g) = ⁅g 0, g 2⁆ := fun _ ↦
    Example44Lie.bracket_apply _
  have hrem2 : ∀ g : Fin 3 → Example44Lie K,
      FilippovAlgebra.bracket K ((2 : Fin 3).removeNth g) = ⁅g 0, g 1⁆ := fun _ ↦
    Example44Lie.bracket_apply _
  constructor
  · intro h
    have hb := h ![Example44Lie.e₀ K, Example44Lie.e₁ K, Example44Lie.e₂ K]
    rw [Fin.sum_univ_three, hrem0, hrem1, hrem2] at hb
    have hb0 := congrArg (fun u ↦ u.val 0) hb
    have hb1 := congrArg (fun u ↦ u.val 1) hb
    have hb2 := congrArg (fun u ↦ u.val 2) hb
    simp only [Example44Lie.val_add, Example44Lie.val_smul, Example44Lie.val_zero,
      Fin.val_zero, Fin.val_one, Fin.val_two, example44Trace_apply, val_example44LinMap,
      Example44Lie.val_lie, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Example44Lie.e₀, Example44Lie.e₁, Example44Lie.e₂] at hb0 hb1 hb2
    exact ⟨by linear_combination hb0, by linear_combination hb1, by linear_combination hb2⟩
  · rintro ⟨e0, e1, e2⟩ x
    rw [Fin.sum_univ_three, hrem0, hrem1, hrem2]
    let d : K :=
      (x 0).val 0 * ((x 1).val 1 * (x 2).val 2 - (x 1).val 2 * (x 2).val 1) -
      (x 0).val 1 * ((x 1).val 0 * (x 2).val 2 - (x 1).val 2 * (x 2).val 0) +
      (x 0).val 2 * ((x 1).val 0 * (x 2).val 1 - (x 1).val 1 * (x 2).val 0)
    refine Example44Lie.ext ?_
    rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, Example44Lie.val_add,
      Example44Lie.val_smul, Example44Lie.val_zero, Fin.val_zero, Fin.val_one, Fin.val_two,
      example44Trace_apply, val_example44LinMap, Example44Lie.val_lie, Function.comp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact ⟨by linear_combination d * e0, by linear_combination d * e1,
      by linear_combination d * e2⟩

/-- Complete two-branch classification over any integral domain `K`: `example44LinMap A` is a
Reynolds operator on both `Example44Lie K` and its trace-extended `3`-Lie algebra if and only if
either its second column vanishes with `A 1 0 * A 0 2 = A 0 0 * A 1 2`, or its third column has
`A 0 2 = A 1 2 = 0` with `A 0 0 = -A 1 1` and `A 1 0 * A 0 1 = -A 1 1 ^ 2`. -/
theorem example44_simultaneous_reynolds_iff [IsDomain K] (A : Matrix (Fin 3) (Fin 3) K) :
    (IsReynoldsOperator K 2 (example44LinMap A) ∧
      @IsReynoldsOperator K 3 (Example44Lie K) _ _ _
        (FilippovAlgebra.traceExtendedFilippovAlgebra (isBracketTrace_example44Trace K))
        (example44LinMap A)) ↔
      (A 0 1 = 0 ∧ A 1 1 = 0 ∧ A 2 1 = 0 ∧ A 1 0 * A 0 2 = A 0 0 * A 1 2) ∨
      (A 0 0 = -A 1 1 ∧ A 1 0 * A 0 1 = -A 1 1 ^ 2 ∧ A 0 2 = 0 ∧ A 1 2 = 0) := by
  constructor
  · rintro ⟨hLie, hThree⟩
    obtain ⟨e0, e1, e2⟩ := (example44_isReynolds_threeLie_iff hLie).mp hThree
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := (example44_isReynolds_lie_iff A).mp hLie
    by_cases hcol : A 0 1 = 0 ∧ A 2 1 = 0
    · rcases hcol with ⟨ha01, ha21⟩
      by_cases ha11 : A 1 1 = 0
      · left; refine ⟨ha01, ha11, ha21, ?_⟩; rw [ha11] at h7; linear_combination -h7
      · exfalso
        have hsq : A 1 1 ^ 2 ≠ 0 := pow_ne_zero 2 ha11
        have ha00 : 1 - A 0 0 = 0 := (mul_eq_zero.mp (by rw [ha01] at h9; linear_combination h9)
          ).resolve_right hsq
        have ha02 : 1 - A 0 2 = 0 := (mul_eq_zero.mp
          (by rw [ha01] at e1; linear_combination e1 + ha00 * A 1 1 ^ 2)).resolve_right hsq
        exact hsq (by rw [ha01] at h8; linear_combination h8 + ha02 * A 1 1 ^ 2)
    · right
      have hne : A 0 1 ≠ 0 ∨ A 2 1 ≠ 0 := by tauto
      have cancel_col : ∀ p : K, p * A 0 1 = 0 → p * A 2 1 = 0 → p = 0 := fun p hp0 hp2 ↦
        hne.elim ((mul_eq_zero.mp hp0).resolve_right) ((mul_eq_zero.mp hp2).resolve_right)
      have hE1 : A 1 0 * A 0 2 - A 0 0 * A 1 2 + A 1 2 = 0 := cancel_col _ h1 h3
      have hE2 : A 1 1 * A 0 2 - A 0 1 * A 1 2 - A 0 2 = 0 := cancel_col _ h2 h4
      have hE3 : A 0 0 + A 1 1 - A 0 0 * A 1 1 + A 1 0 * A 0 1 = 0 := cancel_col _ h5 h6
      have hdet12 : A 0 0 * A 1 1 - A 1 0 * A 0 1 = 0 := by linear_combination -h9 + hE3 * A 1 1
      have ha00 : A 0 0 = -A 1 1 := by linear_combination hE3 + hdet12
      exact ⟨ha00, by linear_combination -hdet12 + A 1 1 * ha00,
        by linear_combination h8 - (A 1 1 + 1) * hE2,
        by linear_combination h7 + (A 1 1 + 1) * hE1⟩
  · intro hbr
    have hLie : IsReynoldsOperator K 2 (example44LinMap A) := by
      rw [example44_isReynolds_lie_iff]
      rcases hbr with ⟨ha01, ha11, ha21, hdet⟩ | ⟨ha00, hprod, ha02, ha12⟩
      · simp only [ha01, ha11, ha21]
        exact ⟨by ring, by ring, by ring, by ring, by ring, by ring,
          by linear_combination -hdet, by ring, by ring⟩
      · simp only [ha00, ha02, ha12]
        exact ⟨by ring, by ring, by ring, by ring, by linear_combination A 0 1 * hprod,
          by linear_combination A 2 1 * hprod, by ring, by ring,
          by linear_combination (A 1 1 + 1) * hprod⟩
    refine ⟨hLie, (example44_isReynolds_threeLie_iff hLie).mpr ?_⟩
    rcases hbr with ⟨ha01, ha11, ha21, _⟩ | ⟨ha00, hprod, ha02, ha12⟩
    · simp [ha01, ha11, ha21]
    · simp only [ha00, ha02, ha12]
      exact ⟨by linear_combination -A 0 1 * hprod, by linear_combination -A 1 1 * hprod,
        by linear_combination -A 2 1 * hprod⟩

/-- First explicit `3 × 3` matrix family of simultaneous Reynolds operators over a field `F`
(`a₂₁ ≠ 0`). -/
def example44Matrix1 {F : Type*} [Field F] (a₁₁ a₂₁ a₂₃ a₃₁ a₃₃ : F) :
    Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![a₁₁, 0, a₁₁ * a₂₃ / a₂₁], ![a₂₁, 0, a₂₃], ![a₃₁, 0, a₃₃]]

/-- Second explicit `3 × 3` matrix family of simultaneous Reynolds operators over a field `F`
(`a₁₂ ≠ 0`). -/
def example44Matrix2 {F : Type*} [Field F] (a₁₂ a₂₂ a₃₁ a₃₂ a₃₃ : F) :
    Matrix (Fin 3) (Fin 3) F :=
  Matrix.of ![![-a₂₂, a₁₂, 0], ![-a₂₂ ^ 2 / a₁₂, a₂₂, 0], ![a₃₁, a₃₂, a₃₃]]

/-- For any `a₂₁ ≠ 0` in a field `F`, `example44Matrix1` defines a Reynolds operator on both
`Example44Lie F` and its trace-extended `3`-Lie algebra. -/
theorem isSimultaneousReynolds_example44Matrix1 {F : Type*} [Field F]
    (a₁₁ a₂₁ a₂₃ a₃₁ a₃₃ : F) (ha₂₁ : a₂₁ ≠ 0) :
    IsReynoldsOperator F 2 (example44LinMap (example44Matrix1 a₁₁ a₂₁ a₂₃ a₃₁ a₃₃)) ∧
      @IsReynoldsOperator F 3 (Example44Lie F) _ _ _
        (FilippovAlgebra.traceExtendedFilippovAlgebra (isBracketTrace_example44Trace F))
        (example44LinMap (example44Matrix1 a₁₁ a₂₁ a₂₃ a₃₁ a₃₃)) := by
  rw [example44_simultaneous_reynolds_iff]
  left
  simp [example44Matrix1, mul_div_cancel₀ _ ha₂₁]

/-- For any `a₁₂ ≠ 0` in a field `F`, `example44Matrix2` defines a Reynolds operator on both
`Example44Lie F` and its trace-extended `3`-Lie algebra. -/
theorem isSimultaneousReynolds_example44Matrix2 {F : Type*} [Field F]
    (a₁₂ a₂₂ a₃₁ a₃₂ a₃₃ : F) (ha₁₂ : a₁₂ ≠ 0) :
    IsReynoldsOperator F 2 (example44LinMap (example44Matrix2 a₁₂ a₂₂ a₃₁ a₃₂ a₃₃)) ∧
      @IsReynoldsOperator F 3 (Example44Lie F) _ _ _
        (FilippovAlgebra.traceExtendedFilippovAlgebra (isBracketTrace_example44Trace F))
        (example44LinMap (example44Matrix2 a₁₂ a₂₂ a₃₁ a₃₂ a₃₃)) := by
  rw [example44_simultaneous_reynolds_iff]
  right
  simp [example44Matrix2, div_mul_cancel₀ _ ha₁₂]

/-! ### 5. Counterexample to the Printed Bracket Formula on `Example44Lie ℝ` -/

/-- Concrete `3 × 3` real matrix `[[1, 0, 1], [1, 0, 1], [0, 0, 0]]` obtained by specializing the
first simultaneous Reynolds family at `a₁₁ = a₂₁ = a₂₃ = 1` and `a₃₁ = a₃₃ = 0`. -/
def example44CounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1, 0, 1], ![1, 0, 1], ![0, 0, 0]]

/-- `example44CounterexampleMatrix` agrees with `example44Matrix1 1 1 1 0 0`. -/
theorem example44CounterexampleMatrix_eq :
    example44CounterexampleMatrix = example44Matrix1 (F := ℝ) 1 1 1 0 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [example44CounterexampleMatrix, example44Matrix1]

/-- Concrete simultaneous Reynolds operator `R : Example44Lie ℝ →ₗ[ℝ] Example44Lie ℝ` sending
`e₀ ↦ e₀ + e₁`, `e₁ ↦ 0`, and `e₂ ↦ e₀ + e₁`. -/
noncomputable def example44CounterexampleMap : Example44Lie ℝ →ₗ[ℝ] Example44Lie ℝ :=
  example44LinMap example44CounterexampleMatrix

/-- On `Example44Lie ℝ` equipped with `example44Trace ℝ` and the genuine simultaneous Reynolds
operator `example44CounterexampleMap`, all hypotheses for inducing a trace-extended Reynolds
`3`-Lie algebra hold, yet the printed bracket expression `cor43PrintedBracket` evaluates at the
repeated tuple `![e₀, e₀, e₀]` to `(2 : ℝ) • e₁ ≠ 0`, refuting alternation. -/
theorem cor43PrintedBracket_not_alternating :
    IsReynoldsOperator ℝ 2 example44CounterexampleMap ∧
    FilippovAlgebra.IsBracketTrace ℝ 2 (example44Trace ℝ) ∧
    @IsReynoldsOperator ℝ 3 (Example44Lie ℝ) _ _ _
      (FilippovAlgebra.traceExtendedFilippovAlgebra (isBracketTrace_example44Trace ℝ))
      example44CounterexampleMap ∧
    cor43PrintedBracket (example44Trace ℝ) example44CounterexampleMap
      ![Example44Lie.e₀ ℝ, Example44Lie.e₀ ℝ, Example44Lie.e₀ ℝ] =
      (2 : ℝ) • Example44Lie.e₁ ℝ ∧
    cor43PrintedBracket (example44Trace ℝ) example44CounterexampleMap
      ![Example44Lie.e₀ ℝ, Example44Lie.e₀ ℝ, Example44Lie.e₀ ℝ] ≠ 0 := by
  have hsim := isSimultaneousReynolds_example44Matrix1 (F := ℝ) 1 1 1 0 0 one_ne_zero
  rw [← example44CounterexampleMatrix_eq] at hsim
  have heval : cor43PrintedBracket (example44Trace ℝ) example44CounterexampleMap
      ![Example44Lie.e₀ ℝ, Example44Lie.e₀ ℝ, Example44Lie.e₀ ℝ] =
      (2 : ℝ) • Example44Lie.e₁ ℝ := by
    let u : Fin 3 → Example44Lie ℝ :=
      ![Example44Lie.e₀ ℝ, Example44Lie.e₀ ℝ, Example44Lie.e₀ ℝ]
    have hRu : ∀ j : Fin 3,
        example44CounterexampleMap (u j) = Example44Lie.e₀ ℝ + Example44Lie.e₁ ℝ := fun j ↦ by
      ext k; fin_cases j <;> fin_cases k <;>
        norm_num [u, example44CounterexampleMap, val_example44LinMap,
          example44CounterexampleMatrix, Example44Lie.e₀, Example44Lie.e₁]
    have hfR : ∀ j : Fin 3, example44Trace ℝ (example44CounterexampleMap (u j)) = 1 := fun j ↦ by
      rw [hRu j]; norm_num [Example44Lie.e₀, Example44Lie.e₁]
    have hrem1 : ∀ j : Fin 3,
        FilippovAlgebra.bracket ℝ (j.removeNth (example44CounterexampleMap ∘ u)) = 0 := fun j ↦ by
      rw [Example44Lie.bracket_apply, show j.removeNth (example44CounterexampleMap ∘ u) 0 = _ from
        hRu (j.succAbove 0), show j.removeNth (example44CounterexampleMap ∘ u) 1 = _ from
        hRu (j.succAbove 1), lie_self]
    have hrem2 : ∀ i j : Fin 3, FilippovAlgebra.bracket ℝ
        (snocDoubleRemoveNth i j (example44CounterexampleMap ∘ u) (u i)) =
        -Example44Lie.e₁ ℝ := fun i j ↦ by
      rw [Example44Lie.bracket_apply]
      have h0 : snocDoubleRemoveNth i j (example44CounterexampleMap ∘ u) (u i) 0 =
          Example44Lie.e₀ ℝ + Example44Lie.e₁ ℝ := by fin_cases i <;> fin_cases j <;> exact hRu _
      have h1 : snocDoubleRemoveNth i j (example44CounterexampleMap ∘ u) (u i) 1 =
          Example44Lie.e₀ ℝ := by fin_cases i <;> fin_cases j <;> rfl
      rw [h0, h1, add_lie, lie_self, zero_add, Example44Lie.lie_e₁_e₀]
    change cor43PrintedBracket (example44Trace ℝ) example44CounterexampleMap u = _
    rw [cor43PrintedBracket_apply]
    simp only [hfR, one_smul, hrem1, smul_zero, Finset.sum_const_zero, add_zero, hrem2]
    rw [Fin.sum_univ_three]
    simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Fin.val_zero, Fin.val_one,
      Fin.val_two]
    rw [Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
    ext k; fin_cases k <;> norm_num [Example44Lie.e₁]
  refine ⟨hsim.1, isBracketTrace_example44Trace ℝ, hsim.2, heval, ?_⟩
  rw [heval]
  intro hzero
  have hcoord := congrArg (fun v ↦ v.val 1) hzero
  norm_num [Example44Lie.e₁] at hcoord
end Example44Classification
end Example44
end Papers.arxiv_2108_04407
