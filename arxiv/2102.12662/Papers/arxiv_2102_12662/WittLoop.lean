module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandro Mattarei, "A sandwich in thin Lie
   algebras", arXiv:2102.12662 (v2), https://arxiv.org/abs/2102.12662 (Proc. Edinb. Math. Soc.,
   II. Ser. 65 (2022), 136-145). Original paper copyright (c) 2021 Sandro Mattarei, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Algebra.Lie.Sandwich.CyclicLoop
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2102_12662.SandwichTheory

/-!
# Modular Witt Lie Algebras, Thin Cyclic Loop Algebras, and Sandwich Witnesses

Constructs the modular Witt Lie algebra $W_1(p)$ over $\mathbb{F}_p = \mathrm{ZMod}\,p$ for prime
$p$ as derivations $X^i \partial_X$ of truncated polynomials $\mathbb{F}_p[X]/(X^p)$, endows it
with the cyclic $\mathrm{ZMod}\,(p - 1)$-grading $\deg(X^i \partial_X) = -(i - 1)$, and forms
its positive cyclic loop algebra $L(W_1(p), p - 1)$.

For every prime $p \ge 3$, we prove that $L(W_1(p), p - 1)$ is an infinite-dimensional thin Lie
algebra with second diamond $L_p$, and for $p \ge 5$ it admits the explicit sandwich element
$y_p = t \otimes X^{p-1} \partial_X \in L_1$ spanning $C_{L_1}(L_2)$, illustrating the loop
algebra realizations of Sandro Mattarei, *A sandwich in thin Lie algebras*
(`arXiv:2102.12662v2` / `arXiv:2102.12662`, `Sandwiches.tex`).
Concrete instantiations at $p = 7$ and $p = 5$ establish joint intended-domain satisfiability of
the main sandwich theorems, the characteristic-$5$ borderline remark, and a non-homogeneous ideal
witness in $L(W_1(7), 6)$ containing no term of the lower central series.

## Main declarations

- **Modular Witt Lie algebra**: `wittEnd`, `lie_wittEnd`, `wittSubalgebra`, `WittAlgebra`,
  `linearIndependent_wittEnd`, `wittBasis`, `lie_wittBasis`, `finrank_wittAlgebra`.
- **Cyclic grading and Witt sandwich**: `WittAlgebra.zmodPredGrade`,
  `WittAlgebra.instGradedLieAlgebraZModPredGrade`, `WittAlgebra.finrank_zmodPredGrade_one`,
  `WittAlgebra.finrank_zmodPredGrade_of_ne_one`, `WittAlgebra.isAdSquareZero_wittBasis_pred`,
  `WittAlgebra.isSandwich_wittBasis_pred`.
- **Thin Witt loop algebras**: `WittLoop`, `WittLoop.sandwichElement`,
  `WittLoop.isThinLieAlgebra`, `WittLoop.isSecondDiamond`,
  `WittLoop.isAdSquareZero_sandwichElement`, `WittLoop.isSandwich_sandwichElement`,
  `WittLoop.span_sandwichElement_eq_gradedCentralizer`,
  `WittLoop.exists_lieIdeal_not_lowerCentralSeries_le`.
- **Small-prime witnesses (`p = 7` and `p = 5`)**: `WittLoopSeven`,
  `isSecondDiamond_wittLoopSeven`, `odd_ringChar_zmod_seven`, `isSandwich_sandwichSeven`,
  `joint_satisfiability_wittLoopSeven`, `exists_lieIdeal_not_lowerCentralSeries_le_wittLoopSeven`,
  `WittLoopFive`, `isSecondDiamond_wittLoopFive`, `lie_grade_seven_sandwichFive`,
  `isDiamond_nine_wittLoopFive`, `isSandwich_sandwichFive`.

## Source correspondence

- Abstract (`Sandwiches.tex`, line 110):
  `WittLoop.exists_lieIdeal_not_lowerCentralSeries_le`,
  `exists_lieIdeal_not_lowerCentralSeries_le_wittLoopSeven`.
- Theorem 1, Theorem 11, and Section 3
  (`Sandwiches.tex`):
  `WittLoop`, `WittLoop.isThinLieAlgebra`, `WittLoop.isSecondDiamond`,
  `WittLoop.isSandwich_sandwichElement`, `WittLoopSeven`, `joint_satisfiability_wittLoopSeven`.
- Remark 12 (`Sandwiches.tex`):
  `WittLoopFive`, `isSecondDiamond_wittLoopFive`, `finrank_grade_three_wittLoopFive`,
  `finrank_grade_five_wittLoopFive`, `lie_grade_seven_sandwichFive`,
  `isDiamond_nine_wittLoopFive`, `isSandwich_sandwichFive`.
-/

@[expose] public section

open scoped DirectSum

namespace Papers.arxiv_2102_12662

open LieAlgebra

/-! ### 1. The modular Witt Lie algebra $W_1(p)$ -/

section WittEndomorphism

/-- The derivation $X^i \partial_X$ acting on truncated polynomials $\mathbb{F}_p[X]/(X^p)$
represented by `Fin p → ZMod p`. -/
def wittEnd (p : ℕ) (i : Fin p) : Module.End (ZMod p) (Fin p → ZMod p) where
  toFun f k :=
    if h : i.1 ≤ k.1 ∧ k.1 + 1 - i.1 < p then
      ((k.1 + 1 - i.1 : ℕ) : ZMod p) * f ⟨k.1 + 1 - i.1, h.2⟩
    else 0
  map_add' f g := by ext k; dsimp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' c f := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> [ring; simp]

/-- Coordinate evaluation of `wittEnd`. -/
@[simp]
theorem wittEnd_apply (p : ℕ) (i : Fin p) (f : Fin p → ZMod p) (k : Fin p) :
    wittEnd p i f k =
      if h : i.1 ≤ k.1 ∧ k.1 + 1 - i.1 < p then
        ((k.1 + 1 - i.1 : ℕ) : ZMod p) * f ⟨k.1 + 1 - i.1, h.2⟩
      else 0 :=
  rfl

/-- Action of `wittEnd p i` on a monomial basis vector `Pi.single r 1`. -/
theorem wittEnd_single (p : ℕ) (i r : Fin p) :
    wittEnd p i (Pi.single r (1 : ZMod p)) =
      if h : 1 ≤ r.1 ∧ r.1 + i.1 - 1 < p then
        (r.1 : ZMod p) • Pi.single ⟨r.1 + i.1 - 1, h.2⟩ (1 : ZMod p)
      else 0 := by
  ext k
  rw [wittEnd_apply]
  by_cases h : 1 ≤ r.1 ∧ r.1 + i.1 - 1 < p
  · rw [dite_eq_left h]
    by_cases hk : k = ⟨r.1 + i.1 - 1, h.2⟩
    · subst hk
      have hcond : i.1 ≤ r.1 + i.1 - 1 ∧ (r.1 + i.1 - 1) + 1 - i.1 < p :=
        ⟨by omega, by rw [show (r.1 + i.1 - 1) + 1 - i.1 = r.1 by omega]; exact r.2⟩
      rw [dite_eq_left hcond,
        show (⟨(⟨r.1 + i.1 - 1, h.2⟩ : Fin p).1 + 1 - i.1, hcond.2⟩ : Fin p) = r from
          Fin.ext (by dsimp only; omega),
        Pi.single_eq_same, mul_one, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      dsimp only; congr 1; omega
    · rw [Pi.smul_apply, Pi.single_eq_of_ne hk, smul_zero]
      split_ifs with hcond
      · have hne : (⟨k.1 + 1 - i.1, hcond.2⟩ : Fin p) ≠ r := by
          intro heq; have heqv := congrArg Fin.val heq; dsimp only at heqv
          exact hk (Fin.ext (by dsimp only; omega))
        rw [Pi.single_eq_of_ne hne, mul_zero]
      · rfl
  · rw [dite_eq_right h, Pi.zero_apply]
    split_ifs with hcond
    · by_cases heq : (⟨k.1 + 1 - i.1, hcond.2⟩ : Fin p) = r
      · have heqv := congrArg Fin.val heq; dsimp only at heqv
        by_cases hr0 : r.1 = 0
        · have hz : ((k.1 + 1 - i.1 : ℕ) : ZMod p) = 0 := by
            rw [show k.1 + 1 - i.1 = 0 by omega, Nat.cast_zero]
          rw [hz, zero_mul]
        · exact absurd ⟨by omega, by have := k.2; omega⟩ h
      · rw [Pi.single_eq_of_ne heq, mul_zero]
    · rfl

private lemma wittEnd_wittEnd_single (p : ℕ) {i j r : Fin p}
    (hij : 1 ≤ i.1 + j.1) (hr : 1 ≤ r.1) :
    wittEnd p i (wittEnd p j (Pi.single r (1 : ZMod p))) =
      if hk : r.1 + i.1 + j.1 - 2 < p then
        ((r.1 : ZMod p) * ((r.1 + j.1 - 1 : ℕ) : ZMod p)) •
          Pi.single ⟨r.1 + i.1 + j.1 - 2, hk⟩ (1 : ZMod p)
      else 0 := by
  rw [wittEnd_single]
  by_cases hj : 1 ≤ r.1 ∧ r.1 + j.1 - 1 < p
  · rw [dite_eq_left hj, map_smul, wittEnd_single]
    by_cases hi : 1 ≤ r.1 + j.1 - 1 ∧ (r.1 + j.1 - 1) + i.1 - 1 < p
    · have hi' : 1 ≤ (⟨r.1 + j.1 - 1, hj.2⟩ : Fin p).1 ∧
          (⟨r.1 + j.1 - 1, hj.2⟩ : Fin p).1 + i.1 - 1 < p := by simpa using hi
      have hk : r.1 + i.1 + j.1 - 2 < p := by omega
      rw [dite_eq_left hi', dite_eq_left hk, smul_smul,
        show (⟨(⟨r.1 + j.1 - 1, hj.2⟩ : Fin p).1 + i.1 - 1, hi'.2⟩ : Fin p) =
          ⟨r.1 + i.1 + j.1 - 2, hk⟩ from Fin.ext (by dsimp only; omega)]
    · have hi' : ¬(1 ≤ (⟨r.1 + j.1 - 1, hj.2⟩ : Fin p).1 ∧
          (⟨r.1 + j.1 - 1, hj.2⟩ : Fin p).1 + i.1 - 1 < p) := by simpa using hi
      rw [dite_eq_right hi', smul_zero]
      by_cases hk : r.1 + i.1 + j.1 - 2 < p
      · rw [dite_eq_left hk, show r.1 + j.1 - 1 = 0 by omega, Nat.cast_zero, mul_zero, zero_smul]
      · rw [dite_eq_right hk]
  · rw [dite_eq_right hj, map_zero]
    by_cases hk : r.1 + i.1 + j.1 - 2 < p
    · rw [dite_eq_left hk, show r.1 + j.1 - 1 = p by omega, ZMod.natCast_self, mul_zero,
        zero_smul]
    · rw [dite_eq_right hk]

section Bracket

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Standard Witt Lie bracket identity $[X^i \partial_X, X^j \partial_X] = (j - i) X^{i+j-1}
\partial_X$ when $1 \le i + j$ and $i + j - 1 < p$, and $0$ otherwise. -/
theorem lie_wittEnd (p : ℕ) (i j : Fin p) :
    ⁅wittEnd p i, wittEnd p j⁆ =
      if h : 1 ≤ i.1 + j.1 ∧ i.1 + j.1 - 1 < p then
        ((j.1 : ZMod p) - (i.1 : ZMod p)) • wittEnd p ⟨i.1 + j.1 - 1, h.2⟩
      else 0 := by
  by_cases hij0 : i.1 + j.1 = 0
  · obtain rfl : i = j := Fin.ext (by omega); rw [lie_self, dite_eq_right (by omega)]
  · have hij : 1 ≤ i.1 + j.1 := by omega
    apply (Pi.basisFun (ZMod p) (Fin p)).ext; intro r
    rw [Pi.basisFun_apply, Ring.lie_def, LinearMap.sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp]
    by_cases hr : 1 ≤ r.1
    · rw [wittEnd_wittEnd_single p hij hr, wittEnd_wittEnd_single p (by omega : 1 ≤ j.1 + i.1) hr]
      by_cases hk : r.1 + i.1 + j.1 - 2 < p
      · have hk' : r.1 + j.1 + i.1 - 2 < p := by omega
        have hres : 1 ≤ i.1 + j.1 ∧ i.1 + j.1 - 1 < p := ⟨hij, by omega⟩
        have hr_step : 1 ≤ r.1 ∧ r.1 + (⟨i.1 + j.1 - 1, hres.2⟩ : Fin p).1 - 1 < p := by
          dsimp only; omega
        rw [dite_eq_left hk, dite_eq_left hk', dite_eq_left hres, LinearMap.smul_apply,
          wittEnd_single, dite_eq_left hr_step,
          show (⟨r.1 + j.1 + i.1 - 2, hk'⟩ : Fin p) = ⟨r.1 + i.1 + j.1 - 2, hk⟩ from
            Fin.ext (by dsimp only; omega),
          show (⟨r.1 + (⟨i.1 + j.1 - 1, hres.2⟩ : Fin p).1 - 1, hr_step.2⟩ : Fin p) =
            ⟨r.1 + i.1 + j.1 - 2, hk⟩ from Fin.ext (by dsimp only; omega),
          smul_smul, ← sub_smul]
        congr 1
        rw [Nat.cast_sub (by omega : 1 ≤ r.1 + j.1), Nat.cast_sub (by omega : 1 ≤ r.1 + i.1),
          Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
      · rw [dite_eq_right hk, dite_eq_right (by omega : ¬ r.1 + j.1 + i.1 - 2 < p), sub_zero]
        split_ifs with hres
        · have hstep : ¬(1 ≤ r.1 ∧ r.1 + (⟨i.1 + j.1 - 1, hres.2⟩ : Fin p).1 - 1 < p) := by
            dsimp only; omega
          rw [LinearMap.smul_apply, wittEnd_single, dite_eq_right hstep, smul_zero]
        · rfl
    · have hw0 : ∀ k : Fin p, wittEnd p k (Pi.single r (1 : ZMod p)) = 0 := fun k ↦ by
        rw [wittEnd_single, dite_eq_right (by omega)]
      rw [hw0 j, hw0 i, map_zero, map_zero, sub_self]
      split_ifs with hres
      · rw [LinearMap.smul_apply, hw0 ⟨i.1 + j.1 - 1, hres.2⟩, smul_zero]
      · rfl

/-- The modular Witt Lie algebra $W_1(p)$ as a Lie subalgebra of
`Module.End (ZMod p) (Fin p → ZMod p)` spanned by `wittEnd p`. -/
def wittSubalgebra (p : ℕ) :
    LieSubalgebra (ZMod p) (Module.End (ZMod p) (Fin p → ZMod p)) :=
  { Submodule.span (ZMod p) (Set.range (wittEnd p)) with
    lie_mem' := by
      intro x y hx hy
      induction hx, hy using Submodule.span_induction₂ with
      | mem_mem _ _ hx' hy' =>
        obtain ⟨i, rfl⟩ := hx'; obtain ⟨j, rfl⟩ := hy'; rw [lie_wittEnd]
        split_ifs
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
        · exact Submodule.zero_mem _
      | zero_left => rw [zero_lie]; exact Submodule.zero_mem _
      | zero_right => rw [lie_zero]; exact Submodule.zero_mem _
      | add_left _ _ _ _ _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
      | add_right _ _ _ _ _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
      | smul_left c _ _ _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ c h
      | smul_right c _ _ _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h }

/-- Membership in `wittSubalgebra` coincides with membership in
`Submodule.span (ZMod p) (Set.range (wittEnd p))`. -/
@[simp, grind =]
theorem mem_wittSubalgebra_iff {p : ℕ} {x : Module.End (ZMod p) (Fin p → ZMod p)} :
    x ∈ wittSubalgebra p ↔ x ∈ Submodule.span (ZMod p) (Set.range (wittEnd p)) :=
  Iff.rfl

/-- `wittSubalgebra` is generated as a Lie subalgebra by `Set.range (wittEnd p)`. -/
theorem wittSubalgebra_eq_lieSpan (p : ℕ) :
    wittSubalgebra p =
      LieSubalgebra.lieSpan (ZMod p) (Module.End (ZMod p) (Fin p → ZMod p))
        (Set.range (wittEnd p)) := by
  refine le_antisymm (fun x hx ↦ ?_)
    (LieSubalgebra.lieSpan_le.mpr fun _ hx ↦ Submodule.subset_span hx)
  rw [mem_wittSubalgebra_iff] at hx
  exact Submodule.span_induction (fun _ hy ↦ LieSubalgebra.subset_lieSpan hy)
    (LieSubalgebra.zero_mem _) (fun _ _ _ _ ha hb ↦ LieSubalgebra.add_mem _ ha hb)
    (fun c _ _ ha ↦ LieSubalgebra.smul_mem _ c ha) hx

end Bracket

/-- The modular Witt Lie algebra $W_1(p)$ over `ZMod p`. -/
def WittAlgebra (p : ℕ) : Type := ↥(wittSubalgebra p)

/-- Underlying linear endomorphism of an element of `WittAlgebra p`. -/
def WittAlgebra.val {p : ℕ} (x : WittAlgebra p) : Module.End (ZMod p) (Fin p → ZMod p) :=
  Subtype.val x

/-- Coercion from `WittAlgebra p` to `Module.End (ZMod p) (Fin p → ZMod p)`. -/
instance instCoeOutWittAlgebra (p : ℕ) :
    CoeOut (WittAlgebra p) (Module.End (ZMod p) (Fin p → ZMod p)) :=
  ⟨WittAlgebra.val⟩

/-- Constructor for elements of `WittAlgebra p`. -/
def WittAlgebra.mk {p : ℕ} (f : Module.End (ZMod p) (Fin p → ZMod p))
    (hf : f ∈ wittSubalgebra p) : WittAlgebra p :=
  ⟨f, hf⟩

/-- Extensionality for `WittAlgebra p`. -/
@[ext]
theorem WittAlgebra.ext {p : ℕ} {x y : WittAlgebra p}
    (h : (x : Module.End (ZMod p) (Fin p → ZMod p)) = y) : x = y :=
  Subtype.ext h

/-- Lie ring structure on `WittAlgebra p` inherited from
`Module.End (ZMod p) (Fin p → ZMod p)`. -/
instance instLieRingWittAlgebra (p : ℕ) : LieRing (WittAlgebra p) :=
  let _ : LieRing (Module.End (ZMod p) (Fin p → ZMod p)) := LieRing.ofAssociativeRing
  inferInstanceAs (LieRing ↥(wittSubalgebra p))

/-- `ZMod p`-Lie algebra structure on `WittAlgebra p`. -/
instance instLieAlgebraWittAlgebra (p : ℕ) : LieAlgebra (ZMod p) (WittAlgebra p) :=
  let _ : LieRing (Module.End (ZMod p) (Fin p → ZMod p)) := LieRing.ofAssociativeRing
  inferInstanceAs (LieAlgebra (ZMod p) ↥(wittSubalgebra p))

/-- The Witt derivations `wittEnd p i` (`i : Fin p`) are linearly independent over `ZMod p` when
`2 ≤ p`, verified by evaluating on the indeterminate `X = Pi.single ⟨1, _⟩ 1`. -/
theorem linearIndependent_wittEnd (p : ℕ) (hp2 : 2 ≤ p) :
    LinearIndependent (ZMod p) (wittEnd p) := by
  let e1 : Fin p → ZMod p := Pi.single ⟨1, hp2⟩ (1 : ZMod p)
  have heval : ∀ i : Fin p, wittEnd p i e1 = Pi.single i (1 : ZMod p) := fun i ↦ by
    dsimp only [e1]; rw [wittEnd_single]
    have hcond : 1 ≤ (⟨1, hp2⟩ : Fin p).1 ∧ (⟨1, hp2⟩ : Fin p).1 + i.1 - 1 < p := by simp [i.2]
    rw [dite_eq_left hcond,
      show (⟨(⟨1, hp2⟩ : Fin p).1 + i.1 - 1, hcond.2⟩ : Fin p) = i from Fin.ext (by simp),
      show ((⟨1, hp2⟩ : Fin p).1 : ZMod p) = 1 by simp, one_smul]
  rw [Fintype.linearIndependent_iff]; intro c hc i₀
  have h0 := congrArg (fun f : Module.End (ZMod p) (Fin p → ZMod p) ↦ f e1 i₀) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, Pi.zero_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, heval] at h0
  rwa [Finset.sum_eq_single i₀ (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji.symm, mul_zero])
    (fun hi ↦ (hi (Finset.mem_univ i₀)).elim), Pi.single_eq_same, mul_one] at h0

/-- The canonical basis `{e_{-1}, e_0, ..., e_{p-2}}` of `WittAlgebra p`, where `wittBasis p i`
corresponds to $X^i \partial_X = e_{i-1}$. -/
noncomputable def wittBasis (p : ℕ) [Fact p.Prime] :
    Module.Basis (Fin p) (ZMod p) (WittAlgebra p) :=
  let v : Fin p → WittAlgebra p := fun i ↦
    WittAlgebra.mk (wittEnd p i) (Submodule.subset_span ⟨i, rfl⟩)
  have hli : LinearIndependent (ZMod p) v := by
    rw [Fintype.linearIndependent_iff]; intro c hc i
    have hval : ∑ j : Fin p, c j • wittEnd p j = 0 := by
      let φ : WittAlgebra p →ₗ[ZMod p] Module.End (ZMod p) (Fin p → ZMod p) :=
        { toFun := WittAlgebra.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      have hsum : (∑ j : Fin p, c j • v j).val = ∑ j : Fin p, c j • wittEnd p j :=
        map_sum φ _ Finset.univ
      rw [← hsum]; exact congrArg WittAlgebra.val hc
    exact (Fintype.linearIndependent_iff.mp
      (linearIndependent_wittEnd p (Fact.out : p.Prime).two_le)) c hval i
  have hsp : ⊤ ≤ Submodule.span (ZMod p) (Set.range v) := by
    rintro ⟨xval, hx⟩ _
    rw [mem_wittSubalgebra_iff] at hx
    refine Submodule.span_induction
      (p := fun y hy ↦ (WittAlgebra.mk y hy) ∈ Submodule.span (ZMod p) (Set.range v))
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hx
    rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩
  Module.Basis.mk hli hsp

/-- Underlying endomorphism of `wittBasis p i`. -/
@[simp]
theorem val_wittBasis (p : ℕ) [Fact p.Prime] (i : Fin p) :
    (wittBasis p i : Module.End (ZMod p) (Fin p → ZMod p)) = wittEnd p i := by
  dsimp only [wittBasis]; rw [Module.Basis.mk_apply]; rfl

/-- Lie bracket of basis elements in `WittAlgebra p`. -/
theorem lie_wittBasis (p : ℕ) [Fact p.Prime] (i j : Fin p) :
    ⁅wittBasis p i, wittBasis p j⁆ =
      if h : 1 ≤ i.1 + j.1 ∧ i.1 + j.1 - 1 < p then
        ((j.1 : ZMod p) - (i.1 : ZMod p)) • wittBasis p ⟨i.1 + j.1 - 1, h.2⟩
      else 0 := by
  let _ : LieRing (Module.End (ZMod p) (Fin p → ZMod p)) := LieRing.ofAssociativeRing
  apply WittAlgebra.ext
  rw [show WittAlgebra.val ⁅wittBasis p i, wittBasis p j⁆ =
    ⁅(wittBasis p i : Module.End (ZMod p) (Fin p → ZMod p)),
      (wittBasis p j : Module.End (ZMod p) (Fin p → ZMod p))⁆ from rfl,
    val_wittBasis, val_wittBasis, lie_wittEnd]
  split_ifs with h
  · change _ = ((j.1 : ZMod p) - (i.1 : ZMod p)) •
      (wittBasis p ⟨i.1 + j.1 - 1, h.2⟩ : Module.End (ZMod p) (Fin p → ZMod p))
    rw [val_wittBasis]
  · rfl

/-- Dimension of the modular Witt Lie algebra $W_1(p)$ over `ZMod p`. -/
theorem finrank_wittAlgebra (p : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (WittAlgebra p) = p := by
  rw [Module.finrank_eq_card_basis (wittBasis p), Fintype.card_fin]

end WittEndomorphism

/-! ### 2. Cyclic $\mathrm{ZMod}\,(p - 1)$-grading and sandwich element in $W_1(p)$ -/

private lemma pred_lt_self (p : ℕ) [Fact p.Prime] : p - 1 < p :=
  Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos

private lemma neZero_pred (p : ℕ) [Fact p.Prime] : NeZero (p - 1) :=
  ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩

private lemma pred_index_lt (p : ℕ) [Fact p.Prime] (r : ZMod (p - 1)) : (1 - r).val < p := by
  have : NeZero (p - 1) := neZero_pred p
  have hlt : (1 - r).val < p - 1 := ZMod.val_lt (1 - r)
  omega

private lemma two_ne_zero_zmod (p : ℕ) (hp3 : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h0
  rw [← Nat.cast_two, ZMod.natCast_eq_zero_iff] at h0
  exact absurd (Nat.le_of_dvd (by decide) h0) (by omega)

namespace WittAlgebra

/-- The cyclic $\mathrm{ZMod}\,(p - 1)$-grading on `WittAlgebra p` placing `wittBasis p i`
($X^i \partial_X = e_{i-1}$) in degree $-(i - 1) \pmod{p - 1}$. -/
def zmodPredGrade (p : ℕ) [Fact p.Prime] :
    ZMod (p - 1) → Submodule (ZMod p) (WittAlgebra p) :=
  fun r ↦ Submodule.span (ZMod p)
    {wittBasis p i | (i : Fin p) (_ : (-((i.1 : ℤ) - 1) : ZMod (p - 1)) = r)}

/-- Definitional characterization of `WittAlgebra.zmodPredGrade`. -/
theorem zmodPredGrade_def (p : ℕ) [Fact p.Prime] (r : ZMod (p - 1)) :
    zmodPredGrade p r =
      Submodule.span (ZMod p)
        {wittBasis p i | (i : Fin p) (_ : (-((i.1 : ℤ) - 1) : ZMod (p - 1)) = r)} :=
  rfl

/-- Every basis vector `wittBasis p i` belongs to the homogeneous piece of degree
`(-((i.1 : ℤ) - 1) : ZMod (p - 1))`. -/
theorem wittBasis_mem_zmodPredGrade (p : ℕ) [Fact p.Prime] (i : Fin p) :
    wittBasis p i ∈ zmodPredGrade p (-((i.1 : ℤ) - 1) : ZMod (p - 1)) :=
  Submodule.subset_span ⟨i, rfl, rfl⟩

/-- The cyclic grading `WittAlgebra.zmodPredGrade p` makes `WittAlgebra p` a `ZMod (p - 1)`-graded
Lie algebra. -/
noncomputable instance instGradedLieAlgebraZModPredGrade (p : ℕ) [Fact p.Prime] :
    GradedLieAlgebra (zmodPredGrade p) where
  bracket_mem {r s x y} hx hy := by
    rw [zmodPredGrade_def] at hx hy ⊢
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem _ _ hx' hy' =>
      obtain ⟨i, hi, rfl⟩ := hx'
      obtain ⟨j, hj, rfl⟩ := hy'
      rw [lie_wittBasis]
      split_ifs with h
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i.1 + j.1 - 1, h.2⟩, ?_, rfl⟩)
        rw [← hi, ← hj, vadd_eq_add]; dsimp only; push_cast
        rw [Nat.cast_sub h.1, Nat.cast_add, Nat.cast_one]; ring
      · exact Submodule.zero_mem _
    | zero_left => rw [zero_lie]; exact Submodule.zero_mem _
    | zero_right => rw [lie_zero]; exact Submodule.zero_mem _
    | add_left _ _ _ _ _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
    | add_right _ _ _ _ _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
    | smul_left c _ _ _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ c h
    | smul_right c _ _ _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h
  toDecomposition :=
    let f : Fin p → ⨁ r : ZMod (p - 1), zmodPredGrade p r := fun i ↦
      DirectSum.of (fun r : ZMod (p - 1) ↦ zmodPredGrade p r)
        (-((i.1 : ℤ) - 1) : ZMod (p - 1)) ⟨wittBasis p i, wittBasis_mem_zmodPredGrade p i⟩
    let decomp : WittAlgebra p →ₗ[ZMod p] ⨁ r : ZMod (p - 1), zmodPredGrade p r :=
      (wittBasis p).constr (ZMod p) f
    DirectSum.Decomposition.ofLinearMap (zmodPredGrade p) decomp
      ((wittBasis p).ext fun i ↦ by simp [decomp, f])
      (DirectSum.linearMap_ext (ZMod p) fun r ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ by
        rw [zmodPredGrade_def] at hx
        refine Submodule.span_induction
          (p := fun y hy ↦
            (decomp ∘ₗ DirectSum.coeLinearMap (zmodPredGrade p))
              (DirectSum.lof (ZMod p) (ZMod (p - 1)) (fun s ↦ zmodPredGrade p s) r ⟨y, hy⟩) =
              DirectSum.lof (ZMod p) (ZMod (p - 1)) (fun s ↦ zmodPredGrade p s) r ⟨y, hy⟩)
          ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨i, hi, rfl⟩; subst hi; simp [decomp, f, DirectSum.lof_eq_of]
        · simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
          have h0 : (⟨(0 : WittAlgebra p), Submodule.zero_mem _⟩ : zmodPredGrade p r) = 0 := rfl
          rw [h0, map_zero, map_zero]
        · intro a b ha hb hma hmb
          rw [show (⟨a + b, Submodule.add_mem _ ha hb⟩ : zmodPredGrade p r) =
            ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, map_add, map_add, hma, hmb]
        · intro c a ha hma
          rw [show (⟨c • a, Submodule.smul_mem _ c ha⟩ : zmodPredGrade p r) =
            c • ⟨a, ha⟩ from rfl, map_smul, map_smul, hma])

private lemma zmod_pred_weight_eq_one_iff (p : ℕ) [Fact p.Prime] (i : Fin p) :
    (-((i.1 : ℤ) - 1) : ZMod (p - 1)) = 1 ↔ i.1 = 0 ∨ i.1 = p - 1 := by
  have : NeZero (p - 1) := neZero_pred p
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  constructor
  · intro hi
    push_cast at hi
    have hcast : ((i.1 : ℕ) : ZMod (p - 1)) = 0 := by linear_combination -hi
    rw [ZMod.natCast_eq_zero_iff] at hcast
    obtain ⟨m, hm⟩ := hcast
    rcases m with _ | m
    · left; omega
    · have hm0 : m = 0 := by
        by_contra hm_ne
        have hi_lt : i.1 < p := i.2
        have hle : (p - 1) + (p - 1) ≤ i.1 := by
          rw [← mul_two, hm]; exact Nat.mul_le_mul_left (p - 1) (by omega)
        omega
      right; rw [hm, hm0, zero_add, mul_one]
  · rintro (hi0 | hip)
    · rw [hi0]; simp
    · rw [hip]; push_cast; rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      have hz : ((p - 1 : ℕ) : ZMod (p - 1)) = 0 := ZMod.natCast_self (p - 1)
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hz; rw [hz, zero_sub, neg_neg]

/-- Explicit spanning set for `zmodPredGrade p 1`: `wittBasis p 0` and
`wittBasis p ⟨p - 1, _⟩`. -/
theorem zmodPredGrade_one (p : ℕ) [Fact p.Prime] :
    zmodPredGrade p 1 =
      Submodule.span (ZMod p)
        {wittBasis p 0,
          wittBasis p ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos⟩} := by
  rw [zmodPredGrade_def]; apply congrArg (Submodule.span (ZMod p)); ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨i, hi, rfl⟩
    rcases (zmod_pred_weight_eq_one_iff p i).mp hi with h0 | hp1
    · left; rw [show i = 0 from Fin.ext h0]
    · right; rw [show i = ⟨p - 1, pred_lt_self p⟩ from Fin.ext hp1]
  · rintro (rfl | rfl)
    · exact ⟨0, (zmod_pred_weight_eq_one_iff p 0).mpr (Or.inl rfl), rfl⟩
    · exact ⟨⟨p - 1, pred_lt_self p⟩,
        (zmod_pred_weight_eq_one_iff p ⟨p - 1, pred_lt_self p⟩).mpr (Or.inr rfl), rfl⟩

/-- The basis element `wittBasis p ⟨p - 1, _⟩` ($e_{p-2}$) lies in `zmodPredGrade p 1`. -/
theorem wittBasis_pred_mem_one (p : ℕ) [Fact p.Prime] :
    wittBasis p ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos⟩ ∈ zmodPredGrade p 1 := by
  rw [zmodPredGrade_one]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

/-- The basis element `wittBasis p 0` ($e_{-1}$) lies in `zmodPredGrade p 1`. -/
theorem wittBasis_zero_mem_one (p : ℕ) [Fact p.Prime] : wittBasis p 0 ∈ zmodPredGrade p 1 := by
  rw [zmodPredGrade_one]; exact Submodule.subset_span (Set.mem_insert _ _)

/-- The degree-`1` piece `zmodPredGrade p 1` has dimension `2`. -/
theorem finrank_zmodPredGrade_one (p : ℕ) [Fact p.Prime] :
    Module.finrank (ZMod p) (zmodPredGrade p 1) = 2 := by
  rw [zmodPredGrade_one]
  let idx : Fin 2 → Fin p := ![0, ⟨p - 1, pred_lt_self p⟩]
  have hidx_inj : Function.Injective idx := by
    intro a b hab; have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    fin_cases a <;> fin_cases b <;>
      first | rfl | (exfalso; have hv := congrArg Fin.val hab; simp [idx] at hv; omega)
  have hv_lin : LinearIndependent (ZMod p) (fun k : Fin 2 ↦ wittBasis p (idx k)) :=
    (wittBasis p).linearIndependent.comp idx hidx_inj
  have hrange : Set.range (fun k : Fin 2 ↦ wittBasis p (idx k)) =
      ({wittBasis p 0, wittBasis p ⟨p - 1, pred_lt_self p⟩} : Set (WittAlgebra p)) := by
    ext x; simp [idx]; tauto
  rw [← hrange, finrank_span_eq_card hv_lin, Fintype.card_fin]

/-- For any degree `r ≠ 1` in `ZMod (p - 1)`, `zmodPredGrade p r` is spanned by the single basis
element `wittBasis p ⟨(1 - r).val, _⟩`. -/
theorem zmodPredGrade_of_ne_one (p : ℕ) [Fact p.Prime] {r : ZMod (p - 1)} (hr : r ≠ 1) :
    zmodPredGrade p r =
      Submodule.span (ZMod p)
        {wittBasis p ⟨(1 - r).val,
          Nat.lt_of_lt_of_le (by
            have : NeZero (p - 1) := ⟨Nat.sub_ne_zero_of_lt (Fact.out : p.Prime).one_lt⟩
            exact ZMod.val_lt (1 - r)) (Nat.sub_le p 1)⟩} := by
  have : NeZero (p - 1) := neZero_pred p
  have hpos : 0 < (1 - r).val := ZMod.val_pos.mpr (sub_ne_zero.mpr (Ne.symm hr))
  have hlt : (1 - r).val < p - 1 := ZMod.val_lt (1 - r)
  rw [zmodPredGrade_def]; apply congrArg (Submodule.span (ZMod p)); ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
  · rintro ⟨i, hi, rfl⟩
    have hcast : ((i.1 : ℕ) : ZMod (p - 1)) = ((1 - r).val : ZMod (p - 1)) := by
      rw [ZMod.natCast_zmod_val]; push_cast at hi; linear_combination -hi
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hlt] at hcast
    have hi_eq : i.1 = (1 - r).val := by
      by_cases hip : i.1 < p - 1
      · rwa [Nat.mod_eq_of_lt hip] at hcast
      · have heq : i.1 = p - 1 := by have := i.2; omega
        rw [heq, Nat.mod_self] at hcast; omega
    rw [show i = ⟨(1 - r).val, pred_index_lt p r⟩ from Fin.ext hi_eq]
  · rintro rfl; refine ⟨⟨(1 - r).val, pred_index_lt p r⟩, ?_, rfl⟩
    push_cast [Fin.val_mk]; rw [ZMod.natCast_zmod_val, neg_sub, sub_sub_cancel]

/-- For any degree `r ≠ 1` in `ZMod (p - 1)`, `zmodPredGrade p r` has dimension `1`. -/
theorem finrank_zmodPredGrade_of_ne_one (p : ℕ) [Fact p.Prime] {r : ZMod (p - 1)} (hr : r ≠ 1) :
    Module.finrank (ZMod p) (zmodPredGrade p r) = 1 := by
  rw [zmodPredGrade_of_ne_one p hr]; exact finrank_span_singleton ((wittBasis p).ne_zero _)

/-- When `5 ≤ p`, the basis element `wittBasis p ⟨p - 1, _⟩` ($e_{p-2}$) has square-zero adjoint
action in `WittAlgebra p`. -/
theorem isAdSquareZero_wittBasis_pred (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    IsAdSquareZero (ZMod p) (WittAlgebra p)
      (wittBasis p ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos⟩) := by
  let idxP : Fin p := ⟨p - 1, pred_lt_self p⟩
  rw [isAdSquareZero_iff]; apply (wittBasis p).ext; intro j
  simp only [pow_two, mul_apply_eq_comp, ad_apply, LinearMap.zero_apply]; rw [lie_wittBasis]
  by_cases hj : 1 ≤ idxP.1 + j.1 ∧ idxP.1 + j.1 - 1 < p
  · rw [dite_eq_left hj, lie_smul]
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj1
    · have hneg : ¬(1 ≤ idxP.1 + (⟨idxP.1 + j.1 - 1, hj.2⟩ : Fin p).1 ∧
          idxP.1 + (⟨idxP.1 + j.1 - 1, hj.2⟩ : Fin p).1 - 1 < p) := by
        dsimp only [idxP] at hj ⊢; omega
      rw [lie_wittBasis, dite_eq_right hneg, smul_zero]
    · rw [show (⟨idxP.1 + j.1 - 1, hj.2⟩ : Fin p) = idxP from
        Fin.ext (by dsimp only [idxP] at hj ⊢; omega), lie_self, smul_zero]
  · rw [dite_eq_right hj, lie_zero]

/-- When `5 ≤ p`, the basis element `wittBasis p ⟨p - 1, _⟩` ($e_{p-2}$) is a sandwich element
of `WittAlgebra p`. -/
theorem isSandwich_wittBasis_pred (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    IsSandwich (ZMod p) (WittAlgebra p)
      (wittBasis p ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos⟩) := by
  rw [isSandwich_iff_ne_zero_and_isAdSquareZero (two_ne_zero_zmod p (by omega))]
  exact ⟨(wittBasis p).ne_zero _, isAdSquareZero_wittBasis_pred p hp5⟩

end WittAlgebra

/-! ### 3. Positive cyclic loop algebra $L(W_1(p), p - 1)$ and thinness -/

/-- The positive `ZMod (p - 1)`-graded cyclic loop algebra $L(W_1(p), p - 1)$ attached to the
modular Witt Lie algebra `WittAlgebra p`. -/
abbrev WittLoop (p : ℕ) [Fact p.Prime] :=
  CyclicLoopAlgebra (ZMod p) (p - 1) (WittAlgebra p) (WittAlgebra.zmodPredGrade p)

namespace WittLoop

private lemma zmod_pred_two_ne_one (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    (2 : ZMod (p - 1)) ≠ 1 := by
  have : NeZero (p - 1) := neZero_pred p
  intro h21
  have h1 : ((1 : ℕ) : ZMod (p - 1)) = 0 := by rw [Nat.cast_one]; linear_combination h21
  rw [ZMod.natCast_eq_zero_iff] at h1
  exact absurd (Nat.le_of_dvd Nat.one_pos h1) (by omega)

private lemma pred_two_eq_val (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    (1 - (2 : ZMod (p - 1))).val = p - 2 := by
  have : NeZero (p - 1) := neZero_pred p
  have heq : (1 : ZMod (p - 1)) - 2 = ((p - 2 : ℕ) : ZMod (p - 1)) := by
    rw [Nat.cast_sub (by omega : 2 ≤ p), Nat.cast_ofNat]
    have hsub : ((p - 1 : ℕ) : ZMod (p - 1)) = 0 := ZMod.natCast_self (p - 1)
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at hsub; linear_combination -hsub
  rw [heq, ZMod.val_cast_of_lt (by omega : p - 2 < p - 1)]

private lemma natCast_zmod_pred (p : ℕ) [Fact p.Prime] : ((p : ℕ) : ZMod (p - 1)) = 1 := by
  have h1 : ((p - 1 + 1 : ℕ) : ZMod (p - 1)) = 1 := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self, zero_add]
  rwa [Nat.sub_add_cancel (Fact.out : p.Prime).one_lt.le] at h1

private lemma lie_wittBasis_of_eq {p : ℕ} [Fact p.Prime] {i j : Fin p} (k : Fin p)
    (h : 1 ≤ i.1 + j.1) (hk : i.1 + j.1 - 1 = k.1) :
    ⁅wittBasis p i, wittBasis p j⁆ = ((j.1 : ZMod p) - (i.1 : ZMod p)) • wittBasis p k := by
  have hcond : 1 ≤ i.1 + j.1 ∧ i.1 + j.1 - 1 < p := ⟨h, hk ▸ k.2⟩
  rw [lie_wittBasis, dite_eq_left hcond,
    show (⟨i.1 + j.1 - 1, hcond.2⟩ : Fin p) = k from Fin.ext hk]

private lemma smul_inv_neg_cancel {F : Type*} [Field F] {a d : F} (ha : a ≠ 0) (hd : d ≠ 0)
    (k : F) : a * (-k * (a * d)⁻¹) * (-d) = k := by
  calc a * (-k * (a * d)⁻¹) * (-d) = k * ((a * d) * (a * d)⁻¹) := by ring
    _ = k := by rw [mul_inv_cancel₀ (mul_ne_zero ha hd), mul_one]

private lemma exists_lie_eq_of_mem_zmodPredGrade (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    (r : ZMod (p - 1)) {u : WittAlgebra p} (hu : u ∈ WittAlgebra.zmodPredGrade p r) (hu0 : u ≠ 0)
    {w : WittAlgebra p} (hw : w ∈ WittAlgebra.zmodPredGrade p (r + 1)) :
    ∃ c ∈ WittAlgebra.zmodPredGrade p 1, ⁅u, c⁆ = w := by
  have : NeZero (p - 1) := neZero_pred p
  let e0 : WittAlgebra p := wittBasis p 0
  let ep : WittAlgebra p := wittBasis p ⟨p - 1, pred_lt_self p⟩
  have he0_mem : e0 ∈ WittAlgebra.zmodPredGrade p 1 := WittAlgebra.wittBasis_zero_mem_one p
  have hep_mem : ep ∈ WittAlgebra.zmodPredGrade p 1 := WittAlgebra.wittBasis_pred_mem_one p
  by_cases hr1 : r = 1
  · subst hr1
    rw [WittAlgebra.zmodPredGrade_one, Submodule.mem_span_pair] at hu
    obtain ⟨a, b, rfl⟩ := hu
    have h21 : (1 : ZMod (p - 1)) + 1 ≠ 1 := by
      simpa only [one_add_one_eq_two] using zmod_pred_two_ne_one p hp3
    rw [WittAlgebra.zmodPredGrade_of_ne_one p h21, Submodule.mem_span_singleton] at hw
    obtain ⟨k, rfl⟩ := hw
    rw [show (⟨(1 - ((1 : ZMod (p - 1)) + 1)).val, _⟩ : Fin p) = ⟨p - 2, by omega⟩ from
      Fin.ext (by simpa only [one_add_one_eq_two] using pred_two_eq_val p hp3)]
    have he0_ep : ⁅e0, ep⁆ = (-1 : ZMod p) • wittBasis p ⟨p - 2, by omega⟩ := by
      dsimp only [e0, ep]
      rw [lie_wittBasis_of_eq ⟨p - 2, by omega⟩ (by simp only [Fin.val_zero]; omega)
        (by simp only [Fin.val_zero]; omega)]
      congr 1; simp only [Fin.val_zero, Nat.cast_zero, sub_zero]
      rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, ZMod.natCast_self, zero_sub]
    have hep_e0 : ⁅ep, e0⁆ = wittBasis p ⟨p - 2, by omega⟩ := by
      rw [← lie_skew, he0_ep, ← neg_smul, neg_neg, one_smul]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb0 ↦ hu0 (by rw [ha, hb0, zero_smul, zero_smul, add_zero])
      refine ⟨(k * b⁻¹) • e0, Submodule.smul_mem _ _ he0_mem, ?_⟩
      rw [ha, zero_smul, zero_add, smul_lie, lie_smul, hep_e0, smul_smul, mul_left_comm,
        mul_inv_cancel₀ hb, mul_one]
    · refine ⟨(-k * a⁻¹) • ep, Submodule.smul_mem _ _ hep_mem, ?_⟩
      rw [add_lie, smul_lie, smul_lie, lie_smul, lie_smul, he0_ep, lie_self, smul_zero, smul_zero,
        add_zero, smul_smul, smul_smul]
      congr 1; simpa using smul_inv_neg_cancel ha one_ne_zero k
  · rw [WittAlgebra.zmodPredGrade_of_ne_one p hr1, Submodule.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu
    have ha : a ≠ 0 := fun ha0 ↦ hu0 (by rw [ha0, zero_smul])
    let i_r : Fin p := ⟨(1 - r).val, pred_index_lt p r⟩
    have hi_pos : 0 < i_r.1 := ZMod.val_pos.mpr (sub_ne_zero.mpr (Ne.symm hr1))
    have hi_lt : i_r.1 < p - 1 := ZMod.val_lt (1 - r)
    rw [show (⟨(1 - r).val, _⟩ : Fin p) = i_r from rfl]
    by_cases hr0 : r = 0
    · subst hr0
      have : Fact (1 < p - 1) := ⟨by omega⟩
      have hi1 : i_r = ⟨1, by omega⟩ := Fin.ext (by dsimp only [i_r]; rw [sub_zero, ZMod.val_one])
      rw [zero_add, WittAlgebra.zmodPredGrade_one, Submodule.mem_span_pair] at hw
      obtain ⟨k₁, k₂, rfl⟩ := hw
      have h10 : ⁅wittBasis p i_r, e0⁆ = (-1 : ZMod p) • e0 := by
        dsimp only [e0]
        rw [hi1, lie_wittBasis_of_eq 0 (by simp only [Fin.val_zero]; omega) (by simp)]
        simp
      have h1p : ⁅wittBasis p i_r, ep⁆ = (-2 : ZMod p) • ep := by
        dsimp only [ep]
        rw [hi1, lie_wittBasis_of_eq ⟨p - 1, pred_lt_self p⟩
          (by dsimp only; omega) (by dsimp only; omega)]
        congr 1; dsimp only; rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, ZMod.natCast_self]
        ring
      refine ⟨(-k₁ * a⁻¹) • e0 + (-k₂ * (a * 2)⁻¹) • ep,
        Submodule.add_mem _ (Submodule.smul_mem _ _ he0_mem) (Submodule.smul_mem _ _ hep_mem), ?_⟩
      rw [smul_lie, lie_add, lie_smul, lie_smul, h10, h1p, smul_add, smul_smul, smul_smul,
        smul_smul, smul_smul]
      congr 1 <;> congr 1
      · simpa using smul_inv_neg_cancel ha one_ne_zero k₁
      · exact smul_inv_neg_cancel ha (two_ne_zero_zmod p hp3) k₂
    · have : Fact (1 < p - 1) := ⟨by omega⟩
      have hr1_succ : r + 1 ≠ 1 := fun heq ↦ hr0 (by linear_combination heq)
      rw [WittAlgebra.zmodPredGrade_of_ne_one p hr1_succ, Submodule.mem_span_singleton] at hw
      obtain ⟨k, rfl⟩ := hw
      have hsucc_val : (1 - (r + 1)).val = i_r.1 - 1 := by
        have hsub : (1 : ZMod (p - 1)) - (r + 1) = (1 - r) - 1 := by ring
        rw [hsub, ZMod.val_sub (by rw [ZMod.val_one]; exact hi_pos), ZMod.val_one]
      rw [show (⟨(1 - (r + 1)).val, _⟩ : Fin p) = ⟨i_r.1 - 1, by omega⟩ from Fin.ext hsucc_val]
      have hir_e0 : ⁅wittBasis p i_r, e0⁆ =
          (-(i_r.1 : ZMod p)) • wittBasis p ⟨i_r.1 - 1, by omega⟩ := by
        dsimp only [e0]
        rw [lie_wittBasis_of_eq ⟨i_r.1 - 1, by omega⟩ (by simp only [Fin.val_zero]; omega)
          (by simp only [Fin.val_zero]; omega)]; simp
      have hi_ne0 : (i_r.1 : ZMod p) ≠ 0 := fun h0 ↦ by
        rw [ZMod.natCast_eq_zero_iff] at h0; exact absurd (Nat.le_of_dvd (by omega) h0) (by omega)
      refine ⟨(-k * (a * (i_r.1 : ZMod p))⁻¹) • e0, Submodule.smul_mem _ _ he0_mem, ?_⟩
      rw [smul_lie, lie_smul, hir_e0, smul_smul, smul_smul]
      congr 1; exact smul_inv_neg_cancel ha hi_ne0 k

/-- The cyclic Witt loop algebra satisfies the covering property for all primes `p ≥ 3`. -/
theorem hasCoveringProperty (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    HasCoveringProperty (ZMod p) (WittLoop p)
      (CyclicLoopAlgebra.grade (ZMod p) (p - 1) (WittAlgebra p)
        (WittAlgebra.zmodPredGrade p)) where
  covering i hi z hz hz0 := by
    refine le_antisymm (bracketRightSubmodule_le_graded hz le_rfl) fun v hv ↦ ?_
    obtain ⟨u, hu_eq⟩ := CyclicLoopAlgebra.exists_mode_of_mem_grade hi hz
    obtain ⟨w, hw_eq⟩ := CyclicLoopAlgebra.exists_mode_of_mem_grade (Nat.succ_pos i) hv
    have hu0 : u.1 ≠ 0 := fun h0 ↦ hz0 (by rw [hu_eq, show u = 0 from Subtype.ext h0, map_zero])
    have hw' : w.1 ∈ WittAlgebra.zmodPredGrade p ((i : ZMod (p - 1)) + 1) := by
      simpa only [Nat.cast_succ] using w.2
    obtain ⟨c, hc, huc⟩ := exists_lie_eq_of_mem_zmodPredGrade p hp3 (i : ZMod (p - 1)) u.2 hu0 hw'
    rw [mem_bracketRightSubmodule_left_iff]
    refine ⟨CyclicLoopAlgebra.modeOne (ZMod p) (p - 1) (WittAlgebra p)
      (WittAlgebra.zmodPredGrade p) ⟨c, hc⟩, CyclicLoopAlgebra.modeOne_mem_grade_one _, ?_⟩
    rw [hu_eq, hw_eq, CyclicLoopAlgebra.lie_mode_modeOne]
    exact congrArg (CyclicLoopAlgebra.mode (ZMod p) (p - 1) (WittAlgebra p)
      (WittAlgebra.zmodPredGrade p) (i + 1) (Nat.succ_pos i)) (Subtype.ext huc)

/-- The degree-`1` component generates `WittLoop p` as a Lie algebra for all primes `p ≥ 3`. -/
theorem lieSpan_one (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    LieSubalgebra.lieSpan (ZMod p) (WittLoop p)
      (CyclicLoopAlgebra.grade (ZMod p) (p - 1) (WittAlgebra p)
        (WittAlgebra.zmodPredGrade p) 1 : Set (WittLoop p)) = ⊤ := by
  let g := CyclicLoopAlgebra.grade (ZMod p) (p - 1) (WittAlgebra p) (WittAlgebra.zmodPredGrade p)
  let K : LieSubalgebra (ZMod p) (WittLoop p) :=
    LieSubalgebra.lieSpan (ZMod p) (WittLoop p) (g 1 : Set (WittLoop p))
  have hcov : HasCoveringProperty (ZMod p) (WittLoop p) g := hasCoveringProperty p hp3
  have hgrade_ne_bot : ∀ k : ℕ, 1 ≤ k → g k ≠ ⊥ := by
    intro k hk hbot
    have hdim := congrArg
      (fun S : Submodule (ZMod p) (WittLoop p) ↦ Module.finrank (ZMod p) S) hbot
    rw [CyclicLoopAlgebra.finrank_grade_of_pos hk, finrank_bot] at hdim
    by_cases hk1 : (k : ZMod (p - 1)) = 1
    · rw [hk1, WittAlgebra.finrank_zmodPredGrade_one] at hdim; omega
    · rw [WittAlgebra.finrank_zmodPredGrade_of_ne_one p hk1] at hdim; omega
  have hgrade_le : ∀ k : ℕ, g k ≤ K.toSubmodule := by
    intro k; induction k with
    | zero => rw [show g 0 = ⊥ from CyclicLoopAlgebra.grade_zero]; exact bot_le
    | succ k ih =>
      rcases k with _ | k
      · exact fun x hx ↦ LieSubalgebra.subset_lieSpan hx
      · obtain ⟨z, hz, hz0⟩ :=
          Submodule.exists_mem_ne_zero_of_ne_bot (hgrade_ne_bot (k + 1) (by omega))
        have hcovk := hcov.covering (k + 1) (by omega) z hz hz0
        intro v hv; rw [← hcovk, mem_bracketRightSubmodule_iff] at hv
        obtain ⟨w, hw1, rfl⟩ := hv; exact K.lie_mem (LieSubalgebra.subset_lieSpan hw1) (ih hz)
  suffices ∀ x : WittLoop p, x ∈ K from eq_top_iff.mpr fun x _ ↦ this x
  intro x
  induction x using DirectSum.Decomposition.inductionOn g with
  | zero => exact K.zero_mem
  | @homogeneous k m => exact hgrade_le k m.2
  | add a b ha hb => exact K.add_mem ha hb

/-- For every prime `p ≥ 3`, `WittLoop p` is an infinite-dimensional thin Lie algebra. -/
theorem isThinLieAlgebra (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    IsThinLieAlgebra (ZMod p) (WittLoop p)
      (CyclicLoopAlgebra.grade (ZMod p) (p - 1) (WittAlgebra p)
        (WittAlgebra.zmodPredGrade p)) where
  zero_eq_bot := CyclicLoopAlgebra.grade_zero
  covering := (hasCoveringProperty p hp3).covering
  finrank_one := by
    rw [CyclicLoopAlgebra.finrank_grade_of_pos Nat.one_pos, Nat.cast_one,
      WittAlgebra.finrank_zmodPredGrade_one]
  lieSpan_one := lieSpan_one p hp3
  infinite_dimensional := by
    have : NeZero (p - 1) := neZero_pred p
    refine CyclicLoopAlgebra.not_finiteDimensional ⟨1, Submodule.nontrivial_iff_ne_bot.mpr ?_⟩
    intro hbot
    have hdim := congrArg (fun S : Submodule (ZMod p) (WittAlgebra p) ↦
      Module.finrank (ZMod p) S) hbot
    rw [WittAlgebra.finrank_zmodPredGrade_one, finrank_bot] at hdim; omega
  exists_diamond := by
    refine ⟨p, (Fact.out : p.Prime).one_lt, ?_⟩
    rw [CyclicLoopAlgebra.finrank_grade_of_pos (Fact.out : p.Prime).pos, natCast_zmod_pred,
      WittAlgebra.finrank_zmodPredGrade_one]

/-- For every prime `p`, the second diamond of `WittLoop p` occurs at degree `p`. -/
theorem isSecondDiamond (p : ℕ) [Fact p.Prime] :
    IsSecondDiamond (ZMod p) (WittLoop p)
      (CyclicLoopAlgebra.grade (ZMod p) (p - 1) (WittAlgebra p)
        (WittAlgebra.zmodPredGrade p)) p := by
  have : NeZero (p - 1) := neZero_pred p
  refine ⟨(Fact.out : p.Prime).one_lt, ?_, ?_⟩
  · rw [isDiamond_iff, CyclicLoopAlgebra.finrank_grade_of_pos (Fact.out : p.Prime).pos,
      natCast_zmod_pred, WittAlgebra.finrank_zmodPredGrade_one]
  · intro j hj1 hjp hd
    have hj_ne : (j : ZMod (p - 1)) ≠ 1 := fun h1 ↦ by
      have hsub : ((j - 1 : ℕ) : ZMod (p - 1)) = 0 := by
        rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one, h1, sub_self]
      rw [ZMod.natCast_eq_zero_iff] at hsub
      exact absurd (Nat.le_of_dvd (by omega) hsub) (by omega)
    rw [isDiamond_iff, CyclicLoopAlgebra.finrank_grade_of_pos (by omega : 0 < j),
      WittAlgebra.finrank_zmodPredGrade_of_ne_one p hj_ne] at hd; omega

/-- The canonical sandwich element $y_p = t \otimes X^{p-1}\partial_X \in L_1$ of `WittLoop p`. -/
noncomputable def sandwichElement (p : ℕ) [Fact p.Prime] : WittLoop p :=
  CyclicLoopAlgebra.modeOne (ZMod p) (p - 1) (WittAlgebra p) (WittAlgebra.zmodPredGrade p)
    ⟨wittBasis p ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos Nat.one_pos⟩,
      WittAlgebra.wittBasis_pred_mem_one p⟩

/-- `WittLoop.sandwichElement` lies in degree `1`. -/
theorem sandwichElement_mem_grade_one (p : ℕ) [Fact p.Prime] :
    sandwichElement p ∈
      CyclicLoopAlgebra.grade (ZMod p) (p - 1) (WittAlgebra p) (WittAlgebra.zmodPredGrade p) 1 :=
  CyclicLoopAlgebra.modeOne_mem_grade_one _

/-- `WittLoop.sandwichElement` is nonzero. -/
theorem sandwichElement_ne_zero (p : ℕ) [Fact p.Prime] : sandwichElement p ≠ 0 := by
  dsimp only [sandwichElement]; rw [ne_eq, CyclicLoopAlgebra.modeOne_eq_zero_iff]
  exact fun h0 ↦ (wittBasis p).ne_zero ⟨p - 1, pred_lt_self p⟩ (congrArg Subtype.val h0)

/-- When `5 ≤ p`, `WittLoop.sandwichElement p` has square-zero adjoint action in `WittLoop p`. -/
theorem isAdSquareZero_sandwichElement (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    IsAdSquareZero (ZMod p) (WittLoop p) (sandwichElement p) :=
  let _ : NeZero (p - 1) := neZero_pred p
  (CyclicLoopAlgebra.isAdSquareZero_modeOne_iff _).mpr
    (WittAlgebra.isAdSquareZero_wittBasis_pred p hp5)

/-- When `5 ≤ p`, `WittLoop.sandwichElement p` is a sandwich element of `WittLoop p`. -/
theorem isSandwich_sandwichElement (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    IsSandwich (ZMod p) (WittLoop p) (sandwichElement p) :=
  let _ : NeZero (p - 1) := neZero_pred p
  (CyclicLoopAlgebra.isSandwich_modeOne_iff _).mpr (WittAlgebra.isSandwich_wittBasis_pred p hp5)

/-- When `5 ≤ p`, `WittLoop.sandwichElement p` spans $C_{L_1}(L_2)$ in `WittLoop p`. -/
theorem span_sandwichElement_eq_gradedCentralizer (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    Submodule.span (ZMod p) {sandwichElement p} =
      gradedCentralizer (ZMod p) (WittLoop p)
        (CyclicLoopAlgebra.grade (ZMod p) (p - 1) (WittAlgebra p)
          (WittAlgebra.zmodPredGrade p)) 1 2 := by
  have : IsThinLieAlgebra (ZMod p) (WittLoop p)
    (CyclicLoopAlgebra.grade (ZMod p) (p - 1) (WittAlgebra p)
      (WittAlgebra.zmodPredGrade p)) := isThinLieAlgebra p (by omega)
  have : NeZero (p - 1) := neZero_pred p
  refine IsThinCoveringLieAlgebra.span_eq_gradedCentralizer_one_two _ (sandwichElement_ne_zero p)
    (mem_gradedCentralizer_iff.mpr ⟨sandwichElement_mem_grade_one p, fun v hv ↦ ?_⟩)
  obtain ⟨⟨x, hx⟩, rfl⟩ := CyclicLoopAlgebra.exists_mode_of_mem_grade (by decide : 0 < 2) hv
  have h21 : ((2 : ℕ) : ZMod (p - 1)) ≠ 1 := zmod_pred_two_ne_one p (by omega)
  rw [WittAlgebra.zmodPredGrade_of_ne_one p h21, Submodule.mem_span_singleton] at hx
  obtain ⟨c, rfl⟩ := hx
  have hidx : ∀ h, (⟨(1 - ((2 : ℕ) : ZMod (p - 1))).val, h⟩ : Fin p) = ⟨p - 2, by omega⟩ :=
    fun _ ↦ Fin.ext (by simpa only [Nat.cast_ofNat] using pred_two_eq_val p (by omega))
  dsimp only [sandwichElement]
  rw [CyclicLoopAlgebra.lie_modeOne_mode, CyclicLoopAlgebra.mode_eq_zero_iff]
  apply Subtype.ext; dsimp only; rw [hidx _, lie_smul, lie_wittBasis]
  have hneg : ¬(1 ≤ (⟨p - 1, pred_lt_self p⟩ : Fin p).1 + (⟨p - 2, by omega⟩ : Fin p).1 ∧
      (⟨p - 1, pred_lt_self p⟩ : Fin p).1 + (⟨p - 2, by omega⟩ : Fin p).1 - 1 < p) := by
    dsimp only; omega
  rw [dite_eq_right hneg, smul_zero]; rfl

private lemma loopAlgebra_eq_sum_single_witt (p : ℕ)
    (u : loopAlgebra (ZMod p) ℕ (WittAlgebra p)) :
    u = ∑ k ∈ (LoopAlgebra.toFinsupp (ZMod p) ℕ (WittAlgebra p) u).support,
      AddMonoidAlgebra.single k (1 : ZMod p) ⊗ₜ[ZMod p]
        (LoopAlgebra.toFinsupp (ZMod p) ℕ (WittAlgebra p) u k) := by
  have hsum : ∑ k ∈ (LoopAlgebra.toFinsupp (ZMod p) ℕ (WittAlgebra p) u).support,
      Finsupp.single k (LoopAlgebra.toFinsupp (ZMod p) ℕ (WittAlgebra p) u k) =
        LoopAlgebra.toFinsupp (ZMod p) ℕ (WittAlgebra p) u :=
    Finsupp.sum_single (LoopAlgebra.toFinsupp (ZMod p) ℕ (WittAlgebra p) u)
  apply (LoopAlgebra.toFinsupp (ZMod p) ℕ (WittAlgebra p)).injective
  rw [map_sum]
  simpa only [LoopAlgebra.toFinsupp_single_tmul] using hsum.symm

private noncomputable def wittLoopEvalOne (p : ℕ) [Fact p.Prime] :
    WittLoop p →ₗ⁅ZMod p⁆ WittAlgebra p :=
  let φ : loopAlgebra (ZMod p) ℕ (WittAlgebra p) →ₗ[ZMod p] WittAlgebra p :=
    (Finsupp.lsum (ZMod p) (fun _ : ℕ ↦ LinearMap.id)).comp
      (LoopAlgebra.toFinsupp (ZMod p) ℕ (WittAlgebra p)).toLinearMap
  have htmul : ∀ (k : ℕ) (x : WittAlgebra p),
      φ (AddMonoidAlgebra.single k (1 : ZMod p) ⊗ₜ[ZMod p] x) = x :=
    fun k x ↦ by simp [φ]
  { toLinearMap := φ.comp
      (cyclicLoopSubalgebra (ZMod p) (p - 1) (WittAlgebra p)
        (WittAlgebra.zmodPredGrade p)).subtype
    map_lie' := fun {u v} ↦ by
      change φ ⁅u.1, v.1⁆ = ⁅φ u.1, φ v.1⁆
      conv_lhs => rw [loopAlgebra_eq_sum_single_witt p u.1,
        loopAlgebra_eq_sum_single_witt p v.1, sum_lie_sum]
      conv_rhs => rw [loopAlgebra_eq_sum_single_witt p u.1,
        loopAlgebra_eq_sum_single_witt p v.1]
      simp only [map_sum, sum_lie_sum, ExtendScalars.bracket_tmul,
        AddMonoidAlgebra.single_mul_single, one_mul, htmul] }

private lemma wittLoopEvalOne_mode (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 0 < k)
    (x : WittAlgebra.zmodPredGrade p (k : ZMod (p - 1))) :
    wittLoopEvalOne p
      (CyclicLoopAlgebra.mode (ZMod p) (p - 1) (WittAlgebra p)
        (WittAlgebra.zmodPredGrade p) k hk x) = x.1 := by
  change (Finsupp.lsum (ZMod p) (fun _ : ℕ ↦ LinearMap.id))
    (LoopAlgebra.toFinsupp (ZMod p) ℕ (WittAlgebra p)
      (CyclicLoopAlgebra.mode (ZMod p) (p - 1) (WittAlgebra p)
        (WittAlgebra.zmodPredGrade p) k hk x).1) = x.1
  rw [CyclicLoopAlgebra.val_mode, LoopAlgebra.toFinsupp_single_tmul, Finsupp.lsum_single,
    LinearMap.id_apply]

private lemma exists_mode_mem_lowerCentralSeries (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (k : ℕ) :
    ∃ x : WittAlgebra.zmodPredGrade p ((k + 1 : ℕ) : ZMod (p - 1)),
      x.1 ≠ 0 ∧
      CyclicLoopAlgebra.mode (ZMod p) (p - 1) (WittAlgebra p)
        (WittAlgebra.zmodPredGrade p) (k + 1) (Nat.succ_pos k) x ∈
        LieModule.lowerCentralSeries (ZMod p) (WittLoop p) (WittLoop p) k := by
  induction k with
  | zero =>
    refine ⟨⟨wittBasis p 0, by
        rw [Nat.zero_add, Nat.cast_one]
        exact WittAlgebra.wittBasis_zero_mem_one p⟩,
      (wittBasis p).ne_zero 0, ?_⟩
    rw [LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.mem_top _
  | succ k ih =>
    obtain ⟨x, hx0, hx_lcs⟩ := ih
    let r : ZMod (p - 1) := ((k + 1 : ℕ) : ZMod (p - 1))
    have hr_ne_bot : WittAlgebra.zmodPredGrade p (r + 1) ≠ ⊥ := by
      intro hbot
      have hdim := congrArg
        (fun U : Submodule (ZMod p) (WittAlgebra p) ↦ Module.finrank (ZMod p) U) hbot
      rw [finrank_bot] at hdim
      by_cases h1 : r + 1 = 1
      · rw [h1, WittAlgebra.finrank_zmodPredGrade_one] at hdim; omega
      · rw [WittAlgebra.finrank_zmodPredGrade_of_ne_one p h1] at hdim; omega
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hr_ne_bot
    obtain ⟨c, hc, hxc⟩ := exists_lie_eq_of_mem_zmodPredGrade p hp3 r x.2 hx0 hw
    have hw_mem : -w ∈ WittAlgebra.zmodPredGrade p (((k + 1 + 1 : ℕ) : ZMod (p - 1))) := by
      have hcast : ((k + 1 + 1 : ℕ) : ZMod (p - 1)) = r + 1 := by
        dsimp only [r]; push_cast; ring
      rw [hcast]
      exact Submodule.neg_mem _ hw
    refine ⟨⟨-w, hw_mem⟩, neg_ne_zero.mpr hw0, ?_⟩
    have hbr :
        ⁅CyclicLoopAlgebra.modeOne (ZMod p) (p - 1) (WittAlgebra p)
            (WittAlgebra.zmodPredGrade p) ⟨c, hc⟩,
          CyclicLoopAlgebra.mode (ZMod p) (p - 1) (WittAlgebra p)
            (WittAlgebra.zmodPredGrade p) (k + 1) (Nat.succ_pos k) x⁆ =
        CyclicLoopAlgebra.mode (ZMod p) (p - 1) (WittAlgebra p)
          (WittAlgebra.zmodPredGrade p) (k + 1 + 1) (Nat.succ_pos (k + 1)) ⟨-w, hw_mem⟩ := by
      rw [← lie_skew, CyclicLoopAlgebra.lie_mode_modeOne, ← map_neg]
      exact congrArg
        (CyclicLoopAlgebra.mode (ZMod p) (p - 1) (WittAlgebra p)
          (WittAlgebra.zmodPredGrade p) (k + 1 + 1) (Nat.succ_pos (k + 1)))
        (Subtype.ext (by rw [Submodule.coe_neg]; dsimp only; rw [hxc]))
    rw [← hbr, LieModule.lowerCentralSeries_succ]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) hx_lcs

/-- For every prime `p ≥ 3`, the uncompleted thin Witt loop algebra `WittLoop p` contains a
nonzero (non-homogeneous) Lie ideal $I = \ker(\mathrm{eval}_{t=1})$ that contains no term of the
lower central series of `WittLoop p`, showing that the lower-central-series sandwiching property
holds only for homogeneous ideals (or in the degree completion). -/
theorem exists_lieIdeal_not_lowerCentralSeries_le (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    ∃ I : LieIdeal (ZMod p) (WittLoop p), I ≠ ⊥ ∧
      ∀ k : ℕ, ¬ (LieModule.lowerCentralSeries (ZMod p) (WittLoop p) (WittLoop p) k ≤ I) := by
  let ev := wittLoopEvalOne p
  let I : LieIdeal (ZMod p) (WittLoop p) := ev.ker
  refine ⟨I, ?_, fun k hle ↦ ?_⟩
  · intro hbot
    let e0 : WittAlgebra p := wittBasis p 0
    have he0_1 : e0 ∈ WittAlgebra.zmodPredGrade p ((1 : ℕ) : ZMod (p - 1)) := by
      rw [Nat.cast_one]
      exact WittAlgebra.wittBasis_zero_mem_one p
    have he0_p : e0 ∈ WittAlgebra.zmodPredGrade p ((p : ℕ) : ZMod (p - 1)) := by
      rw [natCast_zmod_pred p]
      exact WittAlgebra.wittBasis_zero_mem_one p
    let u : WittLoop p :=
      CyclicLoopAlgebra.mode (ZMod p) (p - 1) (WittAlgebra p) (WittAlgebra.zmodPredGrade p)
        p (Fact.out : p.Prime).pos ⟨e0, he0_p⟩ -
      CyclicLoopAlgebra.mode (ZMod p) (p - 1) (WittAlgebra p) (WittAlgebra.zmodPredGrade p)
        1 Nat.one_pos ⟨e0, he0_1⟩
    have hu_mem : u ∈ I := by
      rw [LieHom.mem_ker, map_sub]
      simp only [ev, wittLoopEvalOne_mode, sub_self]
    rw [hbot, LieSubmodule.mem_bot] at hu_mem
    have hcoeff := congrArg (fun w : WittLoop p ↦ CyclicLoopAlgebra.toFinsupp w p) hu_mem
    simp only [u, map_sub, Finsupp.sub_apply, map_zero, Finsupp.zero_apply,
      CyclicLoopAlgebra.toFinsupp_apply, CyclicLoopAlgebra.toFinsupp_mode_same,
      CyclicLoopAlgebra.toFinsupp_mode_of_ne Nat.one_pos (by omega : p ≠ 1),
      sub_zero] at hcoeff
    exact (wittBasis p).ne_zero 0 hcoeff
  · obtain ⟨x, hx0, hx_lcs⟩ := exists_mode_mem_lowerCentralSeries p hp3 k
    have hmem : CyclicLoopAlgebra.mode (ZMod p) (p - 1) (WittAlgebra p)
        (WittAlgebra.zmodPredGrade p) (k + 1) (Nat.succ_pos k) x ∈ I :=
      hle hx_lcs
    rw [LieHom.mem_ker, wittLoopEvalOne_mode] at hmem
    exact hx0 hmem

end WittLoop

/-! ### 4. Small-prime witnesses: `p = 7` and `p = 5` -/

section Seven

local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- The thin Witt loop algebra $L(W_1(7), 6)$ over $\mathbb{F}_7$. -/
abbrev WittLoopSeven := WittLoop 7

/-- The canonical sandwich element $y_7 = t \otimes X^6 \partial_X \in L_1$ of `WittLoopSeven`. -/
noncomputable def sandwichSeven : WittLoopSeven := WittLoop.sandwichElement 7

/-- `WittLoopSeven` is a thin Lie algebra over `ZMod 7`. -/
noncomputable instance instIsThinLieAlgebraWittLoopSeven :
    IsThinLieAlgebra (ZMod 7) WittLoopSeven
      (CyclicLoopAlgebra.grade (ZMod 7) (7 - 1) (WittAlgebra 7) (WittAlgebra.zmodPredGrade 7)) :=
  WittLoop.isThinLieAlgebra 7 (by decide)

/-- The second diamond of `WittLoopSeven` is `L_7` (`5 < 7`). -/
theorem isSecondDiamond_wittLoopSeven :
    IsSecondDiamond (ZMod 7) WittLoopSeven
      (CyclicLoopAlgebra.grade (ZMod 7) (7 - 1) (WittAlgebra 7)
        (WittAlgebra.zmodPredGrade 7)) 7 :=
  WittLoop.isSecondDiamond 7

/-- In `WittLoopSeven`, $\dim L_3 = 1$. -/
theorem finrank_grade_three_wittLoopSeven :
    Module.finrank (ZMod 7) (CyclicLoopAlgebra.grade (ZMod 7) (7 - 1) (WittAlgebra 7)
      (WittAlgebra.zmodPredGrade 7) 3) = 1 :=
  IsSecondDiamond.finrank_eq_one isSecondDiamond_wittLoopSeven (by decide) (by decide)

/-- In `WittLoopSeven`, $\dim L_5 = 1$. -/
theorem finrank_grade_five_wittLoopSeven :
    Module.finrank (ZMod 7) (CyclicLoopAlgebra.grade (ZMod 7) (7 - 1) (WittAlgebra 7)
      (WittAlgebra.zmodPredGrade 7) 5) = 1 :=
  IsSecondDiamond.finrank_eq_one isSecondDiamond_wittLoopSeven (by decide) (by decide)

/-- `ringChar (ZMod 7)` is odd. -/
theorem odd_ringChar_zmod_seven : Odd (ringChar (ZMod 7)) := by
  rw [ZMod.ringChar_zmod_n]; exact ⟨3, rfl⟩

/-- `sandwichSeven` lies in degree `1` and spans $C_{L_1}(L_2)$ in `WittLoopSeven`. -/
theorem span_sandwichSeven_eq_gradedCentralizer :
    Submodule.span (ZMod 7) {sandwichSeven} =
      gradedCentralizer (ZMod 7) WittLoopSeven
        (CyclicLoopAlgebra.grade (ZMod 7) (7 - 1) (WittAlgebra 7)
          (WittAlgebra.zmodPredGrade 7)) 1 2 :=
  WittLoop.span_sandwichElement_eq_gradedCentralizer 7 (by decide)

/-- `sandwichSeven` is a sandwich element in degree `1` of `WittLoopSeven`. -/
theorem isSandwich_sandwichSeven : IsSandwich (ZMod 7) WittLoopSeven sandwichSeven :=
  WittLoop.isSandwich_sandwichElement 7 (by decide)

/-- Joint intended-domain satisfiability witness on `WittLoopSeven` for
`IsThinLieAlgebra.exists_isSandwich_of_secondDiamond_gt_five`,
`IsThinLieAlgebra.isSandwich_of_two_ne_zero`, and
`IsThinLieAlgebra.isSandwich_of_odd_ringChar`. -/
theorem joint_satisfiability_wittLoopSeven :
    (2 : ZMod 7) ≠ 0 ∧ Odd (ringChar (ZMod 7)) ∧
      (∃ y ∈ CyclicLoopAlgebra.grade (ZMod 7) (7 - 1) (WittAlgebra 7)
          (WittAlgebra.zmodPredGrade 7) 1, IsSandwich (ZMod 7) WittLoopSeven y) ∧
        IsAdSquareZero (ZMod 7) WittLoopSeven sandwichSeven ∧
          IsSandwich (ZMod 7) WittLoopSeven sandwichSeven :=
  ⟨by decide, odd_ringChar_zmod_seven,
    IsThinLieAlgebra.exists_isSandwich_of_secondDiamond_gt_five (by decide)
      isSecondDiamond_wittLoopSeven (by decide : 5 < 7),
    IsThinLieAlgebra.isAdSquareZero_of_two_ne_zero (by decide)
      finrank_grade_three_wittLoopSeven finrank_grade_five_wittLoopSeven
      span_sandwichSeven_eq_gradedCentralizer,
    IsThinLieAlgebra.isSandwich_of_odd_ringChar odd_ringChar_zmod_seven
      finrank_grade_three_wittLoopSeven finrank_grade_five_wittLoopSeven
      span_sandwichSeven_eq_gradedCentralizer⟩

/-- Concrete specialization of `WittLoop.exists_lieIdeal_not_lowerCentralSeries_le` to
`WittLoopSeven` ($p = 7$, second diamond $L_7$ with $7 > 5$), providing a nonzero
non-homogeneous Lie ideal that contains no term of the lower central series while satisfying
all standing and main-theorem hypotheses. -/
theorem exists_lieIdeal_not_lowerCentralSeries_le_wittLoopSeven :
    ∃ I : LieIdeal (ZMod 7) WittLoopSeven, I ≠ ⊥ ∧
      ∀ k : ℕ, ¬ (LieModule.lowerCentralSeries (ZMod 7) WittLoopSeven WittLoopSeven k ≤ I) :=
  WittLoop.exists_lieIdeal_not_lowerCentralSeries_le 7 (by decide)

end Seven

section Five

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- The thin Witt loop algebra $L(W_1(5), 4)$ over $\mathbb{F}_5$, witnessing the
characteristic-$5$ borderline regime. -/
abbrev WittLoopFive := WittLoop 5

/-- The canonical sandwich element $y_5 = t \otimes X^4 \partial_X \in L_1$ of `WittLoopFive`. -/
noncomputable def sandwichFive : WittLoopFive := WittLoop.sandwichElement 5

/-- `WittLoopFive` is a thin Lie algebra over `ZMod 5`. -/
noncomputable instance instIsThinLieAlgebraWittLoopFive :
    IsThinLieAlgebra (ZMod 5) WittLoopFive
      (CyclicLoopAlgebra.grade (ZMod 5) (5 - 1) (WittAlgebra 5) (WittAlgebra.zmodPredGrade 5)) :=
  WittLoop.isThinLieAlgebra 5 (by decide)

/-- The second diamond of `WittLoopFive` is `L_5`. -/
theorem isSecondDiamond_wittLoopFive :
    IsSecondDiamond (ZMod 5) WittLoopFive
      (CyclicLoopAlgebra.grade (ZMod 5) (5 - 1) (WittAlgebra 5)
        (WittAlgebra.zmodPredGrade 5)) 5 :=
  WittLoop.isSecondDiamond 5

/-- In `WittLoopFive`, $\dim L_3 = 1$. -/
theorem finrank_grade_three_wittLoopFive :
    Module.finrank (ZMod 5) (CyclicLoopAlgebra.grade (ZMod 5) (5 - 1) (WittAlgebra 5)
      (WittAlgebra.zmodPredGrade 5) 3) = 1 :=
  IsSecondDiamond.finrank_eq_one isSecondDiamond_wittLoopFive (by decide) (by decide)

/-- In `WittLoopFive`, $\dim L_5 = 2$. -/
theorem finrank_grade_five_wittLoopFive :
    Module.finrank (ZMod 5) (CyclicLoopAlgebra.grade (ZMod 5) (5 - 1) (WittAlgebra 5)
      (WittAlgebra.zmodPredGrade 5) 5) = 2 :=
  isDiamond_iff.mp (isSecondDiamond_iff.mp isSecondDiamond_wittLoopFive).2.1

/-- In `WittLoopFive`, the degree-$7$ component satisfies $[L_7, y_5] = 0$. -/
theorem lie_grade_seven_sandwichFive :
    ∀ w ∈ CyclicLoopAlgebra.grade (ZMod 5) (5 - 1) (WittAlgebra 5)
      (WittAlgebra.zmodPredGrade 5) 7, ⁅w, sandwichFive⁆ = 0 := by
  intro w hw
  obtain ⟨⟨x, hx⟩, rfl⟩ := CyclicLoopAlgebra.exists_mode_of_mem_grade (by decide : 0 < 7) hw
  have h71 : ((7 : ℕ) : ZMod (5 - 1)) ≠ 1 := by decide
  rw [WittAlgebra.zmodPredGrade_of_ne_one 5 h71, Submodule.mem_span_singleton] at hx
  obtain ⟨c, rfl⟩ := hx
  have hidx : ∀ h, (⟨(1 - ((7 : ℕ) : ZMod (5 - 1))).val, h⟩ : Fin 5) = 2 :=
    fun _ ↦ Fin.ext (by dsimp only; decide)
  dsimp only [sandwichFive, WittLoop.sandwichElement]
  rw [CyclicLoopAlgebra.lie_mode_modeOne, CyclicLoopAlgebra.mode_eq_zero_iff]
  apply Subtype.ext; dsimp only
  rw [hidx _, smul_lie, lie_wittBasis, dite_eq_right (by decide), smul_zero]; rfl

/-- In `WittLoopFive`, `L_9` is a diamond. -/
theorem isDiamond_nine_wittLoopFive :
    IsDiamond (ZMod 5) WittLoopFive (CyclicLoopAlgebra.grade (ZMod 5) (5 - 1) (WittAlgebra 5)
      (WittAlgebra.zmodPredGrade 5)) 9 := by
  rw [isDiamond_iff, CyclicLoopAlgebra.finrank_grade_of_pos (by decide : 0 < 9),
    show ((9 : ℕ) : ZMod (5 - 1)) = 1 by decide, WittAlgebra.finrank_zmodPredGrade_one]

/-- `sandwichFive` is a sandwich element in degree `1` of `WittLoopFive`, witnessing the
characteristic-$5$ borderline regime. -/
theorem isSandwich_sandwichFive : IsSandwich (ZMod 5) WittLoopFive sandwichFive :=
  WittLoop.isSandwich_sandwichElement 5 (by decide)

end Five

end Papers.arxiv_2102_12662
