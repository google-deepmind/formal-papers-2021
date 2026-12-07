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
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2102_12662.SandwichTheory

/-!
# Characteristic-Two Zassenhaus Loop Algebra and Sandwich Witness

Constructs the $7$-dimensional simple derived divided-power Zassenhaus Lie algebra
$S = W_1(\underline{3})^{(1)}$ over $\mathbb{F}_2 = \mathrm{ZMod}\,2$ as explicit derivations
$D_a = x^{(a)}\partial$ ($0 \le a \le 6$) acting on the $8$-dimensional divided-power polynomial
algebra $\mathcal{O}_1(3) = \mathbb{F}_2\langle x^{(0)}, \dots, x^{(7)}\rangle$, endows $S$ with
the cyclic $\mathrm{ZMod}\,6$-grading $\deg(D_a) = -(a - 1) \pmod 6$, and forms its positive
cyclic loop algebra $L(W_1(\underline{3})^{(1)}, 6)$ over $\mathrm{ZMod}\,2$.

We prove that $L(W_1(\underline{3})^{(1)}, 6)$ is an infinite-dimensional thin Lie algebra of
characteristic two whose second diamond occurs at degree $k = 7 = 2 \cdot 4 - 1 > 5$, and that
$y = t \otimes D_6 \in L_1$ spans $C_{L_1}(L_2)$ and satisfies both $(\mathrm{ad}\,y)^2 = 0$ and
Kostrikin's full sandwich condition, establishing joint intended-domain satisfiability for the
characteristic-two sandwich theorems of Sandro Mattarei, *A sandwich in thin Lie algebras*
(`arXiv:2102.12662v2` / `arXiv:2102.12662`, `Sandwiches.tex`).

## Main declarations

- **Divided-power Zassenhaus Lie algebra over `ZMod 2`**: `zassenhausEnd`, `zassenhausEnd_apply`,
  `zassenhausEnd_single`, `lie_zassenhausEnd`, `zassenhausSubalgebraTwo`, `ZassenhausAlgebraTwo`,
  `linearIndependent_zassenhausEnd`, `zassenhausBasis`, `lie_zassenhausBasis`,
  `finrank_zassenhausAlgebraTwo`.
- **Cyclic `ZMod 6`-grading and sandwich element**: `zassenhausZMod6Grade`,
  `instGradedLieAlgebraZassenhausZMod6Grade`, `finrank_zassenhausZMod6Grade_one`,
  `finrank_zassenhausZMod6Grade_of_ne_one`, `isAdSquareZero_zassenhausBasis_six`,
  `isSandwich_zassenhausBasis_six`.
- **Thin Zassenhaus loop algebra in characteristic two**: `ZassenhausLoopTwo`,
  `hasCoveringProperty_zassenhausLoopTwo`, `lieSpan_one_zassenhausLoopTwo`,
  `instIsThinLieAlgebraZassenhausLoopTwo`, `isSecondDiamond_zassenhausLoopTwo`,
  `sandwichZassenhausTwo`, `span_sandwichZassenhausTwo_eq_gradedCentralizer`,
  `isAdSquareZero_sandwichZassenhausTwo`, `isSandwich_sandwichZassenhausTwo`,
  `joint_satisfiability_zassenhausLoopTwo`.

## Source correspondence

- Section 1 (`Sandwiches.tex`, line 135): realization in
  characteristic two of a thin Lie algebra with second diamond at degree $2q - 1 = 7$ ($q = 4$).
- Theorem 2, Theorem 1, and Section 3
  (`Sandwiches.tex`): `ZassenhausLoopTwo`,
  `instIsThinLieAlgebraZassenhausLoopTwo`, `isSecondDiamond_zassenhausLoopTwo`,
  `span_sandwichZassenhausTwo_eq_gradedCentralizer`, `isAdSquareZero_sandwichZassenhausTwo`,
  `isSandwich_sandwichZassenhausTwo`, `joint_satisfiability_zassenhausLoopTwo`.
-/

@[expose] public section

open scoped DirectSum

namespace Papers.arxiv_2102_12662

open LieAlgebra

/-! ### 1. Divided-power Zassenhaus algebra $W_1(\underline{3})^{(1)}$ over $\mathrm{ZMod}\,2$ -/

section ZassenhausEndomorphism

/-- The divided-power derivation $D_a = x^{(a)}\partial$ ($a \in \mathrm{Fin}\,7$) acting on the
$8$-dimensional divided-power polynomial algebra $\mathcal{O}_1(3)$ over `ZMod 2`, represented by
`Fin 8 → ZMod 2`. -/
def zassenhausEnd (a : Fin 7) : Module.End (ZMod 2) (Fin 8 → ZMod 2) where
  toFun f k :=
    if h : a.1 ≤ k.1 ∧ k.1 + 1 - a.1 < 8 then
      (Nat.choose k.1 a.1 : ZMod 2) * f ⟨k.1 + 1 - a.1, h.2⟩
    else 0
  map_add' f g := by
    ext k; dsimp only [Pi.add_apply]; split_ifs <;> simp [mul_add]
  map_smul' c f := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> [ring; simp]

/-- Coordinate evaluation of `zassenhausEnd`. -/
@[simp]
theorem zassenhausEnd_apply (a : Fin 7) (f : Fin 8 → ZMod 2) (k : Fin 8) :
    zassenhausEnd a f k =
      if h : a.1 ≤ k.1 ∧ k.1 + 1 - a.1 < 8 then
        (Nat.choose k.1 a.1 : ZMod 2) * f ⟨k.1 + 1 - a.1, h.2⟩
      else 0 :=
  rfl

/-- Action of `zassenhausEnd a` on a divided-power basis vector `Pi.single r 1`. -/
theorem zassenhausEnd_single (a : Fin 7) (r : Fin 8) :
    zassenhausEnd a (Pi.single r (1 : ZMod 2)) =
      if h : 1 ≤ r.1 ∧ a.1 + r.1 - 1 < 8 then
        (Nat.choose (a.1 + r.1 - 1) a.1 : ZMod 2) •
          Pi.single ⟨a.1 + r.1 - 1, h.2⟩ (1 : ZMod 2)
      else 0 := by
  ext k
  rw [zassenhausEnd_apply]
  by_cases h : 1 ≤ r.1 ∧ a.1 + r.1 - 1 < 8
  · rw [dite_eq_left h]
    by_cases hk : k = ⟨a.1 + r.1 - 1, h.2⟩
    · subst hk
      have hcond : a.1 ≤ a.1 + r.1 - 1 ∧ (a.1 + r.1 - 1) + 1 - a.1 < 8 :=
        ⟨by omega, by rw [show (a.1 + r.1 - 1) + 1 - a.1 = r.1 by omega]; exact r.2⟩
      rw [dite_eq_left hcond,
        show (⟨(⟨a.1 + r.1 - 1, h.2⟩ : Fin 8).1 + 1 - a.1, hcond.2⟩ : Fin 8) = r from
          Fin.ext (by dsimp only; omega),
        Pi.single_eq_same, mul_one, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [Pi.smul_apply, Pi.single_eq_of_ne hk, smul_zero]
      split_ifs with hcond
      · have hne : (⟨k.1 + 1 - a.1, hcond.2⟩ : Fin 8) ≠ r := by
          intro heq
          have heqv := congrArg Fin.val heq; dsimp only at heqv
          exact hk (Fin.ext (by dsimp only; omega))
        rw [Pi.single_eq_of_ne hne, mul_zero]
      · rfl
  · rw [dite_eq_right h, Pi.zero_apply]
    split_ifs with hcond
    · have hne : (⟨k.1 + 1 - a.1, hcond.2⟩ : Fin 8) ≠ r := by
        intro heq
        have heqv := congrArg Fin.val heq; dsimp only at heqv
        exact h ⟨by omega, by have := k.2; omega⟩
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · rfl

private def zassenhausCompCoeff (a b r : ℕ) : ZMod 2 :=
  if 1 ≤ r ∧ b + r - 1 < 8 then
    (Nat.choose (b + r - 1) b : ZMod 2) * (Nat.choose (a + b + r - 2) a : ZMod 2)
  else 0

private def zassenhausBracketCoeff (a b r : ℕ) : ZMod 2 :=
  if 1 ≤ r ∧ (1 ≤ a + b ∧ a + b - 1 < 7) then
    ((Nat.choose (a + b - 1) a : ZMod 2) - (Nat.choose (a + b - 1) b : ZMod 2)) *
      (Nat.choose (a + b + r - 2) (a + b - 1) : ZMod 2)
  else 0

private lemma zassenhaus_comp_single (a b : Fin 7) (r : Fin 8)
    (hab : 1 ≤ a.1 + b.1) (hr : 1 ≤ r.1) :
    zassenhausEnd a (zassenhausEnd b (Pi.single r (1 : ZMod 2))) =
      if hk : a.1 + b.1 + r.1 - 2 < 8 then
        zassenhausCompCoeff a.1 b.1 r.1 • Pi.single ⟨a.1 + b.1 + r.1 - 2, hk⟩ (1 : ZMod 2)
      else 0 := by
  rw [zassenhausEnd_single]
  by_cases hb : 1 ≤ r.1 ∧ b.1 + r.1 - 1 < 8
  · rw [dite_eq_left hb, map_smul, zassenhausEnd_single]
    by_cases ha : 1 ≤ b.1 + r.1 - 1 ∧ a.1 + (b.1 + r.1 - 1) - 1 < 8
    · have ha' : 1 ≤ (⟨b.1 + r.1 - 1, hb.2⟩ : Fin 8).1 ∧
          a.1 + (⟨b.1 + r.1 - 1, hb.2⟩ : Fin 8).1 - 1 < 8 := by simpa using ha
      have hk : a.1 + b.1 + r.1 - 2 < 8 := by omega
      rw [dite_eq_left ha', dite_eq_left hk, smul_smul,
        show (⟨a.1 + (⟨b.1 + r.1 - 1, hb.2⟩ : Fin 8).1 - 1, ha'.2⟩ : Fin 8) =
          ⟨a.1 + b.1 + r.1 - 2, hk⟩ from Fin.ext (by dsimp only; omega)]
      congr 1
      dsimp only [zassenhausCompCoeff]
      rw [ite_eq_left hb, show a.1 + (⟨b.1 + r.1 - 1, hb.2⟩ : Fin 8).1 - 1 =
        a.1 + b.1 + r.1 - 2 by dsimp only; omega]
    · have ha' : ¬(1 ≤ (⟨b.1 + r.1 - 1, hb.2⟩ : Fin 8).1 ∧
          a.1 + (⟨b.1 + r.1 - 1, hb.2⟩ : Fin 8).1 - 1 < 8) := by simpa using ha
      rw [dite_eq_right ha', smul_zero]
      by_cases hk : a.1 + b.1 + r.1 - 2 < 8
      · rw [dite_eq_left hk]
        have hc0 : zassenhausCompCoeff a.1 b.1 r.1 = 0 := by
          dsimp only [zassenhausCompCoeff]
          rw [ite_eq_left hb, show a.1 + b.1 + r.1 - 2 = a.1 - 1 by omega,
            Nat.choose_eq_zero_of_lt (by omega : a.1 - 1 < a.1), Nat.cast_zero, mul_zero]
        rw [hc0, zero_smul]
      · rw [dite_eq_right hk]
  · rw [dite_eq_right hb, map_zero]
    by_cases hk : a.1 + b.1 + r.1 - 2 < 8
    · rw [dite_eq_left hk]
      have hc0 : zassenhausCompCoeff a.1 b.1 r.1 = 0 := by
        dsimp only [zassenhausCompCoeff]; rw [ite_eq_right hb]
      rw [hc0, zero_smul]
    · rw [dite_eq_right hk]

private lemma zassenhaus_scalar_identity (r : Fin 8) :
    ∀ a b : Fin 7,
      zassenhausCompCoeff a.1 b.1 r.1 - zassenhausCompCoeff b.1 a.1 r.1 =
        zassenhausBracketCoeff a.1 b.1 r.1 := by
  fin_cases r <;> decide

section Bracket

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Divided-power Lie bracket identity in characteristic two: for $a, b \in \mathrm{Fin}\,7$,
$[D_a, D_b] = \bigl(\binom{a+b-1}{a} - \binom{a+b-1}{b}\bigr) D_{a+b-1}$ when $1 \le a + b$ and
$a + b - 1 < 7$, and $0$ otherwise (including $a + b = 8$, where $\binom{7}{a} \equiv 1 \pmod 2$
for all $a$). -/
theorem lie_zassenhausEnd (a b : Fin 7) :
    ⁅zassenhausEnd a, zassenhausEnd b⁆ =
      if h : 1 ≤ a.1 + b.1 ∧ a.1 + b.1 - 1 < 7 then
        ((Nat.choose (a.1 + b.1 - 1) a.1 : ZMod 2) -
          (Nat.choose (a.1 + b.1 - 1) b.1 : ZMod 2)) •
          zassenhausEnd ⟨a.1 + b.1 - 1, h.2⟩
      else 0 := by
  by_cases hab0 : a.1 + b.1 = 0
  · obtain rfl : a = b := Fin.ext (by omega)
    rw [lie_self, dite_eq_right (by omega)]
  · have hab : 1 ≤ a.1 + b.1 := by omega
    apply (Pi.basisFun (ZMod 2) (Fin 8)).ext; intro r
    rw [Pi.basisFun_apply, Ring.lie_def, LinearMap.sub_apply,
      mul_apply_eq_comp, mul_apply_eq_comp]
    by_cases hr : 1 ≤ r.1
    · rw [zassenhaus_comp_single a b r hab hr,
        zassenhaus_comp_single b a r (by omega : 1 ≤ b.1 + a.1) hr]
      by_cases hk : a.1 + b.1 + r.1 - 2 < 8
      · have hk' : b.1 + a.1 + r.1 - 2 < 8 := by omega
        rw [dite_eq_left hk, dite_eq_left hk',
          show (⟨b.1 + a.1 + r.1 - 2, hk'⟩ : Fin 8) = ⟨a.1 + b.1 + r.1 - 2, hk⟩ from
            Fin.ext (by dsimp only; omega),
          ← sub_smul, zassenhaus_scalar_identity r a b]
        by_cases hlt7 : 1 ≤ a.1 + b.1 ∧ a.1 + b.1 - 1 < 7
        · have hr_step : 1 ≤ r.1 ∧ (⟨a.1 + b.1 - 1, hlt7.2⟩ : Fin 7).1 + r.1 - 1 < 8 := by
            dsimp only; omega
          rw [dite_eq_left hlt7, LinearMap.smul_apply, zassenhausEnd_single, dite_eq_left hr_step,
            smul_smul,
            show (⟨(⟨a.1 + b.1 - 1, hlt7.2⟩ : Fin 7).1 + r.1 - 1, hr_step.2⟩ : Fin 8) =
              ⟨a.1 + b.1 + r.1 - 2, hk⟩ from Fin.ext (by dsimp only; omega)]
          congr 1
          dsimp only [zassenhausBracketCoeff]
          rw [ite_eq_left ⟨hr, hlt7⟩, show (⟨a.1 + b.1 - 1, hlt7.2⟩ : Fin 7).1 + r.1 - 1 =
            a.1 + b.1 + r.1 - 2 by dsimp only; omega]
        · rw [dite_eq_right hlt7, LinearMap.zero_apply]
          have hc0 : zassenhausBracketCoeff a.1 b.1 r.1 = 0 := by
            dsimp only [zassenhausBracketCoeff]
            rw [ite_eq_right (fun hc ↦ hlt7 hc.2)]
          rw [hc0, zero_smul]
      · rw [dite_eq_right hk, dite_eq_right (by omega : ¬ b.1 + a.1 + r.1 - 2 < 8), sub_zero]
        split_ifs with hlt7
        · have hstep : ¬(1 ≤ r.1 ∧ (⟨a.1 + b.1 - 1, hlt7.2⟩ : Fin 7).1 + r.1 - 1 < 8) := by
            dsimp only; omega
          rw [LinearMap.smul_apply, zassenhausEnd_single, dite_eq_right hstep, smul_zero]
        · rfl
    · have hz0 : ∀ c : Fin 7, zassenhausEnd c (Pi.single r (1 : ZMod 2)) = 0 := fun c ↦ by
        rw [zassenhausEnd_single, dite_eq_right (by omega)]
      rw [hz0 b, hz0 a, map_zero, map_zero, sub_self]
      split_ifs with hlt7
      · rw [LinearMap.smul_apply, hz0 ⟨a.1 + b.1 - 1, hlt7.2⟩, smul_zero]
      · rfl

/-- The $7$-dimensional simple derived Zassenhaus Lie algebra $W_1(\underline{3})^{(1)}$ over
`ZMod 2` as a Lie subalgebra of `Module.End (ZMod 2) (Fin 8 → ZMod 2)`. -/
def zassenhausSubalgebraTwo :
    LieSubalgebra (ZMod 2) (Module.End (ZMod 2) (Fin 8 → ZMod 2)) :=
  { Submodule.span (ZMod 2) (Set.range zassenhausEnd) with
    lie_mem' := by
      intro x y hx hy
      induction hx, hy using Submodule.span_induction₂ with
      | mem_mem _ _ hx' hy' =>
        obtain ⟨a, rfl⟩ := hx'; obtain ⟨b, rfl⟩ := hy'; rw [lie_zassenhausEnd]
        split_ifs
        · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
        · exact Submodule.zero_mem _
      | zero_left => rw [zero_lie]; exact Submodule.zero_mem _
      | zero_right => rw [lie_zero]; exact Submodule.zero_mem _
      | add_left _ _ _ _ _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
      | add_right _ _ _ _ _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
      | smul_left c _ _ _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ c h
      | smul_right c _ _ _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h }

/-- Membership in `zassenhausSubalgebraTwo` coincides with membership in
`Submodule.span (ZMod 2) (Set.range zassenhausEnd)`. -/
@[simp, grind =]
theorem mem_zassenhausSubalgebraTwo_iff {x : Module.End (ZMod 2) (Fin 8 → ZMod 2)} :
    x ∈ zassenhausSubalgebraTwo ↔ x ∈ Submodule.span (ZMod 2) (Set.range zassenhausEnd) :=
  Iff.rfl

/-- `zassenhausSubalgebraTwo` is generated as a Lie subalgebra by `Set.range zassenhausEnd`. -/
theorem zassenhausSubalgebraTwo_eq_lieSpan :
    zassenhausSubalgebraTwo =
      LieSubalgebra.lieSpan (ZMod 2) (Module.End (ZMod 2) (Fin 8 → ZMod 2))
        (Set.range zassenhausEnd) := by
  refine le_antisymm (fun x hx ↦ ?_)
    (LieSubalgebra.lieSpan_le.mpr fun _ hx ↦ Submodule.subset_span hx)
  rw [mem_zassenhausSubalgebraTwo_iff] at hx
  exact Submodule.span_induction (fun _ hy ↦ LieSubalgebra.subset_lieSpan hy)
    (LieSubalgebra.zero_mem _) (fun _ _ _ _ ha hb ↦ LieSubalgebra.add_mem _ ha hb)
    (fun c _ _ ha ↦ LieSubalgebra.smul_mem _ c ha) hx

end Bracket

/-- The $7$-dimensional simple derived Zassenhaus Lie algebra $W_1(\underline{3})^{(1)}$ over
`ZMod 2`. -/
def ZassenhausAlgebraTwo : Type := ↥zassenhausSubalgebraTwo

/-- Underlying linear endomorphism of an element of `ZassenhausAlgebraTwo`. -/
def ZassenhausAlgebraTwo.val (x : ZassenhausAlgebraTwo) :
    Module.End (ZMod 2) (Fin 8 → ZMod 2) :=
  Subtype.val x

/-- Coercion from `ZassenhausAlgebraTwo` to `Module.End (ZMod 2) (Fin 8 → ZMod 2)`. -/
instance instCoeOutZassenhausAlgebraTwo :
    CoeOut ZassenhausAlgebraTwo (Module.End (ZMod 2) (Fin 8 → ZMod 2)) :=
  ⟨ZassenhausAlgebraTwo.val⟩

/-- Constructor for elements of `ZassenhausAlgebraTwo`. -/
def ZassenhausAlgebraTwo.mk (f : Module.End (ZMod 2) (Fin 8 → ZMod 2))
    (hf : f ∈ zassenhausSubalgebraTwo) : ZassenhausAlgebraTwo :=
  ⟨f, hf⟩

/-- Extensionality for `ZassenhausAlgebraTwo`. -/
@[ext]
theorem ZassenhausAlgebraTwo.ext {x y : ZassenhausAlgebraTwo}
    (h : (x : Module.End (ZMod 2) (Fin 8 → ZMod 2)) = y) : x = y :=
  Subtype.ext h

/-- Lie ring structure on `ZassenhausAlgebraTwo` inherited from
`Module.End (ZMod 2) (Fin 8 → ZMod 2)`. -/
instance instLieRingZassenhausAlgebraTwo : LieRing ZassenhausAlgebraTwo :=
  let _ : LieRing (Module.End (ZMod 2) (Fin 8 → ZMod 2)) := LieRing.ofAssociativeRing
  inferInstanceAs (LieRing ↥zassenhausSubalgebraTwo)

/-- `ZMod 2`-Lie algebra structure on `ZassenhausAlgebraTwo`. -/
instance instLieAlgebraZassenhausAlgebraTwo : LieAlgebra (ZMod 2) ZassenhausAlgebraTwo :=
  let _ : LieRing (Module.End (ZMod 2) (Fin 8 → ZMod 2)) := LieRing.ofAssociativeRing
  inferInstanceAs (LieAlgebra (ZMod 2) ↥zassenhausSubalgebraTwo)

/-- Linear independence of the divided-power derivations `zassenhausEnd a` (`a : Fin 7`) over
`ZMod 2`, verified by evaluating on $x^{(1)} = \mathrm{Pi.single}\,1\,1$. -/
theorem linearIndependent_zassenhausEnd :
    LinearIndependent (ZMod 2) zassenhausEnd := by
  let e1 : Fin 8 → ZMod 2 := Pi.single 1 (1 : ZMod 2)
  have heval : ∀ a : Fin 7, zassenhausEnd a e1 =
      Pi.single ⟨a.1, Nat.lt_trans a.2 (by decide)⟩ (1 : ZMod 2) := fun a ↦ by
    dsimp only [e1]; rw [zassenhausEnd_single]
    have hcond : 1 ≤ (1 : Fin 8).1 ∧ a.1 + (1 : Fin 8).1 - 1 < 8 := ⟨le_rfl, by omega⟩
    rw [dite_eq_left hcond,
      show (⟨a.1 + (1 : Fin 8).1 - 1, hcond.2⟩ : Fin 8) = ⟨a.1, Nat.lt_trans a.2 (by decide)⟩
        from Fin.ext (by simp),
      show a.1 + (1 : Fin 8).1 - 1 = a.1 by simp,
      Nat.choose_self, Nat.cast_one, one_smul]
  rw [Fintype.linearIndependent_iff]; intro c hc a₀
  have h0 := congrArg
    (fun f : Module.End (ZMod 2) (Fin 8 → ZMod 2) ↦
      f e1 ⟨a₀.1, Nat.lt_trans a₀.2 (by decide)⟩) hc
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, Pi.zero_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, heval] at h0
  rwa [Finset.sum_eq_single a₀
    (fun b _ hba ↦ by
      have hne : (⟨a₀.1, Nat.lt_trans a₀.2 (by decide)⟩ : Fin 8) ≠
          ⟨b.1, Nat.lt_trans b.2 (by decide)⟩ := fun heq ↦
        hba (Fin.ext (by simpa using congrArg Fin.val heq.symm))
      rw [Pi.single_eq_of_ne hne, mul_zero])
    (fun ha ↦ (ha (Finset.mem_univ a₀)).elim), Pi.single_eq_same, mul_one] at h0

/-- The canonical divided-power basis `{D_0, ..., D_6}` of `ZassenhausAlgebraTwo`. -/
noncomputable def zassenhausBasis :
    Module.Basis (Fin 7) (ZMod 2) ZassenhausAlgebraTwo :=
  let v : Fin 7 → ZassenhausAlgebraTwo := fun a ↦
    ZassenhausAlgebraTwo.mk (zassenhausEnd a) (Submodule.subset_span ⟨a, rfl⟩)
  have hli : LinearIndependent (ZMod 2) v := by
    rw [Fintype.linearIndependent_iff]; intro c hc a
    have hval : ∑ b : Fin 7, c b • zassenhausEnd b = 0 := by
      let φ : ZassenhausAlgebraTwo →ₗ[ZMod 2] Module.End (ZMod 2) (Fin 8 → ZMod 2) :=
        { toFun := ZassenhausAlgebraTwo.val, map_add' := fun _ _ ↦ rfl,
          map_smul' := fun _ _ ↦ rfl }
      have hsum : (∑ b : Fin 7, c b • v b).val = ∑ b : Fin 7, c b • zassenhausEnd b :=
        map_sum φ (fun b ↦ c b • v b) Finset.univ
      rw [← hsum]; exact congrArg ZassenhausAlgebraTwo.val hc
    exact (Fintype.linearIndependent_iff.mp linearIndependent_zassenhausEnd) c hval a
  have hsp : ⊤ ≤ Submodule.span (ZMod 2) (Set.range v) := by
    rintro ⟨xval, hx⟩ _
    rw [mem_zassenhausSubalgebraTwo_iff] at hx
    refine Submodule.span_induction
      (p := fun y hy ↦ (ZassenhausAlgebraTwo.mk y hy) ∈ Submodule.span (ZMod 2) (Set.range v))
      ?_ (Submodule.zero_mem _) (fun _ _ _ _ ha hb ↦ Submodule.add_mem _ ha hb)
      (fun c _ _ ha ↦ Submodule.smul_mem _ c ha) hx
    rintro _ ⟨a, rfl⟩; exact Submodule.subset_span ⟨a, rfl⟩
  Module.Basis.mk hli hsp

/-- Underlying endomorphism of `zassenhausBasis a`. -/
@[simp]
theorem val_zassenhausBasis (a : Fin 7) :
    (zassenhausBasis a : Module.End (ZMod 2) (Fin 8 → ZMod 2)) = zassenhausEnd a := by
  dsimp only [zassenhausBasis]; rw [Module.Basis.mk_apply]; rfl

/-- Lie bracket of basis elements in `ZassenhausAlgebraTwo`. -/
theorem lie_zassenhausBasis (a b : Fin 7) :
    ⁅zassenhausBasis a, zassenhausBasis b⁆ =
      if h : 1 ≤ a.1 + b.1 ∧ a.1 + b.1 - 1 < 7 then
        ((Nat.choose (a.1 + b.1 - 1) a.1 : ZMod 2) -
          (Nat.choose (a.1 + b.1 - 1) b.1 : ZMod 2)) •
          zassenhausBasis ⟨a.1 + b.1 - 1, h.2⟩
      else 0 := by
  let _ : LieRing (Module.End (ZMod 2) (Fin 8 → ZMod 2)) := LieRing.ofAssociativeRing
  apply ZassenhausAlgebraTwo.ext
  rw [show ZassenhausAlgebraTwo.val ⁅zassenhausBasis a, zassenhausBasis b⁆ =
    ⁅(zassenhausBasis a : Module.End (ZMod 2) (Fin 8 → ZMod 2)),
      (zassenhausBasis b : Module.End (ZMod 2) (Fin 8 → ZMod 2))⁆ from rfl,
    val_zassenhausBasis, val_zassenhausBasis, lie_zassenhausEnd]
  split_ifs with h
  · change _ = _ • (zassenhausBasis ⟨a.1 + b.1 - 1, h.2⟩ :
      Module.End (ZMod 2) (Fin 8 → ZMod 2))
    rw [val_zassenhausBasis]
  · rfl

/-- Dimension of `ZassenhausAlgebraTwo` over `ZMod 2`. -/
theorem finrank_zassenhausAlgebraTwo :
    Module.finrank (ZMod 2) ZassenhausAlgebraTwo = 7 := by
  rw [Module.finrank_eq_card_basis zassenhausBasis, Fintype.card_fin]

end ZassenhausEndomorphism

/-! ### 2. Cyclic $\mathrm{ZMod}\,6$-grading and sandwich element in $W_1(\underline{3})^{(1)}$ -/

section ZassenhausGrading

/-- The cyclic `ZMod 6`-grading on `ZassenhausAlgebraTwo` placing `zassenhausBasis a` ($D_a$) in
degree $-(a - 1) \pmod 6$. -/
def zassenhausZMod6Grade : ZMod 6 → Submodule (ZMod 2) ZassenhausAlgebraTwo :=
  fun r ↦ Submodule.span (ZMod 2)
    {zassenhausBasis a | (a : Fin 7) (_ : (-((a.1 : ℤ) - 1) : ZMod 6) = r)}

/-- Definitional characterization of `zassenhausZMod6Grade`. -/
theorem zassenhausZMod6Grade_def (r : ZMod 6) :
    zassenhausZMod6Grade r =
      Submodule.span (ZMod 2)
        {zassenhausBasis a | (a : Fin 7) (_ : (-((a.1 : ℤ) - 1) : ZMod 6) = r)} :=
  rfl

/-- Every basis vector `zassenhausBasis a` lies in degree `(-((a.1 : ℤ) - 1) : ZMod 6)`. -/
theorem zassenhausBasis_mem_zassenhausZMod6Grade (a : Fin 7) :
    zassenhausBasis a ∈ zassenhausZMod6Grade (-((a.1 : ℤ) - 1) : ZMod 6) :=
  Submodule.subset_span ⟨a, rfl, rfl⟩

/-- The cyclic grading `zassenhausZMod6Grade` makes `ZassenhausAlgebraTwo` a `ZMod 6`-graded Lie
algebra. -/
noncomputable instance instGradedLieAlgebraZassenhausZMod6Grade :
    GradedLieAlgebra zassenhausZMod6Grade where
  bracket_mem {r s x y} hx hy := by
    rw [zassenhausZMod6Grade_def] at hx hy ⊢
    induction hx, hy using Submodule.span_induction₂ with
    | mem_mem _ _ hx' hy' =>
      obtain ⟨a, ha, rfl⟩ := hx'
      obtain ⟨b, hb, rfl⟩ := hy'
      rw [lie_zassenhausBasis]
      split_ifs with h
      · refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a.1 + b.1 - 1, h.2⟩, ?_, rfl⟩)
        rw [← ha, ← hb, vadd_eq_add]; dsimp only; push_cast
        rw [Nat.cast_sub h.1, Nat.cast_add, Nat.cast_one]; ring
      · exact Submodule.zero_mem _
    | zero_left => rw [zero_lie]; exact Submodule.zero_mem _
    | zero_right => rw [lie_zero]; exact Submodule.zero_mem _
    | add_left _ _ _ _ _ _ ha hb => rw [add_lie]; exact Submodule.add_mem _ ha hb
    | add_right _ _ _ _ _ _ ha hb => rw [lie_add]; exact Submodule.add_mem _ ha hb
    | smul_left c _ _ _ _ h => rw [smul_lie]; exact Submodule.smul_mem _ c h
    | smul_right c _ _ _ _ h => rw [lie_smul]; exact Submodule.smul_mem _ c h
  toDecomposition :=
    let f : Fin 7 → ⨁ r : ZMod 6, zassenhausZMod6Grade r := fun a ↦
      DirectSum.of (fun r : ZMod 6 ↦ zassenhausZMod6Grade r) (-((a.1 : ℤ) - 1) : ZMod 6)
        ⟨zassenhausBasis a, zassenhausBasis_mem_zassenhausZMod6Grade a⟩
    let decomp : ZassenhausAlgebraTwo →ₗ[ZMod 2] ⨁ r : ZMod 6, zassenhausZMod6Grade r :=
      zassenhausBasis.constr (ZMod 2) f
    DirectSum.Decomposition.ofLinearMap zassenhausZMod6Grade decomp
      (zassenhausBasis.ext fun a ↦ by simp [decomp, f])
      (DirectSum.linearMap_ext (ZMod 2) fun r ↦ LinearMap.ext fun ⟨x, hx⟩ ↦ by
        rw [zassenhausZMod6Grade_def] at hx
        refine Submodule.span_induction
          (p := fun y hy ↦
            (decomp ∘ₗ DirectSum.coeLinearMap zassenhausZMod6Grade)
              (DirectSum.lof (ZMod 2) (ZMod 6) (fun s ↦ zassenhausZMod6Grade s) r ⟨y, hy⟩) =
              DirectSum.lof (ZMod 2) (ZMod 6) (fun s ↦ zassenhausZMod6Grade s) r ⟨y, hy⟩)
          ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨a, ha, rfl⟩; subst ha; simp [decomp, f, DirectSum.lof_eq_of]
        · simp only [LinearMap.comp_apply, DirectSum.coeLinearMap_lof]
          have h0 : (⟨(0 : ZassenhausAlgebraTwo), Submodule.zero_mem _⟩ :
              zassenhausZMod6Grade r) = 0 := rfl
          rw [h0, map_zero, map_zero]
        · intro u v hu hv hmu hmv
          rw [show (⟨u + v, Submodule.add_mem _ hu hv⟩ : zassenhausZMod6Grade r) =
            ⟨u, hu⟩ + ⟨v, hv⟩ from rfl, map_add, map_add, hmu, hmv]
        · intro c u hu hmu
          rw [show (⟨c • u, Submodule.smul_mem _ c hu⟩ : zassenhausZMod6Grade r) =
            c • ⟨u, hu⟩ from rfl, map_smul, map_smul, hmu])

private lemma zmod6_weight_eq_one_iff (a : Fin 7) :
    (-((a.1 : ℤ) - 1) : ZMod 6) = 1 ↔ a = 0 ∨ a = 6 := by
  revert a; decide

/-- Explicit spanning set for `zassenhausZMod6Grade 1`: `zassenhausBasis 0` and
`zassenhausBasis 6`. -/
theorem zassenhausZMod6Grade_one :
    zassenhausZMod6Grade 1 =
      Submodule.span (ZMod 2) {zassenhausBasis 0, zassenhausBasis 6} := by
  rw [zassenhausZMod6Grade_def]; apply congrArg (Submodule.span (ZMod 2)); ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
  · rintro ⟨a, ha, rfl⟩
    rcases (zmod6_weight_eq_one_iff a).mp ha with rfl | rfl <;> [left; right] <;> rfl
  · rintro (rfl | rfl)
    · exact ⟨0, (zmod6_weight_eq_one_iff 0).mpr (Or.inl rfl), rfl⟩
    · exact ⟨6, (zmod6_weight_eq_one_iff 6).mpr (Or.inr rfl), rfl⟩

/-- `zassenhausBasis 0` ($D_0 = \partial$) lies in `zassenhausZMod6Grade 1`. -/
theorem zassenhausBasis_zero_mem_one : zassenhausBasis 0 ∈ zassenhausZMod6Grade 1 := by
  rw [zassenhausZMod6Grade_one]; exact Submodule.subset_span (Set.mem_insert _ _)

/-- `zassenhausBasis 6` ($D_6 = x^{(6)}\partial$) lies in `zassenhausZMod6Grade 1`. -/
theorem zassenhausBasis_six_mem_one : zassenhausBasis 6 ∈ zassenhausZMod6Grade 1 := by
  rw [zassenhausZMod6Grade_one]; exact Submodule.subset_span (Set.mem_insert_of_mem _ rfl)

/-- The degree-`1` piece `zassenhausZMod6Grade 1` has dimension `2`. -/
theorem finrank_zassenhausZMod6Grade_one :
    Module.finrank (ZMod 2) (zassenhausZMod6Grade 1) = 2 := by
  rw [zassenhausZMod6Grade_one]
  let idx : Fin 2 → Fin 7 := ![0, 6]
  have hidx_inj : Function.Injective idx := by decide
  have hv_lin : LinearIndependent (ZMod 2) (fun k : Fin 2 ↦ zassenhausBasis (idx k)) :=
    zassenhausBasis.linearIndependent.comp idx hidx_inj
  have hrange : Set.range (fun k : Fin 2 ↦ zassenhausBasis (idx k)) =
      ({zassenhausBasis 0, zassenhausBasis 6} : Set ZassenhausAlgebraTwo) := by
    ext x; simp [idx]; tauto
  rw [← hrange, finrank_span_eq_card hv_lin, Fintype.card_fin]

private lemma zmod6_index_lt (r : ZMod 6) : (1 - r).val < 7 :=
  Nat.lt_trans (ZMod.val_lt (1 - r)) (by decide)

private lemma zmod6_weight_eq_of_ne_one {r : ZMod 6} (hr : r ≠ 1) (a : Fin 7) :
    (-((a.1 : ℤ) - 1) : ZMod 6) = r ↔ a = ⟨(1 - r).val, zmod6_index_lt r⟩ := by
  revert a hr r; decide

/-- For any degree `r ≠ 1` in `ZMod 6`, `zassenhausZMod6Grade r` is spanned by the single basis
element `zassenhausBasis ⟨(1 - r).val, _⟩`. -/
theorem zassenhausZMod6Grade_of_ne_one {r : ZMod 6} (hr : r ≠ 1) :
    zassenhausZMod6Grade r =
      Submodule.span (ZMod 2)
        {zassenhausBasis ⟨(1 - r).val, Nat.lt_trans (ZMod.val_lt (1 - r)) (by decide)⟩} := by
  rw [zassenhausZMod6Grade_def]; apply congrArg (Submodule.span (ZMod 2)); ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]; constructor
  · rintro ⟨a, ha, rfl⟩
    rw [(zmod6_weight_eq_of_ne_one hr a).mp ha]
  · rintro rfl
    exact ⟨⟨(1 - r).val, zmod6_index_lt r⟩,
      (zmod6_weight_eq_of_ne_one hr ⟨(1 - r).val, zmod6_index_lt r⟩).mpr rfl, rfl⟩

/-- For any degree `r ≠ 1` in `ZMod 6`, `zassenhausZMod6Grade r` has dimension `1`. -/
theorem finrank_zassenhausZMod6Grade_of_ne_one {r : ZMod 6} (hr : r ≠ 1) :
    Module.finrank (ZMod 2) (zassenhausZMod6Grade r) = 1 := by
  rw [zassenhausZMod6Grade_of_ne_one hr]; exact finrank_span_singleton (zassenhausBasis.ne_zero _)

private lemma lie_zassenhausBasis_six (a : Fin 7) :
    ⁅zassenhausBasis 6, zassenhausBasis a⁆ =
      if a = 0 then zassenhausBasis 5
      else if a = 1 then zassenhausBasis 6
      else 0 := by
  fin_cases a <;> dsimp
  · simp [lie_zassenhausBasis]
  · rw [lie_zassenhausBasis, dite_eq_left (by decide)]
    convert one_smul (ZMod 2) (zassenhausBasis 6) <;> decide
  all_goals simp [lie_zassenhausBasis]

private lemma lie_zassenhausBasis_six_right (a : Fin 7) :
    ⁅zassenhausBasis a, zassenhausBasis 6⁆ =
      if a = 0 then zassenhausBasis 5
      else if a = 1 then zassenhausBasis 6
      else 0 := by
  fin_cases a <;> dsimp
  · simp [lie_zassenhausBasis]
  · rw [lie_zassenhausBasis, dite_eq_left (by decide)]
    convert one_smul (ZMod 2) (zassenhausBasis 6) <;> decide
  all_goals simp [lie_zassenhausBasis]

private lemma lie_zassenhausBasis_five_right (a : Fin 7) :
    ⁅zassenhausBasis a, zassenhausBasis 5⁆ =
      if a = 0 then zassenhausBasis 4
      else if a = 2 then zassenhausBasis 6
      else 0 := by
  fin_cases a <;> dsimp
  · simp [lie_zassenhausBasis]
  · rw [lie_zassenhausBasis, dite_eq_left (by decide)]
    convert zero_smul (ZMod 2) (zassenhausBasis 5) <;> decide
  · rw [lie_zassenhausBasis, dite_eq_left (by decide)]
    convert one_smul (ZMod 2) (zassenhausBasis 6) <;> decide
  all_goals simp [lie_zassenhausBasis]

/-- The highest-weight basis derivation `zassenhausBasis 6` ($D_6 = x^{(6)}\partial$) has
square-zero adjoint action in `ZassenhausAlgebraTwo`. -/
theorem isAdSquareZero_zassenhausBasis_six :
    IsAdSquareZero (ZMod 2) ZassenhausAlgebraTwo (zassenhausBasis 6) := by
  rw [isAdSquareZero_iff]; apply zassenhausBasis.ext; intro a
  simp only [pow_two, mul_apply_eq_comp, ad_apply, LinearMap.zero_apply]
  fin_cases a <;> simp [lie_zassenhausBasis_six]

/-- In `ZassenhausAlgebraTwo`, `zassenhausBasis 6` ($D_6 = x^{(6)}\partial$) satisfies Kostrikin's
full sandwich condition (`(ad D_6)^2 = 0` and `(ad D_6)(ad z)(ad D_6) = 0` for all `z`). -/
theorem isSandwich_zassenhausBasis_six :
    IsSandwich (ZMod 2) ZassenhausAlgebraTwo (zassenhausBasis 6) := by
  rw [isSandwich_iff]
  refine ⟨zassenhausBasis.ne_zero 6, isAdSquareZero_zassenhausBasis_six, fun z ↦ ?_⟩
  apply zassenhausBasis.ext; intro u
  simp only [LinearMap.comp_apply, ad_apply, LinearMap.zero_apply]
  rw [← zassenhausBasis.sum_repr z, sum_lie, lie_sum]
  refine Finset.sum_eq_zero fun b _ ↦ ?_
  rw [smul_lie, lie_smul]
  suffices ⁅zassenhausBasis 6, ⁅zassenhausBasis b, ⁅zassenhausBasis 6, zassenhausBasis u⁆⁆⁆ = 0 by
    rw [this, smul_zero]
  fin_cases u <;> fin_cases b <;>
    simp [lie_zassenhausBasis_six, lie_zassenhausBasis_six_right, lie_zassenhausBasis_five_right]

end ZassenhausGrading

/-! ### 3. Positive cyclic loop algebra $L(W_1(\underline{3})^{(1)}, 6)$ and thinness -/

/-- The positive `ZMod 6`-graded cyclic loop algebra $L(W_1(\underline{3})^{(1)}, 6)$ over
`ZMod 2`, realizing an infinite-dimensional characteristic-two thin Lie algebra with second
diamond at degree $7$. -/
abbrev ZassenhausLoopTwo :=
  CyclicLoopAlgebra (ZMod 2) 6 ZassenhausAlgebraTwo zassenhausZMod6Grade

section ZassenhausLoop

private lemma lie_zassenhausBasis_one_zero :
    ⁅zassenhausBasis 1, zassenhausBasis 0⁆ = zassenhausBasis 0 := by
  simp [lie_zassenhausBasis]

private lemma lie_zassenhausBasis_zero_right (a : Fin 7) (ha : 1 ≤ a.1) :
    ⁅zassenhausBasis a, zassenhausBasis 0⁆ = zassenhausBasis ⟨a.1 - 1, by omega⟩ := by
  fin_cases a
  · exact absurd ha (by decide)
  all_goals simp [lie_zassenhausBasis]

private lemma zmod6_succ_sub_val {r : ZMod 6} (hr0 : r ≠ 0) (hr1 : r ≠ 1) :
    (⟨(1 - (r + 1)).val, Nat.lt_trans (ZMod.val_lt (1 - (r + 1))) (by decide)⟩ : Fin 7) =
      ⟨(1 - r).val - 1, by have := ZMod.val_lt (1 - r); omega⟩ := by
  revert hr1 hr0 r; decide

private lemma exists_lie_eq_of_mem_zassenhausZMod6Grade (r : ZMod 6)
    {u : ZassenhausAlgebraTwo} (hu : u ∈ zassenhausZMod6Grade r) (hu0 : u ≠ 0)
    {w : ZassenhausAlgebraTwo} (hw : w ∈ zassenhausZMod6Grade (r + 1)) :
    ∃ c ∈ zassenhausZMod6Grade 1, ⁅u, c⁆ = w := by
  let d0 : ZassenhausAlgebraTwo := zassenhausBasis 0
  let d6 : ZassenhausAlgebraTwo := zassenhausBasis 6
  have hd0 : d0 ∈ zassenhausZMod6Grade 1 := zassenhausBasis_zero_mem_one
  have hd6 : d6 ∈ zassenhausZMod6Grade 1 := zassenhausBasis_six_mem_one
  by_cases hr1 : r = 1
  · subst hr1
    rw [zassenhausZMod6Grade_one, Submodule.mem_span_pair] at hu
    obtain ⟨a, b, rfl⟩ := hu
    have h21 : (1 : ZMod 6) + 1 ≠ 1 := by decide
    rw [zassenhausZMod6Grade_of_ne_one h21, Submodule.mem_span_singleton] at hw
    obtain ⟨k, rfl⟩ := hw
    have hidx : ∀ h, (⟨(1 - ((1 : ZMod 6) + 1)).val, h⟩ : Fin 7) = 5 :=
      fun _ ↦ Fin.ext (by dsimp only; decide)
    rw [hidx _]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb0 ↦ hu0 (by rw [ha, hb0, zero_smul, zero_smul, add_zero])
      refine ⟨(k * b⁻¹) • d0, Submodule.smul_mem _ _ hd0, ?_⟩
      rw [ha, zero_smul, zero_add, smul_lie, lie_smul, smul_smul, mul_comm b, mul_assoc,
        inv_mul_cancel₀ hb, mul_one]
      dsimp only [d6, d0]
      rw [lie_zassenhausBasis_six]; simp
    · refine ⟨(k * a⁻¹) • d6, Submodule.smul_mem _ _ hd6, ?_⟩
      rw [add_lie, smul_lie, smul_lie, lie_smul, lie_smul]
      dsimp only [d0, d6]
      rw [lie_zassenhausBasis_six_right, lie_self, smul_zero, smul_zero, add_zero, smul_smul,
        mul_comm a, mul_assoc, inv_mul_cancel₀ ha, mul_one]
      simp
  · rw [zassenhausZMod6Grade_of_ne_one hr1, Submodule.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu
    have ha : a ≠ 0 := fun ha0 ↦ hu0 (by rw [ha0, zero_smul])
    by_cases hr0 : r = 0
    · subst hr0
      have hidx0 : ∀ h, (⟨(1 - (0 : ZMod 6)).val, h⟩ : Fin 7) = 1 :=
        fun _ ↦ Fin.ext (by dsimp only; decide)
      rw [hidx0 _]
      rw [zero_add, zassenhausZMod6Grade_one, Submodule.mem_span_pair] at hw
      obtain ⟨k₁, k₂, rfl⟩ := hw
      refine ⟨(k₁ * a⁻¹) • d0 + (k₂ * a⁻¹) • d6,
        Submodule.add_mem _ (Submodule.smul_mem _ _ hd0) (Submodule.smul_mem _ _ hd6), ?_⟩
      rw [smul_lie, lie_add, lie_smul, lie_smul, smul_add, smul_smul, smul_smul]
      dsimp only [d0, d6]
      rw [lie_zassenhausBasis_one_zero, lie_zassenhausBasis_six_right,
        mul_comm a, mul_assoc, inv_mul_cancel₀ ha, mul_one,
        mul_comm a, mul_assoc, inv_mul_cancel₀ ha, mul_one]
      simp
    · have hr1_succ : r + 1 ≠ 1 := fun heq ↦ hr0 (by linear_combination heq)
      rw [zassenhausZMod6Grade_of_ne_one hr1_succ, Submodule.mem_span_singleton] at hw
      obtain ⟨k, rfl⟩ := hw
      let i_r : Fin 7 := ⟨(1 - r).val, zmod6_index_lt r⟩
      have hi_pos : 1 ≤ i_r.1 := ZMod.val_pos.mpr (sub_ne_zero.mpr (Ne.symm hr1))
      rw [show (⟨(1 - r).val, _⟩ : Fin 7) = i_r from rfl, zmod6_succ_sub_val hr0 hr1]
      refine ⟨(k * a⁻¹) • d0, Submodule.smul_mem _ _ hd0, ?_⟩
      rw [smul_lie, lie_smul, smul_smul]
      dsimp only [d0]
      rw [lie_zassenhausBasis_zero_right i_r hi_pos,
        mul_comm a, mul_assoc, inv_mul_cancel₀ ha, mul_one]

/-- `ZassenhausLoopTwo` satisfies the covering property `[z, L_1] = L_{i+1}` for every nonzero
homogeneous element `z ∈ L_i` (`i ≥ 1`). -/
theorem hasCoveringProperty_zassenhausLoopTwo :
    HasCoveringProperty (ZMod 2) ZassenhausLoopTwo
      (CyclicLoopAlgebra.grade (ZMod 2) 6 ZassenhausAlgebraTwo zassenhausZMod6Grade) where
  covering i hi z hz hz0 := by
    refine le_antisymm (bracketRightSubmodule_le_graded hz le_rfl) fun v hv ↦ ?_
    obtain ⟨u, hu_eq⟩ := CyclicLoopAlgebra.exists_mode_of_mem_grade hi hz
    obtain ⟨w, hw_eq⟩ := CyclicLoopAlgebra.exists_mode_of_mem_grade (Nat.succ_pos i) hv
    have hu0 : u.1 ≠ 0 := fun h0 ↦ hz0 (by rw [hu_eq, show u = 0 from Subtype.ext h0, map_zero])
    have hw' : w.1 ∈ zassenhausZMod6Grade ((i : ZMod 6) + 1) := by
      simpa only [Nat.cast_succ] using w.2
    obtain ⟨c, hc, huc⟩ :=
      exists_lie_eq_of_mem_zassenhausZMod6Grade (i : ZMod 6) u.2 hu0 hw'
    rw [mem_bracketRightSubmodule_left_iff]
    refine ⟨CyclicLoopAlgebra.modeOne (ZMod 2) 6 ZassenhausAlgebraTwo zassenhausZMod6Grade
      ⟨c, hc⟩, CyclicLoopAlgebra.modeOne_mem_grade_one _, ?_⟩
    rw [hu_eq, hw_eq, CyclicLoopAlgebra.lie_mode_modeOne]
    exact congrArg (CyclicLoopAlgebra.mode (ZMod 2) 6 ZassenhausAlgebraTwo zassenhausZMod6Grade
      (i + 1) (Nat.succ_pos i)) (Subtype.ext huc)

/-- The degree-`1` component generates `ZassenhausLoopTwo` as a Lie algebra. -/
theorem lieSpan_one_zassenhausLoopTwo :
    LieSubalgebra.lieSpan (ZMod 2) ZassenhausLoopTwo
      (CyclicLoopAlgebra.grade (ZMod 2) 6 ZassenhausAlgebraTwo zassenhausZMod6Grade 1 :
        Set ZassenhausLoopTwo) = ⊤ := by
  let g := CyclicLoopAlgebra.grade (ZMod 2) 6 ZassenhausAlgebraTwo zassenhausZMod6Grade
  let K : LieSubalgebra (ZMod 2) ZassenhausLoopTwo :=
    LieSubalgebra.lieSpan (ZMod 2) ZassenhausLoopTwo (g 1 : Set ZassenhausLoopTwo)
  have hcov : HasCoveringProperty (ZMod 2) ZassenhausLoopTwo g :=
    hasCoveringProperty_zassenhausLoopTwo
  have hgrade_ne_bot : ∀ k : ℕ, 1 ≤ k → g k ≠ ⊥ := by
    intro k hk hbot
    have hdim := congrArg
      (fun S : Submodule (ZMod 2) ZassenhausLoopTwo ↦ Module.finrank (ZMod 2) S) hbot
    rw [CyclicLoopAlgebra.finrank_grade_of_pos hk, finrank_bot] at hdim
    by_cases hk1 : (k : ZMod 6) = 1
    · rw [hk1, finrank_zassenhausZMod6Grade_one] at hdim; omega
    · rw [finrank_zassenhausZMod6Grade_of_ne_one hk1] at hdim; omega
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
  suffices ∀ x : ZassenhausLoopTwo, x ∈ K from eq_top_iff.mpr fun x _ ↦ this x
  intro x
  induction x using DirectSum.Decomposition.inductionOn g with
  | zero => exact K.zero_mem
  | @homogeneous k m => exact hgrade_le k m.2
  | add a b ha hb => exact K.add_mem ha hb

/-- `ZassenhausLoopTwo` is an infinite-dimensional thin Lie algebra over `ZMod 2`. -/
noncomputable instance instIsThinLieAlgebraZassenhausLoopTwo :
    IsThinLieAlgebra (ZMod 2) ZassenhausLoopTwo
      (CyclicLoopAlgebra.grade (ZMod 2) 6 ZassenhausAlgebraTwo zassenhausZMod6Grade) where
  zero_eq_bot := CyclicLoopAlgebra.grade_zero
  covering := hasCoveringProperty_zassenhausLoopTwo.covering
  finrank_one := by
    rw [CyclicLoopAlgebra.finrank_grade_of_pos Nat.one_pos, Nat.cast_one,
      finrank_zassenhausZMod6Grade_one]
  lieSpan_one := lieSpan_one_zassenhausLoopTwo
  infinite_dimensional := by
    refine CyclicLoopAlgebra.not_finiteDimensional ⟨1, Submodule.nontrivial_iff_ne_bot.mpr ?_⟩
    intro hbot
    have hdim := congrArg
      (fun S : Submodule (ZMod 2) ZassenhausAlgebraTwo ↦ Module.finrank (ZMod 2) S) hbot
    rw [finrank_zassenhausZMod6Grade_one, finrank_bot] at hdim; omega
  exists_diamond := by
    refine ⟨7, by decide, ?_⟩
    rw [CyclicLoopAlgebra.finrank_grade_of_pos (by decide : 0 < 7),
      show ((7 : ℕ) : ZMod 6) = 1 by decide, finrank_zassenhausZMod6Grade_one]

/-- The second diamond of `ZassenhausLoopTwo` occurs at degree `7 = 2 * 4 - 1 > 5`. -/
theorem isSecondDiamond_zassenhausLoopTwo :
    IsSecondDiamond (ZMod 2) ZassenhausLoopTwo
      (CyclicLoopAlgebra.grade (ZMod 2) 6 ZassenhausAlgebraTwo zassenhausZMod6Grade) 7 := by
  refine ⟨by decide, ?_, ?_⟩
  · rw [isDiamond_iff, CyclicLoopAlgebra.finrank_grade_of_pos (by decide : 0 < 7),
      show ((7 : ℕ) : ZMod 6) = 1 by decide, finrank_zassenhausZMod6Grade_one]
  · intro j hj1 hj7 hd
    have hj_ne : (j : ZMod 6) ≠ 1 := by
      have hj_cases : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
      rcases hj_cases with rfl | rfl | rfl | rfl | rfl <;> decide
    rw [isDiamond_iff, CyclicLoopAlgebra.finrank_grade_of_pos (by omega : 0 < j),
      finrank_zassenhausZMod6Grade_of_ne_one hj_ne] at hd
    omega

/-- In `ZassenhausLoopTwo`, $\dim L_3 = 1$. -/
theorem finrank_grade_three_zassenhausLoopTwo :
    Module.finrank (ZMod 2) (CyclicLoopAlgebra.grade (ZMod 2) 6 ZassenhausAlgebraTwo
      zassenhausZMod6Grade 3) = 1 :=
  IsSecondDiamond.finrank_eq_one isSecondDiamond_zassenhausLoopTwo (by decide) (by decide)

/-- In `ZassenhausLoopTwo`, $\dim L_5 = 1$. -/
theorem finrank_grade_five_zassenhausLoopTwo :
    Module.finrank (ZMod 2) (CyclicLoopAlgebra.grade (ZMod 2) 6 ZassenhausAlgebraTwo
      zassenhausZMod6Grade 5) = 1 :=
  IsSecondDiamond.finrank_eq_one isSecondDiamond_zassenhausLoopTwo (by decide) (by decide)

/-- In `ZassenhausLoopTwo`, $\dim L_7 = 2$. -/
theorem finrank_grade_seven_zassenhausLoopTwo :
    Module.finrank (ZMod 2) (CyclicLoopAlgebra.grade (ZMod 2) 6 ZassenhausAlgebraTwo
      zassenhausZMod6Grade 7) = 2 :=
  isDiamond_iff.mp (isSecondDiamond_iff.mp isSecondDiamond_zassenhausLoopTwo).2.1

/-- The canonical sandwich element $y = t \otimes D_6 \in L_1$ of `ZassenhausLoopTwo`. -/
noncomputable def sandwichZassenhausTwo : ZassenhausLoopTwo :=
  CyclicLoopAlgebra.modeOne (ZMod 2) 6 ZassenhausAlgebraTwo zassenhausZMod6Grade
    ⟨zassenhausBasis 6, zassenhausBasis_six_mem_one⟩

/-- `sandwichZassenhausTwo` lies in degree `1`. -/
theorem sandwichZassenhausTwo_mem_grade_one :
    sandwichZassenhausTwo ∈
      CyclicLoopAlgebra.grade (ZMod 2) 6 ZassenhausAlgebraTwo zassenhausZMod6Grade 1 :=
  CyclicLoopAlgebra.modeOne_mem_grade_one _

/-- `sandwichZassenhausTwo` is nonzero. -/
theorem sandwichZassenhausTwo_ne_zero : sandwichZassenhausTwo ≠ 0 := by
  dsimp only [sandwichZassenhausTwo]
  rw [ne_eq, CyclicLoopAlgebra.modeOne_eq_zero_iff]
  exact fun h0 ↦ zassenhausBasis.ne_zero 6 (congrArg Subtype.val h0)

/-- `sandwichZassenhausTwo` spans $C_{L_1}(L_2)$ in `ZassenhausLoopTwo`. -/
theorem span_sandwichZassenhausTwo_eq_gradedCentralizer :
    Submodule.span (ZMod 2) {sandwichZassenhausTwo} =
      gradedCentralizer (ZMod 2) ZassenhausLoopTwo
        (CyclicLoopAlgebra.grade (ZMod 2) 6 ZassenhausAlgebraTwo zassenhausZMod6Grade) 1 2 := by
  refine IsThinCoveringLieAlgebra.span_eq_gradedCentralizer_one_two _
    sandwichZassenhausTwo_ne_zero
    (mem_gradedCentralizer_iff.mpr ⟨sandwichZassenhausTwo_mem_grade_one, fun v hv ↦ ?_⟩)
  obtain ⟨⟨x, hx⟩, rfl⟩ := CyclicLoopAlgebra.exists_mode_of_mem_grade (by decide : 0 < 2) hv
  have h21 : ((2 : ℕ) : ZMod 6) ≠ 1 := by decide
  rw [zassenhausZMod6Grade_of_ne_one h21, Submodule.mem_span_singleton] at hx
  obtain ⟨c, rfl⟩ := hx
  have hidx : ∀ h, (⟨(1 - ((2 : ℕ) : ZMod 6)).val, h⟩ : Fin 7) = 5 :=
    fun _ ↦ Fin.ext (by dsimp only; decide)
  dsimp only [sandwichZassenhausTwo]
  rw [CyclicLoopAlgebra.lie_modeOne_mode, CyclicLoopAlgebra.mode_eq_zero_iff]
  apply Subtype.ext; dsimp only
  rw [hidx _, lie_smul, lie_zassenhausBasis_six]; simp

/-- `sandwichZassenhausTwo` has square-zero adjoint action in `ZassenhausLoopTwo`, obtained via
the characteristic-two thin Lie algebra theorem `IsThinLieAlgebra.isAdSquareZero_of_charP_two`. -/
theorem isAdSquareZero_sandwichZassenhausTwo :
    IsAdSquareZero (ZMod 2) ZassenhausLoopTwo sandwichZassenhausTwo :=
  IsThinLieAlgebra.isAdSquareZero_of_charP_two finrank_grade_three_zassenhausLoopTwo
    span_sandwichZassenhausTwo_eq_gradedCentralizer

/-- `sandwichZassenhausTwo` satisfies Kostrikin's full sandwich condition in
`ZassenhausLoopTwo`. -/
theorem isSandwich_sandwichZassenhausTwo :
    IsSandwich (ZMod 2) ZassenhausLoopTwo sandwichZassenhausTwo :=
  (CyclicLoopAlgebra.isSandwich_modeOne_iff _).mpr isSandwich_zassenhausBasis_six

/-- Joint intended-domain satisfiability witness on `ZassenhausLoopTwo` over `ZMod 2` for the
characteristic-two sandwich theorems `IsThinLieAlgebra.isAdSquareZero_of_char_two`,
`IsThinLieAlgebra.isAdSquareZero_of_charP_two`,
`IsThinLieAlgebra.forall_lie_lie_eq_zero_of_char_two`,
`IsThinLieAlgebra.exists_isAdSquareZero_of_secondDiamond_gt_five`, and
`IsThinLieAlgebra.exists_sandwich_of_secondDiamond_gt_five`. -/
theorem joint_satisfiability_zassenhausLoopTwo :
    (2 : ZMod 2) = 0 ∧ CharP (ZMod 2) 2 ∧
      IsSecondDiamond (ZMod 2) ZassenhausLoopTwo
        (CyclicLoopAlgebra.grade (ZMod 2) 6 ZassenhausAlgebraTwo zassenhausZMod6Grade) 7 ∧
      IsAdSquareZero (ZMod 2) ZassenhausLoopTwo sandwichZassenhausTwo ∧
      (∀ z : ZassenhausLoopTwo, ⁅⁅z, sandwichZassenhausTwo⁆, sandwichZassenhausTwo⁆ = 0) ∧
      (∃ y ∈ CyclicLoopAlgebra.grade (ZMod 2) 6 ZassenhausAlgebraTwo zassenhausZMod6Grade 1,
        y ≠ 0 ∧ IsAdSquareZero (ZMod 2) ZassenhausLoopTwo y) ∧
      (∃ y ∈ CyclicLoopAlgebra.grade (ZMod 2) 6 ZassenhausAlgebraTwo zassenhausZMod6Grade 1,
        y ≠ 0 ∧ ∀ z : ZassenhausLoopTwo, ⁅⁅z, y⁆, y⁆ = 0) ∧
      IsSandwich (ZMod 2) ZassenhausLoopTwo sandwichZassenhausTwo :=
  ⟨ZMod.natCast_self 2, inferInstance, isSecondDiamond_zassenhausLoopTwo,
    IsThinLieAlgebra.isAdSquareZero_of_char_two (ZMod.natCast_self 2)
      finrank_grade_three_zassenhausLoopTwo span_sandwichZassenhausTwo_eq_gradedCentralizer,
    IsThinLieAlgebra.forall_lie_lie_eq_zero_of_char_two (ZMod.natCast_self 2)
      finrank_grade_three_zassenhausLoopTwo span_sandwichZassenhausTwo_eq_gradedCentralizer,
    IsThinLieAlgebra.exists_isAdSquareZero_of_secondDiamond_gt_five
      isSecondDiamond_zassenhausLoopTwo (by decide : 5 < 7),
    IsThinLieAlgebra.exists_sandwich_of_secondDiamond_gt_five
      isSecondDiamond_zassenhausLoopTwo (by decide : 5 < 7),
    isSandwich_sandwichZassenhausTwo⟩

end ZassenhausLoop

end Papers.arxiv_2102_12662
