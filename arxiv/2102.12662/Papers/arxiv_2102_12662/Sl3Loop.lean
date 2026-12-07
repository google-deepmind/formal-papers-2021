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

public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2102_12662.Sl2Loop

import Papers.arxiv_2102_12662.SandwichTheory

/-!
# Twisted Thin Cyclic Loop Algebra $A_2^{(2)} = L(\mathfrak{sl}_3(F), 6)$

Constructs the order-$6$ outer-automorphism $\mathrm{ZMod}\,6$-grading `sl3ZMod6Grade` on
$\mathfrak{sl}_3(R)$ and the associated infinite-dimensional twisted cyclic loop Lie algebra
$L(\mathfrak{sl}_3(F), 6)$ of affine type $A_2^{(2)}$ (thin whenever $(2 : F) \ne 0$ and
$(3 : F) \ne 0$, with diamonds precisely in degrees $\equiv \pm 1 \pmod 6$, second diamond $L_5$,
non-vanishing $\llbracket \llbracket L_{i-1}, y \rrbracket, y \rrbracket \ne 0$ for every positive
multiple $i$ of $6$, and characteristic-$3$ failure of the covering property), adapted from
Remark 8 and Section 3 of Sandro Mattarei, *A sandwich in thin Lie algebras* (`arXiv:2102.12662v2`,
`Sandwiches.tex`).

## Main declarations

- **Outer-automorphism $\mathrm{ZMod}\,6$-grading on $\mathfrak{sl}_3(R)$**: `sl3ZMod6Grade`,
  `mem_sl3ZMod6Grade_iff`, `instGradedBracketSl3ZMod6Grade`, `sl3ZMod6Grade_isInternal`, and
  `instGradedLieAlgebraSl3ZMod6Grade`.
- **Twisted $A_2^{(2)} = L(\mathfrak{sl}_3(F), 6)$**: `Sl3Loop`, `Sl3Loop.hasCoveringProperty`,
  `Sl3Loop.lieSpan_one`, `Sl3Loop.isThinLieAlgebra`, `Sl3Loop.isDiamond_iff_mod_six`,
  `Sl3Loop.isSecondDiamond`, `Sl3Loop.centralizerGenerator`, `Sl3Loop.val_centralizerGenerator`,
  `Sl3Loop.span_centralizerGenerator_eq_gradedCentralizer`,
  `Sl3Loop.exists_lie_lie_ne_zero_of_dvd_six`, `Sl3Loop.not_isAdSquareZero_grade_one`, and
  `Sl3Loop.not_isSandwich_grade_one`.
- **Characteristic-$0$, characteristic-$7$, and characteristic-$3$ witnesses**:
  `sl3Loop_rat_witness`, `sl3Loop_zmod_seven_witness`, and `sl3Loop_zmod_three_sharpness`.

## Source correspondence

- Remark 8 (`Sandwiches.tex`, lines 334–346):
  `sl3ZMod6Grade`, `Sl3Loop`, `Sl3Loop.isThinLieAlgebra`, `Sl3Loop.isSecondDiamond`,
  `Sl3Loop.isDiamond_iff_mod_six`, `Sl3Loop.exists_lie_lie_ne_zero_of_dvd_six`,
  `sl3Loop_rat_witness`, `sl3Loop_zmod_seven_witness`, `sl3Loop_zmod_three_sharpness`.
- Section 3 (`Sandwiches.tex`, lines 483–494):
  `Sl3Loop.not_isAdSquareZero_grade_one`, `Sl3Loop.not_isSandwich_grade_one`.
-/

public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_2102_12662

open LieAlgebra

/-! ### 1. Outer-automorphism $\mathrm{ZMod}\,6$-grading on $\mathfrak{sl}_3(F)$ -/

section Sl3Grading

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma zmod_two_cases (r : ZMod 2) : r = 0 ∨ r = 1 := by revert r; decide
private lemma zmod_three_cases (r : ZMod 3) : r = 0 ∨ r = 1 ∨ r = 2 := by revert r; decide
private lemma zmod_six_cases (m : ZMod 6) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by
  revert m; decide

private lemma finrank_span_pair_of_indep {F M : Type*} [Field F] [AddCommGroup M] [Module F M]
    {x y : M} (h : ∀ a b : F, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    Module.finrank F (Submodule.span F ({x, y} : Set M)) = 2 := by
  let v : Fin 2 → M := ![x, y]
  have hv : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    rw [Fin.sum_univ_two] at hc
    obtain ⟨h0, h1⟩ := h (c 0) (c 1) hc
    fin_cases i <;> assumption
  have hrange : Set.range v = ({x, y} : Set M) := by ext; simp [v]; tauto
  rw [← hrange, finrank_span_eq_card hv, Fintype.card_fin]

private def sl3FlipMat {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    Matrix (Fin 3) (Fin 3) R :=
  Matrix.of fun i j ↦ -A j.rev i.rev

private lemma sl3FlipMat_trace {R : Type*} [CommRing R] (A : Matrix (Fin 3) (Fin 3) R) :
    Matrix.trace (sl3FlipMat A) = -Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, sl3FlipMat, Matrix.of_apply]
  change -A 2 2 + -A 1 1 + -A 0 0 = -(A 0 0 + A 1 1 + A 2 2)
  ring

private def sl3Flip (R : Type*) [CommRing R] :
    SpecialLinear.sl (Fin 3) R →ₗ⁅R⁆ SpecialLinear.sl (Fin 3) R where
  toFun A := ⟨sl3FlipMat A.val, by
    rw [SpecialLinear.mem_sl_iff, sl3FlipMat_trace, SpecialLinear.mem_sl_iff.mp A.2, neg_zero]⟩
  map_add' A B := Subtype.ext <| by
    ext i j
    simp only [sl3FlipMat, Matrix.of_apply, AddMemClass.coe_add, Matrix.add_apply]
    ring
  map_smul' c A := Subtype.ext <| by ext i j; simp [sl3FlipMat]
  map_lie' {A B} := Subtype.ext <| by
    change sl3FlipMat (A.val * B.val - B.val * A.val) =
      sl3FlipMat A.val * sl3FlipMat B.val - sl3FlipMat B.val * sl3FlipMat A.val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [sl3FlipMat, Matrix.of_apply, Matrix.sub_apply, Matrix.mul_apply,
        Fin.sum_univ_three] <;>
      dsimp [Fin.rev] <;>
      ring

private lemma sl3Flip_involutive {R : Type*} [CommRing R] (A : SpecialLinear.sl (Fin 3) R) :
    sl3Flip R (sl3Flip R A) = A := by
  apply Subtype.ext
  ext i j
  change -(-A.val i.rev.rev j.rev.rev) = A.val i j
  rw [Fin.rev_rev, Fin.rev_rev, neg_neg]

private def sl3Wt3 (i j : Fin 3) : ZMod 3 :=
  (j.1 : ZMod 3) - (i.1 : ZMod 3)

private lemma sl3Wt3_add (i k j : Fin 3) : sl3Wt3 i k + sl3Wt3 k j = sl3Wt3 i j := by
  dsimp only [sl3Wt3]; ring

private lemma sl3Wt3_rev (i j : Fin 3) : sl3Wt3 j.rev i.rev = sl3Wt3 i j := by
  fin_cases i <;> fin_cases j <;> decide

private def sl3ZMod3Piece (R : Type*) [CommRing R] (r : ZMod 3) :
    Submodule R (SpecialLinear.sl (Fin 3) R) where
  carrier := {A | ∀ i j : Fin 3, sl3Wt3 i j ≠ r → A.val i j = 0}
  zero_mem' _ _ _ := rfl
  add_mem' ha hb i j hij := by
    simp only [AddMemClass.coe_add, Matrix.add_apply, ha i j hij, hb i j hij, add_zero]
  smul_mem' c _ ha i j hij := by
    simp only [SetLike.val_smul, Matrix.smul_apply, ha i j hij, smul_zero]

private lemma sl3ZMod3Piece_lie_mem {R : Type*} [CommRing R] {r s : ZMod 3}
    {A B : SpecialLinear.sl (Fin 3) R} (hA : A ∈ sl3ZMod3Piece R r)
    (hB : B ∈ sl3ZMod3Piece R s) :
    ⁅A, B⁆ ∈ sl3ZMod3Piece R (r + s) := by
  intro i j hij
  rw [SpecialLinear.sl_bracket, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
  have h1 : ∑ k : Fin 3, A.val i k * B.val k j = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      by_cases hik : sl3Wt3 i k = r
      · have hkj : sl3Wt3 k j ≠ s := fun hs ↦ hij (by rw [← sl3Wt3_add i k j, hik, hs])
        rw [hB k j hkj, mul_zero]
      · rw [hA i k hik, zero_mul]
  have h2 : ∑ k : Fin 3, B.val i k * A.val k j = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      by_cases hik : sl3Wt3 i k = s
      · have hkj : sl3Wt3 k j ≠ r := fun hr ↦
          hij (by rw [← sl3Wt3_add i k j, hik, hr, add_comm])
        rw [hA k j hkj, mul_zero]
      · rw [hB i k hik, zero_mul]
  rw [h1, h2, sub_self]

private lemma sl3Flip_mem_zmod3Piece {R : Type*} [CommRing R] {r : ZMod 3}
    {A : SpecialLinear.sl (Fin 3) R} (hA : A ∈ sl3ZMod3Piece R r) :
    sl3Flip R A ∈ sl3ZMod3Piece R r := by
  intro i j hij
  change -A.val j.rev i.rev = 0
  rw [hA j.rev i.rev (by rwa [sl3Wt3_rev]), neg_zero]

private def zmod6To2 : ZMod 6 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 6) (ZMod 2)
private def zmod6To3 : ZMod 6 →+* ZMod 3 := ZMod.castHom (by decide : 3 ∣ 6) (ZMod 3)

@[simp] private lemma zmod6To2_zero : zmod6To2 0 = 0 := by decide
@[simp] private lemma zmod6To2_one : zmod6To2 1 = 1 := by decide
@[simp] private lemma zmod6To2_two : zmod6To2 2 = 0 := by decide
@[simp] private lemma zmod6To2_three : zmod6To2 3 = 1 := by decide
@[simp] private lemma zmod6To2_four : zmod6To2 4 = 0 := by decide
@[simp] private lemma zmod6To2_five : zmod6To2 5 = 1 := by decide

private def zmod2Sign {R : Type*} [CommRing R] (b : ZMod 2) : R :=
  if b = 0 then 1 else -1

@[simp] private lemma zmod2Sign_zero {R : Type*} [CommRing R] :
    zmod2Sign (R := R) 0 = 1 := rfl

@[simp] private lemma zmod2Sign_one {R : Type*} [CommRing R] :
    zmod2Sign (R := R) 1 = -1 := by
  simp [zmod2Sign]

private lemma zmod2Sign_add {R : Type*} [CommRing R] (b₁ b₂ : ZMod 2) :
    zmod2Sign (R := R) (b₁ + b₂) = zmod2Sign b₁ * zmod2Sign b₂ := by
  rcases zmod_two_cases b₁ with rfl | rfl <;>
    rcases zmod_two_cases b₂ with rfl | rfl <;>
    simp [show (1 : ZMod 2) + 1 = 0 by decide]

private lemma zmod2Sign_sq {R : Type*} [CommRing R] (b : ZMod 2) :
    zmod2Sign (R := R) b * zmod2Sign (R := R) b = 1 := by
  rcases zmod_two_cases b with rfl | rfl <;> simp

/-- The order-$6$ outer-automorphism $\mathrm{ZMod}\,6$-grading on $\mathfrak{sl}_3(R)$ realizing
twisted affine type $A_2^{(2)}$, combining the principal $\mathrm{ZMod}\,3$-grading with the
outer involution $X \mapsto -P X^T P$. -/
def sl3ZMod6Grade (R : Type*) [CommRing R] (m : ZMod 6) :
    Submodule R (SpecialLinear.sl (Fin 3) R) where
  carrier := {A | A ∈ sl3ZMod3Piece R (zmod6To3 m) ∧
    sl3Flip R A = zmod2Sign (R := R) (zmod6To2 m) • A}
  zero_mem' := ⟨(sl3ZMod3Piece R _).zero_mem, by simp⟩
  add_mem' ha hb := ⟨(sl3ZMod3Piece R _).add_mem ha.1 hb.1,
    by rw [map_add, ha.2, hb.2, smul_add]⟩
  smul_mem' c _ ha := ⟨(sl3ZMod3Piece R _).smul_mem c ha.1,
    by rw [map_smul, ha.2, smul_comm]⟩

/-- Membership characterization for `sl3ZMod6Grade`. -/
theorem mem_sl3ZMod6Grade_iff {R : Type*} [CommRing R] {m : ZMod 6}
    {A : SpecialLinear.sl (Fin 3) R} :
    A ∈ sl3ZMod6Grade R m ↔
      (∀ i j : Fin 3, ((j.1 : ZMod 3) - (i.1 : ZMod 3)) ≠ ZMod.castHom (by decide) (ZMod 3) m →
        A.val i j = 0) ∧
      (∀ i j : Fin 3, -A.val j.rev i.rev =
        (if ZMod.castHom (by decide) (ZMod 2) m = 0 then (1 : R) else -1) * A.val i j) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i j ↦ congrFun (congrFun (congrArg Subtype.val h2) i) j⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, Subtype.ext ?_⟩
    ext i j
    exact h2 i j

/-- `sl3ZMod6Grade R` is compatible with the Lie bracket over any commutative ring $R$. -/
instance instGradedBracketSl3ZMod6Grade (R : Type*) [CommRing R] :
    SetLike.GradedBracket (sl3ZMod6Grade R) (sl3ZMod6Grade R) where
  bracket_mem {m n A B} hA hB := by
    refine ⟨?_, ?_⟩
    · simpa only [vadd_eq_add, map_add] using sl3ZMod3Piece_lie_mem hA.1 hB.1
    · rw [vadd_eq_add, map_add, zmod2Sign_add, LieHom.map_lie, hA.2, hB.2, smul_lie, lie_smul,
        smul_smul]

private def sl3Proj3 {R : Type*} [CommRing R] (r : ZMod 3) :
    SpecialLinear.sl (Fin 3) R →ₗ[R] SpecialLinear.sl (Fin 3) R where
  toFun A := ⟨Matrix.of fun i j ↦ if sl3Wt3 i j = r then A.val i j else 0, by
    rw [SpecialLinear.mem_sl_iff]
    rcases zmod_three_cases r with rfl | rfl | rfl
    · have htr := SpecialLinear.mem_sl_iff.mp A.2
      simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_three, sl3Wt3] using htr
    · simp [Matrix.trace, Matrix.diag, sl3Wt3, show (0 : ZMod 3) ≠ 1 by decide]
    · simp [Matrix.trace, Matrix.diag, sl3Wt3, show (0 : ZMod 3) ≠ 2 by decide]⟩
  map_add' A B := Subtype.ext <| by
    ext i j
    simp only [AddMemClass.coe_add, Matrix.of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c A := Subtype.ext <| by
    ext i j
    simp only [RingHom.id_apply, SetLike.val_smul, Matrix.of_apply, Matrix.smul_apply]
    split_ifs <;> simp

private lemma sl3Proj3_mem {R : Type*} [CommRing R] (r : ZMod 3)
    (A : SpecialLinear.sl (Fin 3) R) :
    sl3Proj3 r A ∈ sl3ZMod3Piece R r := fun i j hij ↦ by simp [sl3Proj3, hij]

private lemma sl3Proj3_eq_self {R : Type*} [CommRing R] {r : ZMod 3}
    {A : SpecialLinear.sl (Fin 3) R} (hA : A ∈ sl3ZMod3Piece R r) :
    sl3Proj3 r A = A := by
  apply Subtype.ext; ext i j
  simp only [sl3Proj3, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply]
  split_ifs with h
  · rfl
  · exact (hA i j h).symm

private lemma sl3Proj3_eq_zero_of_ne {R : Type*} [CommRing R] {r s : ZMod 3} (hrs : s ≠ r)
    {A : SpecialLinear.sl (Fin 3) R} (hA : A ∈ sl3ZMod3Piece R r) :
    sl3Proj3 s A = 0 := by
  apply Subtype.ext; ext i j
  simp only [sl3Proj3, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, ZeroMemClass.coe_zero,
    Matrix.zero_apply]
  split_ifs with h
  · exact hA i j (h ▸ hrs)
  · rfl

private noncomputable def sl3Proj6 {F : Type*} [Field F] (m : ZMod 6) :
    SpecialLinear.sl (Fin 3) F →ₗ[F] sl3ZMod6Grade F m where
  toFun A := ⟨(2 : F)⁻¹ • (sl3Proj3 (zmod6To3 m) A +
      zmod2Sign (zmod6To2 m) • sl3Flip F (sl3Proj3 (zmod6To3 m) A)),
    ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ (sl3Proj3_mem _ A)
      (Submodule.smul_mem _ _ (sl3Flip_mem_zmod3Piece (sl3Proj3_mem _ A)))), by
      let B := sl3Proj3 (zmod6To3 m) A
      let s : F := zmod2Sign (zmod6To2 m)
      have hflip : sl3Flip F B = (s * s) • sl3Flip F B := by
        rw [zmod2Sign_sq (zmod6To2 m), one_smul]
      rw [map_smul, map_add, map_smul, sl3Flip_involutive]
      change (2 : F)⁻¹ • (sl3Flip F B + s • B) = s • ((2 : F)⁻¹ • (B + s • sl3Flip F B))
      conv_lhs => rw [hflip]
      module⟩⟩
  map_add' A B := Subtype.ext <| by simp only [Submodule.coe_add, map_add, smul_add]; abel
  map_smul' c A := Subtype.ext <| by
    simp only [SetLike.val_smul, RingHom.id_apply, map_smul]; module

private lemma zmod6_prod_inj {m n : ZMod 6} (h2 : zmod6To2 m = zmod6To2 n)
    (h3 : zmod6To3 m = zmod6To3 n) : m = n := by
  revert h2 h3
  rcases zmod_six_cases m with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases zmod_six_cases n with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Over any field $F$ with $(2 : F) \ne 0$, `sl3ZMod6Grade F` forms an internal direct sum
decomposition of $\mathfrak{sl}_3(F)$. -/
theorem sl3ZMod6Grade_isInternal (F : Type*) [Field F] [NeZero (2 : F)] :
    DirectSum.IsInternal (sl3ZMod6Grade F) := by
  let decompMap : SpecialLinear.sl (Fin 3) F →ₗ[F] ⨁ m : ZMod 6, sl3ZMod6Grade F m :=
    ∑ m : ZMod 6, (DirectSum.lof F (ZMod 6) (fun r ↦ sl3ZMod6Grade F r) m).comp (sl3Proj6 m)
  let dec : DirectSum.Decomposition (sl3ZMod6Grade F) :=
    DirectSum.Decomposition.ofLinearMap (sl3ZMod6Grade F) decompMap
      (LinearMap.ext fun A ↦ by
        have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
        simp only [decompMap, LinearMap.comp_apply, LinearMap.sum_apply, map_sum,
          DirectSum.coeLinearMap_lof, LinearMap.id_apply]
        have hsum : (∑ x : ZMod 6, (sl3Proj6 x A : SpecialLinear.sl (Fin 3) F)) =
            (sl3Proj6 0 A : SpecialLinear.sl (Fin 3) F) + sl3Proj6 3 A +
              (sl3Proj6 4 A + sl3Proj6 1 A) + (sl3Proj6 2 A + sl3Proj6 5 A) := by
          have huniv : (Finset.univ : Finset (ZMod 6)) = {0, 1, 2, 3, 4, 5} := by decide
          rw [huniv]
          simp only [Finset.sum_insert (by decide : (0 : ZMod 6) ∉ ({1, 2, 3, 4, 5} : Finset _)),
            Finset.sum_insert (by decide : (1 : ZMod 6) ∉ ({2, 3, 4, 5} : Finset _)),
            Finset.sum_insert (by decide : (2 : ZMod 6) ∉ ({3, 4, 5} : Finset _)),
            Finset.sum_insert (by decide : (3 : ZMod 6) ∉ ({4, 5} : Finset _)),
            Finset.sum_insert (by decide : (4 : ZMod 6) ∉ ({5} : Finset _)),
            Finset.sum_singleton]
          abel
        rw [hsum]
        have hpair : ∀ (m₁ m₂ : ZMod 6) (r : ZMod 3),
            zmod6To3 m₁ = r → zmod6To3 m₂ = r →
            zmod6To2 m₁ = 0 → zmod6To2 m₂ = 1 →
            (sl3Proj6 m₁ A : SpecialLinear.sl (Fin 3) F) + sl3Proj6 m₂ A = sl3Proj3 r A := by
          intro m₁ m₂ r hr1 hr2 hb1 hb2
          change (2 : F)⁻¹ • (sl3Proj3 (zmod6To3 m₁) A +
              zmod2Sign (zmod6To2 m₁) • sl3Flip F (sl3Proj3 (zmod6To3 m₁) A)) +
            (2 : F)⁻¹ • (sl3Proj3 (zmod6To3 m₂) A +
              zmod2Sign (zmod6To2 m₂) • sl3Flip F (sl3Proj3 (zmod6To3 m₂) A)) = sl3Proj3 r A
          rw [hr1, hr2, hb1, hb2]
          simp only [zmod2Sign_zero, zmod2Sign_one, one_smul, neg_smul]
          calc (2 : F)⁻¹ • (sl3Proj3 r A + sl3Flip F (sl3Proj3 r A)) +
                (2 : F)⁻¹ • (sl3Proj3 r A + -sl3Flip F (sl3Proj3 r A))
              = ((2 : F)⁻¹ * 2) • sl3Proj3 r A := by module
            _ = sl3Proj3 r A := by rw [inv_mul_cancel₀ h2, one_smul]
        rw [hpair 0 3 0 (by decide) (by decide) (by decide) (by decide),
          hpair 4 1 1 (by decide) (by decide) (by decide) (by decide),
          hpair 2 5 2 (by decide) (by decide) (by decide) (by decide)]
        apply Subtype.ext; ext i j
        simp only [AddMemClass.coe_add, sl3Proj3, LinearMap.coe_mk, AddHom.coe_mk,
          Matrix.add_apply, Matrix.of_apply]
        rcases zmod_three_cases (sl3Wt3 i j) with h | h | h <;>
          simp [h, show (0 : ZMod 3) ≠ 1 by decide, show (0 : ZMod 3) ≠ 2 by decide,
            show (1 : ZMod 3) ≠ 0 by decide, show (1 : ZMod 3) ≠ 2 by decide,
            show (2 : ZMod 3) ≠ 0 by decide, show (2 : ZMod 3) ≠ 1 by decide])
      (DirectSum.linearMap_ext F fun m ↦ LinearMap.ext fun A ↦ by
        have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
        simp only [decompMap, LinearMap.comp_apply, DirectSum.coeLinearMap_lof,
          LinearMap.sum_apply, LinearMap.id_apply]
        apply DirectSum.ext
        intro n
        rw [DirectSum.sum_apply, Finset.sum_eq_single n
          (fun k _ hkn ↦ by rw [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne k n _ hkn.symm])
          (fun h ↦ (h (Finset.mem_univ n)).elim)]
        by_cases hnm : n = m
        · subst hnm
          rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.lof_eq_of,
            DirectSum.of_eq_same]
          apply Subtype.ext
          change (2 : F)⁻¹ • (sl3Proj3 (zmod6To3 n) A.1 +
            zmod2Sign (zmod6To2 n) • sl3Flip F (sl3Proj3 (zmod6To3 n) A.1)) = A.1
          rw [sl3Proj3_eq_self A.2.1, A.2.2, smul_smul, zmod2Sign_sq, one_smul, ← two_smul F A.1,
            smul_smul, inv_mul_cancel₀ h2, one_smul]
        · rw [DirectSum.lof_eq_of, DirectSum.of_eq_same, DirectSum.lof_eq_of,
            DirectSum.of_eq_of_ne m n _ hnm]
          apply Subtype.ext
          change (2 : F)⁻¹ • (sl3Proj3 (zmod6To3 n) A.1 +
            zmod2Sign (zmod6To2 n) • sl3Flip F (sl3Proj3 (zmod6To3 n) A.1)) = 0
          by_cases h3eq : zmod6To3 n = zmod6To3 m
          · have h2ne : zmod6To2 n ≠ zmod6To2 m := fun h2eq ↦ hnm (zmod6_prod_inj h2eq h3eq)
            have hsign : zmod2Sign (R := F) (zmod6To2 n) = -zmod2Sign (R := F) (zmod6To2 m) := by
              rcases zmod_two_cases (zmod6To2 n) with h1 | h1 <;>
                rcases zmod_two_cases (zmod6To2 m) with h2' | h2'
              · exact absurd (h1.trans h2'.symm) h2ne
              · simp [h1, h2']
              · simp [h1, h2']
              · exact absurd (h1.trans h2'.symm) h2ne
            rw [h3eq, sl3Proj3_eq_self A.2.1, A.2.2, hsign, smul_smul, neg_mul, zmod2Sign_sq,
              neg_one_smul, add_neg_cancel, smul_zero]
          · rw [sl3Proj3_eq_zero_of_ne h3eq A.2.1, map_zero, smul_zero, add_zero, smul_zero])
  exact @DirectSum.Decomposition.isInternal _ _ _ _ _ _ _ (sl3ZMod6Grade F) dec

/-- Over any field $F$ with $(2 : F) \ne 0$, `sl3ZMod6Grade F` makes $\mathfrak{sl}_3(F)$ a
$\mathrm{ZMod}\,6$-graded Lie algebra. -/
noncomputable instance instGradedLieAlgebraSl3ZMod6Grade (F : Type*) [Field F] [NeZero (2 : F)] :
    GradedLieAlgebra (sl3ZMod6Grade F) where
  bracket_mem := SetLike.GradedBracket.bracket_mem
  toDecomposition := DirectSum.IsInternal.chooseDecomposition (sl3ZMod6Grade F)
    (sl3ZMod6Grade_isInternal F)

private def sl3H0 (R : Type*) [CommRing R] : SpecialLinear.sl (Fin 3) R :=
  SpecialLinear.singleSubSingle 0 2 (1 : R)

private def sl3X1 (R : Type*) [CommRing R] : SpecialLinear.sl (Fin 3) R :=
  SpecialLinear.single 0 1 (by decide) (1 : R) + SpecialLinear.single 1 2 (by decide) (1 : R)

private def sl3Y1 (R : Type*) [CommRing R] : SpecialLinear.sl (Fin 3) R :=
  SpecialLinear.single 2 0 (by decide) (1 : R)

private def sl3Z2 (R : Type*) [CommRing R] : SpecialLinear.sl (Fin 3) R :=
  SpecialLinear.single 1 0 (by decide) (1 : R) - SpecialLinear.single 2 1 (by decide) (1 : R)

private def sl3K3 (R : Type*) [CommRing R] : SpecialLinear.sl (Fin 3) R :=
  SpecialLinear.singleSubSingle 0 1 (1 : R) - SpecialLinear.singleSubSingle 1 2 (1 : R)

private def sl3Z4 (R : Type*) [CommRing R] : SpecialLinear.sl (Fin 3) R :=
  SpecialLinear.single 0 1 (by decide) (1 : R) - SpecialLinear.single 1 2 (by decide) (1 : R)

private def sl3X5 (R : Type*) [CommRing R] : SpecialLinear.sl (Fin 3) R :=
  SpecialLinear.single 1 0 (by decide) (1 : R) + SpecialLinear.single 2 1 (by decide) (1 : R)

private def sl3Y5 (R : Type*) [CommRing R] : SpecialLinear.sl (Fin 3) R :=
  SpecialLinear.single 0 2 (by decide) (1 : R)

private lemma mem_sl3ZMod6Grade_by_entries {R : Type*} [CommRing R] {m : ZMod 6}
    {A : SpecialLinear.sl (Fin 3) R}
    (h1 : ∀ i j : Fin 3, sl3Wt3 i j ≠ zmod6To3 m → A.val i j = 0)
    (h2 : ∀ i j : Fin 3, -A.val j.rev i.rev = zmod2Sign (R := R) (zmod6To2 m) * A.val i j) :
    A ∈ sl3ZMod6Grade R m :=
  ⟨h1, Subtype.ext <| Matrix.ext h2⟩

private lemma sl3H0_mem (R : Type*) [CommRing R] : sl3H0 R ∈ sl3ZMod6Grade R 0 := by
  refine mem_sl3ZMod6Grade_by_entries (fun i j hij ↦ ?_) (fun i j ↦ ?_)
  · fin_cases i <;> fin_cases j <;> first | exact (hij (by decide)).elim | simp [sl3H0]
  · fin_cases i <;> fin_cases j <;> simp [sl3H0, Fin.rev]

private lemma sl3X1_mem (R : Type*) [CommRing R] : sl3X1 R ∈ sl3ZMod6Grade R 1 := by
  refine mem_sl3ZMod6Grade_by_entries (fun i j hij ↦ ?_) (fun i j ↦ ?_)
  · fin_cases i <;> fin_cases j <;> first | exact (hij (by decide)).elim | simp [sl3X1]
  · fin_cases i <;> fin_cases j <;> simp [sl3X1, Fin.rev]

private lemma sl3Y1_mem (R : Type*) [CommRing R] : sl3Y1 R ∈ sl3ZMod6Grade R 1 := by
  refine mem_sl3ZMod6Grade_by_entries (fun i j hij ↦ ?_) (fun i j ↦ ?_)
  · fin_cases i <;> fin_cases j <;> first | exact (hij (by decide)).elim | simp [sl3Y1]
  · fin_cases i <;> fin_cases j <;> simp [sl3Y1, Fin.rev]

private lemma sl3Z2_mem (R : Type*) [CommRing R] : sl3Z2 R ∈ sl3ZMod6Grade R 2 := by
  refine mem_sl3ZMod6Grade_by_entries (fun i j hij ↦ ?_) (fun i j ↦ ?_)
  · fin_cases i <;> fin_cases j <;> first | exact (hij (by decide)).elim | simp [sl3Z2]
  · fin_cases i <;> fin_cases j <;> simp [sl3Z2, Fin.rev]

private lemma sl3K3_mem (R : Type*) [CommRing R] : sl3K3 R ∈ sl3ZMod6Grade R 3 := by
  refine mem_sl3ZMod6Grade_by_entries (fun i j hij ↦ ?_) (fun i j ↦ ?_)
  · fin_cases i <;> fin_cases j <;> first | exact (hij (by decide)).elim | simp [sl3K3]
  · fin_cases i <;> fin_cases j <;> simp [sl3K3, Fin.rev]

private lemma sl3Z4_mem (R : Type*) [CommRing R] : sl3Z4 R ∈ sl3ZMod6Grade R 4 := by
  refine mem_sl3ZMod6Grade_by_entries (fun i j hij ↦ ?_) (fun i j ↦ ?_)
  · fin_cases i <;> fin_cases j <;> first | exact (hij (by decide)).elim | simp [sl3Z4]
  · fin_cases i <;> fin_cases j <;> simp [sl3Z4, Fin.rev]

private lemma sl3X5_mem (R : Type*) [CommRing R] : sl3X5 R ∈ sl3ZMod6Grade R 5 := by
  refine mem_sl3ZMod6Grade_by_entries (fun i j hij ↦ ?_) (fun i j ↦ ?_)
  · fin_cases i <;> fin_cases j <;> first | exact (hij (by decide)).elim | simp [sl3X5]
  · fin_cases i <;> fin_cases j <;> simp [sl3X5, Fin.rev]

private lemma sl3Y5_mem (R : Type*) [CommRing R] : sl3Y5 R ∈ sl3ZMod6Grade R 5 := by
  refine mem_sl3ZMod6Grade_by_entries (fun i j hij ↦ ?_) (fun i j ↦ ?_)
  · fin_cases i <;> fin_cases j <;> first | exact (hij (by decide)).elim | simp [sl3Y5]
  · fin_cases i <;> fin_cases j <;> simp [sl3Y5, Fin.rev]

private lemma eq_zero_of_two_mul_eq_zero {F : Type*} [Field F] [NeZero (2 : F)] {x : F}
    (hx : -x = x) : x = 0 := by
  have h2 : (2 : F) * x = 0 := by linear_combination -hx
  exact (mul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : F))

private lemma sl3ZMod6Grade_zero_eq_span (F : Type*) [Field F] [NeZero (2 : F)] :
    sl3ZMod6Grade F 0 = Submodule.span F {sl3H0 F} := by
  refine le_antisymm (fun A hA ↦ Submodule.mem_span_singleton.mpr ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (sl3H0_mem F)))
  have h11 : A.val 1 1 = 0 := eq_zero_of_two_mul_eq_zero <| by
    simpa [sl3Flip, sl3FlipMat, Fin.rev] using
      congrFun (congrFun (congrArg Subtype.val hA.2) 1) 1
  have h22 : A.val 2 2 = -A.val 0 0 := by
    have htr := SpecialLinear.mem_sl_iff.mp A.property
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h11, add_zero] at htr
    linear_combination htr
  refine ⟨A.val 0 0, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl3H0, h11, h22, hA.1 0 1 (by decide), hA.1 0 2 (by decide), hA.1 1 0 (by decide),
      hA.1 1 2 (by decide), hA.1 2 0 (by decide), hA.1 2 1 (by decide)]

private lemma sl3ZMod6Grade_one_eq_span (R : Type*) [CommRing R] :
    sl3ZMod6Grade R 1 = Submodule.span R {sl3X1 R, sl3Y1 R} := by
  refine le_antisymm (fun A hA ↦ Submodule.mem_span_pair.mpr ?_)
    (Submodule.span_le.mpr fun _ h ↦ h.elim (· ▸ sl3X1_mem R) (· ▸ sl3Y1_mem R))
  have h12 : A.val 1 2 = A.val 0 1 := neg_inj.mp <| by
    simpa [sl3Flip, sl3FlipMat, Fin.rev] using
      congrFun (congrFun (congrArg Subtype.val hA.2) 0) 1
  refine ⟨A.val 0 1, A.val 2 0, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl3X1, sl3Y1, h12, hA.1 0 0 (by decide), hA.1 0 2 (by decide), hA.1 1 0 (by decide),
      hA.1 1 1 (by decide), hA.1 2 1 (by decide), hA.1 2 2 (by decide)]

private lemma sl3ZMod6Grade_two_eq_span (F : Type*) [Field F] [NeZero (2 : F)] :
    sl3ZMod6Grade F 2 = Submodule.span F {sl3Z2 F} := by
  refine le_antisymm (fun A hA ↦ Submodule.mem_span_singleton.mpr ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (sl3Z2_mem F)))
  have h02 : A.val 0 2 = 0 := eq_zero_of_two_mul_eq_zero <| by
    simpa [sl3Flip, sl3FlipMat, Fin.rev] using
      congrFun (congrFun (congrArg Subtype.val hA.2) 0) 2
  have h21 : A.val 2 1 = -A.val 1 0 := by
    have h : -A.val 2 1 = A.val 1 0 := by
      simpa [sl3Flip, sl3FlipMat, Fin.rev] using
        congrFun (congrFun (congrArg Subtype.val hA.2) 1) 0
    linear_combination -h
  refine ⟨A.val 1 0, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl3Z2, h02, h21, hA.1 0 0 (by decide), hA.1 0 1 (by decide), hA.1 1 1 (by decide),
      hA.1 1 2 (by decide), hA.1 2 0 (by decide), hA.1 2 2 (by decide)]

private lemma sl3ZMod6Grade_three_eq_span (R : Type*) [CommRing R] :
    sl3ZMod6Grade R 3 = Submodule.span R {sl3K3 R} := by
  refine le_antisymm (fun A hA ↦ Submodule.mem_span_singleton.mpr ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (sl3K3_mem R)))
  have h22 : A.val 2 2 = A.val 0 0 := neg_inj.mp <| by
    simpa [sl3Flip, sl3FlipMat, Fin.rev] using
      congrFun (congrFun (congrArg Subtype.val hA.2) 0) 0
  have h11 : A.val 1 1 = -(A.val 0 0 + A.val 0 0) := by
    have htr := SpecialLinear.mem_sl_iff.mp A.property
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three, h22] at htr
    linear_combination htr
  refine ⟨A.val 0 0, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl3K3, h11, h22, hA.1 0 1 (by decide), hA.1 0 2 (by decide), hA.1 1 0 (by decide),
      hA.1 1 2 (by decide), hA.1 2 0 (by decide), hA.1 2 1 (by decide)]
  ring

private lemma sl3ZMod6Grade_four_eq_span (F : Type*) [Field F] [NeZero (2 : F)] :
    sl3ZMod6Grade F 4 = Submodule.span F {sl3Z4 F} := by
  refine le_antisymm (fun A hA ↦ Submodule.mem_span_singleton.mpr ?_)
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (sl3Z4_mem F)))
  have h20 : A.val 2 0 = 0 := eq_zero_of_two_mul_eq_zero <| by
    simpa [sl3Flip, sl3FlipMat, Fin.rev] using
      congrFun (congrFun (congrArg Subtype.val hA.2) 2) 0
  have h12 : A.val 1 2 = -A.val 0 1 := by
    have h : -A.val 1 2 = A.val 0 1 := by
      simpa [sl3Flip, sl3FlipMat, Fin.rev] using
        congrFun (congrFun (congrArg Subtype.val hA.2) 0) 1
    linear_combination -h
  refine ⟨A.val 0 1, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl3Z4, h20, h12, hA.1 0 0 (by decide), hA.1 0 2 (by decide), hA.1 1 0 (by decide),
      hA.1 1 1 (by decide), hA.1 2 1 (by decide), hA.1 2 2 (by decide)]

private lemma sl3ZMod6Grade_five_eq_span (R : Type*) [CommRing R] :
    sl3ZMod6Grade R 5 = Submodule.span R {sl3X5 R, sl3Y5 R} := by
  refine le_antisymm (fun A hA ↦ Submodule.mem_span_pair.mpr ?_)
    (Submodule.span_le.mpr fun _ h ↦ h.elim (· ▸ sl3X5_mem R) (· ▸ sl3Y5_mem R))
  have h21 : A.val 2 1 = A.val 1 0 := neg_inj.mp <| by
    simpa [sl3Flip, sl3FlipMat, Fin.rev] using
      congrFun (congrFun (congrArg Subtype.val hA.2) 1) 0
  refine ⟨A.val 1 0, A.val 0 2, Subtype.ext ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl3X5, sl3Y5, h21, hA.1 0 0 (by decide), hA.1 0 1 (by decide), hA.1 1 1 (by decide),
      hA.1 1 2 (by decide), hA.1 2 0 (by decide), hA.1 2 2 (by decide)]

private lemma finrank_sl3ZMod6Grade_of_ne (F : Type*) [Field F] [NeZero (2 : F)]
    {m : ZMod 6} (hm1 : m ≠ 1) (hm5 : m ≠ 5) :
    Module.finrank F (sl3ZMod6Grade F m) = 1 := by
  rcases zmod_six_cases m with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [sl3ZMod6Grade_zero_eq_span]
    refine finrank_span_singleton fun h0 ↦ ?_
    have hent := congrFun (congrFun (congrArg Subtype.val h0) 0) 0
    simp [sl3H0] at hent
  · exact absurd rfl hm1
  · rw [sl3ZMod6Grade_two_eq_span]
    refine finrank_span_singleton fun h0 ↦ ?_
    have hent := congrFun (congrFun (congrArg Subtype.val h0) 1) 0
    simp [sl3Z2] at hent
  · rw [sl3ZMod6Grade_three_eq_span]
    refine finrank_span_singleton fun h0 ↦ ?_
    have hent := congrFun (congrFun (congrArg Subtype.val h0) 0) 0
    simp [sl3K3] at hent
  · rw [sl3ZMod6Grade_four_eq_span]
    refine finrank_span_singleton fun h0 ↦ ?_
    have hent := congrFun (congrFun (congrArg Subtype.val h0) 0) 1
    simp [sl3Z4] at hent
  · exact absurd rfl hm5

private lemma finrank_sl3ZMod6Grade_one (F : Type*) [Field F] :
    Module.finrank F (sl3ZMod6Grade F 1) = 2 := by
  rw [sl3ZMod6Grade_one_eq_span]
  refine finrank_span_pair_of_indep fun a b hab ↦ ⟨?_, ?_⟩
  · have h01 := congrFun (congrFun (congrArg Subtype.val hab) 0) 1
    simpa [sl3X1, sl3Y1] using h01
  · have h20 := congrFun (congrFun (congrArg Subtype.val hab) 2) 0
    simpa [sl3X1, sl3Y1] using h20

private lemma finrank_sl3ZMod6Grade_five (F : Type*) [Field F] :
    Module.finrank F (sl3ZMod6Grade F 5) = 2 := by
  rw [sl3ZMod6Grade_five_eq_span]
  refine finrank_span_pair_of_indep fun a b hab ↦ ⟨?_, ?_⟩
  · have h10 := congrFun (congrFun (congrArg Subtype.val hab) 1) 0
    simpa [sl3X5, sl3Y5] using h10
  · have h02 := congrFun (congrFun (congrArg Subtype.val hab) 0) 2
    simpa [sl3X5, sl3Y5] using h02

private lemma sl3_lie_H0_X1 (R : Type*) [CommRing R] : ⁅sl3H0 R, sl3X1 R⁆ = sl3X1 R := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl3H0, sl3X1]

private lemma sl3_lie_H0_Y1 (R : Type*) [CommRing R] :
    ⁅sl3H0 R, sl3Y1 R⁆ = -((2 : R) • sl3Y1 R) := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl3H0, sl3Y1, two_smul, sub_eq_add_neg]

private lemma sl3_lie_X1_Y1 (R : Type*) [CommRing R] : ⁅sl3X1 R, sl3Y1 R⁆ = sl3Z2 R := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl3X1, sl3Y1, sl3Z2]

private lemma sl3_lie_Z2_X1 (R : Type*) [CommRing R] : ⁅sl3Z2 R, sl3X1 R⁆ = -sl3K3 R := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Z2, sl3X1, sl3K3]

private lemma sl3_lie_Z2_Y1 (R : Type*) [CommRing R] : ⁅sl3Z2 R, sl3Y1 R⁆ = 0 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Z2, sl3Y1]

private lemma sl3_lie_K3_X1 (R : Type*) [CommRing R] :
    ⁅sl3K3 R, sl3X1 R⁆ = (3 : R) • sl3Z4 R := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl3K3, sl3X1, sl3Z4] <;> ring

private lemma sl3_lie_K3_Y1 (R : Type*) [CommRing R] : ⁅sl3K3 R, sl3Y1 R⁆ = 0 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl3K3, sl3Y1]

private lemma sl3_lie_Z4_X1 (R : Type*) [CommRing R] :
    ⁅sl3Z4 R, sl3X1 R⁆ = (2 : R) • sl3Y5 R := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
    simp [sl3Z4, sl3X1, sl3Y5, two_smul]

private lemma sl3_lie_Z4_Y1 (R : Type*) [CommRing R] : ⁅sl3Z4 R, sl3Y1 R⁆ = -sl3X5 R := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Z4, sl3Y1, sl3X5]

private lemma sl3_lie_X5_X1 (R : Type*) [CommRing R] : ⁅sl3X5 R, sl3X1 R⁆ = -sl3H0 R := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl3X5, sl3X1, sl3H0]

private lemma sl3_lie_X5_Y1 (R : Type*) [CommRing R] : ⁅sl3X5 R, sl3Y1 R⁆ = 0 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl3X5, sl3Y1]

private lemma sl3_lie_Y5_X1 (R : Type*) [CommRing R] : ⁅sl3Y5 R, sl3X1 R⁆ = 0 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Y5, sl3X1]

private lemma sl3_lie_Y5_Y1 (R : Type*) [CommRing R] : ⁅sl3Y5 R, sl3Y1 R⁆ = sl3H0 R := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [sl3Y5, sl3Y1, sl3H0]

private lemma exists_lie_eq_of_mem_sl3ZMod6Grade {F : Type*} [Field F] [NeZero (2 : F)]
    (h3 : (3 : F) ≠ 0) (m : ZMod 6) {u : SpecialLinear.sl (Fin 3) F}
    (hu : u ∈ sl3ZMod6Grade F m) (hu0 : u ≠ 0) {w : SpecialLinear.sl (Fin 3) F}
    (hw : w ∈ sl3ZMod6Grade F (m + 1)) :
    ∃ c ∈ sl3ZMod6Grade F 1, ⁅u, c⁆ = w := by
  have h2 : (2 : F) ≠ 0 := NeZero.ne (2 : F)
  have hX1 : sl3X1 F ∈ sl3ZMod6Grade F 1 := sl3X1_mem F
  have hY1 : sl3Y1 F ∈ sl3ZMod6Grade F 1 := sl3Y1_mem F
  rcases zmod_six_cases m with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [sl3ZMod6Grade_zero_eq_span, Submodule.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu
    have ha : a ≠ 0 := fun h0 ↦ hu0 (by rw [h0, zero_smul])
    have h2a : (2 : F) * a ≠ 0 := mul_ne_zero h2 ha
    rw [zero_add, sl3ZMod6Grade_one_eq_span, Submodule.mem_span_pair] at hw
    obtain ⟨c₁, c₂, rfl⟩ := hw
    refine ⟨(a⁻¹ * c₁) • sl3X1 F + (-(2 * a)⁻¹ * c₂) • sl3Y1 F,
      Submodule.add_mem _ (Submodule.smul_mem _ _ hX1) (Submodule.smul_mem _ _ hY1), ?_⟩
    rw [smul_lie, lie_add, lie_smul, lie_smul, sl3_lie_H0_X1, sl3_lie_H0_Y1]
    simp only [smul_add, smul_neg, smul_smul]
    rw [← neg_smul]
    congr 1 <;> congr 1
    · calc a * (a⁻¹ * c₁) = c₁ * (a * a⁻¹) := by ring
        _ = c₁ := by rw [mul_inv_cancel₀ ha, mul_one]
    · calc -(a * (-(2 * a)⁻¹ * c₂ * 2)) = c₂ * ((2 * a) * (2 * a)⁻¹) := by ring
        _ = c₂ := by rw [mul_inv_cancel₀ h2a, mul_one]
  · rw [sl3ZMod6Grade_one_eq_span, Submodule.mem_span_pair] at hu
    obtain ⟨a, b, rfl⟩ := hu
    rw [show (1 : ZMod 6) + 1 = 2 by decide, sl3ZMod6Grade_two_eq_span,
      Submodule.mem_span_singleton] at hw
    obtain ⟨k, rfl⟩ := hw
    have hYX : ⁅sl3Y1 F, sl3X1 F⁆ = -sl3Z2 F := by rw [← lie_skew, sl3_lie_X1_Y1]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb0 ↦ hu0 (by rw [ha, hb0, zero_smul, zero_smul, add_zero])
      refine ⟨(-k * b⁻¹) • sl3X1 F, Submodule.smul_mem _ _ hX1, ?_⟩
      rw [ha, zero_smul, zero_add, smul_lie, lie_smul, hYX, smul_neg, smul_neg, smul_smul,
        ← neg_smul]
      congr 1
      calc -(b * (-k * b⁻¹)) = k * (b * b⁻¹) := by ring
        _ = k := by rw [mul_inv_cancel₀ hb, mul_one]
    · refine ⟨(k * a⁻¹) • sl3Y1 F, Submodule.smul_mem _ _ hY1, ?_⟩
      rw [add_lie, smul_lie, smul_lie, lie_smul, lie_smul, sl3_lie_X1_Y1, lie_self, smul_zero,
        smul_zero, add_zero, smul_smul]
      congr 1
      calc a * (k * a⁻¹) = k * (a * a⁻¹) := by ring
        _ = k := by rw [mul_inv_cancel₀ ha, mul_one]
  · rw [sl3ZMod6Grade_two_eq_span, Submodule.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu
    have ha : a ≠ 0 := fun h0 ↦ hu0 (by rw [h0, zero_smul])
    rw [show (2 : ZMod 6) + 1 = 3 by decide, sl3ZMod6Grade_three_eq_span,
      Submodule.mem_span_singleton] at hw
    obtain ⟨k, rfl⟩ := hw
    refine ⟨(-k * a⁻¹) • sl3X1 F, Submodule.smul_mem _ _ hX1, ?_⟩
    rw [smul_lie, lie_smul, sl3_lie_Z2_X1, smul_neg, smul_neg, smul_smul, ← neg_smul]
    congr 1
    calc -(a * (-k * a⁻¹)) = k * (a * a⁻¹) := by ring
      _ = k := by rw [mul_inv_cancel₀ ha, mul_one]
  · rw [sl3ZMod6Grade_three_eq_span, Submodule.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu
    have ha : a ≠ 0 := fun h0 ↦ hu0 (by rw [h0, zero_smul])
    have h3a : (3 : F) * a ≠ 0 := mul_ne_zero h3 ha
    rw [show (3 : ZMod 6) + 1 = 4 by decide, sl3ZMod6Grade_four_eq_span,
      Submodule.mem_span_singleton] at hw
    obtain ⟨k, rfl⟩ := hw
    refine ⟨((3 * a)⁻¹ * k) • sl3X1 F, Submodule.smul_mem _ _ hX1, ?_⟩
    rw [smul_lie, lie_smul, sl3_lie_K3_X1, smul_smul, smul_smul]
    congr 1
    calc a * ((3 * a)⁻¹ * k) * 3 = k * ((3 * a) * (3 * a)⁻¹) := by ring
      _ = k := by rw [mul_inv_cancel₀ h3a, mul_one]
  · rw [sl3ZMod6Grade_four_eq_span, Submodule.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu
    have ha : a ≠ 0 := fun h0 ↦ hu0 (by rw [h0, zero_smul])
    have h2a : (2 : F) * a ≠ 0 := mul_ne_zero h2 ha
    rw [show (4 : ZMod 6) + 1 = 5 by decide, sl3ZMod6Grade_five_eq_span,
      Submodule.mem_span_pair] at hw
    obtain ⟨c₁, c₂, rfl⟩ := hw
    refine ⟨((2 * a)⁻¹ * c₂) • sl3X1 F + (-a⁻¹ * c₁) • sl3Y1 F,
      Submodule.add_mem _ (Submodule.smul_mem _ _ hX1) (Submodule.smul_mem _ _ hY1), ?_⟩
    rw [smul_lie, lie_add, lie_smul, lie_smul, sl3_lie_Z4_X1, sl3_lie_Z4_Y1]
    simp only [smul_add, smul_neg, smul_smul]
    rw [add_comm, ← neg_smul]
    congr 1 <;> congr 1
    · calc -(a * (-a⁻¹ * c₁)) = c₁ * (a * a⁻¹) := by ring
        _ = c₁ := by rw [mul_inv_cancel₀ ha, mul_one]
    · calc a * ((2 * a)⁻¹ * c₂ * 2) = c₂ * ((2 * a) * (2 * a)⁻¹) := by ring
        _ = c₂ := by rw [mul_inv_cancel₀ h2a, mul_one]
  · rw [sl3ZMod6Grade_five_eq_span, Submodule.mem_span_pair] at hu
    obtain ⟨a, b, rfl⟩ := hu
    rw [show (5 : ZMod 6) + 1 = 0 by decide, sl3ZMod6Grade_zero_eq_span,
      Submodule.mem_span_singleton] at hw
    obtain ⟨k, rfl⟩ := hw
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb0 ↦ hu0 (by rw [ha, hb0, zero_smul, zero_smul, add_zero])
      refine ⟨(k * b⁻¹) • sl3Y1 F, Submodule.smul_mem _ _ hY1, ?_⟩
      rw [ha, zero_smul, zero_add, smul_lie, lie_smul, sl3_lie_Y5_Y1, smul_smul]
      congr 1
      calc b * (k * b⁻¹) = k * (b * b⁻¹) := by ring
        _ = k := by rw [mul_inv_cancel₀ hb, mul_one]
    · refine ⟨(-k * a⁻¹) • sl3X1 F, Submodule.smul_mem _ _ hX1, ?_⟩
      rw [add_lie, smul_lie, smul_lie, lie_smul, lie_smul, sl3_lie_X5_X1, sl3_lie_Y5_X1,
        smul_zero, smul_zero, add_zero, smul_neg, smul_neg, smul_smul, ← neg_smul]
      congr 1
      calc -(a * (-k * a⁻¹)) = k * (a * a⁻¹) := by ring
        _ = k := by rw [mul_inv_cancel₀ ha, mul_one]

end Sl3Grading

/-! ### 2. Twisted $A_2^{(2)} = L(\mathfrak{sl}_3(F), 6)$, diamonds $\pm 1 \pmod 6$, and
characteristic-$3$ sharpness -/

section Sl3Loop

/-- The twisted cyclic loop algebra $L(\mathfrak{sl}_3(F), 6)$ of affine type $A_2^{(2)}$. -/
abbrev Sl3Loop (F : Type*) [Field F] :=
  CyclicLoopAlgebra F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F)

/-- Over any field $F$ with $(2 : F) \ne 0$ and $(3 : F) \ne 0$, `Sl3Loop F` satisfies the
covering property. -/
theorem Sl3Loop.hasCoveringProperty {F : Type*} [Field F] [NeZero (2 : F)]
    (h3 : (3 : F) ≠ 0) :
    HasCoveringProperty F (Sl3Loop F)
      (CyclicLoopAlgebra.grade F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F)) :=
  cyclicLoopHasCoveringProperty (exists_lie_eq_of_mem_sl3ZMod6Grade h3)

private lemma finrank_sl3ZMod6Grade_pos (F : Type*) [Field F] [NeZero (2 : F)] (m : ZMod 6) :
    0 < Module.finrank F (sl3ZMod6Grade F m) := by
  by_cases hm1 : m = 1
  · rw [hm1, finrank_sl3ZMod6Grade_one]; decide
  · by_cases hm5 : m = 5
    · rw [hm5, finrank_sl3ZMod6Grade_five]; decide
    · rw [finrank_sl3ZMod6Grade_of_ne F hm1 hm5]; decide

/-- Over any field $F$ with $(2 : F) \ne 0$ and $(3 : F) \ne 0$, the degree-$1$ component
generates `Sl3Loop F` as a Lie algebra. -/
theorem Sl3Loop.lieSpan_one {F : Type*} [Field F] [NeZero (2 : F)] (h3 : (3 : F) ≠ 0) :
    LieSubalgebra.lieSpan F (Sl3Loop F)
      (CyclicLoopAlgebra.grade F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F) 1 :
        Set (Sl3Loop F)) = ⊤ :=
  cyclicLoopLieSpanOne (Sl3Loop.hasCoveringProperty h3) (finrank_sl3ZMod6Grade_pos F)

/-- Over any field $F$ with $(2 : F) \ne 0$ and $(3 : F) \ne 0$, `Sl3Loop F` is an
infinite-dimensional thin Lie algebra. -/
theorem Sl3Loop.isThinLieAlgebra {F : Type*} [Field F] [NeZero (2 : F)] (h3 : (3 : F) ≠ 0) :
    IsThinLieAlgebra F (Sl3Loop F)
      (CyclicLoopAlgebra.grade F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F)) :=
  cyclicLoopIsThinLieAlgebra (Sl3Loop.hasCoveringProperty h3)
    (finrank_sl3ZMod6Grade_pos F)
    (finrank_sl3ZMod6Grade_one F)
    ⟨5, by decide, by
      rw [show ((5 : ℕ) : ZMod 6) = 5 by decide, finrank_sl3ZMod6Grade_five]⟩

/-- For $m \ge 1$ over any field $F$ with $(2 : F) \ne 0$, the component $L_m$ of `Sl3Loop F` is
a diamond if and only if $m \equiv 1 \pmod 6$ or $m \equiv 5 \pmod 6$. -/
theorem Sl3Loop.isDiamond_iff_mod_six {F : Type*} [Field F] [NeZero (2 : F)] {m : ℕ}
    (hm : 1 ≤ m) :
    IsDiamond F (Sl3Loop F)
        (CyclicLoopAlgebra.grade F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F)) m ↔
      m % 6 = 1 ∨ m % 6 = 5 := by
  rw [isDiamond_iff, CyclicLoopAlgebra.finrank_grade_of_pos (by omega : 0 < m),
    ← ZMod.natCast_mod m 6]
  have hlt : m % 6 < 6 := Nat.mod_lt m (by decide)
  rcases (show m % 6 = 0 ∨ m % 6 = 1 ∨ m % 6 = 2 ∨ m % 6 = 3 ∨ m % 6 = 4 ∨ m % 6 = 5 by omega)
    with h | h | h | h | h | h <;> rw [h]
  · rw [Nat.cast_zero, finrank_sl3ZMod6Grade_of_ne F (by decide) (by decide)]; decide
  · rw [Nat.cast_one, finrank_sl3ZMod6Grade_one]; decide
  · rw [show ((2 : ℕ) : ZMod 6) = 2 by rfl,
      finrank_sl3ZMod6Grade_of_ne F (by decide) (by decide)]; decide
  · rw [show ((3 : ℕ) : ZMod 6) = 3 by rfl,
      finrank_sl3ZMod6Grade_of_ne F (by decide) (by decide)]; decide
  · rw [show ((4 : ℕ) : ZMod 6) = 4 by rfl,
      finrank_sl3ZMod6Grade_of_ne F (by decide) (by decide)]; decide
  · rw [show ((5 : ℕ) : ZMod 6) = 5 by rfl, finrank_sl3ZMod6Grade_five]; decide

/-- Over any field $F$ with $(2 : F) \ne 0$, the second diamond of `Sl3Loop F` occurs at degree
$5$. -/
theorem Sl3Loop.isSecondDiamond (F : Type*) [Field F] [NeZero (2 : F)] :
    IsSecondDiamond F (Sl3Loop F)
      (CyclicLoopAlgebra.grade F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F)) 5 := by
  refine ⟨by decide, ?_, fun j hj1 hj5 ↦ ?_⟩
  · rw [Sl3Loop.isDiamond_iff_mod_six (by decide : 1 ≤ 5)]; decide
  · rw [Sl3Loop.isDiamond_iff_mod_six (by omega : 1 ≤ j)]; omega

/-- The explicit degree-$1$ centralizer generator $t \otimes E_{20} \in C_{L_1}(L_2)$ of
`Sl3Loop F`. -/
noncomputable def Sl3Loop.centralizerGenerator (F : Type*) [Field F] : Sl3Loop F :=
  CyclicLoopAlgebra.modeOne F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F)
    ⟨sl3Y1 F, sl3Y1_mem F⟩

/-- Underlying loop-algebra element of `Sl3Loop.centralizerGenerator F`. -/
@[simp, grind =]
theorem Sl3Loop.val_centralizerGenerator (F : Type*) [Field F] :
    (Sl3Loop.centralizerGenerator F).1 =
      AddMonoidAlgebra.single 1 1 ⊗ₜ[F] SpecialLinear.single 2 0 (by decide) (1 : F) := by
  rfl

/-- Over any field $F$ with $(2 : F) \ne 0$ and $(3 : F) \ne 0$,
`Sl3Loop.centralizerGenerator F` spans $C_{L_1}(L_2)$. -/
theorem Sl3Loop.span_centralizerGenerator_eq_gradedCentralizer {F : Type*} [Field F]
    [NeZero (2 : F)] (h3 : (3 : F) ≠ 0) :
    Submodule.span F {Sl3Loop.centralizerGenerator F} =
      gradedCentralizer F (Sl3Loop F)
        (CyclicLoopAlgebra.grade F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F)) 1 2 := by
  have : IsThinLieAlgebra F (Sl3Loop F)
      (CyclicLoopAlgebra.grade F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F)) :=
    Sl3Loop.isThinLieAlgebra h3
  have hy0 : Sl3Loop.centralizerGenerator F ≠ 0 := by
    rw [Sl3Loop.centralizerGenerator, ne_eq, CyclicLoopAlgebra.modeOne_eq_zero_iff]
    intro h0
    have hent := congrFun (congrFun (congrArg Subtype.val (congrArg Subtype.val h0)) 2) 0
    simp [sl3Y1] at hent
  refine IsThinCoveringLieAlgebra.span_eq_gradedCentralizer_one_two _ hy0
    (mem_gradedCentralizer_iff.mpr ⟨CyclicLoopAlgebra.modeOne_mem_grade_one _, fun v hv ↦ ?_⟩)
  obtain ⟨⟨x, hx⟩, rfl⟩ := CyclicLoopAlgebra.exists_mode_of_mem_grade (by decide : 0 < 2) hv
  rw [show ((2 : ℕ) : ZMod 6) = 2 by rfl, sl3ZMod6Grade_two_eq_span,
    Submodule.mem_span_singleton] at hx
  obtain ⟨c, rfl⟩ := hx
  rw [Sl3Loop.centralizerGenerator, CyclicLoopAlgebra.lie_modeOne_mode,
    CyclicLoopAlgebra.mode_eq_zero_iff]
  apply Subtype.ext
  change ⁅sl3Y1 F, c • sl3Z2 F⁆ = 0
  rw [lie_smul, ← lie_skew, sl3_lie_Z2_Y1, neg_zero, smul_zero]

/-- In `Sl3Loop F` ($(2 : F) \ne 0$, $(3 : F) \ne 0$), if $y$ spans $C_{L_1}(L_2)$, then for
every positive multiple $i$ of $6$ one has $\llbracket \llbracket L_{i-1}, y \rrbracket,
y \rrbracket \ne 0$. -/
theorem Sl3Loop.exists_lie_lie_ne_zero_of_dvd_six {F : Type*} [Field F] [NeZero (2 : F)]
    (h3 : (3 : F) ≠ 0) {y : Sl3Loop F}
    (hspan : Submodule.span F {y} =
      gradedCentralizer F (Sl3Loop F)
        (CyclicLoopAlgebra.grade F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F)) 1 2)
    {i : ℕ} (hi : 1 ≤ i) (hdvd : 6 ∣ i) :
    ∃ w ∈ CyclicLoopAlgebra.grade F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F) (i - 1),
      ⁅⁅w, y⁆, y⁆ ≠ 0 := by
  have : IsThinLieAlgebra F (Sl3Loop F)
      (CyclicLoopAlgebra.grade F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F)) :=
    Sl3Loop.isThinLieAlgebra h3
  have hdim3 : Module.finrank F
      (CyclicLoopAlgebra.grade F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F) 3) = 1 :=
    IsSecondDiamond.finrank_eq_one (Sl3Loop.isSecondDiamond F) (by decide) (by decide)
  obtain ⟨q, rfl⟩ := hdvd
  have hq : 1 ≤ q := by omega
  have hd1 : IsDiamond F (Sl3Loop F)
      (CyclicLoopAlgebra.grade F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F))
      (6 * q - 1) :=
    (Sl3Loop.isDiamond_iff_mod_six (by omega : 1 ≤ 6 * q - 1)).mpr (Or.inr (by omega))
  have hd2 : IsDiamond F (Sl3Loop F)
      (CyclicLoopAlgebra.grade F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F))
      (6 * q - 1 + 2) :=
    (Sl3Loop.isDiamond_iff_mod_six (by omega : 1 ≤ 6 * q - 1 + 2)).mpr (Or.inl (by omega))
  exact IsThinLieAlgebra.exists_lie_lie_ne_zero_of_isDiamond_add_two hdim3 hspan hd1 hd2

/-- Over any field $F$ with $(2 : F) \ne 0$ and $(3 : F) \ne 0$, no nonzero degree-$1$ element of
`Sl3Loop F` has square-zero adjoint action. -/
theorem Sl3Loop.not_isAdSquareZero_grade_one {F : Type*} [Field F] [NeZero (2 : F)]
    (h3 : (3 : F) ≠ 0) {y : Sl3Loop F}
    (hy : y ∈ CyclicLoopAlgebra.grade F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F) 1)
    (hy0 : y ≠ 0) :
    ¬ IsAdSquareZero F (Sl3Loop F) y :=
  CyclicLoopAlgebra.not_isAdSquareZero_grade_one_of_forall
    (fun _ _ hc ↦ SpecialLinear.not_isAdSquareZero_sl (NeZero.ne (2 : F)) (by simpa using h3) hc)
    hy hy0

/-- Over any field $F$ with $(2 : F) \ne 0$ and $(3 : F) \ne 0$, no degree-$1$ element of
`Sl3Loop F` is a sandwich element. -/
theorem Sl3Loop.not_isSandwich_grade_one {F : Type*} [Field F] [NeZero (2 : F)]
    (h3 : (3 : F) ≠ 0) {y : Sl3Loop F}
    (hy : y ∈ CyclicLoopAlgebra.grade F 6 (SpecialLinear.sl (Fin 3) F) (sl3ZMod6Grade F) 1) :
    ¬ IsSandwich F (Sl3Loop F) y :=
  CyclicLoopAlgebra.not_isSandwich_grade_one_of_forall
    (fun c _ ↦ SpecialLinear.not_isSandwich_sl (NeZero.ne (2 : F)) (by simpa using h3) c) hy

/-- Concrete characteristic-$0$ witness on `Sl3Loop ℚ`: infinite-dimensional thin Lie algebra
with second diamond $L_5$, diamonds in degrees $\equiv \pm 1 \pmod 6$, non-vanishing
$\llbracket \llbracket L_5, y \rrbracket, y \rrbracket \ne 0$, and no nonzero degree-$1$ element
with square-zero adjoint action. -/
theorem sl3Loop_rat_witness :
    IsThinLieAlgebra ℚ (Sl3Loop ℚ)
        (CyclicLoopAlgebra.grade ℚ 6 (SpecialLinear.sl (Fin 3) ℚ) (sl3ZMod6Grade ℚ)) ∧
      IsSecondDiamond ℚ (Sl3Loop ℚ)
        (CyclicLoopAlgebra.grade ℚ 6 (SpecialLinear.sl (Fin 3) ℚ) (sl3ZMod6Grade ℚ)) 5 ∧
      (∃ w ∈ CyclicLoopAlgebra.grade ℚ 6 (SpecialLinear.sl (Fin 3) ℚ) (sl3ZMod6Grade ℚ) 5,
        ⁅⁅w, Sl3Loop.centralizerGenerator ℚ⁆, Sl3Loop.centralizerGenerator ℚ⁆ ≠ 0) ∧
      ∀ y ∈ CyclicLoopAlgebra.grade ℚ 6 (SpecialLinear.sl (Fin 3) ℚ) (sl3ZMod6Grade ℚ) 1,
        y ≠ 0 → ¬ IsAdSquareZero ℚ (Sl3Loop ℚ) y :=
  ⟨Sl3Loop.isThinLieAlgebra (by norm_num), Sl3Loop.isSecondDiamond ℚ,
    Sl3Loop.exists_lie_lie_ne_zero_of_dvd_six (by norm_num)
      (Sl3Loop.span_centralizerGenerator_eq_gradedCentralizer (by norm_num))
      (by decide : 1 ≤ 6) (dvd_refl 6),
    fun _ hy hy0 ↦ Sl3Loop.not_isAdSquareZero_grade_one (by norm_num) hy hy0⟩

section ModularWitnesses

local instance instFactPrimeSevenSl3 : Fact (Nat.Prime 7) := ⟨by decide⟩
local instance instNeZeroTwoZModSeven : NeZero (2 : ZMod 7) := ⟨by decide⟩
local instance instNeZeroTwoZModThree : NeZero (2 : ZMod 3) := ⟨by decide⟩

/-- Concrete characteristic-$7$ ($p > 5$) witness on `Sl3Loop (ZMod 7)`: infinite-dimensional
thin Lie algebra with second diamond $L_5$, showing that $\dim L_5 = 1$ in the odd-characteristic
sandwich theorem is sharp for $p > 5$. -/
theorem sl3Loop_zmod_seven_witness :
    IsThinLieAlgebra (ZMod 7) (Sl3Loop (ZMod 7))
        (CyclicLoopAlgebra.grade (ZMod 7) 6 (SpecialLinear.sl (Fin 3) (ZMod 7))
          (sl3ZMod6Grade (ZMod 7))) ∧
      IsSecondDiamond (ZMod 7) (Sl3Loop (ZMod 7))
        (CyclicLoopAlgebra.grade (ZMod 7) 6 (SpecialLinear.sl (Fin 3) (ZMod 7))
          (sl3ZMod6Grade (ZMod 7))) 5 ∧
      (∃ w ∈ CyclicLoopAlgebra.grade (ZMod 7) 6 (SpecialLinear.sl (Fin 3) (ZMod 7))
          (sl3ZMod6Grade (ZMod 7)) 5,
        ⁅⁅w, Sl3Loop.centralizerGenerator (ZMod 7)⁆,
          Sl3Loop.centralizerGenerator (ZMod 7)⁆ ≠ 0) ∧
      ∀ y ∈ CyclicLoopAlgebra.grade (ZMod 7) 6 (SpecialLinear.sl (Fin 3) (ZMod 7))
          (sl3ZMod6Grade (ZMod 7)) 1,
        y ≠ 0 → ¬ IsAdSquareZero (ZMod 7) (Sl3Loop (ZMod 7)) y :=
  ⟨Sl3Loop.isThinLieAlgebra (by decide), Sl3Loop.isSecondDiamond (ZMod 7),
    Sl3Loop.exists_lie_lie_ne_zero_of_dvd_six (by decide)
      (Sl3Loop.span_centralizerGenerator_eq_gradedCentralizer (by decide))
      (by decide : 1 ≤ 6) (dvd_refl 6),
    fun _ hy hy0 ↦ Sl3Loop.not_isAdSquareZero_grade_one (by decide) hy hy0⟩

/-- Characteristic-$3$ sharpness for `Sl3Loop`: over `ZMod 3` (where
$(3 : \mathrm{ZMod}\,3) = 0$), $[L_3, L_1] = 0 \ne L_4$, so `Sl3Loop (ZMod 3)` fails the covering
property and is not a thin Lie algebra. -/
theorem sl3Loop_zmod_three_sharpness :
    ¬ HasCoveringProperty (ZMod 3) (Sl3Loop (ZMod 3))
        (CyclicLoopAlgebra.grade (ZMod 3) 6 (SpecialLinear.sl (Fin 3) (ZMod 3))
          (sl3ZMod6Grade (ZMod 3))) ∧
      ¬ IsThinLieAlgebra (ZMod 3) (Sl3Loop (ZMod 3))
        (CyclicLoopAlgebra.grade (ZMod 3) 6 (SpecialLinear.sl (Fin 3) (ZMod 3))
          (sl3ZMod6Grade (ZMod 3))) := by
  have hnot_cov : ¬ HasCoveringProperty (ZMod 3) (Sl3Loop (ZMod 3))
      (CyclicLoopAlgebra.grade (ZMod 3) 6 (SpecialLinear.sl (Fin 3) (ZMod 3))
        (sl3ZMod6Grade (ZMod 3))) := by
    intro hcov
    let z : Sl3Loop (ZMod 3) :=
      CyclicLoopAlgebra.mode (ZMod 3) 6 _ _ 3 (by decide) ⟨sl3K3 (ZMod 3), sl3K3_mem (ZMod 3)⟩
    have hz_mem : z ∈ CyclicLoopAlgebra.grade (ZMod 3) 6 _ _ 3 :=
      CyclicLoopAlgebra.mode_mem_grade (by decide) _
    have hz_ne : z ≠ 0 := by
      rw [ne_eq, CyclicLoopAlgebra.mode_eq_zero_iff]
      intro h0
      have hent := congrFun (congrFun (congrArg Subtype.val (congrArg Subtype.val h0)) 0) 0
      simp [sl3K3] at hent
    have h4 : bracketRightSubmodule (ZMod 3) (Sl3Loop (ZMod 3)) z
        (CyclicLoopAlgebra.grade (ZMod 3) 6 _ _ 1) =
        CyclicLoopAlgebra.grade (ZMod 3) 6 _ _ 4 :=
      hcov.covering 3 (by decide) z hz_mem hz_ne
    let w4 : Sl3Loop (ZMod 3) :=
      CyclicLoopAlgebra.mode (ZMod 3) 6 _ _ 4 (by decide) ⟨sl3Z4 (ZMod 3), sl3Z4_mem (ZMod 3)⟩
    have hw4 : w4 ∈ CyclicLoopAlgebra.grade (ZMod 3) 6 _ _ 4 :=
      CyclicLoopAlgebra.mode_mem_grade (by decide) _
    rw [← h4, mem_bracketRightSubmodule_left_iff] at hw4
    obtain ⟨u, hu1, hzu⟩ := hw4
    obtain ⟨⟨c, hc⟩, rfl⟩ := CyclicLoopAlgebra.exists_modeOne_of_mem_grade_one hu1
    rw [sl3ZMod6Grade_one_eq_span, Submodule.mem_span_pair] at hc
    obtain ⟨a, b, hcab⟩ := hc
    have hbr0 : ⁅sl3K3 (ZMod 3), c⁆ = 0 := by
      rw [← hcab, lie_add, lie_smul, lie_smul, sl3_lie_K3_X1, sl3_lie_K3_Y1,
        show (3 : ZMod 3) = 0 by decide, zero_smul, smul_zero, smul_zero, add_zero]
    have hzu0 : ⁅z, CyclicLoopAlgebra.modeOne (ZMod 3) 6 _ _ ⟨c, hc⟩⁆ = 0 := by
      rw [CyclicLoopAlgebra.lie_mode_modeOne, CyclicLoopAlgebra.mode_eq_zero_iff]
      exact Subtype.ext hbr0
    rw [hzu0] at hzu
    have hw40 : w4 = 0 := hzu.symm
    rw [CyclicLoopAlgebra.mode_eq_zero_iff] at hw40
    have hent := congrFun (congrFun (congrArg Subtype.val (congrArg Subtype.val hw40)) 0) 1
    simp [sl3Z4] at hent
  exact ⟨hnot_cov, fun hthin ↦ hnot_cov hthin.toHasCoveringProperty⟩

end ModularWitnesses

end Sl3Loop

end Papers.arxiv_2102_12662
