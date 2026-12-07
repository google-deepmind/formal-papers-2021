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
public import Papers.arxiv_2102_12662.ThinLieAlgebra

/-!
# Untwisted Thin Cyclic Loop Algebra $A_1^{(1)} = L(\mathfrak{sl}_2(F), 2)$

Constructs shared thinness criteria and evaluation maps for positive cyclic loop Lie algebras
`CyclicLoopAlgebra F N S 𝒮`, followed by the classical infinite-dimensional thin cyclic loop
algebra $L(\mathfrak{sl}_2(F), 2)$ of untwisted affine type $A_1^{(1)}$ (with second diamond
$L_3$, $\dim L_4 = 1$, and no degree-$1$ sandwich or square-zero adjoint elements when
$(2 : F) \ne 0$), together with the non-homogeneous ideal counterexample
$I = \ker(\mathrm{eval}_{t=1})$ in the uncompleted polynomial loop algebra, adapted from the
Abstract and Section 3 of Sandro Mattarei, *A sandwich in thin Lie algebras*
(`arXiv:2102.12662v2`, `Sandwiches.tex`).

## Main declarations

- **General cyclic-loop thinness and evaluation**: `cyclicLoopHasCoveringProperty`,
  `cyclicLoopLieSpanOne`, `cyclicLoopIsThinLieAlgebra`, `cyclicLoopEvalOne`, and
  `cyclicLoopEvalOne_mode`.
- **Untwisted $A_1^{(1)} = L(\mathfrak{sl}_2(F), 2)$**: `Sl2Loop`,
  `finrank_sl2ZMod2Grade_zero_of_field`, `finrank_sl2ZMod2Grade_one_of_field`,
  `Sl2Loop.hasCoveringProperty`, `Sl2Loop.lieSpan_one`, `Sl2Loop.isThinLieAlgebra`,
  `Sl2Loop.isSecondDiamond`, `Sl2Loop.finrank_grade_four`,
  `Sl2Loop.not_isAdSquareZero_grade_one`, `Sl2Loop.not_isSandwich_grade_one`,
  `Sl2Loop.exists_lieIdeal_not_lowerCentralSeries_le`, `sl2Loop_rat_witness`, and
  `exists_lieIdeal_not_lowerCentralSeries_le_sl2Loop_rat`.

## Source correspondence

- Abstract (`Sandwiches.tex`, line 110):
  `Sl2Loop.exists_lieIdeal_not_lowerCentralSeries_le`,
  `exists_lieIdeal_not_lowerCentralSeries_le_sl2Loop_rat`.
- Section 3 (`Sandwiches.tex`, lines 483–494):
  `Sl2Loop`, `Sl2Loop.isThinLieAlgebra`, `Sl2Loop.isSecondDiamond`,
  `Sl2Loop.finrank_grade_four`, `Sl2Loop.not_isAdSquareZero_grade_one`,
  `Sl2Loop.not_isSandwich_grade_one`, `sl2Loop_rat_witness`.
-/

public section

open scoped DirectSum TensorProduct

namespace Papers.arxiv_2102_12662

open LieAlgebra

/-! ### 1. General cyclic-loop covering, generation, and evaluation helpers -/

section CyclicLoopHelpers

/-- Sufficient condition on a $\mathrm{ZMod}\,N$-graded Lie algebra $S$ for the positive cyclic
loop algebra `CyclicLoopAlgebra F N S 𝒮` to satisfy `HasCoveringProperty`. -/
theorem cyclicLoopHasCoveringProperty {F : Type*} [Field F] {N : ℕ} {S : Type*}
    [LieRing S] [LieAlgebra F S] {𝒮 : ZMod N → Submodule F S} [SetLike.GradedBracket 𝒮 𝒮]
    (hcov : ∀ (r : ZMod N) {u : S}, u ∈ 𝒮 r → u ≠ 0 →
      ∀ {w : S}, w ∈ 𝒮 (r + 1) → ∃ c ∈ 𝒮 1, ⁅u, c⁆ = w) :
    HasCoveringProperty F (CyclicLoopAlgebra F N S 𝒮) (CyclicLoopAlgebra.grade F N S 𝒮) where
  covering i hi z hz hz0 := by
    refine le_antisymm (fun y hy ↦ by
      obtain ⟨u', hu', rfl⟩ := mem_bracketRightSubmodule_left_iff.mp hy
      obtain ⟨x, rfl⟩ := CyclicLoopAlgebra.exists_modeOne_of_mem_grade_one hu'
      obtain ⟨u₀, rfl⟩ := CyclicLoopAlgebra.exists_mode_of_mem_grade hi hz
      rw [CyclicLoopAlgebra.lie_mode_modeOne]
      exact CyclicLoopAlgebra.mode_mem_grade (Nat.succ_pos i) _)
      fun v hv ↦ ?_
    obtain ⟨u, hu_eq⟩ := CyclicLoopAlgebra.exists_mode_of_mem_grade hi hz
    obtain ⟨w, hw_eq⟩ := CyclicLoopAlgebra.exists_mode_of_mem_grade (Nat.succ_pos i) hv
    have hu0 : u.1 ≠ 0 := fun h0 ↦
      hz0 (by rw [hu_eq, show u = 0 from Subtype.ext h0, map_zero])
    have hw' : w.1 ∈ 𝒮 ((i : ZMod N) + 1) := by simpa only [Nat.cast_succ] using w.2
    obtain ⟨c, hc, huc⟩ := hcov (i : ZMod N) u.2 hu0 hw'
    rw [mem_bracketRightSubmodule_left_iff]
    refine ⟨CyclicLoopAlgebra.modeOne F N S 𝒮 ⟨c, hc⟩,
      CyclicLoopAlgebra.modeOne_mem_grade_one _, ?_⟩
    rw [hu_eq, hw_eq, CyclicLoopAlgebra.lie_mode_modeOne]
    exact congrArg (CyclicLoopAlgebra.mode F N S 𝒮 (i + 1) (Nat.succ_pos i)) (Subtype.ext huc)

/-- If `CyclicLoopAlgebra F N S 𝒮` satisfies the covering property and every graded piece of $S$
has positive dimension, then the degree-$1$ component generates `CyclicLoopAlgebra F N S 𝒮`. -/
theorem cyclicLoopLieSpanOne {F : Type*} [Field F] {N : ℕ} {S : Type*}
    [LieRing S] [LieAlgebra F S] {𝒮 : ZMod N → Submodule F S} [GradedLieAlgebra 𝒮]
    (hcov : HasCoveringProperty F (CyclicLoopAlgebra F N S 𝒮) (CyclicLoopAlgebra.grade F N S 𝒮))
    (hpos : ∀ r : ZMod N, 0 < Module.finrank F (𝒮 r)) :
    LieSubalgebra.lieSpan F (CyclicLoopAlgebra F N S 𝒮)
      (CyclicLoopAlgebra.grade F N S 𝒮 1 : Set (CyclicLoopAlgebra F N S 𝒮)) = ⊤ := by
  let g := CyclicLoopAlgebra.grade F N S 𝒮
  let K : LieSubalgebra F (CyclicLoopAlgebra F N S 𝒮) :=
    LieSubalgebra.lieSpan F (CyclicLoopAlgebra F N S 𝒮) (g 1 : Set (CyclicLoopAlgebra F N S 𝒮))
  have hgrade_ne_bot : ∀ k : ℕ, 1 ≤ k → g k ≠ ⊥ := by
    intro k hk hbot
    have hdim := congrArg (fun U : Submodule F (CyclicLoopAlgebra F N S 𝒮) ↦
      Module.finrank F U) hbot
    rw [CyclicLoopAlgebra.finrank_grade_of_pos hk, finrank_bot] at hdim
    exact (hpos (k : ZMod N)).ne' hdim
  have hgrade_le : ∀ k : ℕ, g k ≤ K.toSubmodule := by
    intro k
    induction k with
    | zero => rw [show g 0 = ⊥ from CyclicLoopAlgebra.grade_zero]; exact bot_le
    | succ k ih =>
      rcases k with _ | k
      · exact fun _ hx ↦ LieSubalgebra.subset_lieSpan hx
      · obtain ⟨z, hz, hz0⟩ :=
          Submodule.exists_mem_ne_zero_of_ne_bot (hgrade_ne_bot (k + 1) (by omega))
        have hcovk := hcov.covering (k + 1) (by omega) z hz hz0
        intro v hv
        dsimp only [g] at hv
        rw [← hcovk, mem_bracketRightSubmodule_iff] at hv
        obtain ⟨w, hw1, rfl⟩ := hv
        exact K.lie_mem (LieSubalgebra.subset_lieSpan hw1) (ih hz)
  suffices ∀ x : CyclicLoopAlgebra F N S 𝒮, x ∈ K from eq_top_iff.mpr fun x _ ↦ this x
  intro x
  induction x using DirectSum.Decomposition.inductionOn g with
  | zero => exact K.zero_mem
  | @homogeneous k m => exact hgrade_le k m.2
  | add a b ha hb => exact K.add_mem ha hb

/-- Criterion for `CyclicLoopAlgebra F N S 𝒮` to be an infinite-dimensional thin Lie algebra from
its covering property, positive piece dimensions, $\dim \mathcal{S}_1 = 2$, and a higher
diamond. -/
theorem cyclicLoopIsThinLieAlgebra {F : Type*} [Field F] {N : ℕ} [NeZero N] {S : Type*}
    [LieRing S] [LieAlgebra F S] {𝒮 : ZMod N → Submodule F S} [GradedLieAlgebra 𝒮]
    (hcov : HasCoveringProperty F (CyclicLoopAlgebra F N S 𝒮) (CyclicLoopAlgebra.grade F N S 𝒮))
    (hpos : ∀ r : ZMod N, 0 < Module.finrank F (𝒮 r))
    (h1 : Module.finrank F (𝒮 1) = 2)
    (hdiam : ∃ k : ℕ, 1 < k ∧ Module.finrank F (𝒮 (k : ZMod N)) = 2) :
    IsThinLieAlgebra F (CyclicLoopAlgebra F N S 𝒮) (CyclicLoopAlgebra.grade F N S 𝒮) where
  zero_eq_bot := CyclicLoopAlgebra.grade_zero
  covering := hcov.covering
  finrank_one := by rw [CyclicLoopAlgebra.finrank_grade_of_pos Nat.one_pos, Nat.cast_one, h1]
  lieSpan_one := cyclicLoopLieSpanOne hcov hpos
  infinite_dimensional := by
    refine CyclicLoopAlgebra.not_finiteDimensional ⟨1, Submodule.nontrivial_iff_ne_bot.mpr ?_⟩
    intro hbot
    have hdim := congrArg (fun U : Submodule F S ↦ Module.finrank F U) hbot
    rw [h1, finrank_bot] at hdim
    omega
  exists_diamond := by
    obtain ⟨k, hk1, hk2⟩ := hdiam
    exact ⟨k, hk1, by rw [CyclicLoopAlgebra.finrank_grade_of_pos (by omega), hk2]⟩

private lemma loopAlgebra_eq_sum_single_local (R S : Type*) [CommRing R] [LieRing S]
    [LieAlgebra R S] (u : loopAlgebra R ℕ S) :
    u = ∑ k ∈ (LoopAlgebra.toFinsupp R ℕ S u).support,
      AddMonoidAlgebra.single k (1 : R) ⊗ₜ[R] (LoopAlgebra.toFinsupp R ℕ S u k) := by
  have hsum : ∑ k ∈ (LoopAlgebra.toFinsupp R ℕ S u).support,
      Finsupp.single k (LoopAlgebra.toFinsupp R ℕ S u k) = LoopAlgebra.toFinsupp R ℕ S u :=
    Finsupp.sum_single (LoopAlgebra.toFinsupp R ℕ S u)
  apply (LoopAlgebra.toFinsupp R ℕ S).injective
  rw [map_sum]
  simpa only [LoopAlgebra.toFinsupp_single_tmul] using hsum.symm

/-- Evaluation Lie algebra homomorphism $t \mapsto 1$ from `CyclicLoopAlgebra R N S 𝒮` to `S`,
sending $\sum_{k \ge 1} t^k \otimes x_k \mapsto \sum_{k \ge 1} x_k$. -/
noncomputable def cyclicLoopEvalOne (R : Type*) (N : ℕ) (S : Type*) [CommRing R] [LieRing S]
    [LieAlgebra R S] (𝒮 : ZMod N → Submodule R S) [SetLike.GradedBracket 𝒮 𝒮] :
    CyclicLoopAlgebra R N S 𝒮 →ₗ⁅R⁆ S :=
  let φ : loopAlgebra R ℕ S →ₗ[R] S :=
    (Finsupp.lsum R (fun _ : ℕ ↦ LinearMap.id)).comp (LoopAlgebra.toFinsupp R ℕ S).toLinearMap
  have htmul : ∀ (k : ℕ) (x : S), φ (AddMonoidAlgebra.single k (1 : R) ⊗ₜ[R] x) = x :=
    fun k x ↦ by simp [φ]
  { toLinearMap := φ.comp (cyclicLoopSubalgebra R N S 𝒮).subtype
    map_lie' := fun {u v} ↦ by
      change φ ⁅u.1, v.1⁆ = ⁅φ u.1, φ v.1⁆
      conv_lhs => rw [loopAlgebra_eq_sum_single_local R S u.1,
        loopAlgebra_eq_sum_single_local R S v.1, sum_lie_sum]
      conv_rhs => rw [loopAlgebra_eq_sum_single_local R S u.1,
        loopAlgebra_eq_sum_single_local R S v.1]
      simp only [map_sum, sum_lie_sum, ExtendScalars.bracket_tmul,
        AddMonoidAlgebra.single_mul_single, one_mul, htmul] }

/-- Evaluation of `cyclicLoopEvalOne` on a homogeneous mode `t^k ⊗ x` yields `x`. -/
@[simp, grind =]
theorem cyclicLoopEvalOne_mode {R : Type*} {N : ℕ} {S : Type*} [CommRing R] [LieRing S]
    [LieAlgebra R S] {𝒮 : ZMod N → Submodule R S} [SetLike.GradedBracket 𝒮 𝒮]
    {k : ℕ} (hk : 0 < k) (x : 𝒮 (k : ZMod N)) :
    cyclicLoopEvalOne R N S 𝒮 (CyclicLoopAlgebra.mode R N S 𝒮 k hk x) = x.1 := by
  change (Finsupp.lsum R (fun _ : ℕ ↦ LinearMap.id))
    (LoopAlgebra.toFinsupp R ℕ S (CyclicLoopAlgebra.mode R N S 𝒮 k hk x).1) = x.1
  rw [CyclicLoopAlgebra.val_mode, LoopAlgebra.toFinsupp_single_tmul, Finsupp.lsum_single,
    LinearMap.id_apply]

private lemma zmod_two_cases (r : ZMod 2) : r = 0 ∨ r = 1 := by revert r; decide

end CyclicLoopHelpers

/-! ### 2. Untwisted $A_1^{(1)} = L(\mathfrak{sl}_2(F), 2)$ and non-homogeneous ideal witness -/

section Sl2Loop

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Over any field $F$, the degree-$0$ piece of `SpecialLinear.sl2ZMod2Grade F` has dimension
$1$. -/
theorem finrank_sl2ZMod2Grade_zero_of_field (F : Type*) [Field F] :
    Module.finrank F (SpecialLinear.sl2ZMod2Grade F 0) = 1 := by
  rw [SpecialLinear.sl2ZMod2Grade_zero]
  refine finrank_span_singleton fun h0 ↦ ?_
  have hent := congrFun (congrFun (congrArg Subtype.val h0) 0) 0
  simp at hent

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

/-- Over any field $F$, the degree-$1$ piece of `SpecialLinear.sl2ZMod2Grade F` has dimension
$2$. -/
theorem finrank_sl2ZMod2Grade_one_of_field (F : Type*) [Field F] :
    Module.finrank F (SpecialLinear.sl2ZMod2Grade F 1) = 2 := by
  rw [SpecialLinear.sl2ZMod2Grade_one]
  refine finrank_span_pair_of_indep fun a b hab ↦ ⟨?_, ?_⟩
  · have h01 := congrFun (congrFun (congrArg Subtype.val hab) 0) 1
    simpa using h01
  · have h10 := congrFun (congrFun (congrArg Subtype.val hab) 1) 0
    simpa using h10

private lemma lie_sl2_H_E (R : Type*) [CommRing R] :
    ⁅SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : R),
      SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : R)⁆ =
      (2 : R) • SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : R) := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [two_smul]

private lemma lie_sl2_H_F (R : Type*) [CommRing R] :
    ⁅SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : R),
      SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : R)⁆ =
      -((2 : R) • SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : R)) := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [two_smul, sub_eq_add_neg]

private lemma exists_lie_eq_of_mem_sl2ZMod2Grade {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (r : ZMod 2) {u : SpecialLinear.sl (Fin 2) F} (hu : u ∈ SpecialLinear.sl2ZMod2Grade F r)
    (hu0 : u ≠ 0) {w : SpecialLinear.sl (Fin 2) F}
    (hw : w ∈ SpecialLinear.sl2ZMod2Grade F (r + 1)) :
    ∃ c ∈ SpecialLinear.sl2ZMod2Grade F 1, ⁅u, c⁆ = w := by
  let H := SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : F)
  let E := SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : F)
  let Fm := SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : F)
  have hE_mem : E ∈ SpecialLinear.sl2ZMod2Grade F 1 := by
    rw [SpecialLinear.sl2ZMod2Grade_one]; exact Submodule.subset_span (Or.inl rfl)
  have hF_mem : Fm ∈ SpecialLinear.sl2ZMod2Grade F 1 := by
    rw [SpecialLinear.sl2ZMod2Grade_one]; exact Submodule.subset_span (Or.inr rfl)
  rcases zmod_two_cases r with rfl | rfl
  · rw [SpecialLinear.sl2ZMod2Grade_zero, Submodule.mem_span_singleton] at hu
    obtain ⟨a, rfl⟩ := hu
    have ha : a ≠ 0 := fun ha0 ↦ hu0 (by rw [ha0, zero_smul])
    have h2a : (2 : F) * a ≠ 0 := mul_ne_zero h2 ha
    rw [zero_add, SpecialLinear.sl2ZMod2Grade_one, Submodule.mem_span_pair] at hw
    obtain ⟨c₁, c₂, rfl⟩ := hw
    refine ⟨((2 * a)⁻¹ * c₁) • E + (-(2 * a)⁻¹ * c₂) • Fm,
      Submodule.add_mem _ (Submodule.smul_mem _ _ hE_mem) (Submodule.smul_mem _ _ hF_mem), ?_⟩
    change ⁅a • H, ((2 * a)⁻¹ * c₁) • E + (-(2 * a)⁻¹ * c₂) • Fm⁆ = c₁ • E + c₂ • Fm
    rw [smul_lie, lie_add, lie_smul, lie_smul, lie_sl2_H_E, lie_sl2_H_F]
    simp only [smul_add, smul_neg, smul_smul]
    rw [← neg_smul]
    congr 1 <;> congr 1
    · calc a * ((2 * a)⁻¹ * c₁ * 2) = c₁ * ((2 * a) * (2 * a)⁻¹) := by ring
        _ = c₁ := by rw [mul_inv_cancel₀ h2a, mul_one]
    · calc -(a * (-(2 * a)⁻¹ * c₂ * 2)) = c₂ * ((2 * a) * (2 * a)⁻¹) := by ring
        _ = c₂ := by rw [mul_inv_cancel₀ h2a, mul_one]
  · rw [SpecialLinear.sl2ZMod2Grade_one, Submodule.mem_span_pair] at hu
    obtain ⟨a, b, rfl⟩ := hu
    have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
    rw [h11, SpecialLinear.sl2ZMod2Grade_zero, Submodule.mem_span_singleton] at hw
    obtain ⟨k, rfl⟩ := hw
    have hEF : ⁅E, Fm⁆ = H := SpecialLinear.lie_single_single_swap zero_ne_one
    have hFE : ⁅Fm, E⁆ = -H := by rw [← lie_skew, hEF]
    by_cases ha : a = 0
    · have hb : b ≠ 0 := fun hb0 ↦ hu0 (by rw [ha, hb0, zero_smul, zero_smul, add_zero])
      refine ⟨(-k * b⁻¹) • E, Submodule.smul_mem _ _ hE_mem, ?_⟩
      change ⁅a • E + b • Fm, (-k * b⁻¹) • E⁆ = k • H
      rw [ha, zero_smul, zero_add, smul_lie, lie_smul, hFE, smul_neg, smul_neg, smul_smul,
        ← neg_smul]
      congr 1
      calc -(b * (-k * b⁻¹)) = k * (b * b⁻¹) := by ring
        _ = k := by rw [mul_inv_cancel₀ hb, mul_one]
    · refine ⟨(k * a⁻¹) • Fm, Submodule.smul_mem _ _ hF_mem, ?_⟩
      change ⁅a • E + b • Fm, (k * a⁻¹) • Fm⁆ = k • H
      rw [add_lie, smul_lie, smul_lie, lie_smul, lie_smul, hEF, lie_self, smul_zero, smul_zero,
        add_zero, smul_smul]
      congr 1
      calc a * (k * a⁻¹) = k * (a * a⁻¹) := by ring
        _ = k := by rw [mul_inv_cancel₀ ha, mul_one]

/-- The untwisted cyclic loop algebra $L(\mathfrak{sl}_2(F), 2)$ of affine type $A_1^{(1)}$. -/
abbrev Sl2Loop (F : Type*) [Field F] :=
  CyclicLoopAlgebra F 2 (SpecialLinear.sl (Fin 2) F) (SpecialLinear.sl2ZMod2Grade F)

/-- Over any field $F$ with $(2 : F) \ne 0$, `Sl2Loop F` satisfies the covering property. -/
theorem Sl2Loop.hasCoveringProperty {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    HasCoveringProperty F (Sl2Loop F)
      (CyclicLoopAlgebra.grade F 2 (SpecialLinear.sl (Fin 2) F)
        (SpecialLinear.sl2ZMod2Grade F)) :=
  cyclicLoopHasCoveringProperty (exists_lie_eq_of_mem_sl2ZMod2Grade h2)

private lemma finrank_sl2ZMod2Grade_pos (F : Type*) [Field F] (r : ZMod 2) :
    0 < Module.finrank F (SpecialLinear.sl2ZMod2Grade F r) := by
  rcases zmod_two_cases r with rfl | rfl
  · rw [finrank_sl2ZMod2Grade_zero_of_field]; decide
  · rw [finrank_sl2ZMod2Grade_one_of_field]; decide

/-- Over any field $F$ with $(2 : F) \ne 0$, the degree-$1$ component generates `Sl2Loop F`. -/
theorem Sl2Loop.lieSpan_one {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    LieSubalgebra.lieSpan F (Sl2Loop F)
      (CyclicLoopAlgebra.grade F 2 (SpecialLinear.sl (Fin 2) F)
        (SpecialLinear.sl2ZMod2Grade F) 1 : Set (Sl2Loop F)) = ⊤ :=
  cyclicLoopLieSpanOne (Sl2Loop.hasCoveringProperty h2) (finrank_sl2ZMod2Grade_pos F)

/-- Over any field $F$ with $(2 : F) \ne 0$, `Sl2Loop F` is an infinite-dimensional thin Lie
algebra. -/
theorem Sl2Loop.isThinLieAlgebra {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    IsThinLieAlgebra F (Sl2Loop F)
      (CyclicLoopAlgebra.grade F 2 (SpecialLinear.sl (Fin 2) F)
        (SpecialLinear.sl2ZMod2Grade F)) :=
  cyclicLoopIsThinLieAlgebra (Sl2Loop.hasCoveringProperty h2)
    (finrank_sl2ZMod2Grade_pos F)
    (finrank_sl2ZMod2Grade_one_of_field F)
    ⟨3, by decide, by
      rw [show ((3 : ℕ) : ZMod 2) = 1 by decide, finrank_sl2ZMod2Grade_one_of_field]⟩

/-- The second diamond of `Sl2Loop F` occurs at degree $3$. -/
theorem Sl2Loop.isSecondDiamond (F : Type*) [Field F] :
    IsSecondDiamond F (Sl2Loop F)
      (CyclicLoopAlgebra.grade F 2 (SpecialLinear.sl (Fin 2) F)
        (SpecialLinear.sl2ZMod2Grade F)) 3 := by
  refine ⟨by decide, ?_, fun j hj1 hj3 ↦ ?_⟩
  · rw [isDiamond_iff, CyclicLoopAlgebra.finrank_grade_of_pos (by decide : 0 < 3),
      show ((3 : ℕ) : ZMod 2) = 1 by decide, finrank_sl2ZMod2Grade_one_of_field]
  · obtain rfl : j = 2 := by omega
    rw [isDiamond_iff, CyclicLoopAlgebra.finrank_grade_of_pos (by decide : 0 < 2),
      show ((2 : ℕ) : ZMod 2) = 0 by decide, finrank_sl2ZMod2Grade_zero_of_field]
    decide

/-- In `Sl2Loop F`, $\dim L_4 = 1$. -/
theorem Sl2Loop.finrank_grade_four (F : Type*) [Field F] :
    Module.finrank F
      (CyclicLoopAlgebra.grade F 2 (SpecialLinear.sl (Fin 2) F)
        (SpecialLinear.sl2ZMod2Grade F) 4) = 1 := by
  rw [CyclicLoopAlgebra.finrank_grade_of_pos (by decide : 0 < 4),
    show ((4 : ℕ) : ZMod 2) = 0 by decide, finrank_sl2ZMod2Grade_zero_of_field]

/-- Over any field $F$ with $(2 : F) \ne 0$, no nonzero degree-$1$ element of `Sl2Loop F` has
square-zero adjoint action. -/
theorem Sl2Loop.not_isAdSquareZero_grade_one {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {y : Sl2Loop F}
    (hy : y ∈ CyclicLoopAlgebra.grade F 2 (SpecialLinear.sl (Fin 2) F)
      (SpecialLinear.sl2ZMod2Grade F) 1)
    (hy0 : y ≠ 0) :
    ¬ IsAdSquareZero F (Sl2Loop F) y :=
  CyclicLoopAlgebra.not_isAdSquareZero_grade_one_of_forall
    (fun _ _ hc ↦ SpecialLinear.not_isAdSquareZero_sl h2 (by simpa using h2) hc) hy hy0

/-- Over any field $F$ with $(2 : F) \ne 0$, no degree-$1$ element of `Sl2Loop F` is a sandwich
element. -/
theorem Sl2Loop.not_isSandwich_grade_one {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    {y : Sl2Loop F}
    (hy : y ∈ CyclicLoopAlgebra.grade F 2 (SpecialLinear.sl (Fin 2) F)
      (SpecialLinear.sl2ZMod2Grade F) 1) :
    ¬ IsSandwich F (Sl2Loop F) y :=
  CyclicLoopAlgebra.not_isSandwich_grade_one_of_forall
    (fun c _ ↦ SpecialLinear.not_isSandwich_sl h2 (by simpa using h2) c) hy

/-- Concrete characteristic-$0$ witness on `Sl2Loop ℚ`: infinite-dimensional thin Lie algebra
with second diamond $L_3$, $\dim L_4 = 1$, and no nonzero degree-$1$ element with square-zero
adjoint action. -/
theorem sl2Loop_rat_witness :
    IsThinLieAlgebra ℚ (Sl2Loop ℚ)
        (CyclicLoopAlgebra.grade ℚ 2 (SpecialLinear.sl (Fin 2) ℚ)
          (SpecialLinear.sl2ZMod2Grade ℚ)) ∧
      IsSecondDiamond ℚ (Sl2Loop ℚ)
        (CyclicLoopAlgebra.grade ℚ 2 (SpecialLinear.sl (Fin 2) ℚ)
          (SpecialLinear.sl2ZMod2Grade ℚ)) 3 ∧
      Module.finrank ℚ
        (CyclicLoopAlgebra.grade ℚ 2 (SpecialLinear.sl (Fin 2) ℚ)
          (SpecialLinear.sl2ZMod2Grade ℚ) 4) = 1 ∧
      ∀ y ∈ CyclicLoopAlgebra.grade ℚ 2 (SpecialLinear.sl (Fin 2) ℚ)
          (SpecialLinear.sl2ZMod2Grade ℚ) 1,
        y ≠ 0 → ¬ IsAdSquareZero ℚ (Sl2Loop ℚ) y :=
  ⟨Sl2Loop.isThinLieAlgebra (by norm_num), Sl2Loop.isSecondDiamond ℚ,
    Sl2Loop.finrank_grade_four ℚ, fun _ hy hy0 ↦
      Sl2Loop.not_isAdSquareZero_grade_one (by norm_num) hy hy0⟩

private noncomputable def sl2LcsMode {F : Type*} [Field F] : ℕ → Sl2Loop F := fun k ↦
  if hk : k % 2 = 0 then
    CyclicLoopAlgebra.mode F 2 (SpecialLinear.sl (Fin 2) F) (SpecialLinear.sl2ZMod2Grade F)
      (k + 1) (Nat.succ_pos k)
      ⟨SpecialLinear.single 0 1 zero_ne_one (1 : F), by
        have hcast : ((k + 1 : ℕ) : ZMod 2) = 1 := by
          rw [← ZMod.natCast_mod (k + 1) 2, show (k + 1) % 2 = 1 by omega, Nat.cast_one]
        rw [hcast, SpecialLinear.sl2ZMod2Grade_one]
        exact Submodule.subset_span (Or.inl rfl)⟩
  else
    CyclicLoopAlgebra.mode F 2 (SpecialLinear.sl (Fin 2) F) (SpecialLinear.sl2ZMod2Grade F)
      (k + 1) (Nat.succ_pos k)
      ⟨SpecialLinear.singleSubSingle 0 1 (1 : F), by
        have hcast : ((k + 1 : ℕ) : ZMod 2) = 0 := by
          rw [← ZMod.natCast_mod (k + 1) 2, show (k + 1) % 2 = 0 by omega, Nat.cast_zero]
        rw [hcast, SpecialLinear.sl2ZMod2Grade_zero]
        exact Submodule.subset_span rfl⟩

private lemma sl2LcsMode_mem_lowerCentralSeries {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (k : ℕ) :
    sl2LcsMode (F := F) k ∈ LieModule.lowerCentralSeries F (Sl2Loop F) (Sl2Loop F) k := by
  induction k with
  | zero =>
    rw [LieModule.lowerCentralSeries_zero]
    exact LieSubmodule.mem_top _
  | succ k ih =>
    rw [LieModule.lowerCentralSeries_succ]
    by_cases hk : k % 2 = 0
    · have hk1 : ¬ (k + 1) % 2 = 0 := by omega
      let xF : Sl2Loop F :=
        CyclicLoopAlgebra.mode F 2 (SpecialLinear.sl (Fin 2) F) (SpecialLinear.sl2ZMod2Grade F)
          1 Nat.one_pos
          ⟨-SpecialLinear.single 1 0 one_ne_zero (1 : F), by
            rw [Nat.cast_one, SpecialLinear.sl2ZMod2Grade_one]
            exact Submodule.neg_mem _ (Submodule.subset_span (Or.inr rfl))⟩
      have heq : ⁅xF, sl2LcsMode (F := F) k⁆ = sl2LcsMode (F := F) (k + 1) := by
        simp only [sl2LcsMode, hk, hk1, ↓reduceDIte, xF, CyclicLoopAlgebra.lie_mode_mode]
        have hbr : ⁅-SpecialLinear.single (1 : Fin 2) 0 one_ne_zero (1 : F),
            SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : F)⁆ =
            SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : F) := by
          rw [neg_lie, ← lie_skew, SpecialLinear.lie_single_single_swap zero_ne_one, neg_neg]
        apply Subtype.ext
        rw [CyclicLoopAlgebra.val_mode, CyclicLoopAlgebra.val_mode]
        dsimp only
        rw [show 1 + (k + 1) = k + 1 + 1 by omega, hbr]
      rw [← heq]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top xF) ih
    · have hk1 : (k + 1) % 2 = 0 := by omega
      let xE : Sl2Loop F :=
        CyclicLoopAlgebra.mode F 2 (SpecialLinear.sl (Fin 2) F) (SpecialLinear.sl2ZMod2Grade F)
          1 Nat.one_pos
          ⟨(-(2 : F)⁻¹) • SpecialLinear.single 0 1 zero_ne_one (1 : F), by
            rw [Nat.cast_one, SpecialLinear.sl2ZMod2Grade_one]
            exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl))⟩
      have heq : ⁅xE, sl2LcsMode (F := F) k⁆ = sl2LcsMode (F := F) (k + 1) := by
        simp only [sl2LcsMode, hk, hk1, ↓reduceDIte, xE, CyclicLoopAlgebra.lie_mode_mode]
        have hbr : ⁅(-(2 : F)⁻¹) • SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : F),
            SpecialLinear.singleSubSingle (0 : Fin 2) 1 (1 : F)⁆ =
            SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : F) := by
          rw [smul_lie, ← lie_skew, lie_sl2_H_E, smul_neg, smul_smul, ← neg_smul]
          have hinv : -(-(2 : F)⁻¹ * 2) = 1 := by
            rw [neg_mul, neg_neg, inv_mul_cancel₀ h2]
          rw [hinv, one_smul]
        apply Subtype.ext
        rw [CyclicLoopAlgebra.val_mode, CyclicLoopAlgebra.val_mode]
        dsimp only
        rw [show 1 + (k + 1) = k + 1 + 1 by omega, hbr]
      rw [← heq]
      exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top xE) ih

private lemma evalOne_sl2LcsMode_ne_zero {F : Type*} [Field F] (k : ℕ) :
    cyclicLoopEvalOne F 2 (SpecialLinear.sl (Fin 2) F) (SpecialLinear.sl2ZMod2Grade F)
      (sl2LcsMode (F := F) k) ≠ 0 := by
  dsimp only [sl2LcsMode]
  split_ifs
  · rw [cyclicLoopEvalOne_mode]
    intro h0
    have hent := congrFun (congrFun (congrArg Subtype.val h0) 0) 1
    simp at hent
  · rw [cyclicLoopEvalOne_mode]
    intro h0
    have hent := congrFun (congrFun (congrArg Subtype.val h0) 0) 0
    simp at hent

/-- In the uncompleted polynomial loop algebra `Sl2Loop F` ($(2 : F) \ne 0$), there exists a
nonzero (non-homogeneous) Lie ideal $I = \ker(\mathrm{eval}_{t=1})$ that contains no term of the
lower central series of `Sl2Loop F`, showing that the lower-central-series sandwiching property
holds only for homogeneous ideals (or in the degree completion). -/
theorem Sl2Loop.exists_lieIdeal_not_lowerCentralSeries_le {F : Type*} [Field F]
    (h2 : (2 : F) ≠ 0) :
    ∃ I : LieIdeal F (Sl2Loop F), I ≠ ⊥ ∧
      ∀ k : ℕ, ¬ (LieModule.lowerCentralSeries F (Sl2Loop F) (Sl2Loop F) k ≤ I) := by
  let ev := cyclicLoopEvalOne F 2 (SpecialLinear.sl (Fin 2) F) (SpecialLinear.sl2ZMod2Grade F)
  let I : LieIdeal F (Sl2Loop F) := ev.ker
  refine ⟨I, ?_, fun k hle ↦ ?_⟩
  · intro hbot
    let E := SpecialLinear.single (0 : Fin 2) 1 zero_ne_one (1 : F)
    have hE1 : E ∈ SpecialLinear.sl2ZMod2Grade F ((1 : ℕ) : ZMod 2) := by
      rw [Nat.cast_one, SpecialLinear.sl2ZMod2Grade_one]
      exact Submodule.subset_span (Or.inl rfl)
    have hE3 : E ∈ SpecialLinear.sl2ZMod2Grade F ((3 : ℕ) : ZMod 2) := by
      rw [show ((3 : ℕ) : ZMod 2) = 1 by decide, SpecialLinear.sl2ZMod2Grade_one]
      exact Submodule.subset_span (Or.inl rfl)
    let u : Sl2Loop F :=
      CyclicLoopAlgebra.mode F 2 _ _ 3 (by decide) ⟨E, hE3⟩ -
        CyclicLoopAlgebra.mode F 2 _ _ 1 Nat.one_pos ⟨E, hE1⟩
    have hu_mem : u ∈ I := by
      rw [LieHom.mem_ker, map_sub]
      simp only [ev, cyclicLoopEvalOne_mode, sub_self]
    rw [hbot, LieSubmodule.mem_bot] at hu_mem
    have hcoeff := congrArg (fun w : Sl2Loop F ↦ CyclicLoopAlgebra.toFinsupp w 3) hu_mem
    simp only [u, map_sub, Finsupp.sub_apply, map_zero, Finsupp.zero_apply,
      CyclicLoopAlgebra.toFinsupp_apply, CyclicLoopAlgebra.toFinsupp_mode_same,
      CyclicLoopAlgebra.toFinsupp_mode_of_ne Nat.one_pos (by decide : (3 : ℕ) ≠ 1),
      sub_zero] at hcoeff
    have hent := congrFun (congrFun (congrArg Subtype.val hcoeff) 0) 1
    simp [E] at hent
  · have hmem : sl2LcsMode (F := F) k ∈ I := hle (sl2LcsMode_mem_lowerCentralSeries h2 k)
    exact evalOne_sl2LcsMode_ne_zero k (LieHom.mem_ker.mp hmem)

/-- Concrete characteristic-$0$ specialization of
`Sl2Loop.exists_lieIdeal_not_lowerCentralSeries_le` on `Sl2Loop ℚ`. -/
theorem exists_lieIdeal_not_lowerCentralSeries_le_sl2Loop_rat :
    ∃ I : LieIdeal ℚ (Sl2Loop ℚ), I ≠ ⊥ ∧
      ∀ k : ℕ, ¬ (LieModule.lowerCentralSeries ℚ (Sl2Loop ℚ) (Sl2Loop ℚ) k ≤ I) :=
  Sl2Loop.exists_lieIdeal_not_lowerCentralSeries_le (by norm_num)

end Sl2Loop

end Papers.arxiv_2102_12662
