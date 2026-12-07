module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On fractional
   semidiscrete Dirac operators of L\'evy-Leblond type", arXiv:2105.00355,
   https://arxiv.org/abs/2105.00355, DOI: https://doi.org/10.1002/mana.202100234. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00355.LatticeSpaces

/-!
# Tempered Lattice Distributions and Ruzhansky--Turunen Duality

Polynomially bounded lattice sequences, right-Clifford-anti-linear continuous functionals
$\mathcal{S}'(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ on the discrete Schwartz
space $\mathcal{S}(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$, the Ruzhansky--Turunen
Exercise 3.1.7 duality isomorphism $\Phi \mapsto \langle \Phi, \Psi \rangle_h$, and the canonical
$\ell_2 \hookrightarrow \mathcal{S}'$ embedding from Section 2.2 of Nelson Faustino,
*On fractional semidiscrete Dirac operators of Lévy-Leblond type* (`arXiv:2105.00355v2`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_00355.IsTemperedGrowthLattice`, `TemperedGrowthLattice`: polynomially
  bounded sequences on $h\mathbb{Z}^n$.
* `Papers.arxiv_2105_00355.TemperedDistLattice`: continuous Clifford-anti-linear functionals
  $\mathcal{S}'(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$.
* `Papers.arxiv_2105_00355.temperedDistEquiv`: Ruzhansky--Turunen Exercise 3.1.7 linear
  isomorphism via `lpInner`.
* `Papers.arxiv_2105_00355.l2ToTemperedGrowthLattice`: canonical injective embedding of
  $\ell_2(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ into tempered distributions.

## Source correspondence

* Section 2.2 (`LevyLeblond_Preprint.tex:340-348`): `IsTemperedGrowthLattice`,
  `TemperedGrowthLattice`, `TemperedDistLattice`, `temperedDistEquiv`,
  `l2ToTemperedGrowthLattice`.

## Formalization Notes

None.
-/

public section
open scoped ComplexConjugate Topology ENNReal NNReal
namespace Papers.arxiv_2105_00355

open MeasureTheory Filter

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev ClN (n : ℕ) := ClComplex n n
private abbrev Lat (n : ℕ) (h : ℝ) := latticeSubgroup n h

/-- Polynomial tempered-growth predicate on the scaled lattice $h\mathbb{Z}^n$. -/
def IsTemperedGrowthLattice {n : ℕ} {h : ℝ} {E : Type*} [SeminormedAddCommGroup E]
    (Ψ : latticeSubgroup n h → E) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ BddAbove (Set.range fun x : latticeSubgroup n h ↦
    (1 + ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ (-M) * ‖Ψ x‖)

@[simp, grind =] theorem isTemperedGrowthLattice_iff {n : ℕ} {h : ℝ} {E : Type*}
    [SeminormedAddCommGroup E] {Ψ : latticeSubgroup n h → E} :
    IsTemperedGrowthLattice Ψ ↔ ∃ M : ℝ, 0 ≤ M ∧
      BddAbove (Set.range fun x : latticeSubgroup n h ↦
        (1 + ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ (-M) * ‖Ψ x‖) := by rfl

/-- Natural-number weight characterization of `IsTemperedGrowthLattice`. -/
theorem isTemperedGrowthLattice_iff_nat {n : ℕ} {h : ℝ} {E : Type*} [SeminormedAddCommGroup E]
    {Ψ : latticeSubgroup n h → E} :
    IsTemperedGrowthLattice Ψ ↔ ∃ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x : latticeSubgroup n h, ‖Ψ x‖ ≤ C * (1 + ‖(x : EuclideanSpace ℝ (Fin n))‖ ^ 2) ^ k := by
  refine ⟨fun ⟨M, _, C, hC⟩ ↦ ?_, fun ⟨k, C, _, hC⟩ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_ge M; refine ⟨k, max C 0, le_max_right _ _, fun x ↦ ?_⟩
    have hx : (1 + ‖(x : Rn n)‖ ^ 2) ^ (-M) * ‖Ψ x‖ ≤ max C 0 :=
      (hC ⟨x, rfl⟩).trans (le_max_left C 0)
    have hb : 1 ≤ 1 + ‖(x : Rn n)‖ ^ 2 := by nlinarith [sq_nonneg ‖(x : Rn n)‖]
    rw [Real.rpow_neg (by positivity), inv_mul_eq_div, div_le_iff₀ (by positivity)] at hx
    exact hx.trans (mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_exponent_le hb hk).trans_eq (Real.rpow_natCast _ k))
      (le_max_right C 0))
  · refine ⟨k, Nat.cast_nonneg k, C, ?_⟩; rintro _ ⟨x, rfl⟩
    change (1 + ‖(x : Rn n)‖ ^ 2) ^ (-(k : ℝ)) * ‖Ψ x‖ ≤ C
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast, inv_mul_eq_div,
      div_le_iff₀ (by positivity)]
    exact hC x

/-- Space of polynomially bounded lattice sequences on $h\mathbb{Z}^n$. -/
@[ext] structure TemperedGrowthLattice (n : ℕ) (h : ℝ) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℂ E] where
  /-- Underlying lattice function. -/
  toFun : latticeSubgroup n h → E
  /-- Polynomial growth bound at infinity. -/
  tempered_growth' : IsTemperedGrowthLattice toFun

namespace TemperedGrowthLattice
variable {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

instance instFunLike : FunLike (TemperedGrowthLattice n h E) (latticeSubgroup n h) E where
  coe := toFun; coe_injective := by rintro ⟨⟩ ⟨⟩ hfg; congr

instance instZero : Zero (TemperedGrowthLattice n h E) :=
  ⟨⟨0, isTemperedGrowthLattice_iff_nat.mpr ⟨0, 0, le_rfl, fun _ ↦ by simp⟩⟩⟩

instance instAdd : Add (TemperedGrowthLattice n h E) := ⟨fun Ψ₁ Ψ₂ ↦ ⟨Ψ₁.toFun + Ψ₂.toFun,
  isTemperedGrowthLattice_iff_nat.mpr <| by
    obtain ⟨k₁, C₁, h10, h1⟩ := isTemperedGrowthLattice_iff_nat.mp Ψ₁.2
    obtain ⟨k₂, C₂, h20, h2⟩ := isTemperedGrowthLattice_iff_nat.mp Ψ₂.2
    refine ⟨max k₁ k₂, C₁ + C₂, add_nonneg h10 h20, fun x ↦ ?_⟩
    have hb : 1 ≤ 1 + ‖(x : Rn n)‖ ^ 2 := by nlinarith [sq_nonneg ‖(x : Rn n)‖]
    have ha := (h1 x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (le_max_left _ k₂)) h10)
    have hc := (h2 x).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (le_max_right k₁ _)) h20)
    calc ‖Ψ₁.toFun x + Ψ₂.toFun x‖
        ≤ ‖Ψ₁.toFun x‖ + ‖Ψ₂.toFun x‖ := norm_add_le _ _
      _ ≤ C₁ * (1 + ‖(x : Rn n)‖ ^ 2) ^ max k₁ k₂ +
            C₂ * (1 + ‖(x : Rn n)‖ ^ 2) ^ max k₁ k₂ := add_le_add ha hc
      _ = (C₁ + C₂) * (1 + ‖(x : Rn n)‖ ^ 2) ^ max k₁ k₂ := by ring⟩⟩

instance instSMulComplex : SMul ℂ (TemperedGrowthLattice n h E) := ⟨fun z Ψ ↦ ⟨z • Ψ.toFun,
  isTemperedGrowthLattice_iff_nat.mpr <| by
    obtain ⟨k, C, hC0, hC⟩ := isTemperedGrowthLattice_iff_nat.mp Ψ.2
    refine ⟨k, ‖z‖ * C, mul_nonneg (norm_nonneg z) hC0, fun x ↦ ?_⟩
    rw [Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg z)⟩⟩

instance instNeg : Neg (TemperedGrowthLattice n h E) := ⟨fun Ψ ↦ ⟨-Ψ.toFun,
  isTemperedGrowthLattice_iff_nat.mpr <| by
    obtain ⟨k, C, hC0, hC⟩ := isTemperedGrowthLattice_iff_nat.mp Ψ.2
    exact ⟨k, C, hC0, fun x ↦ by simpa [Pi.neg_apply] using hC x⟩⟩⟩

instance instSub : Sub (TemperedGrowthLattice n h E) :=
  ⟨fun Ψ₁ Ψ₂ ↦ ⟨Ψ₁.toFun - Ψ₂.toFun, by
    rw [sub_eq_add_neg]; exact (Ψ₁ + -Ψ₂).2⟩⟩

instance instSMulNat : SMul ℕ (TemperedGrowthLattice n h E) :=
  ⟨fun m Ψ ↦ ⟨m • Ψ.toFun, by
    have h1 : m • Ψ.toFun = (m : ℂ) • Ψ.toFun := funext fun x ↦ (Nat.cast_smul_eq_nsmul ℂ m _).symm
    rw [h1]; exact ((m : ℂ) • Ψ).2⟩⟩

instance instSMulInt : SMul ℤ (TemperedGrowthLattice n h E) :=
  ⟨fun m Ψ ↦ ⟨m • Ψ.toFun, by
    have h1 : m • Ψ.toFun = (m : ℂ) • Ψ.toFun := funext fun x ↦ (Int.cast_smul_eq_zsmul ℂ m _).symm
    rw [h1]; exact ((m : ℂ) • Ψ).2⟩⟩

instance instSMulReal : SMul ℝ (TemperedGrowthLattice n h E) :=
  ⟨fun r Ψ ↦ ⟨(r : ℂ) • Ψ.toFun, ((r : ℂ) • Ψ).2⟩⟩

@[simp, grind =] theorem coe_zero : ⇑(0 : TemperedGrowthLattice n h E) = 0 := by rfl
@[simp, grind =] theorem coe_add (Ψ₁ Ψ₂ : TemperedGrowthLattice n h E) :
    ⇑(Ψ₁ + Ψ₂) = ⇑Ψ₁ + ⇑Ψ₂ := by rfl
@[simp, grind =] theorem coe_neg (Ψ : TemperedGrowthLattice n h E) : ⇑(-Ψ) = -⇑Ψ := by rfl
@[simp, grind =] theorem coe_sub (Ψ₁ Ψ₂ : TemperedGrowthLattice n h E) :
    ⇑(Ψ₁ - Ψ₂) = ⇑Ψ₁ - ⇑Ψ₂ := by rfl
@[simp, grind =] theorem coe_smul (z : ℂ) (Ψ : TemperedGrowthLattice n h E) :
    ⇑(z • Ψ) = z • ⇑Ψ := by rfl

instance instAddCommGroup : AddCommGroup (TemperedGrowthLattice n h E) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

instance instModuleComplex : Module ℂ (TemperedGrowthLattice n h E) :=
  DFunLike.coe_injective.module ℂ
    (AddMonoidHom.mk' (fun Ψ : TemperedGrowthLattice n h E ↦ ⇑Ψ) coe_add) coe_smul

noncomputable instance instModuleReal : Module ℝ (TemperedGrowthLattice n h E) :=
  Module.compHom (TemperedGrowthLattice n h E) (algebraMap ℝ ℂ)
end TemperedGrowthLattice

/-- Space $\mathcal{S}'(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ of continuous
Clifford-anti-linear functionals on $\mathcal{S}(h\mathbb{Z}^n;
\mathbb{C} \otimes \mathcal{C}\ell_{n,n})$. -/
@[ext] structure TemperedDistLattice (n : ℕ) (h : ℝ) where
  /-- Action on a discrete Schwartz test function. -/
  toFun : SchwartzLattice n h (ClComplex n n) → ClComplex n n
  /-- Additivity in the test function. -/
  map_add' : ∀ Φ₁ Φ₂, toFun (Φ₁ + Φ₂) = toFun Φ₁ + toFun Φ₂
  /-- Right Clifford sesquilinearity $T(\Phi b) = b^\dagger T(\Phi)$. -/
  map_mul_right' : ∀ (Φ : SchwartzLattice n h (ClComplex n n)) (b : ClComplex n n),
    toFun (schwartzMulRight Φ b) = dagConj b * toFun Φ
  /-- Continuity for the `WithSeminorms` topology on `SchwartzLattice`. -/
  continuous' : Continuous toFun

namespace TemperedDistLattice
variable {n : ℕ} {h : ℝ}

instance instFunLike : FunLike (TemperedDistLattice n h)
    (SchwartzLattice n h (ClComplex n n)) (ClComplex n n) where
  coe := toFun; coe_injective := by rintro ⟨⟩ ⟨⟩ hfg; congr

@[simp] theorem map_add (T : TemperedDistLattice n h)
    (Φ₁ Φ₂ : SchwartzLattice n h (ClComplex n n)) : T (Φ₁ + Φ₂) = T Φ₁ + T Φ₂ := T.map_add' Φ₁ Φ₂

@[simp] theorem map_zero (T : TemperedDistLattice n h) : T 0 = 0 := by
  have h0 : T 0 + 0 = T 0 + T 0 := by
    rw [add_zero]; exact (by rw [zero_add] : T (0 + 0) = T 0).symm.trans (T.map_add 0 0)
  exact (add_left_cancel h0).symm

@[simp] theorem map_mul_right (T : TemperedDistLattice n h)
    (Φ : SchwartzLattice n h (ClComplex n n)) (b : ClComplex n n) :
    T (schwartzMulRight Φ b) = dagConj b * T Φ := T.map_mul_right' Φ b

@[simp] theorem map_smul_conj (T : TemperedDistLattice n h)
    (z : ℂ) (Φ : SchwartzLattice n h (ClComplex n n)) :
    T (z • Φ) = starRingEnd ℂ z • T Φ := by
  have heq : z • Φ = schwartzMulRight Φ (algebraMap ℂ (ClN n) z) := DFunLike.ext _ _ fun x ↦ by
    rw [SchwartzLattice.coe_smul, Pi.smul_apply, schwartzMulRight_apply,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
  rw [heq, T.map_mul_right, dagConj_algebraMap, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul]

/-- Continuity of `T : TemperedDistLattice n h` on `SchwartzLattice`. -/
theorem continuous (T : TemperedDistLattice n h) : Continuous T := T.continuous'

noncomputable instance instZero : Zero (TemperedDistLattice n h) :=
  ⟨⟨0, fun _ _ ↦ by simp, fun _ _ ↦ by simp, continuous_const⟩⟩

noncomputable instance instAdd : Add (TemperedDistLattice n h) :=
  ⟨fun T₁ T₂ ↦ ⟨⇑T₁ + ⇑T₂, fun _ _ ↦ by simp only [Pi.add_apply, map_add]; abel,
    fun _ _ ↦ by simp only [Pi.add_apply, map_mul_right, mul_add],
    T₁.continuous.add T₂.continuous⟩⟩

noncomputable instance instNeg : Neg (TemperedDistLattice n h) :=
  ⟨fun T ↦ ⟨-⇑T, fun _ _ ↦ by simp only [Pi.neg_apply, map_add]; abel,
    fun _ _ ↦ by simp only [Pi.neg_apply, map_mul_right, mul_neg], T.continuous.neg⟩⟩

noncomputable instance instSub : Sub (TemperedDistLattice n h) :=
  ⟨fun T₁ T₂ ↦ ⟨⇑T₁ - ⇑T₂, fun _ _ ↦ by simp only [Pi.sub_apply, map_add]; abel,
    fun _ _ ↦ by simp only [Pi.sub_apply, map_mul_right, mul_sub],
    T₁.continuous.sub T₂.continuous⟩⟩

noncomputable instance instSMulComplex : SMul ℂ (TemperedDistLattice n h) :=
  ⟨fun z T ↦ ⟨z • ⇑T, fun _ _ ↦ by simp only [Pi.smul_apply, map_add, smul_add],
    fun _ _ ↦ by simp only [Pi.smul_apply, map_mul_right, mul_smul_comm],
    T.continuous.const_smul z⟩⟩

noncomputable instance instSMulNat : SMul ℕ (TemperedDistLattice n h) :=
  ⟨fun m T ↦ ⟨m • ⇑T, fun _ _ ↦ by simp only [Pi.smul_apply, map_add, nsmul_add],
    fun Φ b ↦ by
      simp only [Pi.smul_apply, map_mul_right, ← Nat.cast_smul_eq_nsmul ℂ, mul_smul_comm],
    by
      have h1 : m • ⇑T = (m : ℂ) • ⇑T := funext fun _ ↦ (Nat.cast_smul_eq_nsmul ℂ m _).symm
      rw [h1]; exact T.continuous.const_smul (m : ℂ)⟩⟩

noncomputable instance instSMulInt : SMul ℤ (TemperedDistLattice n h) :=
  ⟨fun m T ↦ ⟨m • ⇑T, fun _ _ ↦ by simp only [Pi.smul_apply, map_add, zsmul_add],
    fun Φ b ↦ by
      simp only [Pi.smul_apply, map_mul_right, ← Int.cast_smul_eq_zsmul ℂ, mul_smul_comm],
    by
      have h1 : m • ⇑T = (m : ℂ) • ⇑T := funext fun _ ↦ (Int.cast_smul_eq_zsmul ℂ m _).symm
      rw [h1]; exact T.continuous.const_smul (m : ℂ)⟩⟩

@[simp] theorem coe_zero : ⇑(0 : TemperedDistLattice n h) = 0 := by rfl
@[simp] theorem coe_add (T₁ T₂ : TemperedDistLattice n h) : ⇑(T₁ + T₂) = ⇑T₁ + ⇑T₂ := by rfl
@[simp] theorem coe_neg (T : TemperedDistLattice n h) : ⇑(-T) = -⇑T := by rfl
@[simp] theorem coe_sub (T₁ T₂ : TemperedDistLattice n h) : ⇑(T₁ - T₂) = ⇑T₁ - ⇑T₂ := by rfl
@[simp] theorem coe_smul (z : ℂ) (T : TemperedDistLattice n h) : ⇑(z • T) = z • ⇑T := by rfl
@[simp, grind =] theorem zero_apply (Φ : SchwartzLattice n h (ClComplex n n)) :
    (0 : TemperedDistLattice n h) Φ = 0 := by rfl
@[simp, grind =] theorem add_apply (T₁ T₂ : TemperedDistLattice n h)
    (Φ : SchwartzLattice n h (ClComplex n n)) : (T₁ + T₂) Φ = T₁ Φ + T₂ Φ := by rfl
@[simp, grind =] theorem neg_apply (T : TemperedDistLattice n h)
    (Φ : SchwartzLattice n h (ClComplex n n)) : (-T) Φ = -T Φ := by rfl
@[simp, grind =] theorem sub_apply (T₁ T₂ : TemperedDistLattice n h)
    (Φ : SchwartzLattice n h (ClComplex n n)) : (T₁ - T₂) Φ = T₁ Φ - T₂ Φ := by rfl
@[simp, grind =] theorem smul_apply (z : ℂ) (T : TemperedDistLattice n h)
    (Φ : SchwartzLattice n h (ClComplex n n)) : (z • T) Φ = z • T Φ := by rfl

noncomputable instance instAddCommGroup : AddCommGroup (TemperedDistLattice n h) :=
  DFunLike.coe_injective.addCommGroup _ coe_zero coe_add coe_neg coe_sub
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

noncomputable instance instModuleComplex : Module ℂ (TemperedDistLattice n h) :=
  DFunLike.coe_injective.module ℂ
    (AddMonoidHom.mk' (fun T : TemperedDistLattice n h ↦ ⇑T) coe_add) coe_smul
end TemperedDistLattice

/-- Summability of `‖dagConj (Φ x) * Ψ x‖` for $\Phi \in \mathcal{S}$ and
$\Psi \in \mathcal{S}'$ ($h > 0$). -/
theorem summable_norm_dagConj_mul_schwartz_tempered {n : ℕ} {h : ℝ} (hh : 0 < h)
    (Φ : SchwartzLattice n h (ClComplex n n)) (Ψ : TemperedGrowthLattice n h (ClComplex n n)) :
    Summable (fun x : latticeSubgroup n h ↦ ‖dagConj (Φ x) * Ψ x‖) := by
  obtain ⟨k, C, _, hC⟩ := isTemperedGrowthLattice_iff_nat.mp Ψ.2
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    ((Φ.2.summable_weight_mul_norm hh k).mul_left (Real.sqrt (2 ^ (n + n)) * C))
  calc ‖dagConj (Φ x) * Ψ x‖
      ≤ Real.sqrt (2 ^ (n + n)) * ‖Φ x‖ * ‖Ψ x‖ := by
        simpa [norm_dagConj] using norm_mul_le (dagConj (Φ x)) (Ψ x)
    _ ≤ Real.sqrt (2 ^ (n + n)) * ‖Φ x‖ * (C * (1 + ‖(x : Rn n)‖ ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_left (hC x) (by positivity)
    _ = (Real.sqrt (2 ^ (n + n)) * C) * ((1 + ‖(x : Rn n)‖ ^ 2) ^ k * ‖Φ x‖) := by ring

private noncomputable def schwartzLatticeSeminormReal (n : ℕ) (h : ℝ) :
    SeminormFamily ℝ (SchwartzLattice n h (ClN n)) ℕ := fun k ↦
  { toFun := fun Φ ↦ schwartzLatticeSeminorm n h (ClN n) k Φ
    map_zero' := map_zero (schwartzLatticeSeminorm n h (ClN n) k)
    add_le' := map_add_le_add (schwartzLatticeSeminorm n h (ClN n) k)
    neg' := map_neg_eq_map (schwartzLatticeSeminorm n h (ClN n) k)
    smul' := fun r Φ ↦ by
      rw [show r • Φ = (r : ℂ) • Φ from DFunLike.ext _ _ fun _ ↦ rfl,
        map_smul_eq_mul, Complex.norm_real] }

private theorem schwartzLattice_withSeminorms_real (n : ℕ) (h : ℝ) :
    WithSeminorms (schwartzLatticeSeminormReal n h) := by
  have hwsC := schwartzLattice_withSeminorms n h (ClN n)
  rw [SeminormFamily.withSeminorms_iff_nhds_eq_iInf] at hwsC ⊢; exact hwsC

private noncomputable def TemperedDistLattice.realLin {n : ℕ} {h : ℝ}
    (T : TemperedDistLattice n h) : SchwartzLattice n h (ClN n) →ₗ[ℝ] ClN n where
  toFun := ⇑T; map_add' := T.map_add
  map_smul' r Φ := by
    rw [RingHom.id_apply, show r • Φ = (r : ℂ) • Φ from DFunLike.ext _ _ fun _ ↦ rfl,
      T.map_smul_conj (r : ℂ) Φ, Complex.conj_ofReal, ← clComplex_real_smul]; rfl

private noncomputable def distToSeq {n : ℕ} (h : ℝ) (T : TemperedDistLattice n h)
    (x : Lat n h) : ClN n :=
  (((h ^ n)⁻¹ : ℝ) : ℂ) • T (schwartzSingle n h x 1)

private theorem distToTempered_growth {n : ℕ} {h : ℝ} (hh : 0 < h) (T : TemperedDistLattice n h) :
    IsTemperedGrowthLattice (distToSeq h T) := by
  let q : Seminorm ℝ (SchwartzLattice n h (ClN n)) :=
    { toFun := fun Φ ↦ ‖T Φ‖, map_zero' := by rw [T.map_zero, norm_zero]
      add_le' := fun Φ₁ Φ₂ ↦ by rw [T.map_add]; exact norm_add_le _ _
      neg' := fun Φ ↦ by rw [show T (-Φ) = -T Φ from map_neg T.realLin Φ, norm_neg]
      smul' := fun r Φ ↦ by rw [show T (r • Φ) = r • T Φ from T.realLin.map_smul r Φ, norm_smul] }
  obtain ⟨s, C, _, hC⟩ := Seminorm.bound_of_continuous
    (schwartzLattice_withSeminorms_real n h) q (continuous_norm.comp T.continuous)
  refine isTemperedGrowthLattice_iff_nat.mpr ⟨s.sup id, (h ^ n)⁻¹ * C, by positivity, fun x ↦ ?_⟩
  rw [distToSeq, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hh.le n)), mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC (schwartzSingle n h x 1)).trans
    (mul_le_mul_of_nonneg_left
      (Seminorm.finset_sup_apply_le (by positivity) fun m hm ↦ ?_) C.2))
    (inv_nonneg.mpr (pow_nonneg hh.le n))
  change schwartzLatticeSeminorm n h (ClN n) m (schwartzSingle n h x 1) ≤ _
  rw [schwartzLatticeSeminorm_schwartzSingle, norm_clComplex_eq, dagConj_one, mul_one,
    scalarPart_one, Complex.one_re, Real.sqrt_one, mul_one]
  exact pow_le_pow_right₀ (by nlinarith [sq_nonneg ‖(x : Rn n)‖]) (Finset.le_sup (f := id) hm)

private theorem lpInner_add_schwartz {n : ℕ} {h : ℝ} (hh : 0 < h)
    (Φ₁ Φ₂ : SchwartzLattice n h (ClN n)) (Ψ : TemperedGrowthLattice n h (ClN n)) :
    lpInner h (⇑(Φ₁ + Φ₂)) Ψ = lpInner h Φ₁ Ψ + lpInner h Φ₂ Ψ := by
  rw [lpInner_def, lpInner_def, lpInner_def, ← smul_add,
    ← ((summable_norm_dagConj_mul_schwartz_tempered hh Φ₁ Ψ).of_norm.tsum_add
      (summable_norm_dagConj_mul_schwartz_tempered hh Φ₂ Ψ).of_norm)]
  exact congrArg _ <| tsum_congr fun x ↦ by simp [map_add, add_mul]

private theorem temperedToDist_continuous {n : ℕ} {h : ℝ} (hh : 0 < h)
    (Ψ : TemperedGrowthLattice n h (ClN n)) :
    Continuous (fun Φ : SchwartzLattice n h (ClN n) ↦ lpInner h Φ Ψ) := by
  obtain ⟨k, C, hC0, hC⟩ := isTemperedGrowthLattice_iff_nat.mp Ψ.2
  let S : ℝ := ∑' x : Lat n h, ((1 + ‖(x : Rn n)‖ ^ 2) ^ (n + 1))⁻¹
  have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ inv_nonneg.mpr (by positivity)
  let realLin : SchwartzLattice n h (ClN n) →ₗ[ℝ] ClN n :=
    { toFun := fun Φ ↦ lpInner h Φ Ψ
      map_add' := fun Φ₁ Φ₂ ↦ lpInner_add_schwartz hh Φ₁ Φ₂ Ψ
      map_smul' := fun r Φ ↦ by
        change lpInner h (⇑(r • Φ)) Ψ = r • lpInner h Φ Ψ
        rw [clComplex_real_smul r (lpInner h Φ Ψ), lpInner_def, lpInner_def, smul_smul,
          mul_comm (r : ℂ) ((h ^ n : ℝ) : ℂ), ← smul_smul, ← tsum_const_smul'' (r : ℂ)]
        exact congrArg _ <| tsum_congr fun x ↦ by
          rw [SchwartzLattice.coe_real_smul, Pi.smul_apply, dagConj.map_smulₛₗ,
            Complex.conj_ofReal, smul_mul_assoc] }
  let C_tot : ℝ := h ^ n * Real.sqrt (2 ^ (n + n)) * C * S
  have hC_tot : 0 ≤ C_tot := by positivity
  refine (schwartzLattice_withSeminorms_real n h).continuous_normedSpace_rng (ClN n)
    realLin ⟨{k + (n + 1)}, ⟨C_tot, hC_tot⟩, fun Φ ↦ ?_⟩
  simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton]
  set pΦ := schwartzLatticeSeminorm n h (ClN n) (k + (n + 1)) Φ
  change ‖lpInner h Φ Ψ‖ ≤ C_tot * pΦ
  rw [lpInner_def, norm_smul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hh.le n)]
  refine (mul_le_mul_of_nonneg_left
    (norm_tsum_le_tsum_norm (summable_norm_dagConj_mul_schwartz_tempered hh Φ Ψ))
    (pow_nonneg hh.le n)).trans <|
    (mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum (fun x ↦ ?_)
      (summable_norm_dagConj_mul_schwartz_tempered hh Φ Ψ)
      ((summable_inv_one_add_norm_sq_pow_lattice hh).mul_left
        (Real.sqrt (2 ^ (n + n)) * C * pΦ)))
      (pow_nonneg hh.le n)).trans_eq (by rw [tsum_mul_left]; dsimp [C_tot, S]; ring)
  have h1 : ‖Φ x‖ * (1 + ‖(x : Rn n)‖ ^ 2) ^ k ≤
      pΦ * ((1 + ‖(x : Rn n)‖ ^ 2) ^ (n + 1))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have hle : (1 + ‖(x : Rn n)‖ ^ 2) ^ (k + (n + 1)) * ‖Φ x‖ ≤ pΦ := by
      rw [show pΦ = schwartzLatticeSeminorm n h (ClN n) (k + (n + 1)) Φ from rfl,
        schwartzLatticeSeminorm_apply]
      exact le_ciSup (schwartzLattice_range_bddAbove (k + (n + 1)) Φ) x
    rwa [pow_add, mul_assoc, mul_comm ((1 + ‖(x : Rn n)‖ ^ 2) ^ (n + 1)), ← mul_assoc,
      mul_comm ((1 + ‖(x : Rn n)‖ ^ 2) ^ k)] at hle
  calc ‖dagConj (Φ x) * Ψ x‖
      ≤ Real.sqrt (2 ^ (n + n)) * ‖Φ x‖ * ‖Ψ x‖ := by
        simpa [norm_dagConj] using norm_mul_le (dagConj (Φ x)) (Ψ x)
    _ ≤ Real.sqrt (2 ^ (n + n)) * ‖Φ x‖ * (C * (1 + ‖(x : Rn n)‖ ^ 2) ^ k) :=
        mul_le_mul_of_nonneg_left (hC x) (by positivity)
    _ = (Real.sqrt (2 ^ (n + n)) * C) * (‖Φ x‖ * (1 + ‖(x : Rn n)‖ ^ 2) ^ k) := by ring
    _ ≤ (Real.sqrt (2 ^ (n + n)) * C) * (pΦ * ((1 + ‖(x : Rn n)‖ ^ 2) ^ (n + 1))⁻¹) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (Real.sqrt (2 ^ (n + n)) * C * pΦ) *
          ((1 + ‖(x : Rn n)‖ ^ 2) ^ (n + 1))⁻¹ := by ring

/-- Ruzhansky--Turunen Exercise 3.1.7 Clifford duality equivalence: polynomially bounded lattice
sequences identify $\mathbb{C}$-linearly with $\mathcal{S}'(h\mathbb{Z}^n;
\mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ via $\Phi \mapsto \langle \Phi, \Psi \rangle_h$. -/
noncomputable def temperedDistEquiv (n : ℕ) {h : ℝ} (hh : 0 < h) :
    TemperedGrowthLattice n h (ClComplex n n) ≃ₗ[ℂ] TemperedDistLattice n h where
  toFun Ψ :=
    { toFun := fun Φ ↦ lpInner h Φ Ψ
      map_add' := fun Φ₁ Φ₂ ↦ lpInner_add_schwartz hh Φ₁ Φ₂ Ψ
      map_mul_right' := fun Φ b ↦ by
        rw [show ⇑(schwartzMulRight Φ b) = fun x ↦ Φ x * b by ext x; simp]
        exact lpInner_mul_left_dagConj h
          (summable_norm_dagConj_mul_schwartz_tempered hh Φ Ψ).of_norm b
      continuous' := temperedToDist_continuous hh Ψ }
  map_add' Ψ₁ Ψ₂ := DFunLike.ext _ _ fun Φ ↦ by
    rw [TemperedDistLattice.add_apply]
    change lpInner h Φ (⇑(Ψ₁ + Ψ₂)) = lpInner h Φ Ψ₁ + lpInner h Φ Ψ₂
    rw [lpInner_def, lpInner_def, lpInner_def, ← smul_add,
      ← ((summable_norm_dagConj_mul_schwartz_tempered hh Φ Ψ₁).of_norm.tsum_add
        (summable_norm_dagConj_mul_schwartz_tempered hh Φ Ψ₂).of_norm)]
    exact congrArg _ <| tsum_congr fun x ↦ by simp [mul_add]
  map_smul' z Ψ := by
    rw [RingHom.id_apply]; refine DFunLike.ext _ _ fun Φ ↦ ?_
    rw [TemperedDistLattice.smul_apply]; change lpInner h Φ (⇑(z • Ψ)) = z • lpInner h Φ Ψ
    rw [lpInner_def, lpInner_def, smul_smul,
      mul_comm z ((h ^ n : ℝ) : ℂ), ← smul_smul, ← tsum_const_smul'' z]
    exact congrArg _ <| tsum_congr fun x ↦ by simp
  invFun T := ⟨distToSeq h T, distToTempered_growth hh T⟩
  left_inv Ψ := DFunLike.ext _ _ fun x ↦ by
    change (((h ^ n)⁻¹ : ℝ) : ℂ) • lpInner h (schwartzSingle n h x 1) Ψ = Ψ x
    rw [lpInner_def, smul_smul, ← Complex.ofReal_mul,
      inv_mul_cancel₀ (pow_ne_zero n hh.ne'), Complex.ofReal_one, one_smul, tsum_eq_single x]
    · simp [schwartzSingle_apply]
    · intro y hyx; simp [schwartzSingle_apply, hyx]
  right_inv T := DFunLike.ext _ _ fun Φ ↦ by
    classical
    let ΨT : TemperedGrowthLattice n h (ClN n) := ⟨distToSeq h T, distToTempered_growth hh T⟩
    have htend_T : Tendsto (fun s : Finset (Lat n h) ↦
        T (∑ x ∈ s, schwartzSingle n h x (Φ x))) atTop (𝓝 (T Φ)) :=
      (T.continuous.tendsto Φ).comp (tendsto_finset_sum_schwartzSingle hh Φ)
    have hfin_eq (s : Finset (Lat n h)) : T (∑ x ∈ s, schwartzSingle n h x (Φ x)) =
        ((h ^ n : ℝ) : ℂ) • ∑ x ∈ s, dagConj (Φ x) * ΨT x := by
      change T.realLin (∑ x ∈ s, schwartzSingle n h x (Φ x)) = _
      rw [map_sum T.realLin _ s, Finset.smul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      change T (schwartzSingle n h x (Φ x)) = _
      have hsingle : schwartzSingle n h x (Φ x) =
          schwartzMulRight (schwartzSingle n h x 1) (Φ x) :=
        DFunLike.ext _ _ fun y ↦ by
          rw [schwartzSingle_apply, schwartzMulRight_apply, schwartzSingle_apply]
          by_cases hyx : y = x
          · subst hyx; simp
          · simp [hyx]
      rw [hsingle, T.map_mul_right]
      change dagConj (Φ x) * T (schwartzSingle n h x 1) =
        ((h ^ n : ℝ) : ℂ) • (dagConj (Φ x) * ((((h ^ n)⁻¹ : ℝ) : ℂ) • T (schwartzSingle n h x 1)))
      rw [mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (pow_ne_zero n hh.ne'), Complex.ofReal_one, one_smul]
    simp_rw [hfin_eq] at htend_T
    change lpInner h Φ ΨT = T Φ
    rw [lpInner_def]
    have htend_base : Tendsto (fun s : Finset (Lat n h) ↦ ∑ x ∈ s, dagConj (Φ x) * ΨT x) atTop
        (𝓝 (∑' x : Lat n h, dagConj (Φ x) * ΨT x)) := by
      simpa only [HasSum, SummationFilter.unconditional_filter] using
        (summable_norm_dagConj_mul_schwartz_tempered hh Φ ΨT).of_norm.hasSum
    exact tendsto_nhds_unique
      (((continuous_const_smul ((h ^ n : ℝ) : ℂ)).tendsto _).comp htend_base) htend_T

@[simp, grind =] theorem temperedDistEquiv_apply (n : ℕ) {h : ℝ} (hh : 0 < h)
    (Ψ : TemperedGrowthLattice n h (ClComplex n n)) (Φ : SchwartzLattice n h (ClComplex n n)) :
    temperedDistEquiv n hh Ψ Φ = lpInner h Φ Ψ := by rfl

@[simp, grind =] theorem temperedDistEquiv_symm_apply (n : ℕ) {h : ℝ} (hh : 0 < h)
    (T : TemperedDistLattice n h) (x : latticeSubgroup n h) :
    (temperedDistEquiv n hh).symm T x =
      (((h ^ n)⁻¹ : ℝ) : ℂ) • T (schwartzSingle n h x 1) := by rfl

/-- Canonical injective $\mathbb{C}$-linear embedding
$\ell_2(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n}) \hookrightarrow
\mathcal{S}'(h\mathbb{Z}^n; \mathbb{C} \otimes \mathcal{C}\ell_{n,n})$ for $h > 0$. -/
noncomputable def l2ToTemperedGrowthLattice (n : ℕ) {h : ℝ} (hh : 0 < h) :
    L2Lattice n h →ₗ[ℂ] TemperedGrowthLattice n h (ClComplex n n) where
  toFun f :=
    { toFun := fun x ↦ (f : latticeSubgroup n h → ClComplex n n) x
      tempered_growth' := isTemperedGrowthLattice_iff_nat.mpr
        ⟨0, Real.sqrt (∑' y : Lat n h, ‖(f : Lat n h → ClN n) y‖ ^ 2),
          Real.sqrt_nonneg _, fun x ↦ by
            rw [pow_zero, mul_one]; exact Real.le_sqrt_of_sq_le
              ((L2Lattice.summable_norm_sq hh f).le_tsum x fun _ _ ↦ sq_nonneg _)⟩ }
  map_add' f g := DFunLike.ext _ _ fun x ↦ (ae_eq_latticeMeasure_iff hh).mp (Lp.coeFn_add f g) x
  map_smul' z f := by
    rw [RingHom.id_apply]; exact DFunLike.ext _ _ fun x ↦
      (ae_eq_latticeMeasure_iff hh).mp (Lp.coeFn_smul z f) x

@[simp, grind =] theorem l2ToTemperedGrowthLattice_apply (n : ℕ) {h : ℝ} (hh : 0 < h)
    (f : L2Lattice n h) (x : latticeSubgroup n h) :
    l2ToTemperedGrowthLattice n hh f x = (f : latticeSubgroup n h → ClComplex n n) x := by rfl

/-- Injectivity of `l2ToTemperedGrowthLattice` when $h > 0$. -/
theorem l2ToTemperedGrowthLattice_injective (n : ℕ) {h : ℝ} (hh : 0 < h) :
    Function.Injective (l2ToTemperedGrowthLattice n hh) := fun _ _ hfg ↦
  (L2Lattice.ext_iff hh).mpr fun x ↦
    congrArg (fun u : TemperedGrowthLattice n h (ClComplex n n) ↦ u x) hfg

end Papers.arxiv_2105_00355
