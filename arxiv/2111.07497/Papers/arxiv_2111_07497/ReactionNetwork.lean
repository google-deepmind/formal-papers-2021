module

/- Source paper attribution (adapted work):
   Authors: Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, Ying Sheng.
   Title: The limit of mesoscopic one-way fluxes in a nonequilibrium chemical reaction
   with complex mechanism.
   Source: arXiv:2111.07497 (v1), https://arxiv.org/abs/2111.07497.
   Copyright © 2021 Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, Ying Sheng.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Provided without warranty (CC BY 4.0 Section 5 disclaimer of warranties).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
   Non-endorsement: this adapted work does not imply endorsement by the authors. -/

public import PaperLib.Probability.MarkovProcess.Lumpability
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Chemical Reaction Network Stoichiometry, Mass-Action Kinetics, and the CME

Formalization of Sections 2.1–2.2 of Yong Chen, Wu-Jun Gao, Lu-Yao Qiao, and Ying Sheng,
*The limit of mesoscopic one-way fluxes in a nonequilibrium chemical reaction with complex
mechanism* (`arXiv:2111.07497v1`): stoichiometric matrices, column-uniqueness hypotheses,
mass-action propensity rates, the CME Markov generator, and a catalytic three-cycle witness.

## Main declarations

* `ChemicalReactionNetwork`, `ChemicalReactionNetwork.IsSingleInputOutput`,
  `ChemicalReactionNetwork.stoichX`, `ChemicalReactionNetwork.stoichY`,
  `ChemicalReactionNetwork.stoichMatrix`, `ChemicalReactionNetwork.colY`,
  `ChemicalReactionNetwork.colStoich`, `ChemicalReactionNetwork.forwardMolecularity`,
  `ChemicalReactionNetwork.backwardMolecularity`,
  `ChemicalReactionNetwork.HasDistinctStoichColumns`,
  `ChemicalReactionNetwork.HasDistinctSignedInternalColumns`,
  `ChemicalReactionNetwork.HasDistinctSignedInternalColumns.to_hasDistinctStoichColumns`,
  `ChemicalReactionNetwork.HasDistinctSignedInternalColumns.unique_signed_reaction`,
  `ChemicalReactionNetwork.fallingProd`, `ChemicalReactionNetwork.fallingProd_natCast`,
  `ChemicalReactionNetwork.fallingProd_natCast_nonneg`, `ChemicalReactionNetwork.shiftNatOpt`.
* `ChemicalReactionNetwork.MassActionKinetics`,
  `ChemicalReactionNetwork.MassActionKinetics.mesoscopicRatePos`,
  `ChemicalReactionNetwork.MassActionKinetics.mesoscopicRateNeg`,
  `ChemicalReactionNetwork.MassActionKinetics.mesoscopicRateLiteralPos`,
  `ChemicalReactionNetwork.MassActionKinetics.mesoscopicRateLiteralNeg`,
  `ChemicalReactionNetwork.MassActionKinetics.forwardRate`,
  `ChemicalReactionNetwork.MassActionKinetics.backwardRate`,
  `ChemicalReactionNetwork.MassActionKinetics.forwardRate_nonneg_of_nat`,
  `ChemicalReactionNetwork.MassActionKinetics.backwardRate_nonneg_of_nat`,
  `ChemicalReactionNetwork.MassActionKinetics.cmeOffDiagRate`,
  `ChemicalReactionNetwork.MassActionKinetics.cmeGenerator`,
  `ChemicalReactionNetwork.MassActionKinetics.isMarkovGenerator_cmeGenerator`,
  `ChemicalReactionNetwork.MassActionKinetics.cmeGenerator_apply_add_colY`,
  `ChemicalReactionNetwork.MassActionKinetics.cmeGenerator_apply_sub_colY`,
  `ChemicalReactionNetwork.MassActionKinetics.cmeGenerator_apply_eq_zero_of_ne`,
  `ChemicalReactionNetwork.MassActionKinetics.cmeRHS`,
  `ChemicalReactionNetwork.MassActionKinetics.cmeRHS_eq_vecMul_cmeGenerator`,
  `ChemicalReactionNetwork.catalyticThreeCycleCRN`,
  `ChemicalReactionNetwork.catalyticThreeCycleStates`,
  `ChemicalReactionNetwork.isSingleInputOutput_catalyticThreeCycleCRN`,
  `ChemicalReactionNetwork.hasDistinctSignedInternalColumns_catalyticThreeCycleCRN`,
  `ChemicalReactionNetwork.isMarkovGenerator_cmeGenerator_catalyticThreeCycle`.

## Source correspondence

`main.tex` (`arXiv:2111.07497v1`, Sections 2.1–2.2):
* Section 2.1, Hypothesis 2.1(ii) (lines 215–266): network stoichiometry and
  distinct-column conditions.
* Equations (2.3)–(2.6), CME (lines 274–335): mass-action propensities,
  CME transition rate matrix, and CME equation.

## Formalization Notes

* Line 299 omits `N_A^{n_{\pm \ell} - 1}` in `k_{\pm\ell} = \tilde{k}_{\pm\ell} V^{n_{\pm\ell}-1}`,
  whereas the large-volume proof uses `(V N_A)^{n_{\pm \ell} - 1}`; both `mesoscopicRatePos`/`Neg`
  and `mesoscopicRateLiteralPos`/`Neg` are defined here.
* Literal column injectivity of `\Xi` (`HasDistinctStoichColumns`) does not rule out distinct
  reactions sharing an internal jump `±\Xi_\ell^Y`; `HasDistinctSignedInternalColumns` captures the
  required internal injectivity and sign-disjointness.
* Equation (2.5) (line 288) prints `- M` for `+ 1`, and line 245 writes "row" for "column".
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2111_07497

/-- A chemical reaction network with `N₁` external chemostated species, `N₂` internal species,
and `M` elementary reversible reactions, specified by nonnegative integer reactant and product
stoichiometric matrices. -/
@[ext]
structure ChemicalReactionNetwork (N₁ N₂ M : ℕ) where
  /-- Forward reactant coefficients for external species. -/
  reactantX : Matrix (Fin N₁) (Fin M) ℕ
  /-- Backward product coefficients for external species. -/
  productX : Matrix (Fin N₁) (Fin M) ℕ
  /-- Forward reactant coefficients for internal species. -/
  reactantY : Matrix (Fin N₂) (Fin M) ℕ
  /-- Backward product coefficients for internal species. -/
  productY : Matrix (Fin N₂) (Fin M) ℕ

namespace ChemicalReactionNetwork

section Stoichiometry
variable {N₁ N₂ M : ℕ}

/-- Single-input/single-output exchange condition: external species appear as reactants only in
reaction `0` and as products only in reaction `M - 1`. Automatically satisfied when `N₁ = 0`. -/
def IsSingleInputOutput (crn : ChemicalReactionNetwork N₁ N₂ M) : Prop :=
  (∀ i ℓ, ℓ.1 ≠ 0 → crn.reactantX i ℓ = 0) ∧ ∀ i ℓ, ℓ.1 + 1 ≠ M → crn.productX i ℓ = 0
@[grind =] theorem isSingleInputOutput_iff (crn : ChemicalReactionNetwork N₁ N₂ M) :
    crn.IsSingleInputOutput ↔
      (∀ i ℓ, ℓ.1 ≠ 0 → crn.reactantX i ℓ = 0) ∧
        ∀ i ℓ, ℓ.1 + 1 ≠ M → crn.productX i ℓ = 0 := Iff.rfl
theorem isSingleInputOutput_def (crn : ChemicalReactionNetwork N₁ N₂ M) :
    crn.IsSingleInputOutput ↔
      (∀ i ℓ, ℓ.1 ≠ 0 → crn.reactantX i ℓ = 0) ∧
        ∀ i ℓ, ℓ.1 + 1 ≠ M → crn.productX i ℓ = 0 := crn.isSingleInputOutput_iff
/-- Under `IsSingleInputOutput`, external reactant coefficients vanish away from reaction `0`. -/
theorem IsSingleInputOutput.reactantX_eq_zero {crn : ChemicalReactionNetwork N₁ N₂ M}
    (h : crn.IsSingleInputOutput) (i : Fin N₁) {ℓ : Fin M} (hℓ : ℓ.1 ≠ 0) :
    crn.reactantX i ℓ = 0 := h.1 i ℓ hℓ
/-- Under `IsSingleInputOutput`, external product coefficients vanish away from reaction `M - 1`. -/
theorem IsSingleInputOutput.productX_eq_zero {crn : ChemicalReactionNetwork N₁ N₂ M}
    (h : crn.IsSingleInputOutput) (i : Fin N₁) {ℓ : Fin M} (hℓ : ℓ.1 + 1 ≠ M) :
    crn.productX i ℓ = 0 := h.2 i ℓ hℓ
/-- Every closed chemical reaction network (`N₁ = 0`) satisfies `IsSingleInputOutput`. -/
theorem isSingleInputOutput_of_zero_external (crn : ChemicalReactionNetwork 0 N₂ M) :
    crn.IsSingleInputOutput := ⟨fun i ↦ i.elim0, fun i ↦ i.elim0⟩
/-- External net stoichiometric matrix `productX - reactantX` over `ℤ`. -/
@[expose] def stoichX (crn : ChemicalReactionNetwork N₁ N₂ M) : Matrix (Fin N₁) (Fin M) ℤ :=
  Matrix.of fun i ℓ ↦ (crn.productX i ℓ : ℤ) - (crn.reactantX i ℓ : ℤ)
theorem stoichX_def (crn : ChemicalReactionNetwork N₁ N₂ M) :
    crn.stoichX = Matrix.of fun i ↦ fun ℓ ↦ (crn.productX i ℓ : ℤ) - (crn.reactantX i ℓ : ℤ) := rfl
@[simp, grind =] theorem stoichX_apply (crn : ChemicalReactionNetwork N₁ N₂ M)
    (i : Fin N₁) (ℓ : Fin M) :
    crn.stoichX i ℓ = (crn.productX i ℓ : ℤ) - (crn.reactantX i ℓ : ℤ) := rfl
/-- Internal net stoichiometric matrix `productY - reactantY` over `ℤ`. -/
@[expose] def stoichY (crn : ChemicalReactionNetwork N₁ N₂ M) : Matrix (Fin N₂) (Fin M) ℤ :=
  Matrix.of fun j ℓ ↦ (crn.productY j ℓ : ℤ) - (crn.reactantY j ℓ : ℤ)
theorem stoichY_def (crn : ChemicalReactionNetwork N₁ N₂ M) :
    crn.stoichY = Matrix.of fun j ℓ ↦ (crn.productY j ℓ : ℤ) - (crn.reactantY j ℓ : ℤ) := rfl
@[simp, grind =] theorem stoichY_apply (crn : ChemicalReactionNetwork N₁ N₂ M)
    (j : Fin N₂) (ℓ : Fin M) :
    crn.stoichY j ℓ = (crn.productY j ℓ : ℤ) - (crn.reactantY j ℓ : ℤ) := rfl
/-- Complete block stoichiometric matrix stacking `stoichX` above `stoichY`. -/
@[expose] def stoichMatrix (crn : ChemicalReactionNetwork N₁ N₂ M) :
    Matrix (Fin N₁ ⊕ Fin N₂) (Fin M) ℤ :=
  Matrix.of fun s ℓ ↦ match s with | Sum.inl i => crn.stoichX i ℓ | Sum.inr j => crn.stoichY j ℓ
theorem stoichMatrix_def (crn : ChemicalReactionNetwork N₁ N₂ M) :
    crn.stoichMatrix = Matrix.of fun s ℓ ↦
      match s with | Sum.inl i => crn.stoichX i ℓ | Sum.inr j => crn.stoichY j ℓ := rfl
@[simp, grind =] theorem stoichMatrix_inl (crn : ChemicalReactionNetwork N₁ N₂ M)
    (i : Fin N₁) (ℓ : Fin M) : crn.stoichMatrix (Sum.inl i) ℓ = crn.stoichX i ℓ := rfl
@[simp, grind =] theorem stoichMatrix_inr (crn : ChemicalReactionNetwork N₁ N₂ M)
    (j : Fin N₂) (ℓ : Fin M) : crn.stoichMatrix (Sum.inr j) ℓ = crn.stoichY j ℓ := rfl
/-- The `ℓ`-th column of the internal stoichiometric matrix `stoichY`. -/
@[expose] def colY (crn : ChemicalReactionNetwork N₁ N₂ M) (ℓ : Fin M) : Fin N₂ → ℤ :=
  fun j ↦ crn.stoichY j ℓ
theorem colY_def (crn : ChemicalReactionNetwork N₁ N₂ M) (ℓ : Fin M) :
    crn.colY ℓ = fun j ↦ crn.stoichY j ℓ := rfl
@[simp, grind =] theorem colY_apply (crn : ChemicalReactionNetwork N₁ N₂ M)
    (ℓ : Fin M) (j : Fin N₂) : crn.colY ℓ j = crn.stoichY j ℓ := rfl
/-- The `ℓ`-th column of the complete stoichiometric matrix `stoichMatrix`. -/
@[expose] def colStoich (crn : ChemicalReactionNetwork N₁ N₂ M) (ℓ : Fin M) :
    Fin N₁ ⊕ Fin N₂ → ℤ :=
  fun s ↦ crn.stoichMatrix s ℓ
theorem colStoich_def (crn : ChemicalReactionNetwork N₁ N₂ M) (ℓ : Fin M) :
    crn.colStoich ℓ = fun s ↦ crn.stoichMatrix s ℓ := rfl
@[simp, grind =] theorem colStoich_inl (crn : ChemicalReactionNetwork N₁ N₂ M)
    (ℓ : Fin M) (i : Fin N₁) : crn.colStoich ℓ (Sum.inl i) = crn.stoichX i ℓ := rfl
@[simp, grind =] theorem colStoich_inr (crn : ChemicalReactionNetwork N₁ N₂ M)
    (ℓ : Fin M) (j : Fin N₂) : crn.colStoich ℓ (Sum.inr j) = crn.colY ℓ j := rfl
/-- Total forward molecularity `n_{+ℓ}` summing internal and external reactant counts. -/
@[expose] def forwardMolecularity (crn : ChemicalReactionNetwork N₁ N₂ M) (ℓ : Fin M) : ℕ :=
  (∑ j, crn.reactantY j ℓ) + ∑ i, crn.reactantX i ℓ
theorem forwardMolecularity_def (crn : ChemicalReactionNetwork N₁ N₂ M) (ℓ : Fin M) :
    crn.forwardMolecularity ℓ = (∑ j, crn.reactantY j ℓ) + ∑ i, crn.reactantX i ℓ := rfl
/-- Under `IsSingleInputOutput`, `forwardMolecularity` reduces to internal reactants for `ℓ ≠ 0`. -/
theorem IsSingleInputOutput.forwardMolecularity_of_ne_zero
    {crn : ChemicalReactionNetwork N₁ N₂ M} (h : crn.IsSingleInputOutput) {ℓ : Fin M}
    (hℓ : ℓ.1 ≠ 0) : crn.forwardMolecularity ℓ = ∑ j, crn.reactantY j ℓ := by
  simp [forwardMolecularity_def, h.reactantX_eq_zero _ hℓ]
/-- Total backward molecularity `n_{-ℓ}` summing internal and external product counts. -/
@[expose] def backwardMolecularity (crn : ChemicalReactionNetwork N₁ N₂ M) (ℓ : Fin M) : ℕ :=
  (∑ j, crn.productY j ℓ) + ∑ i, crn.productX i ℓ
theorem backwardMolecularity_def (crn : ChemicalReactionNetwork N₁ N₂ M) (ℓ : Fin M) :
    crn.backwardMolecularity ℓ = (∑ j, crn.productY j ℓ) + ∑ i, crn.productX i ℓ := rfl
/-- Under `IsSingleInputOutput`, `backwardMolecularity` reduces to internal products away from
reaction `M - 1`. -/
theorem IsSingleInputOutput.backwardMolecularity_of_succ_ne
    {crn : ChemicalReactionNetwork N₁ N₂ M} (h : crn.IsSingleInputOutput) {ℓ : Fin M}
    (hℓ : ℓ.1 + 1 ≠ M) : crn.backwardMolecularity ℓ = ∑ j, crn.productY j ℓ := by
  simp [backwardMolecularity_def, h.productX_eq_zero _ hℓ]
/-- Pairwise distinctness of the columns of the full stoichiometric matrix. -/
def HasDistinctStoichColumns (crn : ChemicalReactionNetwork N₁ N₂ M) : Prop :=
  Function.Injective crn.colStoich
@[simp, grind =] theorem hasDistinctStoichColumns_iff (crn : ChemicalReactionNetwork N₁ N₂ M) :
    crn.HasDistinctStoichColumns ↔ Function.Injective crn.colStoich := Iff.rfl
theorem hasDistinctStoichColumns_def (crn : ChemicalReactionNetwork N₁ N₂ M) :
    crn.HasDistinctStoichColumns ↔ Function.Injective crn.colStoich :=
  crn.hasDistinctStoichColumns_iff
/-- Sharpened column-uniqueness condition on internal stoichiometric columns: every `colY ℓ` is
nonzero, `colY` is injective, and no column equals the negation of any column. -/
def HasDistinctSignedInternalColumns (crn : ChemicalReactionNetwork N₁ N₂ M) : Prop :=
  (∀ ℓ, crn.colY ℓ ≠ 0) ∧ Function.Injective crn.colY ∧ ∀ ℓ m, crn.colY ℓ ≠ -crn.colY m
@[grind =] theorem hasDistinctSignedInternalColumns_iff
    (crn : ChemicalReactionNetwork N₁ N₂ M) :
    crn.HasDistinctSignedInternalColumns ↔
      (∀ ℓ, crn.colY ℓ ≠ 0) ∧ Function.Injective crn.colY ∧ ∀ ℓ m, crn.colY ℓ ≠ -crn.colY m :=
  Iff.rfl
theorem hasDistinctSignedInternalColumns_def (crn : ChemicalReactionNetwork N₁ N₂ M) :
    crn.HasDistinctSignedInternalColumns ↔
      (∀ ℓ, crn.colY ℓ ≠ 0) ∧ Function.Injective crn.colY ∧ ∀ ℓ m, crn.colY ℓ ≠ -crn.colY m :=
  crn.hasDistinctSignedInternalColumns_iff
/-- Every internal stoichiometric column under `HasDistinctSignedInternalColumns` is nonzero. -/
theorem HasDistinctSignedInternalColumns.colY_ne_zero
    {crn : ChemicalReactionNetwork N₁ N₂ M} (h : crn.HasDistinctSignedInternalColumns)
    (ℓ : Fin M) : crn.colY ℓ ≠ 0 := h.1 ℓ
/-- Under `HasDistinctSignedInternalColumns`, the internal stoichiometric columns are pairwise
distinct. -/
theorem HasDistinctSignedInternalColumns.colY_injective
    {crn : ChemicalReactionNetwork N₁ N₂ M} (h : crn.HasDistinctSignedInternalColumns) :
    Function.Injective crn.colY := (crn.hasDistinctSignedInternalColumns_iff.mp h).2.1
/-- Under `HasDistinctSignedInternalColumns`, no internal stoichiometric column equals the
negation of any internal column. -/
theorem HasDistinctSignedInternalColumns.colY_ne_neg
    {crn : ChemicalReactionNetwork N₁ N₂ M} (h : crn.HasDistinctSignedInternalColumns)
    (ℓ m : Fin M) : crn.colY ℓ ≠ -crn.colY m :=
  (crn.hasDistinctSignedInternalColumns_iff.mp h).2.2 ℓ m
/-- Every signed internal column under `HasDistinctSignedInternalColumns` is nonzero. -/
theorem HasDistinctSignedInternalColumns.signedCol_ne_zero
    {crn : ChemicalReactionNetwork N₁ N₂ M} (h : crn.HasDistinctSignedInternalColumns)
    (p : Fin M × Bool) : (if p.2 then crn.colY p.1 else -crn.colY p.1) ≠ 0 := by
  cases p.2 <;> simp [h.colY_ne_zero p.1]
/-- `HasDistinctSignedInternalColumns` implies `HasDistinctStoichColumns`. -/
theorem HasDistinctSignedInternalColumns.to_hasDistinctStoichColumns
    {crn : ChemicalReactionNetwork N₁ N₂ M} (h : crn.HasDistinctSignedInternalColumns) :
    crn.HasDistinctStoichColumns := by
  intro ℓ₁ ℓ₂ hcol; apply h.2.1; ext j; simpa using congrFun hcol (Sum.inr j)
/-- Under `HasDistinctSignedInternalColumns`, at most one signed reaction `(ℓ, b)` realizes a
given signed internal vector `δ : Fin N₂ → ℤ` (in particular any nonzero `δ`). -/
theorem HasDistinctSignedInternalColumns.unique_signed_reaction
    {crn : ChemicalReactionNetwork N₁ N₂ M} (h : crn.HasDistinctSignedInternalColumns)
    {δ : Fin N₂ → ℤ} {p q : Fin M × Bool}
    (hp : (if p.2 then crn.colY p.1 else -crn.colY p.1) = δ)
    (hq : (if q.2 then crn.colY q.1 else -crn.colY q.1) = δ) : p = q := by
  rcases p with ⟨ℓ₁, b₁⟩; rcases q with ⟨ℓ₂, b₂⟩
  cases b₁ <;> cases b₂
  · simp only [Bool.false_eq_true, ↓reduceIte] at hp hq
    simp [h.2.1 (neg_inj.mp (hp.trans hq.symm))]
  · simp only [Bool.false_eq_true, ↓reduceIte] at hp hq
    exact absurd (hq.trans hp.symm) (h.2.2 ℓ₂ ℓ₁)
  · simp only [↓reduceIte, Bool.false_eq_true] at hp hq
    exact absurd (hp.trans hq.symm) (h.2.2 ℓ₁ ℓ₂)
  · simp only [↓reduceIte] at hp hq; simp [h.2.1 (hp.trans hq.symm)]

end Stoichiometry

section FallingProduct

/-- Falling factorial product `∏ j, ∏ a ∈ range (m j), (c j - a)` over `ℝ`. -/
def fallingProd {n : ℕ} (c : Fin n → ℝ) (m : Fin n → ℕ) : ℝ :=
  ∏ j, ∏ a ∈ Finset.range (m j), (c j - (a : ℝ))
theorem fallingProd_def {n : ℕ} (c : Fin n → ℝ) (m : Fin n → ℕ) :
    fallingProd c m = ∏ j, ∏ a ∈ Finset.range (m j), (c j - (a : ℝ)) := by rfl
@[simp, grind =] theorem fallingProd_zero_right {n : ℕ} (c : Fin n → ℝ) :
    fallingProd c 0 = 1 := by simp [fallingProd_def]
/-- Whenever every multiplicity `m j` vanishes, `fallingProd c m = 1`. -/
theorem fallingProd_eq_one_of_eq_zero {n : ℕ} (c : Fin n → ℝ) {m : Fin n → ℕ}
    (hm : ∀ j, m j = 0) : fallingProd c m = 1 := by simp [fallingProd_def, hm]
private lemma prod_range_nat_sub_eq_descFactorial (k r : ℕ) :
    ∏ a ∈ Finset.range r, ((k : ℝ) - (a : ℝ)) = (k.descFactorial r : ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_range_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
    rcases le_or_gt r k with hrk | hkr
    · rw [Nat.cast_sub hrk, mul_comm]
    · simp [Nat.descFactorial_eq_zero_iff_lt.mpr hkr]
/-- Evaluation of `fallingProd` at natural-number counts in terms of `Nat.descFactorial`. -/
theorem fallingProd_natCast {n : ℕ} (u m : Fin n → ℕ) :
    fallingProd (fun j ↦ (u j : ℝ)) m = ∏ j, ((u j).descFactorial (m j) : ℝ) := by
  rw [fallingProd_def]
  exact Finset.prod_congr rfl fun j _ ↦ prod_range_nat_sub_eq_descFactorial (u j) (m j)
/-- `fallingProd` evaluated at any natural-number count vector is always nonnegative. -/
theorem fallingProd_natCast_nonneg {n : ℕ} (u m : Fin n → ℕ) :
    0 ≤ fallingProd (fun j ↦ (u j : ℝ)) m := by
  rw [fallingProd_natCast]; exact Finset.prod_nonneg fun j _ ↦ Nat.cast_nonneg _
/-- At natural-number counts `u`, `fallingProd` vanishes iff some species count is strictly
below the required stoichiometric coefficient. -/
theorem fallingProd_natCast_eq_zero_iff {n : ℕ} (u m : Fin n → ℕ) :
    fallingProd (fun j ↦ (u j : ℝ)) m = 0 ↔ ∃ j, u j < m j := by
  rw [fallingProd_natCast, Finset.prod_eq_zero_iff]; simp [Nat.descFactorial_eq_zero_iff_lt]

end FallingProduct

section ShiftNat

/-- Integer shift of `y : Fin N → ℕ` by `δ : Fin N → ℤ`, returning `some u` when every
coordinate `y j + δ j` is nonnegative and `none` otherwise. -/
def shiftNatOpt {N : ℕ} (y : Fin N → ℕ) (δ : Fin N → ℤ) : Option (Fin N → ℕ) :=
  if ∀ j, 0 ≤ (y j : ℤ) + δ j then some fun j ↦ ((y j : ℤ) + δ j).toNat else none
theorem shiftNatOpt_def {N : ℕ} (y : Fin N → ℕ) (δ : Fin N → ℤ) :
    shiftNatOpt y δ =
      if ∀ j, 0 ≤ (y j : ℤ) + δ j then some fun j ↦ ((y j : ℤ) + δ j).toNat else none := by rfl
/-- Characterization of `shiftNatOpt y δ = some u` as `(u : ℤ) = (y : ℤ) + δ`. -/
theorem shiftNatOpt_eq_some_iff {N : ℕ} (y : Fin N → ℕ) (δ : Fin N → ℤ) (u : Fin N → ℕ) :
    shiftNatOpt y δ = some u ↔ ∀ j, (u j : ℤ) = (y j : ℤ) + δ j := by
  rw [shiftNatOpt_def]; split_ifs with h
  · refine ⟨fun hu j ↦ ?_, fun hu ↦ congrArg some (funext fun j ↦ ?_)⟩
    · rw [← congrFun (Option.some.inj hu) j, Int.toNat_of_nonneg (h j)]
    · have hju := hu j; omega
  · refine ⟨fun hc ↦ by simp at hc, fun hu ↦ absurd (fun j ↦ ?_) h⟩
    rw [← hu j]; exact Int.natCast_nonneg _
/-- Characterization of `shiftNatOpt y δ = none` as nonexistence of a nonnegative integer state
realizing `(y : ℤ) + δ`. -/
theorem shiftNatOpt_eq_none_iff {N : ℕ} (y : Fin N → ℕ) (δ : Fin N → ℤ) :
    shiftNatOpt y δ = none ↔ ¬ ∃ u : Fin N → ℕ, ∀ j, (u j : ℤ) = (y j : ℤ) + δ j := by
  refine ⟨fun h ⟨u, hu⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hs := (shiftNatOpt_eq_some_iff y δ u).mpr hu; rw [h] at hs; simp at hs
  · cases hs : shiftNatOpt y δ with
    | none => rfl
    | some u => exact absurd ⟨u, (shiftNatOpt_eq_some_iff y δ u).mp hs⟩ h

end ShiftNat

/-- Macroscopic mass-action rate constants and Avogadro scaling parameter for `crn`. -/
@[ext]
structure MassActionKinetics {N₁ N₂ M : ℕ} (crn : ChemicalReactionNetwork N₁ N₂ M) where
  /-- Macroscopic forward rate constants `k_{+\ell}`. -/
  kPos : Fin M → ℝ
  /-- Macroscopic backward rate constants `k_{-\ell}`. -/
  kNeg : Fin M → ℝ
  /-- Avogadro constant `N_A > 0`. -/
  avogadro : ℝ
  /-- Nonnegativity of forward rate constants. -/
  hkPos : ∀ ℓ, 0 ≤ kPos ℓ
  /-- Nonnegativity of backward rate constants. -/
  hkNeg : ∀ ℓ, 0 ≤ kNeg ℓ
  /-- Strict positivity of the Avogadro scaling parameter. -/
  havogadro : 0 < avogadro

namespace MassActionKinetics

noncomputable section
variable {N₁ N₂ M : ℕ} {crn : ChemicalReactionNetwork N₁ N₂ M}

/-- Volume-scaled mesoscopic forward rate constant `k_{+\ell} / (V * N_A)^{n_{+\ell} - 1}`, using
integer exponentiation so molecularity `0` yields `(V * N_A)⁻¹`. -/
def mesoscopicRatePos (kin : MassActionKinetics crn) (ℓ : Fin M) (V : ℝ) : ℝ :=
  kin.kPos ℓ / (V * kin.avogadro) ^ ((crn.forwardMolecularity ℓ : ℤ) - 1)
theorem mesoscopicRatePos_def (kin : MassActionKinetics crn) (ℓ : Fin M) (V : ℝ) :
    kin.mesoscopicRatePos ℓ V =
      kin.kPos ℓ / (V * kin.avogadro) ^ ((crn.forwardMolecularity ℓ : ℤ) - 1) := by rfl
/-- Volume-scaled mesoscopic backward rate constant `k_{-\ell} / (V * N_A)^{n_{-\ell} - 1}`. -/
def mesoscopicRateNeg (kin : MassActionKinetics crn) (ℓ : Fin M) (V : ℝ) : ℝ :=
  kin.kNeg ℓ / (V * kin.avogadro) ^ ((crn.backwardMolecularity ℓ : ℤ) - 1)
theorem mesoscopicRateNeg_def (kin : MassActionKinetics crn) (ℓ : Fin M) (V : ℝ) :
    kin.mesoscopicRateNeg ℓ V =
      kin.kNeg ℓ / (V * kin.avogadro) ^ ((crn.backwardMolecularity ℓ : ℤ) - 1) := by rfl
/-- Literal volume-only forward rate constant `k_{+\ell} / V^{n_{+\ell} - 1}` without `N_A`. -/
def mesoscopicRateLiteralPos (kin : MassActionKinetics crn) (ℓ : Fin M) (V : ℝ) : ℝ :=
  kin.kPos ℓ / V ^ ((crn.forwardMolecularity ℓ : ℤ) - 1)
theorem mesoscopicRateLiteralPos_def (kin : MassActionKinetics crn) (ℓ : Fin M) (V : ℝ) :
    kin.mesoscopicRateLiteralPos ℓ V = kin.kPos ℓ / V ^ ((crn.forwardMolecularity ℓ : ℤ) - 1) :=
  by rfl
/-- Literal volume-only backward rate constant `k_{-\ell} / V^{n_{-\ell} - 1}` without `N_A`. -/
def mesoscopicRateLiteralNeg (kin : MassActionKinetics crn) (ℓ : Fin M) (V : ℝ) : ℝ :=
  kin.kNeg ℓ / V ^ ((crn.backwardMolecularity ℓ : ℤ) - 1)
theorem mesoscopicRateLiteralNeg_def (kin : MassActionKinetics crn) (ℓ : Fin M) (V : ℝ) :
    kin.mesoscopicRateLiteralNeg ℓ V =
      kin.kNeg ℓ / V ^ ((crn.backwardMolecularity ℓ : ℤ) - 1) := by rfl
/-- Comparison between `mesoscopicRatePos` and `mesoscopicRateLiteralPos`, isolating
`N_A^{n_{+\ell} - 1}`. -/
theorem mesoscopicRatePos_eq_literal_div (kin : MassActionKinetics crn) (ℓ : Fin M) (V : ℝ) :
    kin.mesoscopicRatePos ℓ V =
      kin.mesoscopicRateLiteralPos ℓ V / kin.avogadro ^ ((crn.forwardMolecularity ℓ : ℤ) - 1) := by
  rw [kin.mesoscopicRatePos_def, kin.mesoscopicRateLiteralPos_def, mul_zpow, div_div]
/-- Comparison between `mesoscopicRateNeg` and `mesoscopicRateLiteralNeg`, isolating
`N_A^{n_{-\ell} - 1}`. -/
theorem mesoscopicRateNeg_eq_literal_div (kin : MassActionKinetics crn) (ℓ : Fin M) (V : ℝ) :
    kin.mesoscopicRateNeg ℓ V =
      kin.mesoscopicRateLiteralNeg ℓ V / kin.avogadro ^ ((crn.backwardMolecularity ℓ : ℤ) - 1) := by
  rw [kin.mesoscopicRateNeg_def, kin.mesoscopicRateLiteralNeg_def, mul_zpow, div_div]
/-- Nonnegativity of `mesoscopicRatePos` for `0 < V`. -/
theorem mesoscopicRatePos_nonneg (kin : MassActionKinetics crn) (ℓ : Fin M) {V : ℝ}
    (hV : 0 < V) : 0 ≤ kin.mesoscopicRatePos ℓ V :=
  div_nonneg (kin.hkPos ℓ) (zpow_pos (mul_pos hV kin.havogadro) _).le
/-- Nonnegativity of `mesoscopicRateNeg` for `0 < V`. -/
theorem mesoscopicRateNeg_nonneg (kin : MassActionKinetics crn) (ℓ : Fin M) {V : ℝ}
    (hV : 0 < V) : 0 ≤ kin.mesoscopicRateNeg ℓ V :=
  div_nonneg (kin.hkNeg ℓ) (zpow_pos (mul_pos hV kin.havogadro) _).le

/-- Mesoscopic forward propensity rate `r_{+\ell}(n^x, n^y; V)` for reaction `ℓ`. -/
def forwardRate (kin : MassActionKinetics crn) (ℓ : Fin M)
    (nx : Fin N₁ → ℝ) (ny : Fin N₂ → ℝ) (V : ℝ) : ℝ :=
  kin.mesoscopicRatePos ℓ V *
    fallingProd nx (fun i ↦ crn.reactantX i ℓ) * fallingProd ny (fun j ↦ crn.reactantY j ℓ)
theorem forwardRate_def (kin : MassActionKinetics crn) (ℓ : Fin M)
    (nx : Fin N₁ → ℝ) (ny : Fin N₂ → ℝ) (V : ℝ) :
    kin.forwardRate ℓ nx ny V = kin.mesoscopicRatePos ℓ V *
      fallingProd nx (fun i ↦ crn.reactantX i ℓ) * fallingProd ny (fun j ↦ crn.reactantY j ℓ) :=
  by rfl
/-- Mesoscopic backward propensity rate `r_{-\ell}(n^x, n^y; V)` for reaction `ℓ`. -/
def backwardRate (kin : MassActionKinetics crn) (ℓ : Fin M)
    (nx : Fin N₁ → ℝ) (ny : Fin N₂ → ℝ) (V : ℝ) : ℝ :=
  kin.mesoscopicRateNeg ℓ V *
    fallingProd nx (fun i ↦ crn.productX i ℓ) * fallingProd ny (fun j ↦ crn.productY j ℓ)
theorem backwardRate_def (kin : MassActionKinetics crn) (ℓ : Fin M)
    (nx : Fin N₁ → ℝ) (ny : Fin N₂ → ℝ) (V : ℝ) :
    kin.backwardRate ℓ nx ny V = kin.mesoscopicRateNeg ℓ V *
      fallingProd nx (fun i ↦ crn.productX i ℓ) * fallingProd ny (fun j ↦ crn.productY j ℓ) :=
  by rfl
/-- Under `IsSingleInputOutput`, `forwardRate` for `ℓ ≠ 0` is independent of `nx`. -/
theorem forwardRate_of_isSingleInputOutput_ne_zero (kin : MassActionKinetics crn)
    (hio : crn.IsSingleInputOutput) {ℓ : Fin M} (hℓ : ℓ.1 ≠ 0)
    (nx : Fin N₁ → ℝ) (ny : Fin N₂ → ℝ) (V : ℝ) :
    kin.forwardRate ℓ nx ny V =
      kin.mesoscopicRatePos ℓ V * fallingProd ny (fun j ↦ crn.reactantY j ℓ) := by
  rw [kin.forwardRate_def, fallingProd_eq_one_of_eq_zero nx (fun i ↦ hio.reactantX_eq_zero i hℓ),
    mul_one]
/-- Under `IsSingleInputOutput`, `backwardRate` for `ℓ.1 + 1 ≠ M` is independent of `nx`. -/
theorem backwardRate_of_isSingleInputOutput_succ_ne (kin : MassActionKinetics crn)
    (hio : crn.IsSingleInputOutput) {ℓ : Fin M} (hℓ : ℓ.1 + 1 ≠ M)
    (nx : Fin N₁ → ℝ) (ny : Fin N₂ → ℝ) (V : ℝ) :
    kin.backwardRate ℓ nx ny V =
      kin.mesoscopicRateNeg ℓ V * fallingProd ny (fun j ↦ crn.productY j ℓ) := by
  rw [kin.backwardRate_def, fallingProd_eq_one_of_eq_zero nx (fun i ↦ hio.productX_eq_zero i hℓ),
    mul_one]
/-- Nonnegativity of `forwardRate` at nonnegative external falling products and `ℕ` counts. -/
theorem forwardRate_nonneg_of_fallingProd_nonneg (kin : MassActionKinetics crn) (ℓ : Fin M)
    {nx : Fin N₁ → ℝ} (hfx : 0 ≤ fallingProd nx (fun i ↦ crn.reactantX i ℓ))
    (ny : Fin N₂ → ℕ) {V : ℝ} (hV : 0 < V) :
    0 ≤ kin.forwardRate ℓ nx (fun j ↦ (ny j : ℝ)) V :=
  mul_nonneg (mul_nonneg (kin.mesoscopicRatePos_nonneg ℓ hV) hfx) (fallingProd_natCast_nonneg ny _)
/-- Nonnegativity of `backwardRate` at nonnegative external falling products and `ℕ` counts. -/
theorem backwardRate_nonneg_of_fallingProd_nonneg (kin : MassActionKinetics crn) (ℓ : Fin M)
    {nx : Fin N₁ → ℝ} (hbx : 0 ≤ fallingProd nx (fun i ↦ crn.productX i ℓ))
    (ny : Fin N₂ → ℕ) {V : ℝ} (hV : 0 < V) :
    0 ≤ kin.backwardRate ℓ nx (fun j ↦ (ny j : ℝ)) V :=
  mul_nonneg (mul_nonneg (kin.mesoscopicRateNeg_nonneg ℓ hV) hbx) (fallingProd_natCast_nonneg ny _)
/-- Nonnegativity of `forwardRate` at natural-number external and internal counts for `0 < V`. -/
theorem forwardRate_nonneg_of_nat (kin : MassActionKinetics crn) (ℓ : Fin M)
    (nx : Fin N₁ → ℕ) (ny : Fin N₂ → ℕ) {V : ℝ} (hV : 0 < V) :
    0 ≤ kin.forwardRate ℓ (fun i ↦ (nx i : ℝ)) (fun j ↦ (ny j : ℝ)) V :=
  kin.forwardRate_nonneg_of_fallingProd_nonneg ℓ (fallingProd_natCast_nonneg nx _) ny hV
/-- Nonnegativity of `backwardRate` at natural-number external and internal counts for `0 < V`. -/
theorem backwardRate_nonneg_of_nat (kin : MassActionKinetics crn) (ℓ : Fin M)
    (nx : Fin N₁ → ℕ) (ny : Fin N₂ → ℕ) {V : ℝ} (hV : 0 < V) :
    0 ≤ kin.backwardRate ℓ (fun i ↦ (nx i : ℝ)) (fun j ↦ (ny j : ℝ)) V :=
  kin.backwardRate_nonneg_of_fallingProd_nonneg ℓ (fallingProd_natCast_nonneg nx _) ny hV

/-- Off-diagonal transition rate kernel on internal molecular count vectors `u v : Fin N₂ → ℕ`,
summing forward and backward mass-action rates over reactions realizing the jump `v - u`. -/
def cmeOffDiagRate (kin : MassActionKinetics crn) (nx : Fin N₁ → ℝ) (V : ℝ)
    (u v : Fin N₂ → ℕ) : ℝ :=
  ∑ ℓ : Fin M,
    ((if (fun j ↦ (v j : ℤ)) = (fun j ↦ (u j : ℤ)) + crn.colY ℓ then
        kin.forwardRate ℓ nx (fun j ↦ (u j : ℝ)) V else 0) +
      (if (fun j ↦ (v j : ℤ)) = (fun j ↦ (u j : ℤ)) - crn.colY ℓ then
        kin.backwardRate ℓ nx (fun j ↦ (u j : ℝ)) V else 0))
theorem cmeOffDiagRate_def (kin : MassActionKinetics crn) (nx : Fin N₁ → ℝ) (V : ℝ)
    (u v : Fin N₂ → ℕ) :
    kin.cmeOffDiagRate nx V u v = ∑ ℓ : Fin M,
      ((if (fun j ↦ (v j : ℤ)) = (fun j ↦ (u j : ℤ)) + crn.colY ℓ then
          kin.forwardRate ℓ nx (fun j ↦ (u j : ℝ)) V else 0) +
        (if (fun j ↦ (v j : ℤ)) = (fun j ↦ (u j : ℤ)) - crn.colY ℓ then
          kin.backwardRate ℓ nx (fun j ↦ (u j : ℝ)) V else 0)) := by rfl
/-- Nonnegativity of `cmeOffDiagRate` for `0 < V` and nonnegative external falling products. -/
theorem cmeOffDiagRate_nonneg_of_fallingProd_nonneg (kin : MassActionKinetics crn)
    {nx : Fin N₁ → ℝ} (hfx : ∀ ℓ, 0 ≤ fallingProd nx (fun i ↦ crn.reactantX i ℓ))
    (hbx : ∀ ℓ, 0 ≤ fallingProd nx (fun i ↦ crn.productX i ℓ))
    {V : ℝ} (hV : 0 < V) (u v : Fin N₂ → ℕ) : 0 ≤ kin.cmeOffDiagRate nx V u v := by
  rw [cmeOffDiagRate_def]; refine Finset.sum_nonneg fun ℓ _ ↦ add_nonneg ?_ ?_
  · split_ifs
    · exact kin.forwardRate_nonneg_of_fallingProd_nonneg ℓ (hfx ℓ) u hV
    · exact le_rfl
  · split_ifs
    · exact kin.backwardRate_nonneg_of_fallingProd_nonneg ℓ (hbx ℓ) u hV
    · exact le_rfl
/-- Nonnegativity of `cmeOffDiagRate` at natural-number external counts when `0 < V`. -/
theorem cmeOffDiagRate_nonneg_of_nat (kin : MassActionKinetics crn) (nx : Fin N₁ → ℕ)
    {V : ℝ} (hV : 0 < V) (u v : Fin N₂ → ℕ) :
    0 ≤ kin.cmeOffDiagRate (fun i ↦ (nx i : ℝ)) V u v :=
  kin.cmeOffDiagRate_nonneg_of_fallingProd_nonneg
    (fun _ ↦ fallingProd_natCast_nonneg nx _) (fun _ ↦ fallingProd_natCast_nonneg nx _) hV u v

/-- Conservative continuous-time Markov generator `Q` of the CME on a finite state set
`S : Finset (Fin N₂ → ℕ)`, built via `ProbabilityTheory.stdRateMatrix`. -/
def cmeGenerator (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (nx : Fin N₁ → ℝ) (V : ℝ) : Matrix S S ℝ :=
  ProbabilityTheory.stdRateMatrix (fun u v : S ↦ kin.cmeOffDiagRate nx V u.1 v.1)
theorem cmeGenerator_def (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (nx : Fin N₁ → ℝ) (V : ℝ) :
    kin.cmeGenerator S nx V =
      ProbabilityTheory.stdRateMatrix (fun u v : S ↦ kin.cmeOffDiagRate nx V u.1 v.1) := by rfl
theorem cmeGenerator_apply_of_ne (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (nx : Fin N₁ → ℝ) (V : ℝ) {u v : S} (huv : u ≠ v) :
    kin.cmeGenerator S nx V u v = kin.cmeOffDiagRate nx V u.1 v.1 :=
  ProbabilityTheory.stdRateMatrix_of_ne (fun a b : S ↦ kin.cmeOffDiagRate nx V a.1 b.1) huv
theorem cmeGenerator_diag (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (nx : Fin N₁ → ℝ) (V : ℝ) (u : S) :
    kin.cmeGenerator S nx V u u = -∑ v ∈ Finset.univ.erase u, kin.cmeOffDiagRate nx V u.1 v.1 :=
  ProbabilityTheory.stdRateMatrix_diag (fun a b : S ↦ kin.cmeOffDiagRate nx V a.1 b.1) u
/-- `cmeGenerator` is a Markov generator when `0 < V` and external falling products are
nonnegative. -/
theorem isMarkovGenerator_cmeGenerator_of_fallingProd_nonneg (kin : MassActionKinetics crn)
    (S : Finset (Fin N₂ → ℕ)) {nx : Fin N₁ → ℝ}
    (hfx : ∀ ℓ, 0 ≤ fallingProd nx (fun i ↦ crn.reactantX i ℓ))
    (hbx : ∀ ℓ, 0 ≤ fallingProd nx (fun i ↦ crn.productX i ℓ))
    {V : ℝ} (hV : 0 < V) : (kin.cmeGenerator S nx V).IsMarkovGenerator :=
  ProbabilityTheory.isMarkovGenerator_stdRateMatrix fun u v ↦
    kin.cmeOffDiagRate_nonneg_of_fallingProd_nonneg hfx hbx hV u.1 v.1
/-- `cmeGenerator` is a Markov generator at natural-number external counts when `0 < V`. -/
theorem isMarkovGenerator_cmeGenerator (kin : MassActionKinetics crn)
    (S : Finset (Fin N₂ → ℕ)) (nx : Fin N₁ → ℕ) {V : ℝ} (hV : 0 < V) :
    (kin.cmeGenerator S (fun i ↦ (nx i : ℝ)) V).IsMarkovGenerator :=
  kin.isMarkovGenerator_cmeGenerator_of_fallingProd_nonneg S
    (fun _ ↦ fallingProd_natCast_nonneg nx _) (fun _ ↦ fallingProd_natCast_nonneg nx _) hV

private lemma sub_eq_of_add_eq {u v : Fin N₂ → ℕ} {δ : Fin N₂ → ℤ}
    (h : (fun j ↦ (v j : ℤ)) = (fun j ↦ (u j : ℤ)) + δ) :
    (fun j ↦ (v j : ℤ)) - (fun j ↦ (u j : ℤ)) = δ := by
  ext j; have hj := congrFun h j; dsimp at hj ⊢; omega

private lemma eq_zero_of_add_self {u : Fin N₂ → ℕ} {δ : Fin N₂ → ℤ}
    (h : (fun j ↦ (u j : ℤ)) = (fun j ↦ (u j : ℤ)) + δ) : δ = 0 := by
  ext j; have hj := congrFun h j; dsimp at hj ⊢; omega

private lemma cmeOffDiagRate_signedCol (kin : MassActionKinetics crn)
    (huniq : crn.HasDistinctSignedInternalColumns) (nx : Fin N₁ → ℝ) (V : ℝ)
    {u v : Fin N₂ → ℕ} (ℓ : Fin M) (b : Bool)
    (hstep : (fun j ↦ (v j : ℤ)) =
      (fun j ↦ (u j : ℤ)) + if b then crn.colY ℓ else -crn.colY ℓ) :
    kin.cmeOffDiagRate nx V u v =
      if b then kin.forwardRate ℓ nx (fun j ↦ (u j : ℝ)) V
      else kin.backwardRate ℓ nx (fun j ↦ (u j : ℝ)) V := by
  set δ := (fun j ↦ (v j : ℤ)) - (fun j ↦ (u j : ℤ))
  have hδ : (if (ℓ, b).2 then crn.colY (ℓ, b).1 else -crn.colY (ℓ, b).1) = δ :=
    (sub_eq_of_add_eq hstep).symm
  rw [cmeOffDiagRate_def, Finset.sum_eq_single ℓ]
  · cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      have hsub : (fun j ↦ (v j : ℤ)) = (fun j ↦ (u j : ℤ)) - crn.colY ℓ := by
        simpa [sub_eq_add_neg] using hstep
      have hno : (fun j ↦ (v j : ℤ)) ≠ (fun j ↦ (u j : ℤ)) + crn.colY ℓ := fun hpos ↦ by
        simpa using huniq.unique_signed_reaction (p := (ℓ, true)) (q := (ℓ, false))
          (sub_eq_of_add_eq hpos).symm hδ
      rw [ite_eq_right hno, ite_eq_left hsub, zero_add]
    · simp only [↓reduceIte] at hstep ⊢
      have hno : (fun j ↦ (v j : ℤ)) ≠ (fun j ↦ (u j : ℤ)) - crn.colY ℓ := fun hneg ↦ by
        have hneg' : (fun j ↦ (v j : ℤ)) = (fun j ↦ (u j : ℤ)) + -crn.colY ℓ := by
          simpa [sub_eq_add_neg] using hneg
        simpa using huniq.unique_signed_reaction (p := (ℓ, false)) (q := (ℓ, true))
          (sub_eq_of_add_eq hneg').symm hδ
      rw [ite_eq_left hstep, ite_eq_right hno, add_zero]
  · intro m _ hmℓ
    have h1 : (fun j ↦ (v j : ℤ)) ≠ (fun j ↦ (u j : ℤ)) + crn.colY m := fun hpos ↦
      hmℓ (congrArg Prod.fst (huniq.unique_signed_reaction (p := (m, true)) (q := (ℓ, b))
        (sub_eq_of_add_eq hpos).symm hδ))
    have h2 : (fun j ↦ (v j : ℤ)) ≠ (fun j ↦ (u j : ℤ)) - crn.colY m := fun hneg ↦ by
      have hneg' : (fun j ↦ (v j : ℤ)) = (fun j ↦ (u j : ℤ)) + -crn.colY m := by
        simpa [sub_eq_add_neg] using hneg
      exact hmℓ (congrArg Prod.fst (huniq.unique_signed_reaction (p := (m, false)) (q := (ℓ, b))
        (sub_eq_of_add_eq hneg').symm hδ))
    rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  · intro hmem; exact absurd (Finset.mem_univ ℓ) hmem

/-- Under `HasDistinctSignedInternalColumns`, `cmeOffDiagRate` at `+colY ℓ` equals
`forwardRate ℓ`. -/
theorem cmeOffDiagRate_add_colY (kin : MassActionKinetics crn)
    (huniq : crn.HasDistinctSignedInternalColumns) (nx : Fin N₁ → ℝ) (V : ℝ)
    {u v : Fin N₂ → ℕ} {ℓ : Fin M}
    (hstep : (fun j ↦ (v j : ℤ)) = (fun j ↦ (u j : ℤ)) + crn.colY ℓ) :
    kin.cmeOffDiagRate nx V u v = kin.forwardRate ℓ nx (fun j ↦ (u j : ℝ)) V := by
  simpa using kin.cmeOffDiagRate_signedCol huniq nx V ℓ true (by simpa using hstep)
/-- Under `HasDistinctSignedInternalColumns`, `cmeOffDiagRate` at `-colY ℓ` equals
`backwardRate ℓ`. -/
theorem cmeOffDiagRate_sub_colY (kin : MassActionKinetics crn)
    (huniq : crn.HasDistinctSignedInternalColumns) (nx : Fin N₁ → ℝ) (V : ℝ)
    {u v : Fin N₂ → ℕ} {ℓ : Fin M}
    (hstep : (fun j ↦ (v j : ℤ)) = (fun j ↦ (u j : ℤ)) - crn.colY ℓ) :
    kin.cmeOffDiagRate nx V u v = kin.backwardRate ℓ nx (fun j ↦ (u j : ℝ)) V := by
  simpa using kin.cmeOffDiagRate_signedCol huniq nx V ℓ false
    (by simpa [sub_eq_add_neg] using hstep)
/-- `cmeOffDiagRate` vanishes whenever `v - u` matches no signed column `±colY ℓ`. -/
theorem cmeOffDiagRate_eq_zero_of_ne (kin : MassActionKinetics crn) (nx : Fin N₁ → ℝ) (V : ℝ)
    {u v : Fin N₂ → ℕ}
    (hfwd : ∀ ℓ, (fun j ↦ (v j : ℤ)) ≠ (fun j ↦ (u j : ℤ)) + crn.colY ℓ)
    (hbwd : ∀ ℓ, (fun j ↦ (v j : ℤ)) ≠ (fun j ↦ (u j : ℤ)) - crn.colY ℓ) :
    kin.cmeOffDiagRate nx V u v = 0 := by
  rw [kin.cmeOffDiagRate_def]
  exact Finset.sum_eq_zero fun ℓ _ ↦ by
    rw [ite_eq_right (hfwd ℓ), ite_eq_right (hbwd ℓ), add_zero]
/-- Under `HasDistinctSignedInternalColumns`, the generator entry from `u` to `v = u + colY ℓ`
equals `forwardRate ℓ`. -/
theorem cmeGenerator_apply_add_colY (kin : MassActionKinetics crn)
    (huniq : crn.HasDistinctSignedInternalColumns) (S : Finset (Fin N₂ → ℕ))
    (nx : Fin N₁ → ℝ) (V : ℝ) {u v : S} {ℓ : Fin M}
    (hstep : (fun j ↦ (v.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) + crn.colY ℓ) :
    kin.cmeGenerator S nx V u v = kin.forwardRate ℓ nx (fun j ↦ (u.1 j : ℝ)) V := by
  have huv : u ≠ v := fun heq ↦ by
    subst heq; exact huniq.colY_ne_zero ℓ (eq_zero_of_add_self hstep)
  rw [kin.cmeGenerator_apply_of_ne _ _ _ huv, kin.cmeOffDiagRate_add_colY huniq _ _ hstep]
/-- Under `HasDistinctSignedInternalColumns`, the generator entry from `u` to `v = u - colY ℓ`
equals `backwardRate ℓ`. -/
theorem cmeGenerator_apply_sub_colY (kin : MassActionKinetics crn)
    (huniq : crn.HasDistinctSignedInternalColumns) (S : Finset (Fin N₂ → ℕ))
    (nx : Fin N₁ → ℝ) (V : ℝ) {u v : S} {ℓ : Fin M}
    (hstep : (fun j ↦ (v.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) - crn.colY ℓ) :
    kin.cmeGenerator S nx V u v = kin.backwardRate ℓ nx (fun j ↦ (u.1 j : ℝ)) V := by
  have huv : u ≠ v := fun heq ↦ by
    subst heq
    have hstep' : (fun j ↦ (u.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) + -crn.colY ℓ := by
      simpa [sub_eq_add_neg] using hstep
    exact huniq.colY_ne_zero ℓ (neg_eq_zero.mp (eq_zero_of_add_self hstep'))
  rw [kin.cmeGenerator_apply_of_ne _ _ _ huv, kin.cmeOffDiagRate_sub_colY huniq _ _ hstep]
/-- Any off-diagonal generator entry not matching `±colY ℓ` vanishes. -/
theorem cmeGenerator_apply_eq_zero_of_ne (kin : MassActionKinetics crn)
    (S : Finset (Fin N₂ → ℕ)) (nx : Fin N₁ → ℝ) (V : ℝ) {u v : S} (huv : u ≠ v)
    (hfwd : ∀ ℓ, (fun j ↦ (v.1 j : ℤ)) ≠ (fun j ↦ (u.1 j : ℤ)) + crn.colY ℓ)
    (hbwd : ∀ ℓ, (fun j ↦ (v.1 j : ℤ)) ≠ (fun j ↦ (u.1 j : ℤ)) - crn.colY ℓ) :
    kin.cmeGenerator S nx V u v = 0 := by
  rw [kin.cmeGenerator_apply_of_ne _ _ _ huv, kin.cmeOffDiagRate_eq_zero_of_ne _ _ hfwd hbwd]

/-- Right-hand side of the chemical master equation (CME) at internal molecular count state `y`,
summing incoming and outgoing mass-action probability fluxes over all reactions. -/
def cmeRHS (kin : MassActionKinetics crn) (p : (Fin N₂ → ℕ) → ℝ)
    (nx : Fin N₁ → ℝ) (V : ℝ) (y : Fin N₂ → ℕ) : ℝ :=
  ∑ ℓ : Fin M,
    ((match shiftNatOpt y (-crn.colY ℓ) with
      | some u => kin.forwardRate ℓ nx (fun j ↦ (u j : ℝ)) V * p u | none => 0) -
     (kin.forwardRate ℓ nx (fun j ↦ (y j : ℝ)) V +
        kin.backwardRate ℓ nx (fun j ↦ (y j : ℝ)) V) * p y +
     (match shiftNatOpt y (crn.colY ℓ) with
      | some u => kin.backwardRate ℓ nx (fun j ↦ (u j : ℝ)) V * p u | none => 0))
theorem cmeRHS_def (kin : MassActionKinetics crn) (p : (Fin N₂ → ℕ) → ℝ)
    (nx : Fin N₁ → ℝ) (V : ℝ) (y : Fin N₂ → ℕ) :
    kin.cmeRHS p nx V y = ∑ ℓ : Fin M,
      ((match shiftNatOpt y (-crn.colY ℓ) with
        | some u => kin.forwardRate ℓ nx (fun j ↦ (u j : ℝ)) V * p u | none => 0) -
       (kin.forwardRate ℓ nx (fun j ↦ (y j : ℝ)) V +
          kin.backwardRate ℓ nx (fun j ↦ (y j : ℝ)) V) * p y +
       (match shiftNatOpt y (crn.colY ℓ) with
        | some u => kin.backwardRate ℓ nx (fun j ↦ (u j : ℝ)) V * p u | none => 0)) := by rfl

private lemma natVec_eq_of_add_eq {u₁ u₂ v : Fin N₂ → ℕ} {δ : Fin N₂ → ℤ}
    (h1 : (fun j ↦ (u₁ j : ℤ)) = (fun j ↦ (v j : ℤ)) + δ)
    (h2 : (fun j ↦ (u₂ j : ℤ)) = (fun j ↦ (v j : ℤ)) + δ) : u₁ = u₂ := by
  ext j; exact Int.ofNat.inj ((congrFun h1 j).trans (congrFun h2 j).symm)

private lemma natVec_eq_of_sub_eq {u₁ u₂ v : Fin N₂ → ℕ} {δ : Fin N₂ → ℤ}
    (h1 : (fun j ↦ (v j : ℤ)) = (fun j ↦ (u₁ j : ℤ)) + δ)
    (h2 : (fun j ↦ (v j : ℤ)) = (fun j ↦ (u₂ j : ℤ)) + δ) : u₁ = u₂ := by
  ext j; exact Int.ofNat.inj (add_right_cancel ((congrFun h1 j).symm.trans (congrFun h2 j)))

private lemma sum_erase_out_step (S : Finset (Fin N₂ → ℕ)) (y : S) (r : ℝ) (δ : Fin N₂ → ℤ)
    (hclosed : r ≠ 0 → ∃ w ∈ S, (fun j ↦ (w j : ℤ)) = (fun j ↦ (y.1 j : ℤ)) + δ) :
    (∑ w ∈ Finset.univ.erase y,
      if (fun j ↦ (w.1 j : ℤ)) = (fun j ↦ (y.1 j : ℤ)) + δ then r else 0) =
      if δ = 0 then 0 else r := by
  by_cases hδ : δ = 0
  · rw [ite_eq_left hδ]
    exact Finset.sum_eq_zero fun w hw ↦ ite_eq_right fun heq ↦
      (Finset.mem_erase.mp hw).1 (Subtype.ext (natVec_eq_of_add_eq heq (by simp [hδ])))
  · rw [ite_eq_right hδ]; by_cases hr : r = 0
    · simp [hr]
    · obtain ⟨w₀, hw₀, hstep⟩ := hclosed hr
      have hw'_mem : (⟨w₀, hw₀⟩ : S) ∈ Finset.univ.erase y := Finset.mem_erase.mpr
        ⟨fun heq ↦ hδ (eq_zero_of_add_self (by rwa [← congrArg Subtype.val heq] at hstep)),
          Finset.mem_univ _⟩
      rw [Finset.sum_eq_single ⟨w₀, hw₀⟩
        (fun w _ hww' ↦ ite_eq_right fun heq ↦ hww' (Subtype.ext (natVec_eq_of_add_eq heq hstep)))
        (fun hnot ↦ absurd hw'_mem hnot), ite_eq_left hstep]

private lemma sum_erase_in_step (S : Finset (Fin N₂ → ℕ)) (p : (Fin N₂ → ℕ) → ℝ)
    (hsupp : ∀ u, u ∉ S → p u = 0) (r : (Fin N₂ → ℕ) → ℝ) (δ : Fin N₂ → ℤ) (y : S) :
    (∑ u ∈ Finset.univ.erase y,
      p u.1 * (if (fun j ↦ (y.1 j : ℤ)) = (fun j ↦ (u.1 j : ℤ)) + δ then r u.1 else 0)) =
      if δ = 0 then 0 else
        match shiftNatOpt y.1 (-δ) with | some u => r u * p u | none => 0 := by
  by_cases hδ : δ = 0
  · rw [ite_eq_left hδ]; refine Finset.sum_eq_zero fun u hu ↦ ?_
    rw [ite_eq_right fun heq ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext
      (natVec_eq_of_add_eq (u₁ := y.1) (u₂ := u.1) (v := u.1) (δ := δ)
        heq (by ext j; simp [hδ])).symm), mul_zero]
  · rw [ite_eq_right hδ]; cases hs : shiftNatOpt y.1 (-δ) with
    | none =>
      have hnone := (shiftNatOpt_eq_none_iff y.1 (-δ)).mp hs
      exact Finset.sum_eq_zero fun u _ ↦ by
        rw [ite_eq_right fun heq ↦ hnone ⟨u.1, fun j ↦ by
          have hj := congrFun heq j; dsimp at hj ⊢; omega⟩, mul_zero]
    | some u₀ =>
      have hu₀ := (shiftNatOpt_eq_some_iff y.1 (-δ) u₀).mp hs
      have hstep₀ : (fun j ↦ (y.1 j : ℤ)) = (fun j ↦ (u₀ j : ℤ)) + δ := by
        ext j; have hj := hu₀ j; dsimp at hj ⊢; omega
      by_cases hu₀S : u₀ ∈ S
      · have hu'_mem : (⟨u₀, hu₀S⟩ : S) ∈ Finset.univ.erase y := Finset.mem_erase.mpr
          ⟨fun heq ↦ hδ (eq_zero_of_add_self (by rwa [← congrArg Subtype.val heq] at hstep₀)),
            Finset.mem_univ _⟩
        rw [Finset.sum_eq_single ⟨u₀, hu₀S⟩
          (fun u _ huu' ↦ by
            rw [ite_eq_right fun heq ↦ huu' (Subtype.ext (natVec_eq_of_sub_eq heq hstep₀)),
              mul_zero])
          (fun hnot ↦ absurd hu'_mem hnot), ite_eq_left hstep₀, mul_comm]
      · dsimp only; rw [hsupp u₀ hu₀S, mul_zero]
        exact Finset.sum_eq_zero fun u _ ↦ by
          rw [ite_eq_right fun heq ↦ hu₀S (by
            rw [← natVec_eq_of_sub_eq heq hstep₀]; exact u.2), mul_zero]

/-- On any finite subset `S : Finset (Fin N₂ → ℕ)` closed under positive-rate transitions and for
any function `p : (Fin N₂ → ℕ) → ℝ` supported on `S`, `cmeRHS` at `y ∈ S` coincides with left
matrix-vector multiplication `p ᵥ* cmeGenerator`. -/
theorem cmeRHS_eq_vecMul_cmeGenerator (kin : MassActionKinetics crn) (S : Finset (Fin N₂ → ℕ))
    (p : (Fin N₂ → ℕ) → ℝ) (hsupp : ∀ u, u ∉ S → p u = 0) (nx : Fin N₁ → ℝ) (V : ℝ)
    (hclosedFwd : ∀ u ∈ S, ∀ ℓ : Fin M,
      kin.forwardRate ℓ nx (fun j ↦ (u j : ℝ)) V ≠ 0 →
        ∃ w ∈ S, (fun j ↦ (w j : ℤ)) = (fun j ↦ (u j : ℤ)) + crn.colY ℓ)
    (hclosedBwd : ∀ u ∈ S, ∀ ℓ : Fin M,
      kin.backwardRate ℓ nx (fun j ↦ (u j : ℝ)) V ≠ 0 →
        ∃ w ∈ S, (fun j ↦ (w j : ℤ)) = (fun j ↦ (u j : ℤ)) - crn.colY ℓ)
    (y : S) :
    kin.cmeRHS p nx V y.1 = ((fun u : S ↦ p u.1) ᵥ* kin.cmeGenerator S nx V) y := by
  rw [Matrix.vecMul, dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ y),
    cmeGenerator_diag, cmeRHS_def]
  have hoff : (∑ u ∈ Finset.univ.erase y, p u.1 * kin.cmeGenerator S nx V u y) =
      ∑ u ∈ Finset.univ.erase y, p u.1 * kin.cmeOffDiagRate nx V u.1 y.1 :=
    Finset.sum_congr rfl fun u hu ↦ by
      rw [cmeGenerator_apply_of_ne _ _ _ _ (Finset.mem_erase.mp hu).1]
  have hout : (∑ w ∈ Finset.univ.erase y, kin.cmeOffDiagRate nx V y.1 w.1) =
      ∑ ℓ : Fin M,
        ((if crn.colY ℓ = 0 then 0 else kin.forwardRate ℓ nx (fun j ↦ (y.1 j : ℝ)) V) +
          (if crn.colY ℓ = 0 then 0 else kin.backwardRate ℓ nx (fun j ↦ (y.1 j : ℝ)) V)) := by
    simp_rw [cmeOffDiagRate_def]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; rw [Finset.sum_add_distrib]
    have hof := sum_erase_out_step S y (kin.forwardRate ℓ nx (fun j ↦ (y.1 j : ℝ)) V)
      (crn.colY ℓ) (hclosedFwd y.1 y.2 ℓ)
    have hob := sum_erase_out_step S y (kin.backwardRate ℓ nx (fun j ↦ (y.1 j : ℝ)) V)
      (-crn.colY ℓ) (by simpa [sub_eq_add_neg] using hclosedBwd y.1 y.2 ℓ)
    simp only [sub_eq_add_neg, neg_eq_zero] at hof hob ⊢; rw [hof, hob]
  have hin : (∑ u ∈ Finset.univ.erase y, p u.1 * kin.cmeOffDiagRate nx V u.1 y.1) =
      ∑ ℓ : Fin M,
        ((if crn.colY ℓ = 0 then 0 else
            match shiftNatOpt y.1 (-crn.colY ℓ) with
            | some u => kin.forwardRate ℓ nx (fun j ↦ (u j : ℝ)) V * p u | none => 0) +
          (if crn.colY ℓ = 0 then 0 else
            match shiftNatOpt y.1 (crn.colY ℓ) with
            | some u => kin.backwardRate ℓ nx (fun j ↦ (u j : ℝ)) V * p u | none => 0)) := by
    simp_rw [cmeOffDiagRate_def, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; simp_rw [mul_add]; rw [Finset.sum_add_distrib]
    have hf := sum_erase_in_step S p hsupp (fun u ↦ kin.forwardRate ℓ nx (fun j ↦ (u j : ℝ)) V)
      (crn.colY ℓ) y
    have hb := sum_erase_in_step S p hsupp (fun u ↦ kin.backwardRate ℓ nx (fun j ↦ (u j : ℝ)) V)
      (-crn.colY ℓ) y
    simp only [sub_eq_add_neg, neg_neg, neg_eq_zero] at hf hb ⊢; rw [hf, hb]
  rw [hoff, hout, hin, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hcol : crn.colY ℓ = 0
  · have hs (δ : Fin N₂ → ℤ) (hδ : δ = 0) : shiftNatOpt y.1 δ = some y.1 :=
      (shiftNatOpt_eq_some_iff y.1 δ y.1).mpr fun j ↦ by simp [hδ]
    rw [ite_eq_left hcol, ite_eq_left hcol, ite_eq_left hcol, ite_eq_left hcol,
      hs _ (neg_eq_zero.mpr hcol), hs _ hcol]; ring
  · rw [ite_eq_right hcol, ite_eq_right hcol, ite_eq_right hcol, ite_eq_right hcol]
    cases shiftNatOpt y.1 (-crn.colY ℓ) <;> cases shiftNatOpt y.1 (crn.colY ℓ) <;> ring

end
end MassActionKinetics

section Witnesses

/-- Non-degenerate open three-cycle catalytic network with `N₁ = 2` external species, `N₂ = 3`
internal species, and `M = 3` reactions:
`R₁ : X₁ + Y₁ ⇌ Y₂`, `R₂ : Y₂ ⇌ Y₃`, `R₃ : Y₃ ⇌ Y₁ + X₂`. -/
@[expose] def catalyticThreeCycleCRN : ChemicalReactionNetwork 2 3 3 where
  reactantX := Matrix.of fun i ℓ ↦ if i = 0 ∧ ℓ = 0 then 1 else 0
  productX := Matrix.of fun i ℓ ↦ if i = 1 ∧ ℓ = 2 then 1 else 0
  reactantY := Matrix.of fun j ℓ ↦ if j.1 = ℓ.1 then 1 else 0
  productY := Matrix.of fun j ℓ ↦ if j.1 = (ℓ.1 + 1) % 3 then 1 else 0
/-- Canonical three-state internal counting space `{(1,0,0), (0,1,0), (0,0,1)}` for
`catalyticThreeCycleCRN`. -/
@[expose] def catalyticThreeCycleStates : Finset (Fin 3 → ℕ) :=
  {fun j ↦ if j = 0 then 1 else 0, fun j ↦ if j = 1 then 1 else 0, fun j ↦ if j = 2 then 1 else 0}
@[simp, grind =] theorem mem_catalyticThreeCycleStates_iff (x : Fin 3 → ℕ) :
    x ∈ catalyticThreeCycleStates ↔
      x = (fun j ↦ if j = 0 then 1 else 0) ∨
        x = (fun j ↦ if j = 1 then 1 else 0) ∨
        x = (fun j ↦ if j = 2 then 1 else 0) := by
  simp [catalyticThreeCycleStates]
/-- `catalyticThreeCycleCRN` satisfies `IsSingleInputOutput`. -/
theorem isSingleInputOutput_catalyticThreeCycleCRN :
    catalyticThreeCycleCRN.IsSingleInputOutput := by
  rw [isSingleInputOutput_iff]
  refine ⟨fun i ℓ hℓ ↦ ?_, fun i ℓ hℓ ↦ ?_⟩ <;>
    fin_cases i <;> fin_cases ℓ <;> simp_all [catalyticThreeCycleCRN]
/-- `catalyticThreeCycleCRN` satisfies `HasDistinctSignedInternalColumns`. -/
theorem hasDistinctSignedInternalColumns_catalyticThreeCycleCRN :
    catalyticThreeCycleCRN.HasDistinctSignedInternalColumns := by
  rw [hasDistinctSignedInternalColumns_iff]
  refine ⟨by decide, fun ℓ₁ ℓ₂ h ↦ ?_, by decide⟩
  fin_cases ℓ₁ <;> fin_cases ℓ₂ <;> first | rfl | exact absurd h (by decide)
/-- For any mass-action kinetics on `catalyticThreeCycleCRN`, natural-number external counts `nx`,
and positive volume `0 < V`, the CME generator on `catalyticThreeCycleStates` is a conservative
Markov generator. -/
theorem isMarkovGenerator_cmeGenerator_catalyticThreeCycle
    (kin : MassActionKinetics catalyticThreeCycleCRN) (nx : Fin 2 → ℕ) {V : ℝ} (hV : 0 < V) :
    (kin.cmeGenerator catalyticThreeCycleStates (fun i ↦ (nx i : ℝ)) V).IsMarkovGenerator :=
  kin.isMarkovGenerator_cmeGenerator catalyticThreeCycleStates nx hV
/-- Separation witness: `HasDistinctStoichColumns` does not imply
`HasDistinctSignedInternalColumns`. -/
theorem exists_hasDistinctStoichColumns_not_hasDistinctSignedInternalColumns :
    ∃ crn : ChemicalReactionNetwork 1 2 2,
      crn.HasDistinctStoichColumns ∧ ¬ crn.HasDistinctSignedInternalColumns := by
  let crn : ChemicalReactionNetwork 1 2 2 :=
    { reactantX := Matrix.of fun _ ℓ ↦ if ℓ = 0 then 1 else 0, productX := 0
      reactantY := Matrix.of fun j _ ↦ if j = 0 then 1 else 0
      productY := Matrix.of fun j _ ↦ if j = 1 then 1 else 0 }
  refine ⟨crn, fun ℓ₁ ℓ₂ hcol ↦ ?_, fun h ↦ ?_⟩
  · fin_cases ℓ₁ <;> fin_cases ℓ₂ <;>
      first | rfl | exact absurd (congrFun hcol (Sum.inl 0)) (by simp [crn])
  · have heq : (0 : Fin 2) = 1 := h.2.1 (funext fun j ↦ by fin_cases j <;> simp [crn])
    exact absurd heq (by decide)

end Witnesses
end ChemicalReactionNetwork
end Papers.arxiv_2111_07497
