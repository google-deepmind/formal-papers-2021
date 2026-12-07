module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Andrews, Michael A. Forbes, "Ideals,
   Determinants, and Straightening: Proving and Using Lower Bounds for Polynomial Ideals",
   arXiv:2112.00792, https://arxiv.org/abs/2112.00792, DOI:
   https://doi.org/10.1145/3519935.3520025. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_00792.LowDepthPIT
import Papers.arxiv_2112_00792.BorderLST
import Mathlib.RingTheory.LaurentSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hardness Versus Randomness for Formulas (Section 7)

This module formalizes Section 7 of Andrews–Forbes (`arXiv:2112.00792`):
* `det_ideal_to_canonBidet_formula` & `det_ideal_to_canonBidet_homFormula`: reducing any border
  (general or homogeneous) formula for a nonzero polynomial in `determinantalIdeal F M M r` to a
  border (general or homogeneous) formula for a canonical bideterminant `(K_σ | K_σ)(X)` with
  `r ≤ σ.headD 0` via `BideterminantReduction.reduction_to_single_bideterminant`.
* `formula_matrix_generator` & `homFormula_matrix_generator`
  (**Lemma `lem:formula matrix generator`**): over any field `F`, lower bounds on the border
  (general or homogeneous) formula complexity of canonical bideterminants yield matrix hitting set
  generators for `borderFormulaClass` and `borderHomFormulaClass`.
* `iterMatrixGenFormula`: explicit homogeneous `ΣΠ` formulas for each coordinate of
  `iterMatrixGen`.
* `formula_recursion_superpoly_lb` & `homFormula_recursion_superpoly_lb`
  (**Proposition `prop:formula recursion superpoly lb`**): over any field `F`, super-polynomial
  border (general or homogeneous) formula lower bounds for canonical bideterminants yield recursive
  hitting set generators `G_k` with all four claimed properties.
* `formula_hardness_randomness` (**Theorem `thm:formula hardness-randomness`**): over any
  characteristic-zero field `F`, super-polynomial border formula lower bounds for any polynomial
  family computable by polynomial-size layered ABPs imply the full hitting set generator conclusion
  of Proposition `prop:formula recursion superpoly lb`.
-/

public section

namespace Papers.arxiv_2112_00792

open MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic
open scoped LaurentSeries LaurentPolynomial

/-! ### 1. Reducing Border (Homogeneous) Formulas in `determinantalIdeal` to `(K_σ | K_σ)` -/

section FormulaMatrixGen

/-- Converting `evalMatLaurent L R_mat f` to `MvPolynomial (Fin M × Fin M) F⸨X⸩` via
`LaurentPolynomial.toLaurentSeries` yields homogeneous linear substitutions whose leading term
approximates `(K_σ | K_σ)(X)`. -/
private theorem reduction_to_canonBidet_depthThree {F : Type*} [Field F] {M r : ℕ}
    {f : MvPolynomial (Fin M × Fin M) F}
    (hf_mem : f ∈ determinantalIdeal F M M r) (hf_ne : f ≠ 0) :
    ∃ (σ : List ℕ) (Φ : DepthThreeOracleCircuit F⸨X⸩ (Fin M × Fin M) (Fin M × Fin M)),
      IsPartition σ ∧ (∀ x ∈ σ, x ≤ M) ∧ r ≤ σ.headD 0 ∧
      Φ.topConst = 0 ∧
      (∀ p, (Φ.bottomForms p).IsHomogeneous 1) ∧
      Approximates (Φ.eval (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f))
        (bidet F (canonTab M σ) (canonTab M σ)) := by
  obtain ⟨L, R_mat, q, α, σ, _, _, hα_ne, hpart, hbd, hwidth, hcoeff⟩ :=
    reduction_to_single_bideterminant hf_mem hf_ne
  let toLS : F[T;T⁻¹] →+* F⸨X⸩ := LaurentPolynomial.toLaurentSeries
  let bottom : Fin M × Fin M → MvPolynomial (Fin M × Fin M) F⸨X⸩ := fun p =>
    ∑ i : Fin M, ∑ j : Fin M,
      MvPolynomial.C (toLS (L p.1 i * R_mat j p.2)) * MvPolynomial.X (i, j)
  have hbottom_hom : ∀ p, (bottom p).IsHomogeneous 1 := fun p =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ =>
      MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => by
        have hm := (MvPolynomial.isHomogeneous_C (Fin M × Fin M)
          (toLS (L p.1 i * R_mat j p.2))).mul (MvPolynomial.isHomogeneous_X F⸨X⸩ (i, j))
        rwa [zero_add] at hm
  let Φ : DepthThreeOracleCircuit F⸨X⸩ (Fin M × Fin M) (Fin M × Fin M) :=
    { bottomForms := bottom
      bottomForms_deg := fun p => (hbottom_hom p).totalDegree_le
      topCoeff := HahnSeries.single (-q) α⁻¹
      topConst := 0 }
  refine ⟨σ, Φ, hpart, fun x hx => le_trans (hbd x hx) (min_le_left M M), hwidth, rfl,
    hbottom_hom, ?_⟩
  -- Relate `aeval bottom (map HahnSeries.C f)` to `evalMatLaurent L R_mat f` via termwise Laurent
  -- series expansion.
  let s : (MvPolynomial (Fin M × Fin M) F)[T;T⁻¹] := evalMatLaurent L R_mat f
  let ψ : (MvPolynomial (Fin M × Fin M) F)[T;T⁻¹] →+* MvPolynomial (Fin M × Fin M) F⸨X⸩ :=
    AddMonoidAlgebra.liftNCRingHom
      (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩))
      { toFun := fun z : Multiplicative ℤ =>
          MvPolynomial.C (HahnSeries.single (Multiplicative.toAdd z) (1 : F))
        map_one' := by
          rw [toAdd_one, ← HahnSeries.C_apply, map_one, map_one]
        map_mul' := fun a b => by
          simp only [toAdd_mul, ← map_mul, HahnSeries.single_mul_single, one_mul] }
      (fun _ _ => Commute.all _ _)
  have hψ_C : ∀ p : MvPolynomial (Fin M × Fin M) F,
      ψ (LaurentPolynomial.C p) = MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) p := fun p => by
    dsimp only [ψ]
    change AddMonoidAlgebra.liftNCRingHom _ _ _ (AddMonoidAlgebra.single (0 : ℤ) p) = _
    rw [AddMonoidAlgebra.liftNCRingHom_single]
    simp
  have hψ_map : ∀ u : F[T;T⁻¹],
      ψ (AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.C (R := F) (σ := Fin M × Fin M)) u) =
        MvPolynomial.C (toLS u) := by
    intro u
    induction u using LaurentPolynomial.induction_on' with
    | C_mul_T z r =>
      have hCT : LaurentPolynomial.C r * LaurentPolynomial.T z =
          AddMonoidAlgebra.single z r := by
        change AddMonoidAlgebra.single (0 : ℤ) r * AddMonoidAlgebra.single z 1 = _
        rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
      have hs1 : AddMonoidAlgebra.mapRingHom ℤ (MvPolynomial.C (R := F) (σ := Fin M × Fin M))
          (LaurentPolynomial.C r * LaurentPolynomial.T z) =
          AddMonoidAlgebra.single z (MvPolynomial.C r) := by
        rw [hCT, AddMonoidAlgebra.mapRingHom_single]
      have htoLS : toLS (LaurentPolynomial.C r * LaurentPolynomial.T z) =
          HahnSeries.single z r := by
        ext t
        rw [hCT]
        change (LaurentPolynomial.toLaurentSeries (AddMonoidAlgebra.single z r)).coeff t = _
        rw [LaurentPolynomial.coeff_toLaurentSeries, HahnSeries.coeff_single]
        change (Finsupp.single z r) t = _
        by_cases ht : t = z
        · subst ht; simp
        · rw [Finsupp.single_eq_of_ne ht]; simp [ht]
      rw [hs1, htoLS]
      dsimp only [ψ]
      rw [AddMonoidAlgebra.liftNCRingHom_single]
      simp only [MonoidHom.coe_mk, OneHom.coe_mk, MvPolynomial.map_C, ← map_mul,
        HahnSeries.C_apply, HahnSeries.single_mul_single, mul_one, zero_add]
      rfl
    | add u v ihu ihv =>
      rw [map_add, map_add, ihu, ihv, map_add, map_add]
  have heval_eq : MvPolynomial.aeval bottom (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f) =
      ψ s := by
    change ((MvPolynomial.aeval bottom).toRingHom.comp
      (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩))) f =
      (ψ.comp (evalMatLaurent L R_mat)) f
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalMatLaurent_def, hψ_C, MvPolynomial.algebraMap_eq]
    · intro p
      simp only [RingHom.comp_apply, MvPolynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        MvPolynomial.aeval_X, evalMatLaurent_def, MvPolynomial.eval₂Hom_X', map_sum, map_mul, hψ_C,
        hψ_map, bottom]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  -- Extract the coefficient expansion of `ψ s`.
  have hψ_s : ψ s = ∑ t ∈ s.coeff.support,
      MvPolynomial.C (HahnSeries.single t (1 : F)) *
        MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) (s.coeff t) := by
    change (s.coeff.sum fun t a =>
        MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) a *
          MvPolynomial.C (HahnSeries.single t (1 : F))) = _
    rw [Finsupp.sum]
    refine Finset.sum_congr rfl fun t _ => mul_comm _ _
  -- Evaluate `Φ.eval` and check `OrderGe 1` of the error.
  apply approximates_of_orderGe_sub
  simp only [Φ, DepthThreeOracleCircuit.eval_def, map_zero, zero_add]
  rw [heval_eq, hψ_s]
  have hq_mem : q ∈ s.coeff.support := by
    rw [Finsupp.mem_support_iff]
    change s.coeff q ≠ 0
    rw [hcoeff q le_rfl]
    simp only [↓reduceIte]
    intro h0
    have hdiag := congrArg (diagEval F M M M) h0
    rw [map_zero, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq,
      diagEval_canonBidet le_rfl le_rfl (fun x hx => le_trans (hbd x hx) (min_le_left M M)),
      MvPolynomial.C_mul_monomial, mul_one] at hdiag
    have hco := congrArg (fun p : MvPolynomial (Fin M) F => p.coeff (conjVec M σ)) hdiag
    exact hα_ne (by simpa using hco)
  have hsplit : ∑ t ∈ s.coeff.support,
        MvPolynomial.C (HahnSeries.single t (1 : F)) *
          MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) (s.coeff t) =
      MvPolynomial.C (HahnSeries.single q α) *
        MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) (bidet F (canonTab M σ) (canonTab M σ)) +
      ∑ t ∈ s.coeff.support.filter (fun t => q < t),
        MvPolynomial.C (HahnSeries.single t (1 : F)) *
          MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) (s.coeff t) := by
    rw [← Finset.add_sum_erase _ _ hq_mem]
    congr 1
    · rw [hcoeff q le_rfl]
      simp only [↓reduceIte]
      rw [map_mul, MvPolynomial.map_C, ← mul_assoc, ← map_mul,
        HahnSeries.C_apply, HahnSeries.single_mul_single, add_zero, one_mul]
    · symm
      refine Finset.sum_subset (fun t ht => by
        rcases Finset.mem_filter.1 ht with ⟨hts, hqt⟩
        exact Finset.mem_erase.2 ⟨ne_of_gt hqt, hts⟩) fun t ht hnot => ?_
      have hts := (Finset.mem_erase.1 ht).2
      have hne := (Finset.mem_erase.1 ht).1
      have hle : t ≤ q := by
        by_contra hgt
        exact hnot (Finset.mem_filter.2 ⟨hts, lt_of_not_ge hgt⟩)
      rw [hcoeff t hle]
      simp only [hne, ↓reduceIte, map_zero, mul_zero]
  rw [hsplit, mul_add, ← mul_assoc, ← map_mul, HahnSeries.single_mul_single, neg_add_cancel,
    inv_mul_cancel₀ hα_ne, show HahnSeries.single (0 : ℤ) (1 : F) = 1 from rfl, map_one, one_mul,
    add_sub_cancel_left, Finset.mul_sum]
  refine orderGe_sum fun t ht => ?_
  have hqt : q < t := (Finset.mem_filter.1 ht).2
  rw [← mul_assoc, ← map_mul, HahnSeries.single_mul_single, mul_one]
  have hord := orderGe_mul (orderGe_C_single (-q + t) α⁻¹)
    (orderGe_map_C (s.coeff t))
  refine orderGe_mono ?_ hord
  omega

private theorem isHomSPFormula_spFormulaMapConst {K L : Type*} {N d : ℕ}
    (φ : K → L) {Φ : SPFormula K N} (h : IsHomSPFormula Φ d) :
    IsHomSPFormula (spFormulaMapConst φ Φ) d := by
  induction h with
  | input i => exact .input i
  | const a => exact .const (φ a)
  | add c args d _ ih => exact .add (φ ∘ c) _ d ih
  | mul args degs _ ih => exact .mul _ degs ih

/-- Lifting a border `SPFormula` for a nonzero polynomial `f ∈ determinantalIdeal F M M r` to a
border `SPFormula` for a canonical bideterminant `(K_σ | K_σ)(X)` with `r ≤ σ.headD 0` and
`nodeCount ≤ Ψ.nodeCount * (M * M + 1) + 1`. Moreover, if `Ψ` is homogeneous of degree `d`, then
so is the lifted formula! -/
theorem det_ideal_to_canonBidet_formula {F : Type*} [Field F] {M r : ℕ}
    {f : MvPolynomial (Fin M × Fin M) F}
    (hf_mem : f ∈ determinantalIdeal F M M r) (hf_ne : f ≠ 0)
    {Ψ : SPFormula F⸨X⸩ (M * M)}
    (hΨ_approx : Approximates (rename finProdFinEquiv.symm Ψ.polynomial) f) :
    ∃ (σ : List ℕ) (Θ : SPFormula F⸨X⸩ (M * M)),
      IsPartition σ ∧ (∀ x ∈ σ, x ≤ M) ∧ r ≤ σ.headD 0 ∧
      Θ.nodeCount ≤ Ψ.nodeCount * (M * M + 1) + 1 ∧
      (∀ d, IsHomSPFormula Ψ d → IsHomSPFormula Θ d) ∧
      Approximates (rename finProdFinEquiv.symm Θ.polynomial)
        (bidet F (canonTab M σ) (canonTab M σ)) := by
  obtain ⟨σ, Φ, hpart, hbd, hwidth, htop0, hhom_bot, hΦ_exact⟩ :=
    reduction_to_canonBidet_depthThree hf_mem hf_ne
  obtain ⟨h, hh_eq, hh_approx⟩ := approximates_iff_exists_powerSeries.1 hΨ_approx
  obtain ⟨N, hN, happrox⟩ := DepthThreeOracleCircuit.exact_to_approx hh_approx Φ hΦ_exact
  have hscale_eq :
      MvPolynomial.map ((substDeltaPow F N hN).comp HahnSeries.C) h =
        rename finProdFinEquiv.symm
          (spFormulaMapConst (scaleLaurentSeries F N hN) Ψ).polynomial := by
    rw [substDeltaPow_comp_C_eq_scaleLaurentSeries N hN, ← MvPolynomial.map_map, hh_eq,
      MvPolynomial.map_rename, polynomial_spFormulaMapConst]
  let Ψ' := spFormulaMapConst (scaleLaurentSeries F N hN) Ψ
  let forms : Fin (M * M) → SPFormula F⸨X⸩ (M * M) := fun idx =>
    homLinearFormula (rename finProdFinEquiv (Φ.bottomForms (finProdFinEquiv.symm idx)))
  let Θ : SPFormula F⸨X⸩ (M * M) :=
    SPFormula.add ![Φ.topCoeff] ![Ψ'.bind forms]
  refine ⟨σ, Θ, hpart, hbd, hwidth, ?_, ?_, ?_⟩
  · -- Node count bound: `1 + Ψ'.nodeCount * (M * M + 1)`.
    unfold Θ SPFormula.add
    simp only [Formula.nodeCount_gate, Fin.sum_univ_one, Matrix.cons_val_zero]
    have hbind := nodeCount_spFormula_bind_le (B := M * M + 1) (by omega) Ψ' forms
      (fun idx => (nodeCount_homLinearFormula _).le)
    have hΨ'_nc : Ψ'.nodeCount = Ψ.nodeCount := nodeCount_spFormulaMapConst _ Ψ
    rw [hΨ'_nc] at hbind
    omega
  · -- Homogeneity preservation.
    intro d hhomΨ
    have hΨ'_hom : IsHomSPFormula Ψ' d := isHomSPFormula_spFormulaMapConst _ hhomΨ
    have hbind_hom : IsHomSPFormula (Ψ'.bind forms) (1 * d) :=
      IsHomSPFormula.bind hΨ'_hom (fun idx => isHomSPFormula_homLinearFormula _)
    rw [one_mul] at hbind_hom
    exact .add _ _ d fun j => by fin_cases j; exact hbind_hom
  · -- Border approximation of `(K_σ | K_σ)(X)`.
    have hΘ_poly : rename finProdFinEquiv.symm Θ.polynomial =
        Φ.eval (MvPolynomial.map ((substDeltaPow F N hN).comp HahnSeries.C) h) := by
      rw [hscale_eq]
      simp only [Θ, SPFormula.polynomial_add, Fin.sum_univ_one, Matrix.cons_val_zero,
        map_mul, rename_C, DepthThreeOracleCircuit.eval_def, htop0, map_zero, zero_add]
      congr 1
      rw [SPFormula.polynomial, Formula.eval_bind, ← MvPolynomial.algebraMap_eq,
        ← SPFormula.aeval_polynomial, MvPolynomial.aeval_rename]
      change ((rename finProdFinEquiv.symm).comp
        (aeval fun idx => (forms idx).polynomial)) Ψ'.polynomial =
        (aeval (Φ.bottomForms ∘ finProdFinEquiv.symm)) Ψ'.polynomial
      congr 1
      apply MvPolynomial.algHom_ext
      intro idx
      simp only [AlgHom.comp_apply, aeval_X, Function.comp_apply, forms]
      have hhom_ren :
          (rename finProdFinEquiv (Φ.bottomForms (finProdFinEquiv.symm idx))).IsHomogeneous 1 := by
        rw [(Φ.bottomForms (finProdFinEquiv.symm idx)).as_sum, map_sum]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he => ?_
        rw [MvPolynomial.rename_eq_aeval, MvPolynomial.aeval_monomial,
          MvPolynomial.algebraMap_eq, Finsupp.prod]
        have hdeg_e : e.sum (fun _ d => d) = 1 := by
          simpa [Finsupp.weight_apply, Finsupp.sum] using
            hhom_bot (finProdFinEquiv.symm idx) (MvPolynomial.mem_support_iff.1 he)
        have hprod : (∏ u ∈ e.support, (X (finProdFinEquiv u) :
            MvPolynomial (Fin (M * M)) F⸨X⸩) ^ e u).IsHomogeneous 1 := by
          have hsum_deg : ∑ u ∈ e.support, 1 * e u = 1 := by
            simp only [one_mul]; exact hdeg_e
          rw [← hsum_deg]
          refine MvPolynomial.IsHomogeneous.prod _ _ _ fun u _ => ?_
          simpa [mul_comm] using (MvPolynomial.isHomogeneous_X F⸨X⸩ (finProdFinEquiv u)).pow (e u)
        have hC : (C ((Φ.bottomForms (finProdFinEquiv.symm idx)).coeff e) :
            MvPolynomial (Fin (M * M)) F⸨X⸩).IsHomogeneous 0 := MvPolynomial.isHomogeneous_C _ _
        simpa only [zero_add, Function.comp_apply] using hC.mul hprod
      rw [polynomial_homLinearFormula hhom_ren, MvPolynomial.rename_rename,
        Equiv.symm_comp_self, MvPolynomial.rename_id, AlgHom.id_apply]
    rw [hΘ_poly]
    exact happrox

/-- **Lemma `lem:formula matrix generator` (general formula form)** (Andrews–Forbes §7):
over any field `F`, let `t : ℕ → ℕ` be a monotone function lower-bounding the border formula size
of every canonical bideterminant `(K_σ | K_σ)(X)` (in `M × M` variables) by `t (σ.headD 0)`.
Whenever `1 ≤ r` and `s * (ceilSqrt n * ceilSqrt n + 1) + 1 < t r`, the degree-2 matrix generator
`rectMatMulGen F (ceilSqrt n) (r - 1) n (le_ceilSqrt_sq n)` is a hitting set generator for
`borderFormulaClass F n s`. -/
theorem formula_matrix_generator {F : Type*} [Field F] {n s r : ℕ}
    (hr : 1 ≤ r) {t : ℕ → ℕ} (ht_mono : Monotone t)
    (ht_lb : ∀ (M : ℕ) (σ : List ℕ), IsPartition σ → (∀ x ∈ σ, x ≤ M) →
      ∀ Θ : SPFormula F⸨X⸩ (M * M),
        Approximates (rename finProdFinEquiv.symm Θ.polynomial)
          (bidet F (canonTab M σ) (canonTab M σ)) →
        t (σ.headD 0) ≤ Θ.nodeCount)
    (hsize : s * (ceilSqrt n * ceilSqrt n + 1) + 1 < t r) :
    IsHittingSetGenerator (borderFormulaClass F n s)
      (rectMatMulGen F (ceilSqrt n) (r - 1) n (le_ceilSqrt_sq n)) := by
  intro f hf_mem hf_ne hvanish
  rcases hf_mem with ⟨Ψ, hΨ_size, hΨ_approx⟩
  set M := ceilSqrt n
  have hn_le_M2 : n ≤ M * M := le_ceilSqrt_sq n
  let emb : Fin n → Fin (M * M) := fun i => ⟨i.1, lt_of_lt_of_le i.2 hn_le_M2⟩
  let fPad : MvPolynomial (Fin M × Fin M) F :=
    rename (fun i : Fin n => finProdFinEquiv.symm (emb i)) f
  have hemb_inj : Function.Injective (fun i : Fin n => finProdFinEquiv.symm (emb i)) := by
    intro i j hij
    exact Fin.ext (by simpa [emb] using congrArg Fin.val (finProdFinEquiv.symm.injective hij))
  have hfPad_ne : fPad ≠ 0 := fun h0 =>
    hf_ne (MvPolynomial.rename_injective _ hemb_inj (by simpa [fPad] using h0))
  have hfPad_vanish : aeval (matrixGenerator M M (r - 1) F) fPad = 0 := by
    have h1 : rename (rectMatMulVarEquiv M (r - 1))
        (aeval (matrixGenerator M M (r - 1) F) fPad) = 0 := by
      rw [← hvanish]
      change ((rename (rectMatMulVarEquiv M (r - 1))).comp
        ((aeval (matrixGenerator M M (r - 1) F)).comp
          (rename (fun i : Fin n => finProdFinEquiv.symm (emb i))))) f =
        aeval (rectMatMulGen F M (r - 1) n hn_le_M2) f
      congr 1
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, rename_X, aeval_X]
      exact (rectMatMulGen_eq_rename_matrixGenerator F hn_le_M2 i).symm
    exact MvPolynomial.rename_injective _ (rectMatMulVarEquiv M (r - 1)).injective
      (by simpa using h1)
  have hfPad_mem : fPad ∈ determinantalIdeal F M M r := by
    have hmem := (aeval_matrixGenerator_eq_zero_iff (n := M) (m := M) (r := r - 1) fPad).1
      hfPad_vanish
    rwa [Nat.sub_add_cancel hr] at hmem
  let ΨPad : SPFormula F⸨X⸩ (M * M) := Ψ.bind (fun i => Formula.input (emb i))
  have hΨPad_size : ΨPad.nodeCount ≤ s := by
    have h1 := nodeCount_spFormula_bind_le (B := 1) le_rfl Ψ
      (fun i => (Formula.input (emb i) : SPFormula F⸨X⸩ (M * M))) (fun _ => le_rfl)
    exact (by simpa using h1 : ΨPad.nodeCount ≤ Ψ.nodeCount).trans hΨ_size
  have hΨPad_approx : Approximates (rename finProdFinEquiv.symm ΨPad.polynomial) fPad := by
    have hpoly : ΨPad.polynomial = rename emb Ψ.polynomial := by
      rw [SPFormula.polynomial, Formula.eval_bind, ← MvPolynomial.algebraMap_eq,
        ← SPFormula.aeval_polynomial, MvPolynomial.rename_eq_aeval]
      rfl
    rw [hpoly, MvPolynomial.rename_rename]
    exact approximates_rename _ hΨ_approx
  obtain ⟨σ, Θ, hpart, hbd, hwidth, hΘ_size, _, hΘ_approx⟩ :=
    det_ideal_to_canonBidet_formula hfPad_mem hfPad_ne hΨPad_approx
  have hlb := ht_lb M σ hpart hbd Θ hΘ_approx
  have htr : t r ≤ Θ.nodeCount := (ht_mono hwidth).trans hlb
  have hupper : Θ.nodeCount ≤ s * (M * M + 1) + 1 :=
    hΘ_size.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hΨPad_size) 1)
  omega

/-- **Lemma `lem:formula matrix generator` (homogeneous formula form)** (Andrews–Forbes §7):
over any field `F`, if `t` lower-bounds the border *homogeneous* formula size of `(K_σ | K_σ)(X)`,
then `rectMatMulGen F (ceilSqrt n) (r - 1) n (le_ceilSqrt_sq n)` is a hitting set generator for
`borderHomFormulaClass F n s`. -/
theorem homFormula_matrix_generator {F : Type*} [Field F] {n s r : ℕ}
    (hr : 1 ≤ r) {t : ℕ → ℕ} (ht_mono : Monotone t)
    (ht_lb : ∀ (M : ℕ) (σ : List ℕ), IsPartition σ → (∀ x ∈ σ, x ≤ M) →
      ∀ (d : ℕ) (Θ : SPFormula F⸨X⸩ (M * M)),
        IsHomSPFormula Θ d →
        Approximates (rename finProdFinEquiv.symm Θ.polynomial)
          (bidet F (canonTab M σ) (canonTab M σ)) →
        t (σ.headD 0) ≤ Θ.nodeCount)
    (hsize : s * (ceilSqrt n * ceilSqrt n + 1) + 1 < t r) :
    IsHittingSetGenerator (borderHomFormulaClass F n s)
      (rectMatMulGen F (ceilSqrt n) (r - 1) n (le_ceilSqrt_sq n)) := by
  intro f hf_mem hf_ne hvanish
  rcases hf_mem with ⟨d, Ψ, hΨ_hom, hΨ_size, hΨ_approx⟩
  set M := ceilSqrt n
  have hn_le_M2 : n ≤ M * M := le_ceilSqrt_sq n
  let emb : Fin n → Fin (M * M) := fun i => ⟨i.1, lt_of_lt_of_le i.2 hn_le_M2⟩
  let fPad : MvPolynomial (Fin M × Fin M) F :=
    rename (fun i : Fin n => finProdFinEquiv.symm (emb i)) f
  have hemb_inj : Function.Injective (fun i : Fin n => finProdFinEquiv.symm (emb i)) := by
    intro i j hij
    exact Fin.ext (by simpa [emb] using congrArg Fin.val (finProdFinEquiv.symm.injective hij))
  have hfPad_ne : fPad ≠ 0 := fun h0 =>
    hf_ne (MvPolynomial.rename_injective _ hemb_inj (by simpa [fPad] using h0))
  have hfPad_vanish : aeval (matrixGenerator M M (r - 1) F) fPad = 0 := by
    have h1 : rename (rectMatMulVarEquiv M (r - 1))
        (aeval (matrixGenerator M M (r - 1) F) fPad) = 0 := by
      rw [← hvanish]
      change ((rename (rectMatMulVarEquiv M (r - 1))).comp
        ((aeval (matrixGenerator M M (r - 1) F)).comp
          (rename (fun i : Fin n => finProdFinEquiv.symm (emb i))))) f =
        aeval (rectMatMulGen F M (r - 1) n hn_le_M2) f
      congr 1
      apply MvPolynomial.algHom_ext
      intro i
      simp only [AlgHom.comp_apply, rename_X, aeval_X]
      exact (rectMatMulGen_eq_rename_matrixGenerator F hn_le_M2 i).symm
    exact MvPolynomial.rename_injective _ (rectMatMulVarEquiv M (r - 1)).injective
      (by simpa using h1)
  have hfPad_mem : fPad ∈ determinantalIdeal F M M r := by
    have hmem := (aeval_matrixGenerator_eq_zero_iff (n := M) (m := M) (r := r - 1) fPad).1
      hfPad_vanish
    rwa [Nat.sub_add_cancel hr] at hmem
  let ΨPad : SPFormula F⸨X⸩ (M * M) := Ψ.bind (fun i => Formula.input (emb i))
  have hΨPad_hom : IsHomSPFormula ΨPad d := by
    simpa [one_mul] using IsHomSPFormula.bind hΨ_hom (fun i => IsHomSPFormula.input (emb i))
  have hΨPad_size : ΨPad.nodeCount ≤ s := by
    have h1 := nodeCount_spFormula_bind_le (B := 1) le_rfl Ψ
      (fun i => (Formula.input (emb i) : SPFormula F⸨X⸩ (M * M))) (fun _ => le_rfl)
    exact (by simpa using h1 : ΨPad.nodeCount ≤ Ψ.nodeCount).trans hΨ_size
  have hΨPad_approx : Approximates (rename finProdFinEquiv.symm ΨPad.polynomial) fPad := by
    have hpoly : ΨPad.polynomial = rename emb Ψ.polynomial := by
      rw [SPFormula.polynomial, Formula.eval_bind, ← MvPolynomial.algebraMap_eq,
        ← SPFormula.aeval_polynomial, MvPolynomial.rename_eq_aeval]
      rfl
    rw [hpoly, MvPolynomial.rename_rename]
    exact approximates_rename _ hΨ_approx
  obtain ⟨σ, Θ, hpart, hbd, hwidth, hΘ_size, hΘ_hom, hΘ_approx⟩ :=
    det_ideal_to_canonBidet_formula hfPad_mem hfPad_ne hΨPad_approx
  have hlb := ht_lb M σ hpart hbd d Θ (hΘ_hom d hΨPad_hom) hΘ_approx
  have htr : t r ≤ Θ.nodeCount := (ht_mono hwidth).trans hlb
  have hupper : Θ.nodeCount ≤ s * (M * M + 1) + 1 :=
    hΘ_size.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hΨPad_size) 1)
  omega

end FormulaMatrixGen

/-! ### 2. Homogeneous Formulas for `iterMatrixGen` and Proposition 7.2 -/

section FormulaRecursion

/-- Coordinatewise homogeneous `ΣΠ` formula computing `iterMatrixGen F n rs o`. -/
def iterMatrixGenFormula (F : Type*) [CommRing F] (n : ℕ) :
    ∀ {k : ℕ} (rs : Fin k → ℕ) (_ : Fin n), SPFormula F (iterSeedLen n rs)
  | 0, _, o => Formula.input o
  | _ + 1, rs, o =>
    let m := iterSeedLen n (fun j => rs j.castSucc)
    let fPrev := iterMatrixGenFormula F n (fun j => rs j.castSucc) o
    fPrev.bind (rectMatMulFormula F (ceilSqrt m) (rs (Fin.last _)) m (le_ceilSqrt_sq m))

theorem polynomial_iterMatrixGenFormula (F : Type*) [CommRing F] (n : ℕ) :
    ∀ {k : ℕ} (rs : Fin k → ℕ) (o : Fin n),
      (iterMatrixGenFormula F n rs o).polynomial = iterMatrixGen F n rs o
  | 0, _, _ => rfl
  | k + 1, rs, o => by
    set m := iterSeedLen n (fun j => rs j.castSucc)
    change SPFormula.polynomial ((iterMatrixGenFormula F n (fun j => rs j.castSucc) o).bind
        (rectMatMulFormula F (ceilSqrt m) (rs (Fin.last k)) m (le_ceilSqrt_sq m))) =
      aeval (rectMatMulGen F (ceilSqrt m) (rs (Fin.last k)) m (le_ceilSqrt_sq m))
        (iterMatrixGen F n (fun j => rs j.castSucc) o)
    rw [SPFormula.polynomial, Formula.eval_bind, ← MvPolynomial.algebraMap_eq,
      ← SPFormula.aeval_polynomial, polynomial_iterMatrixGenFormula F n (fun j => rs j.castSucc) o]
    congr 1; congr 1
    funext u
    exact polynomial_rectMatMulFormula F _ _ _ _ u

theorem isHomSPFormula_iterMatrixGenFormula (F : Type*) [CommRing F] (n : ℕ) :
    ∀ {k : ℕ} (rs : Fin k → ℕ) (o : Fin n),
      IsHomSPFormula (iterMatrixGenFormula F n rs o) (2 ^ k)
  | 0, _, o => by
    change IsHomSPFormula (Formula.input o : SPFormula F n) 1
    exact IsHomSPFormula.input o
  | k + 1, rs, o => by
    set m := iterSeedLen n (fun j => rs j.castSucc)
    change IsHomSPFormula ((iterMatrixGenFormula F n (fun j => rs j.castSucc) o).bind
      (rectMatMulFormula F (ceilSqrt m) (rs (Fin.last k)) m (le_ceilSqrt_sq m))) (2 ^ (k + 1))
    rw [pow_succ']
    exact IsHomSPFormula.bind (isHomSPFormula_iterMatrixGenFormula F n (fun j => rs j.castSucc) o)
      (isHomSPFormula_rectMatMulFormula F _ _ _ _)

theorem nodeCount_iterMatrixGenFormula_le (F : Type*) [CommRing F] (n : ℕ) {R : ℕ} :
    ∀ {k : ℕ} {rs : Fin k → ℕ}, (∀ j, rs j ≤ R) →
      ∀ o : Fin n, (iterMatrixGenFormula F n rs o).nodeCount ≤ (3 * R + 1) ^ k
  | 0, _, _, o => by
    change (Formula.input o : SPFormula F n).nodeCount ≤ 1
    simp [Formula.nodeCount_input]
  | k + 1, rs, hrsR, o => by
    set m := iterSeedLen n (fun j => rs j.castSucc)
    have ih := nodeCount_iterMatrixGenFormula_le F n (R := R) (fun j => hrsR j.castSucc) o
    have hstep := nodeCount_spFormula_bind_le (B := 3 * R + 1) (by omega)
      (iterMatrixGenFormula F n (fun j => rs j.castSucc) o)
      (rectMatMulFormula F (ceilSqrt m) (rs (Fin.last k)) m (le_ceilSqrt_sq m))
      (fun u => by
        rw [nodeCount_rectMatMulFormula]
        have := hrsR (Fin.last k)
        omega)
    calc (iterMatrixGenFormula F n rs o).nodeCount
        ≤ (iterMatrixGenFormula F n (fun j => rs j.castSucc) o).nodeCount * (3 * R + 1) := hstep
      _ ≤ (3 * R + 1) ^ k * (3 * R + 1) := Nat.mul_le_mul_right _ ih
      _ = (3 * R + 1) ^ (k + 1) := (pow_succ _ _).symm

/-- Super-polynomial growth: `t(r) ≥ r^{ω(1)}`, i.e., for every exponent `B`,
eventually `r^B ≤ t r`. -/
@[expose] def IsSuperPoly (t : ℕ → ℕ) : Prop :=
  ∀ B : ℕ, ∃ R₀ : ℕ, ∀ r ≥ R₀, r ^ B ≤ t r

private theorem orderGe_one_zero_fp {F : Type*} [Field F] {σ : Type*} :
    OrderGe 0 (1 : MvPolynomial σ F⸨X⸩) := by
  simpa using orderGe_map_C (1 : MvPolynomial σ F)

private theorem orderGe_pow_zero_fp {F : Type*} [Field F] {σ : Type*}
    {p : MvPolynomial σ F⸨X⸩} (hp : OrderGe 0 p) : ∀ k : ℕ, OrderGe 0 (p ^ k)
  | 0 => by simpa using (orderGe_one_zero_fp (F := F) (σ := σ))
  | k + 1 => by
    rw [pow_succ]
    have h := orderGe_mul (orderGe_pow_zero_fp hp k) hp
    rwa [add_zero] at h

private theorem orderGe_prod_zero_fp {F : Type*} [Field F] {σ ι : Type*}
    {s : Finset ι} {f : ι → MvPolynomial σ F⸨X⸩}
    (hf : ∀ i ∈ s, OrderGe 0 (f i)) : OrderGe 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (orderGe_one_zero_fp (F := F) (σ := σ))
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have h := orderGe_mul (hf a (Finset.mem_insert_self a t))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rwa [add_zero] at h

private theorem approximates_bind_iterMatrixGen {F : Type*} [Field F] {n R j : ℕ}
    {f : MvPolynomial (Fin n) F} {Ψ : SPFormula F⸨X⸩ n} (hΨ_approx : Approximates Ψ.polynomial f) :
    Approximates
      (SPFormula.polynomial (Ψ.bind (fun o => spFormulaMapConst (HahnSeries.C : F →+* F⸨X⸩)
        (iterMatrixGenFormula F n (fun _ : Fin j => R - 1) o))))
      (aeval (iterMatrixGen F n (fun _ : Fin j => R - 1)) f) := by
  set mj := iterSeedLen n (fun _ : Fin j => R - 1)
  have hpoly :
      SPFormula.polynomial (Ψ.bind (fun o => spFormulaMapConst (HahnSeries.C : F →+* F⸨X⸩)
        (iterMatrixGenFormula F n (fun _ : Fin j => R - 1) o))) =
      aeval (fun o => MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
        (iterMatrixGen F n (fun _ : Fin j => R - 1) o)) Ψ.polynomial := by
    rw [SPFormula.polynomial, Formula.eval_bind, ← MvPolynomial.algebraMap_eq,
      ← SPFormula.aeval_polynomial]
    congr 1; congr 1; funext o
    change SPFormula.polynomial (spFormulaMapConst (HahnSeries.C : F →+* F⸨X⸩)
      (iterMatrixGenFormula F n (fun _ : Fin j => R - 1) o)) = _
    rw [polynomial_spFormulaMapConst, polynomial_iterMatrixGenFormula]
  rw [hpoly]
  apply approximates_of_orderGe_sub
  have hsub : aeval (fun o => MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
        (iterMatrixGen F n (fun _ : Fin j => R - 1) o)) Ψ.polynomial -
      MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
        (aeval (iterMatrixGen F n (fun _ : Fin j => R - 1)) f) =
      aeval (fun o => MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
        (iterMatrixGen F n (fun _ : Fin j => R - 1) o))
        (Ψ.polynomial - MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f) := by
    rw [map_sub]; congr 1
    change ((MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)).comp
      (aeval (iterMatrixGen F n (fun _ : Fin j => R - 1))).toRingHom) f =
      ((aeval (fun o => MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
        (iterMatrixGen F n (fun _ : Fin j => R - 1) o))).toRingHom.comp
        (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩))) f
    congr 1; apply MvPolynomial.ringHom_ext
    · intro a; simp [MvPolynomial.algebraMap_eq]
    · intro i; simp
  rw [hsub]
  have hord := orderGe_sub_of_approximates hΨ_approx
  set P := Ψ.polynomial - MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) f
  rw [P.as_sum, map_sum]
  refine orderGe_sum fun e _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
  have hc1 : OrderGe 1 (MvPolynomial.C (P.coeff e) : MvPolynomial (Fin mj) F⸨X⸩) := by
    intro d t ht
    rw [MvPolynomial.coeff_C]; split_ifs
    · exact hord e t ht
    · simp
  have hprod0 : OrderGe 0 (∏ i ∈ e.support,
      (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩)
        (iterMatrixGen F n (fun _ : Fin j => R - 1) i)) ^ e i) :=
    orderGe_prod_zero_fp fun i _ => orderGe_pow_zero_fp (orderGe_map_C _) _
  have hmul := orderGe_mul hc1 hprod0
  rwa [add_zero] at hmul

private theorem formula_recursion_superpoly_aux {F : Type*} [Field F]
    {Cls : ∀ n : ℕ, ℕ → Set (MvPolynomial (Fin n) F)}
    (hX_mem : ∀ n s, 1 ≤ s → ∀ o : Fin n, (X o : MvPolynomial (Fin n) F) ∈ Cls n s)
    (hcomp : ∀ {n s R j : ℕ} {f : MvPolynomial (Fin n) F},
      1 ≤ R → f ∈ Cls n s →
      aeval (iterMatrixGen F n (fun _ : Fin j => R - 1)) f ∈
        Cls (iterSeedLen n (fun _ : Fin j => R - 1)) (s * (3 * R + 1) ^ j))
    {t : ℕ → ℕ} (ht_sp : IsSuperPoly t)
    (hgen : ∀ {n s r : ℕ}, 1 ≤ r →
      s * (ceilSqrt n * ceilSqrt n + 1) + 1 < t r →
      IsHittingSetGenerator (Cls n s)
        (rectMatMulGen F (ceilSqrt n) (r - 1) n (le_ceilSqrt_sq n)))
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) (C : ℕ) :
    ∃ (N₀ K : ℕ), ∀ n ≥ N₀, ∀ s ≥ n,
      ∃ (m : ℕ) (G : Fin n → MvPolynomial (Fin m) F),
        IsHittingSetGenerator (Cls n s) G ∧
        (m : ℝ) ≤ (n : ℝ) ^ (1 / (2 : ℝ) ^ k) * (s : ℝ) ^ ε ∧
        (∀ o : Fin n, (G o).totalDegree = 2 ^ k) ∧
        (∃ Φs : Fin n → SPFormula F m,
          (∀ o, (Φs o).polynomial = G o) ∧
          (∀ o, IsHomSPFormula (Φs o) (2 ^ k)) ∧
          ((∑ o : Fin n, (Φs o).nodeCount : ℕ) : ℝ) ≤ (n : ℝ) * (s : ℝ) ^ ε) ∧
        (s ≤ n ^ C →
          ∃ ca : Circuit (arithSignature F) m n,
            (∀ (x : Fin m → MvPolynomial (Fin m) F) (o : Fin n),
              ca.eval (arithInterpretationWith F MvPolynomial.C) x o = aeval x (G o)) ∧
            ca.size ≤ K * n * (Nat.log 2 n + 1) ^ 2) := by
  let δ : ℝ := min (min (ε / (2 * (k : ℝ))) (1 / (8 * (k : ℝ)))) (1 / (40 * ((C + 1 : ℕ) : ℝ)))
  have hδ : 0 < δ := by positivity
  have hδ_k : (k : ℝ) * δ ≤ ε / 2 := by
    have : δ ≤ ε / (2 * (k : ℝ)) := (min_le_left _ _).trans (min_le_left _ _)
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * k)).1 this
    linarith
  have hδ_2 : 2 * δ ≤ ε := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : 1 * δ ≤ (k : ℝ) * δ := by gcongr
    linarith
  have hδ_8k : 8 * (k : ℝ) * δ ≤ 1 := by
    have : δ ≤ 1 / (8 * (k : ℝ)) := (min_le_left _ _).trans (min_le_right _ _)
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * k)).1 this
    linarith
  have hδ_C : 40 * ((C + 1 : ℕ) : ℝ) * δ ≤ 1 := by
    have : δ ≤ 1 / (40 * ((C + 1 : ℕ) : ℝ)) := min_le_right _ _
    have := (le_div_iff₀ (by positivity : (0 : ℝ) < 40 * ((C + 1 : ℕ) : ℝ))).1 this
    linarith
  let B : ℕ := Nat.ceil (28 / δ) + 1
  obtain ⟨R₀, hR₀⟩ := ht_sp B
  let N₀ : ℕ := max 16 (Nat.ceil ((max (R₀ + 4) 16 : ℝ) ^ (2 / δ)) + 1)
  let K : ℕ := 2 + 4 * 4640 * (10 * (C + 2) + 1) ^ 2 + k * 2
  refine ⟨N₀, K, fun n hn s hns => ?_⟩
  have hn16 : 16 ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hs16 : 16 ≤ s := hn16.trans hns
  have hs1 : 1 ≤ s := by omega
  set R : ℕ := Nat.floor ((s : ℝ) ^ (δ / 2))
  have hs_half_ge : (max (R₀ + 4) 16 : ℝ) ≤ (s : ℝ) ^ (δ / 2) := by
    have h1 : ((max (R₀ + 4) 16 : ℝ) ^ (2 / δ)) ≤ (n : ℝ) := by
      have : Nat.ceil ((max (R₀ + 4) 16 : ℝ) ^ (2 / δ)) ≤ n := by
        have := le_trans (le_max_right _ _) hn; omega
      exact (Nat.le_ceil _).trans (by exact_mod_cast this)
    have h2 := Real.rpow_le_rpow (by positivity)
      (h1.trans (by exact_mod_cast hns : (n : ℝ) ≤ (s : ℝ)))
      (by positivity : (0 : ℝ) ≤ δ / 2)
    rw [← Real.rpow_mul (by positivity)] at h2
    have hmul : 2 / δ * (δ / 2) = 1 := by field_simp
    rw [hmul, Real.rpow_one] at h2
    exact h2
  have hB_ge : 28 / δ ≤ (B : ℝ) := by
    have : (Nat.ceil (28 / δ) : ℝ) ≤ B := by exact_mod_cast Nat.le_succ _
    exact (Nat.le_ceil _).trans this
  clear_value B N₀
  have hR_ge_max : max (R₀ + 4) 16 ≤ R := Nat.le_floor (by exact_mod_cast hs_half_ge)
  have hR_ge_R0 : R₀ ≤ R := by omega
  have hR_ge_16 : 16 ≤ R := by omega
  have hR1 : 1 ≤ R := by omega
  have hRsub1 : 1 ≤ R - 1 := by omega
  have h4R_le : (4 * R : ℝ) ≤ (s : ℝ) ^ δ := by
    have hR_le : (R : ℝ) ≤ (s : ℝ) ^ (δ / 2) := Nat.floor_le (by positivity)
    have h4_le : (4 : ℝ) ≤ (s : ℝ) ^ (δ / 2) :=
      (by norm_num : (4 : ℝ) ≤ 16).trans ((le_max_right _ _).trans hs_half_ge)
    calc (4 * R : ℝ) ≤ (s : ℝ) ^ (δ / 2) * (s : ℝ) ^ (δ / 2) := by gcongr
      _ = (s : ℝ) ^ δ := by rw [← Real.rpow_add (by positivity)]; ring_nf
  have hR_ge_half : (s : ℝ) ^ (δ / 2) / 2 ≤ R := by
    have h1 : (s : ℝ) ^ (δ / 2) < (R : ℝ) + 1 := Nat.lt_floor_add_one _
    have hR16 : (16 : ℝ) ≤ R := by exact_mod_cast hR_ge_16
    linarith only [h1, hR16]
  have htR_gt : s ^ 6 < t R := by
    have hRB := hR₀ R hR_ge_R0
    have hpow_gt : (s : ℝ) ^ (6 : ℕ) < (R : ℝ) ^ B := by
      have hR_ge2 : (2 : ℝ) ≤ R := by exact_mod_cast (by omega : 2 ≤ R)
      have h1 : ((s : ℝ) ^ (δ / 2) / 2) ^ (28 / δ) ≤ (R : ℝ) ^ (B : ℝ) := by
        refine (Real.rpow_le_rpow (by positivity) hR_ge_half (by positivity)).trans ?_
        exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hR_ge2]) hB_ge
      have h2_le : (2 : ℝ) ≤ (s : ℝ) ^ (δ / 4) := by
        have h16 : (16 : ℝ) ≤ (s : ℝ) ^ (δ / 2) := (le_max_right _ _).trans hs_half_ge
        have hsq := Real.rpow_le_rpow (by positivity) h16 (by positivity : (0 : ℝ) ≤ 1 / 2)
        rw [← Real.rpow_mul (by positivity)] at hsq
        have h4 : (2 : ℝ) ≤ (16 : ℝ) ^ ((1 : ℝ) / 2) := by
          have : (2 : ℝ) ^ 2 ≤ 16 := by norm_num
          have h := Real.rpow_le_rpow (by positivity) this (by positivity : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h; simpa using h
        have hsimp : δ / 2 * (1 / 2) = δ / 4 := by ring
        rw [hsimp] at hsq
        exact h4.trans hsq
      have hfrac : (s : ℝ) ^ (δ / 4) ≤ (s : ℝ) ^ (δ / 2) / 2 := by
        rw [le_div_iff₀ two_pos]
        calc (s : ℝ) ^ (δ / 4) * 2 ≤ (s : ℝ) ^ (δ / 4) * (s : ℝ) ^ (δ / 4) := by gcongr
          _ = (s : ℝ) ^ (δ / 2) := by rw [← Real.rpow_add (by positivity)]; ring_nf
      have h2 : (s : ℝ) ^ (7 : ℝ) ≤ ((s : ℝ) ^ (δ / 2) / 2) ^ (28 / δ) := by
        have := Real.rpow_le_rpow (by positivity) hfrac (by positivity : (0 : ℝ) ≤ 28 / δ)
        rw [← Real.rpow_mul (by positivity)] at this
        have hsimp : δ / 4 * (28 / δ) = 7 := by field_simp; ring
        rwa [hsimp] at this
      have hs67 : (s : ℝ) ^ (6 : ℕ) < (s : ℝ) ^ (7 : ℝ) := by
        rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hs16R : (16 : ℝ) ≤ s := by exact_mod_cast hs16
        have hpow6 : (0 : ℝ) < (s : ℝ) ^ (6 : ℕ) := by positivity
        rw [pow_succ]; nlinarith only [hs16R, hpow6]
      rw [Real.rpow_natCast] at h1
      exact lt_of_lt_of_le hs67 (h2.trans h1)
    have hpow_nat : s ^ 6 < R ^ B := by exact_mod_cast hpow_gt
    exact lt_of_lt_of_le hpow_nat hRB
  set rs : Fin k → ℕ := fun _ => R - 1
  set m := iterSeedLen n rs
  set G := iterMatrixGen F n rs
  have hhit_ind : ∀ j (hj : j ≤ k),
      IsHittingSetGenerator (Cls n s) (iterMatrixGen F n (fun _ : Fin j => R - 1)) := by
    intro j
    induction j with
    | zero =>
      intro _ f _ hf_ne hvan
      have : aeval (X : Fin n → MvPolynomial (Fin n) F) f = f := by simp
      exact hf_ne (this ▸ hvan)
    | succ j ih =>
      intro hj f hf_mem hf_ne hvan
      have hf_prev_ne : aeval (iterMatrixGen F n (fun _ : Fin j => R - 1)) f ≠ 0 :=
        fun h0 => ih (by omega) f hf_mem hf_ne h0
      set mj := iterSeedLen n (fun _ : Fin j => R - 1)
      have hsize_lt : (s * (3 * R + 1) ^ j) * (ceilSqrt mj * ceilSqrt mj + 1) + 1 < t R := by
        have h3R : ((3 * R + 1 : ℕ) : ℝ) ^ j ≤ (s : ℝ) := by
          have h1 : ((3 * R + 1 : ℕ) : ℝ) ≤ (4 * R : ℝ) := by
            exact_mod_cast (by omega : 3 * R + 1 ≤ 4 * R)
          have h2 : ((3 * R + 1 : ℕ) : ℝ) ^ j ≤ ((s : ℝ) ^ δ) ^ j :=
            pow_le_pow_left₀ (by positivity) (h1.trans h4R_le) j
          rw [← Real.rpow_natCast ((s : ℝ) ^ δ), ← Real.rpow_mul (by positivity)] at h2
          have hjδ : δ * (j : ℝ) ≤ 1 := by
            have hj_le : (j : ℝ) ≤ k := by exact_mod_cast (by omega : j ≤ k)
            have hjk : δ * (j : ℝ) ≤ (k : ℝ) * δ := by nlinarith only [hδ, hj_le]
            have hk_pos : (0 : ℝ) ≤ (k : ℝ) * δ := by positivity
            linarith only [hjk, hk_pos, hδ_8k]
          exact h2.trans (by
            simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs1) hjδ)
        have hmj_le : (mj : ℝ) ≤ (s : ℝ) ^ (2 : ℕ) := by
          have hseed := iterSeedLen_le hn1 hR1 (k := j) (rs := fun _ => R - 1)
            (fun _ => hRsub1) (fun _ => Nat.sub_le R 1)
          have hn_pow : (n : ℝ) ^ (1 / (2 : ℝ) ^ j) ≤ s := by
            have hexp : 1 / (2 : ℝ) ^ j ≤ 1 := by
              rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
            exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hexp).trans
              (by rw [Real.rpow_one]; exact_mod_cast hns)
          have h4R' : ((4 * R : ℕ) : ℝ) ≤ (s : ℝ) ^ δ := by simpa using h4R_le
          have h2δ : ((s : ℝ) ^ δ) ^ 2 ≤ (s : ℝ) := by
            rw [← Real.rpow_natCast ((s : ℝ) ^ δ), ← Real.rpow_mul (by positivity)]
            have h2 : δ * ((2 : ℕ) : ℝ) ≤ 1 := by
              have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
              have h8 : 8 * 1 * δ ≤ 8 * (k : ℝ) * δ := by gcongr
              norm_num
              linarith only [h8, hδ_8k, hδ]
            simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs1) h2
          calc (mj : ℝ) ≤ ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (1 / (2 : ℝ) ^ j) := hseed
            _ ≤ ((s : ℝ) ^ δ) ^ 2 * (s : ℝ) := by gcongr
            _ ≤ (s : ℝ) * (s : ℝ) := by gcongr
            _ = (s : ℝ) ^ (2 : ℕ) := by ring
        have h3R_nat : (3 * R + 1) ^ j ≤ s := by exact_mod_cast h3R
        have hmj_nat : mj ≤ s ^ 2 := by exact_mod_cast hmj_le
        have hceil_sq : ceilSqrt mj * ceilSqrt mj ≤ 4 * mj := by
          by_cases hmj0 : mj = 0
          · rw [hmj0]; simp [ceilSqrt_def]
          · have hmj1 : 1 ≤ mj := Nat.pos_of_ne_zero hmj0
            have h1 := ceilSqrt_le_sqrt_add_one mj
            have h2 : Nat.sqrt mj * Nat.sqrt mj ≤ mj := Nat.sqrt_le mj
            have h3 : Nat.sqrt mj ≤ mj := Nat.sqrt_le_self mj
            nlinarith only [h1, h2, h3, hmj1]
        have hprod_le : (s * (3 * R + 1) ^ j) * (ceilSqrt mj * ceilSqrt mj + 1) + 1 ≤ s ^ 6 := by
          have h1 : s * (3 * R + 1) ^ j ≤ s ^ 2 := by nlinarith only [h3R_nat]
          have h2 : ceilSqrt mj * ceilSqrt mj + 1 ≤ 4 * s ^ 2 + 1 := by
            nlinarith only [hceil_sq, hmj_nat]
          have h3 : 4 * s ^ 2 + 1 ≤ s ^ 3 := by nlinarith only [hs16]
          have h4 : s ^ 2 * s ^ 3 + 1 ≤ s ^ 6 := by
            have h5 : s ^ 2 * s ^ 3 = s ^ 5 := by ring
            have h6 : s ^ 5 * s = s ^ 6 := by ring
            have h5_pos : 1 ≤ s ^ 5 := Nat.one_le_pow 5 s hs1
            nlinarith only [hs16, h5, h6, h5_pos]
          nlinarith only [h1, h2, h3, h4]
        exact lt_of_le_of_lt hprod_le htR_gt
      have hhit := hgen hR1 hsize_lt
      have hvan' : aeval (rectMatMulGen F (ceilSqrt mj) (R - 1) mj (le_ceilSqrt_sq mj))
          (aeval (iterMatrixGen F n (fun _ : Fin j => R - 1)) f) = 0 := by
        have heq : ∀ g : MvPolynomial (Fin n) F,
            aeval (rectMatMulGen F (ceilSqrt mj) (R - 1) mj (le_ceilSqrt_sq mj))
              (aeval (iterMatrixGen F n (fun _ : Fin j => R - 1)) g) =
            aeval (iterMatrixGen F n (fun _ : Fin (j + 1) => R - 1)) g := fun g => by
          induction g using MvPolynomial.induction_on with
          | C a => rw [aeval_C, aeval_C, AlgHom.commutes]; rfl
          | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]; rfl
          | mul_X p o hp =>
            simp only [map_mul, hp, aeval_X]
            rfl
        exact (heq f).trans hvan
      exact hhit _ (hcomp hR1 hf_mem) hf_prev_ne hvan'
  have hhit : IsHittingSetGenerator (Cls n s) G := hhit_ind k le_rfl
  refine ⟨m, G, hhit, ?_, ?_, ?_, ?_⟩
  · have h1 := iterSeedLen_le hn1 hR1 (k := k) (rs := rs)
      (fun _ => hRsub1) (fun _ => Nat.sub_le R 1)
    have h4R' : ((4 * R : ℕ) : ℝ) ≤ (s : ℝ) ^ δ := by simpa using h4R_le
    have h2δ : ((s : ℝ) ^ δ) ^ 2 ≤ (s : ℝ) ^ ε := by
      rw [← Real.rpow_natCast ((s : ℝ) ^ δ), ← Real.rpow_mul (by positivity)]
      have h2e : δ * ((2 : ℕ) : ℝ) ≤ ε := by norm_num; linarith only [hδ_2]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs1) h2e
    calc (m : ℝ) ≤ ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ (1 / (2 : ℝ) ^ k) := h1
      _ ≤ ((s : ℝ) ^ δ) ^ 2 * (n : ℝ) ^ (1 / (2 : ℝ) ^ k) := by gcongr
      _ ≤ (s : ℝ) ^ ε * (n : ℝ) ^ (1 / (2 : ℝ) ^ k) := by gcongr
      _ = (n : ℝ) ^ (1 / (2 : ℝ) ^ k) * (s : ℝ) ^ ε := mul_comm _ _
  · intro o
    have hhom := iterMatrixGen_isHomogeneous F n rs o
    have hGo_ne : G o ≠ 0 := by
      intro h0
      exact hhit (X o) (hX_mem n s hs1 o) (MvPolynomial.X_ne_zero o) (by simpa using h0)
    exact hhom.totalDegree hGo_ne
  · refine ⟨iterMatrixGenFormula F n rs,
      fun o => polynomial_iterMatrixGenFormula F n rs o,
      fun o => isHomSPFormula_iterMatrixGenFormula F n rs o, ?_⟩
    have hper : ∀ o : Fin n, ((iterMatrixGenFormula F n rs o).nodeCount : ℝ) ≤ (s : ℝ) ^ ε := by
      intro o
      have h1 : (iterMatrixGenFormula F n rs o).nodeCount ≤ (3 * R + 1) ^ k :=
        nodeCount_iterMatrixGenFormula_le F n (R := R) (fun _ => Nat.sub_le R 1) o
      have h2 : ((3 * R + 1 : ℕ) : ℝ) ≤ (s : ℝ) ^ δ :=
        (by exact_mod_cast (by omega : 3 * R + 1 ≤ 4 * R) :
          ((3 * R + 1 : ℕ) : ℝ) ≤ (4 * R : ℝ)).trans h4R_le
      calc ((iterMatrixGenFormula F n rs o).nodeCount : ℝ)
          ≤ ((3 * R + 1 : ℕ) : ℝ) ^ k := by exact_mod_cast h1
        _ ≤ ((s : ℝ) ^ δ) ^ k := pow_le_pow_left₀ (by positivity) h2 k
        _ = (s : ℝ) ^ ((k : ℝ) * δ) := by
            rw [← Real.rpow_natCast ((s : ℝ) ^ δ), ← Real.rpow_mul (by positivity), mul_comm]
        _ ≤ (s : ℝ) ^ ε :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hs1) (by linarith only [hδ_k, hε])
    calc ((∑ o : Fin n, (iterMatrixGenFormula F n rs o).nodeCount : ℕ) : ℝ)
        = ∑ o : Fin n, ((iterMatrixGenFormula F n rs o).nodeCount : ℝ) := by push_cast; rfl
      _ ≤ ∑ _o : Fin n, (s : ℝ) ^ ε := Finset.sum_le_sum fun o _ => hper o
      _ = (n : ℝ) * (s : ℝ) ^ ε := by simp
  · intro hsC
    have h4R_n : (4 * R : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := by
      have hsC_R : (s : ℝ) ≤ (n : ℝ) ^ (C : ℝ) := by
        simpa [Real.rpow_natCast] using (by exact_mod_cast hsC : (s : ℝ) ≤ ((n ^ C : ℕ) : ℝ))
      have h1 : (s : ℝ) ^ δ ≤ ((n : ℝ) ^ (C : ℝ)) ^ δ :=
        Real.rpow_le_rpow (by positivity) hsC_R hδ.le
      rw [← Real.rpow_mul (by positivity)] at h1
      have hCδ : (C : ℝ) * δ ≤ 1 / 40 := by
        have hC_le : (C : ℝ) ≤ ((C + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ C
        have h1 : (C : ℝ) * δ ≤ ((C + 1 : ℕ) : ℝ) * δ := by gcongr
        linarith only [h1, hδ_C]
      exact (h4R_le.trans h1).trans
        (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) hCδ)
    have hfast : (4 * rs ⟨0, hk⟩) ^ 9 ≤ ceilSqrt n := by
      have h1 : ((4 * (R - 1) : ℕ) : ℝ) ^ 9 ≤ (ceilSqrt n : ℝ) := by
        have h4sub : ((4 * (R - 1) : ℕ) : ℝ) ≤ (4 * R : ℝ) := by
          exact_mod_cast Nat.mul_le_mul_left 4 (Nat.sub_le R 1)
        have hpow9 : ((4 * (R - 1) : ℕ) : ℝ) ^ 9 ≤ (n : ℝ) ^ ((9 : ℝ) / 40) := by
          calc ((4 * (R - 1) : ℕ) : ℝ) ^ 9 ≤ ((n : ℝ) ^ ((1 : ℝ) / 40)) ^ 9 :=
                pow_le_pow_left₀ (by positivity) (h4sub.trans h4R_n) 9
            _ = (n : ℝ) ^ ((9 : ℝ) / 40) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        have hceil_ge : (n : ℝ) ^ ((1 : ℝ) / 2) ≤ (ceilSqrt n : ℝ) := by
          have hsq : (n : ℝ) ≤ (ceilSqrt n : ℝ) ^ 2 := by
            have := le_ceilSqrt_sq n; rw [sq]; exact_mod_cast this
          have h2 := Real.rpow_le_rpow (by positivity) hsq (by positivity : (0 : ℝ) ≤ 1 / 2)
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2; simpa using h2
        exact (hpow9.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
          (by norm_num))).trans hceil_ge
      exact_mod_cast h1
    obtain ⟨ca, hca_eval, hca_size⟩ :=
      exists_iterMatrixGen_arithCircuit F hn1 hR1 hk (rs := rs)
        (fun _ => hRsub1) (fun _ => Nat.sub_le R 1) hfast
    refine ⟨ca, hca_eval, ?_⟩
    have hR_le_n : R ≤ n := by
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      have h1 : (R : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 40) :=
        (by linarith only [hR0] : (R : ℝ) ≤ 4 * R).trans h4R_n
      have h2 : (n : ℝ) ^ ((1 : ℝ) / 40) ≤ (n : ℝ) := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
          (by norm_num : (1 : ℝ) / 40 ≤ 1)
      exact_mod_cast h1.trans h2
    have hlogR_le : Nat.log 2 R + 1 ≤ (C + 2) * (Nat.log 2 n + 1) := by
      have h1 : Nat.log 2 R ≤ Nat.log 2 n := Nat.log_mono_right hR_le_n
      have h2 : 1 ≤ C + 2 := by omega
      nlinarith only [h1, h2]
    have hceil_sq : (ceilSqrt n) ^ 2 ≤ 4 * n := by
      have h1 := ceilSqrt_le_sqrt_add_one n
      have h2 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have h3 : Nat.sqrt n ≤ n := Nat.sqrt_le_self n
      nlinarith only [h1, h2, h3, hn1]
    have hinner_le : 1 + ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (2 * (R : ℝ)) ≤
        2 * (n : ℝ) := by
      have h4R' : ((4 * R : ℕ) : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 40) := by simpa using h4R_n
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      have h2R' : 2 * (R : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 40) :=
        (by linarith only [hR0] : 2 * (R : ℝ) ≤ 4 * R).trans h4R_n
      have hprod : ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (2 * (R : ℝ)) ≤ (n : ℝ) := by
        calc ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (2 * (R : ℝ))
            ≤ ((n : ℝ) ^ ((1 : ℝ) / 40)) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) *
                (n : ℝ) ^ ((1 : ℝ) / 40) := by gcongr
          _ = (n : ℝ) ^ ((23 : ℝ) / 40) := by
              have hpos : (0 : ℝ) < n := by positivity
              rw [sq, ← Real.rpow_add hpos, ← Real.rpow_add hpos, ← Real.rpow_add hpos]
              congr 1; norm_num
          _ ≤ (n : ℝ) := by
              simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1)
                (by norm_num : (23 : ℝ) / 40 ≤ 1)
      have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast hn1
      linarith only [hprod, hn1R]
    have hmain_nat : 2 + 4640 * (10 * (Nat.log 2 R + 1) + 1) ^ 2 * (ceilSqrt n) ^ 2 ≤
        (2 + 4 * 4640 * (10 * (C + 2) + 1) ^ 2) * n * (Nat.log 2 n + 1) ^ 2 := by
      have h10 : 10 * (Nat.log 2 R + 1) + 1 ≤ (10 * (C + 2) + 1) * (Nat.log 2 n + 1) := by
        nlinarith only [hlogR_le]
      have hsq10 : (10 * (Nat.log 2 R + 1) + 1) ^ 2 ≤
          (10 * (C + 2) + 1) ^ 2 * (Nat.log 2 n + 1) ^ 2 := by
        rw [← mul_pow]; exact Nat.pow_le_pow_left h10 2
      have hlog1 : 1 ≤ (Nat.log 2 n + 1) ^ 2 := Nat.one_le_pow 2 _ (Nat.succ_pos _)
      calc 2 + 4640 * (10 * (Nat.log 2 R + 1) + 1) ^ 2 * (ceilSqrt n) ^ 2
          ≤ 2 * n * (Nat.log 2 n + 1) ^ 2 +
              4640 * ((10 * (C + 2) + 1) ^ 2 * (Nat.log 2 n + 1) ^ 2) * (4 * n) := by
            have h2n : 2 ≤ 2 * n * (Nat.log 2 n + 1) ^ 2 := by nlinarith only [hn1, hlog1]
            gcongr
        _ = (2 + 4 * 4640 * (10 * (C + 2) + 1) ^ 2) * n * (Nat.log 2 n + 1) ^ 2 := by ring
    have hfinalR : (ca.size : ℝ) ≤ ((K * n * (Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) := by
      have hk_sub : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      have hlog1 : (1 : ℝ) ≤ ((Nat.log 2 n + 1) ^ 2 : ℕ) := by
        exact_mod_cast Nat.one_le_pow 2 (Nat.log 2 n + 1) (Nat.succ_pos _)
      calc (ca.size : ℝ)
          ≤ ((2 + 4640 * (10 * (Nat.log 2 R + 1) + 1) ^ 2 * (ceilSqrt n) ^ 2 : ℕ) : ℝ) +
              ((k - 1 : ℕ) : ℝ) *
                (1 + ((4 * R : ℕ) : ℝ) ^ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) * (2 * (R : ℝ))) :=
            hca_size
        _ ≤ (((2 + 4 * 4640 * (10 * (C + 2) + 1) ^ 2) * n * (Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) +
              (k : ℝ) * (2 * (n : ℝ)) := by gcongr
        _ ≤ (((2 + 4 * 4640 * (10 * (C + 2) + 1) ^ 2) * n * (Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) +
              (k : ℝ) * (2 * (n : ℝ)) * (((Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) := by
            have hkn : (k : ℝ) * (2 * (n : ℝ)) ≤
                (k : ℝ) * (2 * (n : ℝ)) * (((Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) :=
              le_mul_of_one_le_right (by positivity) hlog1
            linarith only [hkn]
        _ = ((K * n * (Nat.log 2 n + 1) ^ 2 : ℕ) : ℝ) := by
            dsimp only [K]; push_cast; ring
    exact_mod_cast hfinalR

theorem formula_recursion_superpoly_lb {F : Type*} [Field F]
    {t : ℕ → ℕ} (ht_mono : Monotone t) (ht_sp : IsSuperPoly t)
    (ht_lb : ∀ (M : ℕ) (σ : List ℕ), IsPartition σ → (∀ x ∈ σ, x ≤ M) →
      ∀ Θ : SPFormula F⸨X⸩ (M * M),
        Approximates (rename finProdFinEquiv.symm Θ.polynomial)
          (bidet F (canonTab M σ) (canonTab M σ)) →
        t (σ.headD 0) ≤ Θ.nodeCount)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) (C : ℕ) :
    ∃ (N₀ K : ℕ), ∀ n ≥ N₀, ∀ s ≥ n,
      ∃ (m : ℕ) (G : Fin n → MvPolynomial (Fin m) F),
        IsHittingSetGenerator (borderFormulaClass F n s) G ∧
        (m : ℝ) ≤ (n : ℝ) ^ (1 / (2 : ℝ) ^ k) * (s : ℝ) ^ ε ∧
        (∀ o : Fin n, (G o).totalDegree = 2 ^ k) ∧
        (∃ Φs : Fin n → SPFormula F m,
          (∀ o, (Φs o).polynomial = G o) ∧
          (∀ o, IsHomSPFormula (Φs o) (2 ^ k)) ∧
          ((∑ o : Fin n, (Φs o).nodeCount : ℕ) : ℝ) ≤ (n : ℝ) * (s : ℝ) ^ ε) ∧
        (s ≤ n ^ C →
          ∃ ca : Circuit (arithSignature F) m n,
            (∀ (x : Fin m → MvPolynomial (Fin m) F) (o : Fin n),
              ca.eval (arithInterpretationWith F MvPolynomial.C) x o = aeval x (G o)) ∧
            ca.size ≤ K * n * (Nat.log 2 n + 1) ^ 2) :=
  formula_recursion_superpoly_aux (Cls := borderFormulaClass F)
    (fun _ _ hs1 o => ⟨Formula.input o, by simpa using hs1,
      approximates_of_orderGe_sub (by simp [SPFormula.polynomial_input, orderGe_zero])⟩)
    (fun {n s R j f} _ hf_mem => by
      rcases hf_mem with ⟨Ψ, hΨ_size, hΨ_approx⟩
      let Gf : Fin n → SPFormula F⸨X⸩ (iterSeedLen n (fun _ : Fin j => R - 1)) := fun o =>
        spFormulaMapConst (HahnSeries.C : F →+* F⸨X⸩)
          (iterMatrixGenFormula F n (fun _ : Fin j => R - 1) o)
      refine ⟨Ψ.bind Gf, ?_, approximates_bind_iterMatrixGen hΨ_approx⟩
      have h1 := nodeCount_spFormula_bind_le (B := (3 * R + 1) ^ j)
        (Nat.one_le_pow j _ (by omega)) Ψ Gf fun o => by
          simpa [Gf] using nodeCount_iterMatrixGenFormula_le F n (R := R)
            (k := j) (rs := fun _ => R - 1) (fun _ => Nat.sub_le R 1) o
      exact h1.trans (Nat.mul_le_mul_right _ hΨ_size))
    ht_sp (fun hr hsize => formula_matrix_generator hr ht_mono ht_lb hsize) k hk ε hε C

/-- **Proposition `prop:formula recursion superpoly lb` (homogeneous formula form)**
(Andrews–Forbes §7): the exact analogue of `formula_recursion_superpoly_lb` for
`borderHomFormulaClass F n s`, preserving homogeneity at every recursive step via
`IsHomSPFormula.bind` and `isHomSPFormula_iterMatrixGenFormula`. -/
theorem homFormula_recursion_superpoly_lb {F : Type*} [Field F]
    {t : ℕ → ℕ} (ht_mono : Monotone t) (ht_sp : IsSuperPoly t)
    (ht_lb : ∀ (M : ℕ) (σ : List ℕ), IsPartition σ → (∀ x ∈ σ, x ≤ M) →
      ∀ (d : ℕ) (Θ : SPFormula F⸨X⸩ (M * M)),
        IsHomSPFormula Θ d →
        Approximates (rename finProdFinEquiv.symm Θ.polynomial)
          (bidet F (canonTab M σ) (canonTab M σ)) →
        t (σ.headD 0) ≤ Θ.nodeCount)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) (C : ℕ) :
    ∃ (N₀ K : ℕ), ∀ n ≥ N₀, ∀ s ≥ n,
      ∃ (m : ℕ) (G : Fin n → MvPolynomial (Fin m) F),
        IsHittingSetGenerator (borderHomFormulaClass F n s) G ∧
        (m : ℝ) ≤ (n : ℝ) ^ (1 / (2 : ℝ) ^ k) * (s : ℝ) ^ ε ∧
        (∀ o : Fin n, (G o).totalDegree = 2 ^ k) ∧
        (∃ Φs : Fin n → SPFormula F m,
          (∀ o, (Φs o).polynomial = G o) ∧
          (∀ o, IsHomSPFormula (Φs o) (2 ^ k)) ∧
          ((∑ o : Fin n, (Φs o).nodeCount : ℕ) : ℝ) ≤ (n : ℝ) * (s : ℝ) ^ ε) ∧
        (s ≤ n ^ C →
          ∃ ca : Circuit (arithSignature F) m n,
            (∀ (x : Fin m → MvPolynomial (Fin m) F) (o : Fin n),
              ca.eval (arithInterpretationWith F MvPolynomial.C) x o = aeval x (G o)) ∧
            ca.size ≤ K * n * (Nat.log 2 n + 1) ^ 2) :=
  formula_recursion_superpoly_aux (Cls := borderHomFormulaClass F)
    (fun _ _ hs1 o => ⟨1, Formula.input o, .input o, by simpa using hs1,
      approximates_of_orderGe_sub (by simp [SPFormula.polynomial_input, orderGe_zero])⟩)
    (fun {n s R j f} _ hf_mem => by
      rcases hf_mem with ⟨d, Ψ, hΨ_hom, hΨ_size, hΨ_approx⟩
      let Gf : Fin n → SPFormula F⸨X⸩ (iterSeedLen n (fun _ : Fin j => R - 1)) := fun o =>
        spFormulaMapConst (HahnSeries.C : F →+* F⸨X⸩)
          (iterMatrixGenFormula F n (fun _ : Fin j => R - 1) o)
      refine ⟨2 ^ j * d, Ψ.bind Gf,
        IsHomSPFormula.bind hΨ_hom fun o =>
          isHomSPFormula_spFormulaMapConst _ (isHomSPFormula_iterMatrixGenFormula F n _ o),
        ?_, approximates_bind_iterMatrixGen hΨ_approx⟩
      have h1 := nodeCount_spFormula_bind_le (B := (3 * R + 1) ^ j)
        (Nat.one_le_pow j _ (by omega)) Ψ Gf fun o => by
          simpa [Gf] using nodeCount_iterMatrixGenFormula_le F n (R := R)
            (k := j) (rs := fun _ => R - 1) (fun _ => Nat.sub_le R 1) o
      exact h1.trans (Nat.mul_le_mul_right _ hΨ_size))
    ht_sp (fun hr hsize => homFormula_matrix_generator hr ht_mono ht_lb hsize) k hk ε hε C

end FormulaRecursion

/-! ### 3. Theorem `thm:formula hardness-randomness` -/

section FormulaHardnessRandomness

/-- Canonical bideterminant `(K_σ | K_σ)(X)` is nonzero and lies in
`determinantalIdeal F M M (σ.headD 0)`. -/
private theorem canonBidet_mem_and_ne_zero {F : Type*} [Field F] {M : ℕ} {σ : List ℕ}
    (_hpart : IsPartition σ) (hbd : ∀ x ∈ σ, x ≤ M) :
    bidet F (canonTab M σ) (canonTab M σ) ∈ determinantalIdeal F M M (σ.headD 0) ∧
      bidet F (canonTab M σ) (canonTab M σ) ≠ 0 := by
  have hne : bidet F (canonTab M σ) (canonTab M σ) ≠ 0 := by
    intro h0
    have hdiag := congrArg (diagEval F M M M) h0
    rw [map_zero, diagEval_canonBidet le_rfl le_rfl hbd] at hdiag
    have hco := congrArg (fun p : MvPolynomial (Fin M) F => p.coeff (conjVec M σ)) hdiag
    simp at hco
  have hmem : bidet F (canonTab M σ) (canonTab M σ) ∈ determinantalIdeal F M M (σ.headD 0) := by
    have hw : tabWidth (canonTab M σ) = σ.headD 0 := by
      rw [tabWidth_eq_headD, tabShape_canonTab hbd]
    rw [← hw]
    exact bidet_mem_determinantalIdeal_of_width_ge (rfl : tabShape (canonTab M σ) = _) le_rfl
  exact ⟨hmem, hne⟩

/-- **Theorem `thm:formula hardness-randomness`** (Andrews–Forbes §7):
over any field `F` of characteristic zero, let `{f_d}` be a family of `N(d)`-variate polynomials
(with `N(d) ≤ d^c₁ + c₁`) such that:
1. each `f_d` is computable by a layered ABP of size `≤ d^c₂ + c₂` (i.e.,
   `InBorderLayeredABP F (Fin (N d)) (d^c₂ + c₂) (f d)`), and
2. `f_d` has super-polynomial border formula complexity
   (`∀ B, ∃ D₀, ∀ d ≥ D₀, ∀ Φ, Approximates Φ.polynomial (f d) → d^B ≤ Φ.nodeCount`).
Then for every fixed `k ≥ 1`, `ε > 0`, and polynomial exponent `C`, the full hitting set generator
conclusion of Proposition `prop:formula recursion superpoly lb` holds for
`borderFormulaClass F n s`. -/
theorem formula_hardness_randomness {F : Type*} [Field F] [CharZero F]
    {N : ℕ → ℕ} (f : ∀ d, MvPolynomial (Fin (N d)) F)
    {c₁ c₂ : ℕ} (hc₂ : 1 ≤ c₂)
    (hN_poly : ∀ d, N d ≤ d ^ c₁ + c₁)
    (hf_abp : ∀ d, InBorderLayeredABP F (Fin (N d)) (d ^ c₂ + c₂) (f d))
    (hf_hard : ∀ B : ℕ, ∃ D₀ : ℕ, ∀ d ≥ D₀, ∀ Φ : SPFormula F⸨X⸩ (N d),
      Approximates Φ.polynomial (f d) → d ^ B ≤ Φ.nodeCount)
    (k : ℕ) (hk : 1 ≤ k) (ε : ℝ) (hε : 0 < ε) (C : ℕ) :
    ∃ (N₀ K : ℕ), ∀ n ≥ N₀, ∀ s ≥ n,
      ∃ (m : ℕ) (G : Fin n → MvPolynomial (Fin m) F),
        IsHittingSetGenerator (borderFormulaClass F n s) G ∧
        (m : ℝ) ≤ (n : ℝ) ^ (1 / (2 : ℝ) ^ k) * (s : ℝ) ^ ε ∧
        (∀ o : Fin n, (G o).totalDegree = 2 ^ k) ∧
        (∃ Φs : Fin n → SPFormula F m,
          (∀ o, (Φs o).polynomial = G o) ∧
          (∀ o, IsHomSPFormula (Φs o) (2 ^ k)) ∧
          ((∑ o : Fin n, (Φs o).nodeCount : ℕ) : ℝ) ≤ (n : ℝ) * (s : ℝ) ^ ε) ∧
        (s ≤ n ^ C →
          ∃ ca : Circuit (arithSignature F) m n,
            (∀ (x : Fin m → MvPolynomial (Fin m) F) (o : Fin n),
              ca.eval (arithInterpretationWith F MvPolynomial.C) x o = aeval x (G o)) ∧
            ca.size ≤ K * n * (Nat.log 2 n + 1) ^ 2) := by
  classical
  let t : ℕ → ℕ := fun r =>
    sInf {s : ℕ | ∃ (M : ℕ) (σ : List ℕ) (Θ : SPFormula F⸨X⸩ (M * M)),
      IsPartition σ ∧ (∀ x ∈ σ, x ≤ M) ∧ r ≤ σ.headD 0 ∧
      Approximates (rename finProdFinEquiv.symm Θ.polynomial)
        (bidet F (canonTab M σ) (canonTab M σ)) ∧
      Θ.nodeCount = s}
  have ht_nonempty : ∀ r, {s : ℕ | ∃ (M : ℕ) (σ : List ℕ) (Θ : SPFormula F⸨X⸩ (M * M)),
      IsPartition σ ∧ (∀ x ∈ σ, x ≤ M) ∧ r ≤ σ.headD 0 ∧
      Approximates (rename finProdFinEquiv.symm Θ.polynomial)
        (bidet F (canonTab M σ) (canonTab M σ)) ∧
      Θ.nodeCount = s}.Nonempty := by
    intro r
    have hex : ∀ Q : MvPolynomial (Fin (r * r)) F⸨X⸩,
        ∃ Θ : SPFormula F⸨X⸩ (r * r), Θ.polynomial = Q := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => exact ⟨SPFormula.const a, by simp⟩
      | add p q hp hq =>
        rcases hp with ⟨Φp, rfl⟩; rcases hq with ⟨Φq, rfl⟩
        exact ⟨SPFormula.add ![1, 1] ![Φp, Φq], by
          simp [SPFormula.polynomial_add, Fin.sum_univ_two]⟩
      | mul_X p i hp =>
        rcases hp with ⟨Φp, rfl⟩
        exact ⟨SPFormula.mul ![Φp, Formula.input i], by
          simp [SPFormula.polynomial_mul, Fin.prod_univ_two]⟩
    by_cases hr0 : r = 0
    · subst hr0
      let P : MvPolynomial (Fin (0 * 0)) F :=
        rename finProdFinEquiv (bidet F (canonTab 0 []) (canonTab 0 []))
      obtain ⟨Θ, hΘ⟩ := hex (MvPolynomial.map HahnSeries.C P)
      refine ⟨Θ.nodeCount, 0, [], Θ, ⟨by simp, by simp⟩, by simp, by simp, ?_, rfl⟩
      rw [hΘ, ← MvPolynomial.map_rename, MvPolynomial.rename_rename, Equiv.symm_comp_self,
        MvPolynomial.rename_id, AlgHom.id_apply]
      exact approximates_of_orderGe_sub (by rw [sub_self]; exact orderGe_zero 1)
    · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
      let P : MvPolynomial (Fin (r * r)) F :=
        rename finProdFinEquiv (bidet F (canonTab r [r]) (canonTab r [r]))
      obtain ⟨Θ, hΘ⟩ := hex (MvPolynomial.map HahnSeries.C P)
      refine ⟨Θ.nodeCount, r, [r], Θ, ⟨by simp, fun x hx => by simp at hx; omega⟩,
        by simp, by simp, ?_, rfl⟩
      rw [hΘ, ← MvPolynomial.map_rename, MvPolynomial.rename_rename, Equiv.symm_comp_self,
        MvPolynomial.rename_id, AlgHom.id_apply]
      exact approximates_of_orderGe_sub (by rw [sub_self]; exact orderGe_zero 1)
  have ht_mono : Monotone t := by
    intro r₁ r₂ hr
    refine csInf_le_csInf (OrderBot.bddBelow _) (ht_nonempty r₂) ?_
    rintro s ⟨M, σ, Θ, hpart, hbd, hwidth, happrox, hs⟩
    exact ⟨M, σ, Θ, hpart, hbd, hr.trans hwidth, happrox, hs⟩
  have ht_lb : ∀ (M : ℕ) (σ : List ℕ), IsPartition σ → (∀ x ∈ σ, x ≤ M) →
      ∀ Θ : SPFormula F⸨X⸩ (M * M),
        Approximates (rename finProdFinEquiv.symm Θ.polynomial)
          (bidet F (canonTab M σ) (canonTab M σ)) →
        t (σ.headD 0) ≤ Θ.nodeCount := by
    intro M σ hpart hbd Θ happrox
    exact Nat.sInf_le ⟨M, σ, Θ, hpart, hbd, le_rfl, happrox, rfl⟩
  have ht_sp : IsSuperPoly t := by
    intro B
    let B' : ℕ := (2 * c₂ + 1) * B + c₁ + 2
    obtain ⟨D₀, hD₀⟩ := hf_hard B'
    let D₁ : ℕ := max (max D₀ (c₁ + 5)) (max c₂ 5)
    let R₀ : ℕ := (D₁ + 1) ^ c₂ + c₂
    refine ⟨R₀, fun r hr => ?_⟩
    set d : ℕ := Nat.floor (((r - c₂ : ℕ) : ℝ) ^ (1 / (c₂ : ℝ)))
    have hrc2 : c₂ ≤ r := by
      have : c₂ ≤ R₀ := by dsimp only [R₀]; omega
      omega
    have hd_ge_D1 : D₁ ≤ d := by
      apply Nat.le_floor
      have h1 : ((D₁ : ℝ) ^ (c₂ : ℕ)) ≤ ((r - c₂ : ℕ) : ℝ) := by
        have hnat : D₁ ^ c₂ ≤ r - c₂ := by
          have : D₁ ^ c₂ + c₂ ≤ (D₁ + 1) ^ c₂ + c₂ :=
            Nat.add_le_add_right (Nat.pow_le_pow_left (Nat.le_succ D₁) c₂) c₂
          omega
        exact_mod_cast hnat
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : (0 : ℝ) ≤ 1 / (c₂ : ℝ))
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h2
      have hc2_ne : (c₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : c₂ ≠ 0)
      rw [mul_one_div_cancel hc2_ne, Real.rpow_one] at h2
      exact h2
    have hd_pow_le : d ^ c₂ + c₂ ≤ r := by
      have h1 : (d : ℝ) ≤ ((r - c₂ : ℕ) : ℝ) ^ (1 / (c₂ : ℝ)) := Nat.floor_le (by positivity)
      have h2 : (d : ℝ) ^ (c₂ : ℕ) ≤ ((r - c₂ : ℕ) : ℝ) := by
        have hp := pow_le_pow_left₀ (by positivity) h1 c₂
        rw [← Real.rpow_natCast (((r - c₂ : ℕ) : ℝ) ^ (1 / (c₂ : ℝ))),
          ← Real.rpow_mul (by positivity)] at hp
        have hc2_ne : (c₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : c₂ ≠ 0)
        rw [one_div_mul_cancel hc2_ne, Real.rpow_one] at hp
        exact hp
      have hnat : d ^ c₂ ≤ r - c₂ := by exact_mod_cast h2
      omega
    have hr_le_d1 : r ≤ (d + 1) ^ c₂ + c₂ := by
      have h1 : ((r - c₂ : ℕ) : ℝ) ^ (1 / (c₂ : ℝ)) < (d : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : ((r - c₂ : ℕ) : ℝ) ≤ ((d + 1 : ℕ) : ℝ) ^ (c₂ : ℕ) := by
        have hp := pow_le_pow_left₀ (by positivity) h1.le c₂
        rw [← Real.rpow_natCast (((r - c₂ : ℕ) : ℝ) ^ (1 / (c₂ : ℝ))),
          ← Real.rpow_mul (by positivity)] at hp
        have hc2_ne : (c₂ : ℝ) ≠ 0 := by exact_mod_cast (by omega : c₂ ≠ 0)
        rw [one_div_mul_cancel hc2_ne, Real.rpow_one] at hp
        simpa using hp
      have hnat : r - c₂ ≤ (d + 1) ^ c₂ := by exact_mod_cast h2
      omega
    refine le_csInf (ht_nonempty r) ?_
    rintro s ⟨M, σ, Θ, hpart, hbd, hwidth, happrox, rfl⟩
    have ⟨_, hne_b⟩ := canonBidet_mem_and_ne_zero (F := F) hpart hbd
    have hmem_abp : bidet F (canonTab M σ) (canonTab M σ) ∈
        determinantalIdeal F M M (d ^ c₂ + c₂) :=
      bidet_mem_determinantalIdeal_of_width_ge (rfl : tabShape (canonTab M σ) = _)
        (by rw [tabWidth_eq_headD, tabShape_canonTab hbd]; omega)
    obtain ⟨h, hh_eq, hh_approx⟩ := approximates_iff_exists_powerSeries.1 happrox
    obtain ⟨k0, Φ, Nscale, hNscale, _, hΦ_approx⟩ :=
      proj_to_small_abp hmem_abp hne_b hh_approx (hf_abp d)
    rw [ringChar.eq_zero] at hΦ_approx
    simp only [↓reduceIte] at hΦ_approx
    have hscale_eq :
        MvPolynomial.map ((substDeltaPow F Nscale hNscale).comp HahnSeries.C) h =
          rename finProdFinEquiv.symm
            (spFormulaMapConst (scaleLaurentSeries F Nscale hNscale) Θ).polynomial := by
      rw [substDeltaPow_comp_C_eq_scaleLaurentSeries Nscale hNscale, ← MvPolynomial.map_map,
        hh_eq, MvPolynomial.map_rename, polynomial_spFormulaMapConst]
    let Θ' := spFormulaMapConst (scaleLaurentSeries F Nscale hNscale) Θ
    let Ψ := spFormulaComposeDepthThree Φ Θ'
    have hΨ_approx : Approximates Ψ.polynomial (f d) := by
      have hpoly : Ψ.polynomial =
          Φ.eval (MvPolynomial.map ((substDeltaPow F Nscale hNscale).comp HahnSeries.C) h) := by
        rw [polynomial_spFormulaComposeDepthThree, hscale_eq]
      rw [hpoly]
      exact hΦ_approx
    have hd_ge_D0 : D₀ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hd_ge_D1
    have hlb_d : d ^ B' ≤ Ψ.nodeCount := hD₀ d hd_ge_D0 Ψ hΨ_approx
    have hΨ_ub : Ψ.nodeCount ≤ Θ.nodeCount * (N d + 2) + 2 := by
      simpa [Θ'] using nodeCount_spFormulaComposeDepthThree_le Φ Θ'
    have hd_ge_5 : 5 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd_ge_D1
    have hd_ge_c1 : c₁ + 5 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hd_ge_D1
    have hd_ge_c2 : c₂ ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd_ge_D1
    have hNd_le : N d + 4 ≤ d ^ (c₁ + 1) := by
      have h1 := hN_poly d
      by_cases hc10 : c₁ = 0
      · subst hc10; simp at h1 ⊢; omega
      · have h2 : c₁ + 4 ≤ d ^ c₁ :=
          (by omega : c₁ + 4 ≤ d).trans (le_self_pow₀ (by omega) hc10)
        have h3 : 2 * d ^ c₁ ≤ d ^ (c₁ + 1) := by
          rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
        omega
    have hr_le_d : r ≤ d ^ (2 * c₂ + 1) := by
      have h1 : d + 1 ≤ d ^ 2 := by nlinarith only [hd_ge_5]
      have h2 : (d + 1) ^ c₂ ≤ d ^ (2 * c₂) := by
        calc (d + 1) ^ c₂ ≤ (d ^ 2) ^ c₂ := Nat.pow_le_pow_left h1 c₂
          _ = d ^ (2 * c₂) := (pow_mul d 2 c₂).symm
      have h3 : c₂ ≤ d ^ (2 * c₂) :=
        hd_ge_c2.trans (le_self_pow₀ (by omega) (by omega))
      have h4 : 2 * d ^ (2 * c₂) ≤ d ^ (2 * c₂ + 1) := by
        rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hrB_le : r ^ B ≤ d ^ (2 * B * c₂ + B) := by
      calc r ^ B ≤ (d ^ (2 * c₂ + 1)) ^ B := Nat.pow_le_pow_left hr_le_d B
        _ = d ^ ((2 * c₂ + 1) * B) := (pow_mul d _ B).symm
        _ = d ^ (2 * B * c₂ + B) := by congr 1; ring
    have hexp_le : (2 * B * c₂ + B) + (c₁ + 1) ≤ B' := by
      dsimp only [B']; nlinarith only []
    have hΘ_pos : 1 ≤ Θ.nodeCount := by
      cases Θ with
      | input _ => simp [Formula.nodeCount_input]
      | gate _ _ => simp [Formula.nodeCount_gate]
    have hΨ_le : Ψ.nodeCount ≤ Θ.nodeCount * (N d + 4) := by
      calc Ψ.nodeCount ≤ Θ.nodeCount * (N d + 2) + 2 := hΨ_ub
        _ ≤ Θ.nodeCount * (N d + 2) + Θ.nodeCount * 2 := by nlinarith only [hΘ_pos]
        _ = Θ.nodeCount * (N d + 4) := by ring
    have hmul : r ^ B * d ^ (c₁ + 1) ≤ Θ.nodeCount * d ^ (c₁ + 1) := by
      calc r ^ B * d ^ (c₁ + 1)
          ≤ d ^ (2 * B * c₂ + B) * d ^ (c₁ + 1) := Nat.mul_le_mul_right _ hrB_le
        _ = d ^ ((2 * B * c₂ + B) + (c₁ + 1)) := (pow_add d _ _).symm
        _ ≤ d ^ B' := Nat.pow_le_pow_right (by omega) hexp_le
        _ ≤ Ψ.nodeCount := hlb_d
        _ ≤ Θ.nodeCount * (N d + 4) := hΨ_le
        _ ≤ Θ.nodeCount * d ^ (c₁ + 1) := Nat.mul_le_mul_left _ hNd_le
    exact Nat.le_of_mul_le_mul_right hmul (Nat.pow_pos (by omega))
  exact formula_recursion_superpoly_lb ht_mono ht_sp ht_lb k hk ε hε C

end FormulaHardnessRandomness

end Papers.arxiv_2112_00792
