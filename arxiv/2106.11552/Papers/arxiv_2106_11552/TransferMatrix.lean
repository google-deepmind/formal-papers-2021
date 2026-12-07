module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Darbinyan, Rostislav Grigorchuk, Asif
   Shaikh, "Finitely generated subgroups of free groups as formal languages and their cogrowth",
   arXiv:2106.11552 (v2), https://arxiv.org/abs/2106.11552, DOI:
   https://doi.org/10.46298/jgcc.2021.13.2.7617. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Computability.Automata.GeneratingSeries
public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.PowerSeries.Basic
public import Papers.arxiv_2106_11552.AutomataDefs

import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Charpoly.Reverse
import TauCeti.LinearAlgebra.Matrix.Polynomial

/-!
# Transfer Matrix Method and Stanley's Theorem 4.7.2 (§6.2)

Formalization of the walk generating series, transfer matrix identity `(I - zM)⁻¹ = ∑ Mⁿ zⁿ`,
Stanley's Theorem 4.7.2 (polynomial/adjugate formula and rational function degree bound), and
the finite-automaton generating series formula for
`"Finitely generated subgroups of free groups as formal languages and their cogrowth"`
(`arXiv:2106.11552v2`).

## Main declarations

- `walkSeries`, `walkMatrix`, `one_sub_X_smul_mul_walkMatrix`, `walkMatrix_mul_one_sub_X_smul`
- `stanley_4_7_2`, `walkRatFunc`, `stanley_4_7_2_intDegree_lt`
- `generatingSeries_dfa_eq_sum_walkSeries`, `generatingSeries_dfa_eq_dotProduct_walkMatrix`

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2106_11552

open scoped Matrix

section TransferMatrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Walk generating series `γ_{ij}(G, z) = ∑_{n ≥ 0} (M ^ n) i j · z ^ n ∈ ℚ⟦X⟧`. -/
noncomputable def walkSeries (M : Matrix ι ι ℤ) (i j : ι) : PowerSeries ℚ :=
  PowerSeries.mk fun n ↦ ((M ^ n) i j : ℚ)

theorem walkSeries_def (M : Matrix ι ι ℤ) (i j : ι) :
    walkSeries M i j = PowerSeries.mk fun n ↦ ((M ^ n) i j : ℚ) := by rfl

@[simp]
theorem coeff_walkSeries (M : Matrix ι ι ℤ) (i j : ι) (n : ℕ) :
    PowerSeries.coeff n (walkSeries M i j) = ((M ^ n) i j : ℚ) :=
  PowerSeries.coeff_mk n _

/-- Matrix of walk generating series `(I - zM)⁻¹ = ∑_{n ≥ 0} M^n z^n`. -/
noncomputable def walkMatrix (M : Matrix ι ι ℤ) : Matrix ι ι (PowerSeries ℚ) :=
  Matrix.of fun i j ↦ walkSeries M i j

theorem walkMatrix_def (M : Matrix ι ι ℤ) :
    walkMatrix M = Matrix.of fun i j ↦ walkSeries M i j := by rfl

@[simp]
theorem walkMatrix_apply (M : Matrix ι ι ℤ) (i j : ι) :
    walkMatrix M i j = walkSeries M i j := by rfl

theorem one_sub_X_smul_mul_walkMatrix (M : Matrix ι ι ℤ) :
    (1 - (PowerSeries.X : PowerSeries ℚ) • M.map (algebraMap ℤ (PowerSeries ℚ))) *
      walkMatrix M = 1 := by
  rw [sub_mul, one_mul, smul_mul_assoc]
  ext i j n
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  cases n with
  | zero =>
    simp only [map_sub, map_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_X, zero_mul, sub_zero, walkMatrix_apply, coeff_walkSeries,
      pow_zero, Matrix.one_apply, Int.cast_ite, Int.cast_one, Int.cast_zero]
    split_ifs <;> simp
  | succ n =>
    simp only [map_sub, PowerSeries.coeff_succ_X_mul, walkMatrix_apply, coeff_walkSeries,
      Matrix.map_apply, map_sum, Matrix.one_apply]
    have hpow :
        ∑ k : ι,
          PowerSeries.coeff n (algebraMap ℤ (PowerSeries ℚ) (M i k) * walkSeries M k j) =
            ∑ k : ι, (M i k : ℚ) * ((M ^ n) k j : ℚ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmap : algebraMap ℤ (PowerSeries ℚ) (M i k) = PowerSeries.C (M i k : ℚ) := by
        ext m; simp
      rw [hmap, PowerSeries.coeff_C_mul, coeff_walkSeries]
    rw [hpow]
    have hsucc : ((M ^ (n + 1)) i j : ℚ) = ∑ k : ι, (M i k : ℚ) * ((M ^ n) k j : ℚ) := by
      rw [pow_succ', Matrix.mul_apply]
      push_cast
      rfl
    rw [hsucc, sub_self]
    split_ifs <;> simp

theorem walkMatrix_mul_one_sub_X_smul (M : Matrix ι ι ℤ) :
    walkMatrix M *
      (1 - (PowerSeries.X : PowerSeries ℚ) • M.map (algebraMap ℤ (PowerSeries ℚ))) = 1 := by
  rw [mul_sub, mul_one, mul_smul_comm]
  ext i j n
  rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  cases n with
  | zero =>
    simp only [map_sub, map_mul, PowerSeries.coeff_zero_eq_constantCoeff,
      PowerSeries.constantCoeff_X, zero_mul, sub_zero, walkMatrix_apply, coeff_walkSeries,
      pow_zero, Matrix.one_apply, Int.cast_ite, Int.cast_one, Int.cast_zero]
    split_ifs <;> simp
  | succ n =>
    simp only [map_sub, PowerSeries.coeff_succ_X_mul, walkMatrix_apply, coeff_walkSeries,
      Matrix.map_apply, map_sum, Matrix.one_apply]
    have hpow :
        ∑ k : ι,
          PowerSeries.coeff n (walkSeries M i k * algebraMap ℤ (PowerSeries ℚ) (M k j)) =
            ∑ k : ι, ((M ^ n) i k : ℚ) * (M k j : ℚ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmap : algebraMap ℤ (PowerSeries ℚ) (M k j) = PowerSeries.C (M k j : ℚ) := by
        ext m; simp
      rw [hmap, PowerSeries.coeff_mul_C, coeff_walkSeries]
    rw [hpow]
    have hsucc : ((M ^ (n + 1)) i j : ℚ) = ∑ k : ι, ((M ^ n) i k : ℚ) * (M k j : ℚ) := by
      rw [pow_succ, Matrix.mul_apply]
      push_cast
      rfl
    rw [hsucc, sub_self]
    split_ifs <;> simp

/-- **Stanley Theorem 4.7.2 (polynomial/minor form)**: in `ℚ⟦X⟧`,
`det(I - X M) * walkSeries M i j = adjugate(I - X M) i j`. -/
theorem stanley_4_7_2 (M : Matrix ι ι ℤ) (i j : ι) :
    let MQ : Matrix ι ι ℚ := M.map (algebraMap ℤ ℚ)
    let A : Matrix ι ι (Polynomial ℚ) := 1 - (Polynomial.X : Polynomial ℚ) • MQ.map Polynomial.C
    ((A.det : Polynomial ℚ) : PowerSeries ℚ) * walkSeries M i j =
      ((A.adjugate i j : Polynomial ℚ) : PowerSeries ℚ) := by
  intro MQ A
  let f : Polynomial ℚ →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
  have hA : A.map f =
      1 - (PowerSeries.X : PowerSeries ℚ) • M.map (algebraMap ℤ (PowerSeries ℚ)) := by
    refine Matrix.ext fun r s ↦ ?_
    have hC : f (Polynomial.C (MQ r s)) = algebraMap ℤ (PowerSeries ℚ) (M r s) := by
      ext m; simp [f, MQ]
    have hX : f Polynomial.X = PowerSeries.X := Polynomial.coe_X
    by_cases hrs : r = s
    · subst hrs
      simp only [A, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.smul_apply,
        smul_eq_mul, map_sub, map_one, map_mul, hX, hC]
    · simp only [A, Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply_ne hrs, zero_sub,
        Matrix.smul_apply, smul_eq_mul, map_neg, map_mul, hX, hC]
  have hadj := Matrix.adjugate_mul A
  have hadj_ps : (A.adjugate).map f * (A.map f) =
      (A.det : PowerSeries ℚ) • (1 : Matrix ι ι (PowerSeries ℚ)) := by
    rw [← Matrix.map_mul, hadj]
    ext r s
    by_cases hrs : r = s <;> simp [hrs, f]
  have hprod := congrArg (fun X ↦ X * walkMatrix M) hadj_ps
  rw [Matrix.mul_assoc, hA, one_sub_X_smul_mul_walkMatrix M, Matrix.mul_one] at hprod
  have hij := congrFun (congrFun hprod i) j
  simpa [f, Matrix.smul_apply, Matrix.one_mul, smul_eq_mul] using hij.symm

/-- Rational function `r_{ij}(z) = adjugate(I - zM)_{ij} / det(I - zM) ∈ RatFunc ℚ`. -/
noncomputable def walkRatFunc (M : Matrix ι ι ℤ) (i j : ι) : RatFunc ℚ :=
  let MQ : Matrix ι ι ℚ := M.map (algebraMap ℤ ℚ)
  let A : Matrix ι ι (Polynomial ℚ) := 1 - (Polynomial.X : Polynomial ℚ) • MQ.map Polynomial.C
  algebraMap (Polynomial ℚ) (RatFunc ℚ) (A.adjugate i j) /
    algebraMap (Polynomial ℚ) (RatFunc ℚ) A.det

omit [Fintype ι] in
private lemma natDegree_one_sub_X_smul_submatrix_le {m : Type*}
    (MQ : Matrix ι ι ℚ) (f g : m → ι) (r s : m) :
    (((1 - (Polynomial.X : Polynomial ℚ) • MQ.map Polynomial.C).submatrix f g)
        r s).natDegree ≤ 1 := by
  simp only [Matrix.submatrix_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
    Matrix.map_apply, smul_eq_mul]
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · by_cases h : f r = g s <;> simp [h]
  · exact Polynomial.natDegree_mul_le.trans (by simp)

/-- **Stanley Theorem 4.7.2 (degree bound)**: if `walkRatFunc M i j ≠ 0`, its `RatFunc.intDegree`
is strictly less than the multiplicity `n₀` of `0` as an eigenvalue of `M`. -/
theorem stanley_4_7_2_intDegree_lt (M : Matrix ι ι ℤ) (i j : ι)
    (hr : walkRatFunc M i j ≠ 0) :
    (walkRatFunc M i j).intDegree <
      ((M.map (algebraMap ℤ ℚ)).charpoly.rootMultiplicity 0 : ℤ) := by
  let MQ : Matrix ι ι ℚ := M.map (algebraMap ℤ ℚ)
  let A : Matrix ι ι (Polynomial ℚ) := 1 - (Polynomial.X : Polynomial ℚ) • MQ.map Polynomial.C
  have hdet_eq : A.det = MQ.charpolyRev := rfl
  have hdet_ne : A.det ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial ℚ ↦ p.coeff 0) h0
    rw [hdet_eq, Matrix.coeff_charpolyRev_zero] at hc
    exact one_ne_zero hc
  have hadj_ne : A.adjugate i j ≠ 0 := by
    intro h0
    apply hr
    change algebraMap (Polynomial ℚ) (RatFunc ℚ) (A.adjugate i j) /
      algebraMap (Polynomial ℚ) (RatFunc ℚ) A.det = 0
    rw [h0, map_zero, zero_div]
  rw [walkRatFunc, RatFunc.intDegree_div (RatFunc.algebraMap_ne_zero hadj_ne)
      (RatFunc.algebraMap_ne_zero hdet_ne),
    RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial]
  have hdeg_det : A.det.natDegree = Fintype.card ι - MQ.charpoly.rootMultiplicity 0 := by
    rw [hdet_eq, ← Matrix.reverse_charpoly, Polynomial.reverse_natDegree,
      Matrix.charpoly_natDegree_eq_dim, Polynomial.rootMultiplicity_eq_natTrailingDegree']
  have hdeg_adj : (A.adjugate i j).natDegree ≤ Fintype.card ι - 1 := by
    have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
    let e := Fintype.equivFinOfCardEq
      (show Fintype.card ι = (Fintype.card ι - 1).succ by omega)
    let A' := A.submatrix e.symm e.symm
    have hadj_sub : A.adjugate i j = A'.adjugate (e i) (e j) := by
      have h := congrFun (congrFun (Matrix.adjugate_submatrix_equiv_self e.symm A) (e i)) (e j)
      simp [A']
    rw [hadj_sub, Matrix.adjugate_fin_succ_eq_det_submatrix]
    by_cases hdet0 : (A'.submatrix (e j).succAbove (e i).succAbove).det = 0
    · simp [hdet0]
    · rw [Polynomial.natDegree_mul (pow_ne_zero _ (by norm_num)) hdet0]
      simp only [Polynomial.natDegree_pow, Polynomial.natDegree_neg, Polynomial.natDegree_one,
        mul_zero, zero_add]
      have hsub_eq : A'.submatrix (e j).succAbove (e i).succAbove =
          A.submatrix (fun r ↦ e.symm ((e j).succAbove r))
            (fun s ↦ e.symm ((e i).succAbove s)) := rfl
      rw [hsub_eq]
      have hle := Matrix.natDegree_det_le_of_natDegree_le
        (A.submatrix (fun r ↦ e.symm ((e j).succAbove r))
          (fun s ↦ e.symm ((e i).succAbove s))) (fun _ ↦ 1)
        (natDegree_one_sub_X_smul_submatrix_le MQ _ _)
      simpa using hle
  have hn0_le : MQ.charpoly.rootMultiplicity 0 ≤ Fintype.card ι := by
    rw [Polynomial.rootMultiplicity_eq_natTrailingDegree', ← Matrix.charpoly_natDegree_eq_dim MQ]
    exact Polynomial.natTrailingDegree_le_natDegree _
  have hdeg_det' : A.det.natDegree =
      Fintype.card ι - (M.map (algebraMap ℤ ℚ)).charpoly.rootMultiplicity 0 := hdeg_det
  have hn0_le' : (M.map (algebraMap ℤ ℚ)).charpoly.rootMultiplicity 0 ≤ Fintype.card ι := hn0_le
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have h1 : (A.adjugate i j).natDegree <
      A.det.natDegree + (M.map (algebraMap ℤ ℚ)).charpoly.rootMultiplicity 0 := by
    rw [hdeg_det']
    omega
  change ((A.adjugate i j).natDegree : ℤ) - (A.det.natDegree : ℤ) <
    ((M.map (algebraMap ℤ ℚ)).charpoly.rootMultiplicity 0 : ℤ)
  omega

private def dfaPathOfEvalFrom {α Q : Type*} (M : DFA α Q) :
    ∀ (s : Q) (w : List α), M.toNFA.Path s (M.evalFrom s w) w
  | s, [] => NFA.Path.nil s
  | s, a :: w => NFA.Path.cons (M.step s a) s (M.evalFrom s (a :: w)) a w rfl
      (dfaPathOfEvalFrom M (M.step s a) w)

private theorem evalFrom_eq_of_toNFA_path {α Q : Type*} {M : DFA α Q} :
    ∀ {s q : Q} {w : List α}, M.toNFA.Path s q w → M.evalFrom s w = q
  | _, _, [], NFA.Path.nil _ => rfl
  | s, q, a :: w, NFA.Path.cons r _ _ _ _ hr p => by
    have hstep : r = M.step s a := hr
    subst hstep
    rw [DFA.evalFrom_cons]
    exact evalFrom_eq_of_toNFA_path (M := M) p

private theorem wordCount_dfa_accepts {α Q : Type*} [Fintype α] [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) (n : ℕ) :
    Language.wordCount M.accepts n =
      ∑ q : Q,
        (by
          classical
          exact if q ∈ M.accept then ((nfaAdjMatrixNat M.toNFA) ^ n) M.start q else 0) := by
  classical
  let e : {w : List α | w ∈ M.accepts ∧ w.length = n} ≃
      Σ q : {q : Q // q ∈ M.accept},
        Σ w : {w : List α // w.length = n}, M.toNFA.Path M.start q.1 w.1 :=
    { toFun := fun ⟨w, hw, hlen⟩ ↦
        ⟨⟨M.eval w, hw⟩, ⟨w, hlen⟩, dfaPathOfEvalFrom M M.start w⟩
      invFun := fun ⟨⟨q, hq⟩, ⟨w, hlen⟩, p⟩ ↦
        ⟨w, by rw [DFA.mem_accepts, DFA.eval, evalFrom_eq_of_toNFA_path p]; exact hq, hlen⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨q, hq⟩, ⟨w, hlen⟩, p⟩ ↦ by
        have hev : M.evalFrom M.start w = q := evalFrom_eq_of_toNFA_path p
        subst hev
        refine Sigma.ext rfl (heq_of_eq (Sigma.ext rfl ?_))
        have hdet : ∀ s a, (M.toNFA.step s a).Subsingleton :=
          (nfaIsDeterministic_def M.toNFA).mp (dfa_toNFA_isDeterministic M)
        have hsub := nfaPath_subsingleton_of_isDeterministic hdet M.start (M.eval w) (M.eval w) w
          (dfaPathOfEvalFrom M M.start w) p
        exact (Sigma.mk.inj_iff.mp hsub).2 }
  have _ : ∀ (q : {q : Q // q ∈ M.accept}) (w : {w : List α // w.length = n}),
      Finite (M.toNFA.Path M.start q.1 w.1) :=
    fun q w ↦ nfaPath_finite M.toNFA w.1 M.start q.1
  have _ : Finite {w : List α // w.length = n} :=
    (Language.finite_words_of_length (⊤ : Language α) n).to_subtype.of_injective
      (fun ⟨w, hw⟩ ↦ ⟨w, trivial, hw⟩) fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by cases h; rfl
  rw [Language.wordCount_def, Nat.card_congr e, Nat.card_sigma]
  simp_rw [← nfaAdjMatrixNat_pow_apply M.toNFA n M.start _]
  rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ M.accept)) (fun _ ↦ by simp)]
  simp [Finset.sum_filter]

variable {α Q : Type*}

/-- Generating series of a finite `DFA α Q` coerced to `ℚ⟦X⟧` equals the sum of walk series from
`M.start` to each `q ∈ M.accept`. -/
theorem generatingSeries_dfa_eq_sum_walkSeries [Fintype α] [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) :
    PowerSeries.map (Nat.castRingHom ℚ) (Language.generatingSeries M.accepts) =
      ∑ q : Q,
        (by
          classical
          exact if q ∈ M.accept then walkSeries (nfaAdjMatrixInt M.toNFA) M.start q else 0) := by
  classical
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, Language.coeff_generatingSeries, wordCount_dfa_accepts M n,
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q ∈ M.accept
  · simp [hq, nfaAdjMatrixInt_pow_apply]
  · simp [hq]

/-- Matrix transfer formula for a finite `DFA α Q` (`pro:cogrow_from_auto` / `transfer`):
`generatingSeries M.accepts` coerced to `ℚ⟦X⟧` equals `i ⬝ᵥ (walkMatrix A *ᵥ f)`. -/
theorem generatingSeries_dfa_eq_dotProduct_walkMatrix [Fintype α] [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) :
    let initVec : Q → PowerSeries ℚ := Pi.single M.start 1
    let finalVec : Q → PowerSeries ℚ := fun q ↦ by classical exact if q ∈ M.accept then 1 else 0
    PowerSeries.map (Nat.castRingHom ℚ) (Language.generatingSeries M.accepts) =
      initVec ⬝ᵥ (walkMatrix (nfaAdjMatrixInt M.toNFA) *ᵥ finalVec) := by
  classical
  intro initVec finalVec
  rw [generatingSeries_dfa_eq_sum_walkSeries M, dotProduct]
  simp only [initVec, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Matrix.mulVec, dotProduct, walkMatrix_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  by_cases hq : q ∈ M.accept <;> simp [finalVec, hq]

end TransferMatrix

end Papers.arxiv_2106_11552
