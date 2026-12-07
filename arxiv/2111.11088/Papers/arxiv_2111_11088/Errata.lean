module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaroslav Hrdina, Ales Navrat, Petr Vasik,
   Lenka Zalabova, "Note on geometric algebras and control problems with SO(3)-symmetries",
   arXiv:2111.11088, https://arxiv.org/abs/2111.11088. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_11088.CarnotSymmetries
public import Papers.arxiv_2111_11088.Control36
public import Papers.arxiv_2111_11088.Control47
public import Papers.arxiv_2111_11088.GeometricAlgebra
public import Papers.arxiv_2111_11088.RotorConstruction

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.CliffordAlgebra.Spin.Basic
import TauCeti.LinearAlgebra.CliffordAlgebra.Vectors
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Statement Discrepancies, Counterexamples, and Repaired Cross-References (`arXiv:2111.11088v2`)

Compiling counterexamples on the genuine Carnot, sub-Riemannian, and Euclidean geometric-algebra
carriers for the seven statement and proof discrepancies in *A note on geometric algebras and
control problems with SO(3)-symmetries* (`arXiv:2111.11088v2`), paired with cross-references to
the repaired results proved under standard Lean axioms:

1. **$(4,7)$ Carnot law (`\eqref{grupa2}`, L484)**: $\frac{1}{2}\ell \times \ell'$ gives
   $Y_0^{\mathrm{comp}} = \partial_x$ and $[Y_0^{\mathrm{comp}}, Y_1^{\mathrm{comp}}] = 0$
   (`compiledFrame47_disagrees_with_vf`); repaired by `repaired_leftMul47_frame_and_bracket`.
2. **$(4,7)$ fiber level set (L563)**: at $K = (2, 0, 0)$ and $(C_1, C_2, C_3) = (1, 0, 0)$,
   $\|h\|^2 = 4 \neq 1$ ($C = 0$) and $\|h\|^2 = 8 \neq 1$ ($C_4 = 1$)
   (`fiberSol47_levelSet_counterexample`, `fiberSol47_r2Vec_levelSet_counterexample`); repaired
   by `fiberSol47_unit_norm_iff`.
3. **Lemma `\label{l2b}` (L907) and Algorithm `\label{algor}` (L991)**: $NO(x) = NO(x)$ fails to
   imply $x_1 = y_1$ (`wedgeVecs_opns_self_typo_counterexample`), while
   $\widehat{1 + \hat H_V^* \hat H_W^*}$ maps $x_1 \mapsto -y_1$
   (`algor_reversed_factor_counterexample`) and vanishes at $n_V + n_W = 0$
   (`algor_antipodal_vanishing_counterexample`); repaired by `algorRotor`.
4. **GA horizontal ODE signs (`\eqref{rr1GA}`, L1013; `\eqref{xlGA}`, L1113)**: canonical
   geodesic bivector velocities carry $+\frac{1}{2}$ rather than $-\frac{1}{2}$ or $-1$
   (`geodesic36_bivec_deriv_sign`, `geodesic47_bivec_deriv_sign`).
5. **$M/SO(3)$ invariants (`\label{prop4}`, `\eqref{inv}`, L1090–1097)**: printed $z \cdot z$
   and $(x \wedge z)^*$ disagree with `invariants36`
   (`compiledInv36_disagrees_with_canonicalGeodesic36`).
6. **$N/SO(3)$ invariants (`\label{prop5}`, `\eqref{inv2}`, L1196–1201)**: printed
   $(\ell \cdot y)e_1$ and $y \cdot y$ disagree with `invariants47`
   (`compiledInv47_disagrees_with_canonicalGeodesic47`).
7. **Proof of Proposition `\label{geodesics}` (L1049–1059)**: $(\bar v_1 \times \bar v_2) \cdot
   v_3 = -1$ obstructs $SO(3)$ alignment (`compiledBarV_handedness_obstruction`,
   `compiledBarV_stdVec_counterexample`); repaired by `repaired_barV_so3_alignment`.

## Main declarations
- `compiledLeftMul47`, `compiledFrame47`, `compiledFrame47_disagrees_with_vf`,
  `repaired_leftMul47_frame_and_bracket`, `fiberSol47_levelSet_counterexample`,
  `fiberSol47_r2Vec_levelSet_counterexample`, `fiberSol47_unit_norm_iff`.
- `wedgeVecs_opns_self_typo_counterexample`, `algor_reversed_factor_counterexample`,
  `algor_antipodal_vanishing_counterexample`, `geodesic36_bivec_deriv_sign`,
  `geodesic47_bivec_deriv_sign`.
- `compiledInv36NormZ`, `compiledInv36Mixed`, `compiledInv36_disagrees_with_canonicalGeodesic36`,
  `compiledInv47Mixed`, `compiledInv47NormY`, `compiledInv47_disagrees_with_canonicalGeodesic47`.
- `compiledBarV1`, `compiledBarV2`, `compiledBarV_handedness_obstruction`,
  `compiledBarV_stdVec_counterexample`, `repaired_barV_so3_alignment`.

## Source correspondence
- `arxiv_version.tex` (`arXiv:2111.11088v2`): Sections 2.2, 3.4,
  4.1, and 4.2 (`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2111_11088

open CliffordAlgebra Matrix TauCeti.Matrix.SpecialOrthogonalGroup
open scoped Matrix

/-! ### 1. $(4,7)$ Carnot Group Multiplication Law (`\eqref{grupa2}`, `arxiv_version.tex` L484) -/

/-- Literal left-translation map $(x, \ell, y) \cdot (x', \ell', y') =
(x + x', \ell + \ell', y + y' + \frac{1}{2} \ell \times \ell')$. -/
noncomputable def compiledLeftMul47 (q q' : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  (q.1 + q'.1, q.2.1 + q'.2.1, q.2.2 + q'.2.2 + (1 / 2 : ℝ) • (q.2.1 ⨯₃ q'.2.1))
/-- Definitional unfolding of `compiledLeftMul47`. -/
theorem compiledLeftMul47_def (q q' : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    compiledLeftMul47 q q' =
      (q.1 + q'.1, q.2.1 + q'.2.1, q.2.2 + q'.2.2 + (1 / 2 : ℝ) • (q.2.1 ⨯₃ q'.2.1)) := by rfl

/-- Left-invariant horizontal vector fields pushed forward from `0` by `compiledLeftMul47`. -/
noncomputable def compiledFrame47 (a : Fin 4) (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  fderiv ℝ (compiledLeftMul47 q) 0 (Fin.cases (1, 0, 0) (fun j ↦ (0, Pi.single j 1, 0)) a)
/-- Definitional unfolding of `compiledFrame47`. -/
theorem compiledFrame47_def (a : Fin 4) (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    compiledFrame47 a q = fderiv ℝ (compiledLeftMul47 q) 0
      (Fin.cases (1, 0, 0) (fun j ↦ (0, Pi.single j 1, 0)) a) := by rfl

private noncomputable def compiledLeftMul47Lin (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ (v.1, v.2.1, v.2.2 + (1 / 2 : ℝ) • (q.2.1 ⨯₃ v.2.1))
      map_add' := fun u v ↦ Prod.ext rfl (Prod.ext rfl (by
        simp only [Prod.snd_add, Prod.fst_add, map_add, smul_add]; abel))
      map_smul' := fun c v ↦ Prod.ext rfl (Prod.ext rfl (by
        simp only [RingHom.id_apply, Prod.smul_snd, Prod.smul_fst, map_smul, smul_add,
          smul_comm c])) }

private theorem fderiv_compiledLeftMul47_zero (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    fderiv ℝ (compiledLeftMul47 q) 0 = compiledLeftMul47Lin q := by
  have h : compiledLeftMul47 q = fun v ↦ q + compiledLeftMul47Lin q v := by
    ext v i <;> simp [compiledLeftMul47_def, compiledLeftMul47Lin, add_assoc]
  rw [h]; exact ((compiledLeftMul47Lin q).hasFDerivAt.const_add q).fderiv

/-- The zeroth horizontal vector field from `compiledLeftMul47` is identically `(1, 0, 0)`. -/
@[simp] theorem compiledFrame47_zero (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    compiledFrame47 0 q = (1, 0, 0) := by
  rw [compiledFrame47_def, fderiv_compiledLeftMul47_zero]; ext <;> simp [compiledLeftMul47Lin]

/-- For `j : Fin 3`, `compiledFrame47 j.succ q` equals `(0, e_j, (1 / 2) • (q.2.1 ⨯₃ e_j))`. -/
@[simp] theorem compiledFrame47_succ (j : Fin 3) (q : ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    compiledFrame47 j.succ q = (0, Pi.single j 1, (1 / 2 : ℝ) • (q.2.1 ⨯₃ Pi.single j 1)) := by
  rw [compiledFrame47_def, fderiv_compiledLeftMul47_zero]; ext <;> simp [compiledLeftMul47Lin]

/-- The horizontal fields induced by `compiledLeftMul47` disagree with `frame47 0` at
`(0, ![1, 0, 0], 0)` and have vanishing Lie bracket `[Y₀, Y₁]` at the origin, whereas
`verticalFrame47 0 0` is nonzero. -/
theorem compiledFrame47_disagrees_with_vf :
    compiledFrame47 0 (0, ![1, 0, 0], 0) ≠ frame47 0 (0, ![1, 0, 0], 0) ∧
      VectorField.lieBracket ℝ (compiledFrame47 0) (compiledFrame47 1) 0 = 0 ∧
      verticalFrame47 0 0 ≠ 0 := by
  refine ⟨fun h ↦ ?_, ?_, fun h ↦ ?_⟩
  · have h0 := congrFun (congrArg (fun p ↦ p.2.2) h) 0
    simp [compiledFrame47_zero, frame47_zero] at h0
  · have hc0 : compiledFrame47 0 = fun _ ↦ ((1 : ℝ), (0 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)) :=
      funext compiledFrame47_zero
    let L₁ : (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) →L[ℝ] (ℝ × (Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ (0, 0, (1 / 2 : ℝ) • (crossProduct.flip (Pi.single 0 1) v.2.1))
          map_add' := fun u v ↦ by (ext <;> simp); ring
          map_smul' := fun c v ↦ by ext <;> simp [smul_comm c] }
    have hc1 : compiledFrame47 1 =
        fun q ↦ ((0 : ℝ), (Pi.single 0 1 : Fin 3 → ℝ), (0 : Fin 3 → ℝ)) + L₁ q :=
      funext fun q ↦ by
        rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, compiledFrame47_succ]; ext <;> simp [L₁]
    have hf0 : fderiv ℝ (compiledFrame47 0) 0 = 0 := by rw [hc0]; exact fderiv_const_apply _
    have hf1 : fderiv ℝ (compiledFrame47 1) 0 = L₁ := by
      rw [hc1]; exact (L₁.hasFDerivAt.const_add _).fderiv
    simp [VectorField.lieBracket, hf0, hf1, compiledFrame47_zero, L₁]
  · have h0 := congrFun (congrArg (fun p ↦ p.2.2) h) 0; simp [verticalFrame47_apply] at h0

/-- Repaired cross-reference: `leftMul47` pushes the origin basis forward to `frame47` and
satisfies `[frame47 0, frame47 j.succ] = verticalFrame47 j`. -/
theorem repaired_leftMul47_frame_and_bracket :
    (∀ a q, fderiv ℝ (leftMul47 q) 0
        (Fin.cases (1, 0, 0) (fun j ↦ (0, Pi.single j 1, 0)) a) = frame47 a q) ∧
      ∀ j : Fin 3, VectorField.lieBracket ℝ (frame47 0) (frame47 j.succ) = verticalFrame47 j :=
  ⟨leftInvariant_frame47, lieBracket_frame47_zero_succ⟩

/-! ### 2. $(4,7)$ Fiber Level-Set Equation (`arxiv_version.tex` L563) -/

private theorem normK_two_zero_zero :
    (![2, 0, 0] : Fin 3 → ℝ) ≠ 0 ∧ normK ![2, 0, 0] = 2 := by
  refine ⟨fun h ↦ by simpa using congrFun h 0, ?_⟩
  rw [normK_def, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [show (2 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = (2 : ℝ) ^ 2 by ring,
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Counterexample with $K = (2, 0, 0)$, $C_1 = 1, C_2 = C_3 = C = 0$, and $r_2 = e_2$:
$C_1^2 + C_2^2 + C_3^2 = 1$ holds, yet `fiberSol47` has squared Euclidean norm $4 \neq 1$. -/
theorem fiberSol47_levelSet_counterexample :
    let K : Fin 3 → ℝ := ![2, 0, 0]
    K ≠ 0 ∧ normK K = 2 ∧ (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 ∧
      r1Vec K ⬝ᵥ r1Vec K = 1 ∧ (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 ∧
      r1Vec K ⬝ᵥ (![0, 1, 0] : Fin 3 → ℝ) = 0 ∧
      fiberSol47 (normK K) 1 0 0 (r1Vec K) ![0, 1, 0] 0 ⬝ᵥ
        fiberSol47 (normK K) 1 0 0 (r1Vec K) ![0, 1, 0] 0 = 4 ∧
      fiberSol47 (normK K) 1 0 0 (r1Vec K) ![0, 1, 0] 0 ⬝ᵥ
        fiberSol47 (normK K) 1 0 0 (r1Vec K) ![0, 1, 0] 0 ≠ 1 := by
  intro K; obtain ⟨hKne, hnorm⟩ := normK_two_zero_zero
  have hr1 : r1Vec K ⬝ᵥ r1Vec K = 1 := r1Vec_dot_self hKne
  have hr2 : (![0, 1, 0] : Fin 3 → ℝ) ⬝ᵥ ![0, 1, 0] = 1 := by
    simp [dotProduct, Fin.sum_univ_three]
  have hr12 : r1Vec K ⬝ᵥ (![0, 1, 0] : Fin 3 → ℝ) = 0 := by
    simp [r1Vec_def, K, dotProduct, Fin.sum_univ_three]
  have hdot : fiberSol47 (normK K) 1 0 0 (r1Vec K) ![0, 1, 0] 0 ⬝ᵥ
      fiberSol47 (normK K) 1 0 0 (r1Vec K) ![0, 1, 0] 0 = 4 := by
    rw [fiberSol47_dot_self hr1 hr2 hr12, hnorm]; norm_num
  exact ⟨hKne, hnorm, by norm_num, hr1, hr2, hr12, hdot, by linarith⟩

/-- Nonzero-`cnorm47` counterexample with $K = (2, 0, 0)$ and $(C_1, C_2, C_3, C_4) =
(1, 0, 0, 1)$: `cnorm47 K 0 1 = 2`, `(r1Vec K, r2Vec K 0 1)` is orthonormal, and
$C_1^2 + C_2^2 + C_3^2 = 1$, yet `fiberSol47` has squared norm $8 \neq 1$ for all $t$. -/
theorem fiberSol47_r2Vec_levelSet_counterexample :
    let K : Fin 3 → ℝ := ![2, 0, 0]
    K ≠ 0 ∧ normK K = 2 ∧ cnorm47 K 0 1 = 2 ∧ (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 ∧
      r1Vec K ⬝ᵥ r1Vec K = 1 ∧ r2Vec K 0 1 ⬝ᵥ r2Vec K 0 1 = 1 ∧ r1Vec K ⬝ᵥ r2Vec K 0 1 = 0 ∧
      ∀ t : ℝ,
        fiberSol47 (normK K) 1 0 (cnorm47 K 0 1) (r1Vec K) (r2Vec K 0 1) t ⬝ᵥ
          fiberSol47 (normK K) 1 0 (cnorm47 K 0 1) (r1Vec K) (r2Vec K 0 1) t = 8 ∧
        fiberSol47 (normK K) 1 0 (cnorm47 K 0 1) (r1Vec K) (r2Vec K 0 1) t ⬝ᵥ
          fiberSol47 (normK K) 1 0 (cnorm47 K 0 1) (r1Vec K) (r2Vec K 0 1) t ≠ 1 := by
  intro K; obtain ⟨hKne, hnorm⟩ := normK_two_zero_zero
  have hC : cnorm47 K 0 1 = 2 := by
    rw [cnorm47_def]
    simp only [K, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [show (0 * (0 : ℝ) + 1 * 0) ^ 2 + 2 ^ 2 * (0 ^ 2 + 1 ^ 2) = (2 : ℝ) ^ 2 by ring,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have hr1 : r1Vec K ⬝ᵥ r1Vec K = 1 := r1Vec_dot_self hKne
  have hr2 : r2Vec K 0 1 ⬝ᵥ r2Vec K 0 1 = 1 := r2Vec_dot_self (by rw [hC]; norm_num)
  have hr12 : r1Vec K ⬝ᵥ r2Vec K 0 1 = 0 := r1Vec_dot_r2Vec K 0 1
  refine ⟨hKne, hnorm, hC, by norm_num, hr1, hr2, hr12, fun t ↦ ?_⟩
  have hdot : fiberSol47 (normK K) 1 0 (cnorm47 K 0 1) (r1Vec K) (r2Vec K 0 1) t ⬝ᵥ
      fiberSol47 (normK K) 1 0 (cnorm47 K 0 1) (r1Vec K) (r2Vec K 0 1) t = 8 := by
    rw [fiberSol47_dot_self hr1 hr2 hr12, hnorm, hC]; norm_num
  exact ⟨hdot, by linarith⟩

/-- Repaired unit-speed criterion: for orthonormal `(r₁, r₂)`, `fiberSol47 k C₁ C₂ C r₁ r₂ t` has
unit Euclidean norm if and only if `k ^ 2 * (C₁ ^ 2 + C₂ ^ 2) + C ^ 2 = 1`. -/
theorem fiberSol47_unit_norm_iff {r₁ r₂ : Fin 3 → ℝ}
    (h11 : r₁ ⬝ᵥ r₁ = 1) (h22 : r₂ ⬝ᵥ r₂ = 1) (h12 : r₁ ⬝ᵥ r₂ = 0) (k C₁ C₂ C t : ℝ) :
    fiberSol47 k C₁ C₂ C r₁ r₂ t ⬝ᵥ fiberSol47 k C₁ C₂ C r₁ r₂ t = 1 ↔
      k ^ 2 * (C₁ ^ 2 + C₂ ^ 2) + C ^ 2 = 1 := by
  rw [fiberSol47_dot_self h11 h22 h12]

/-! ### 3. Blade Cancellation (`\label{l2b}`, L907) and Rotor Algorithm (`\label{algor}`, L991) -/

private theorem linearIndependent_pair2 {u w : Fin 2 → ℝ}
    (hd : u 0 * w 1 - u 1 * w 0 ≠ 0) : LinearIndependent ℝ ![u, w] := by
  rw [Fintype.linearIndependent_iff]; intro g hg
  have h0 : g 0 * u 0 + g 1 * w 0 = 0 := by simpa [Fin.sum_univ_two] using congrFun hg 0
  have h1 : g 0 * u 1 + g 1 * w 1 = 0 := by simpa [Fin.sum_univ_two] using congrFun hg 1
  have hg0 : g 0 * (u 0 * w 1 - u 1 * w 0) = 0 := by linear_combination w 1 * h0 - w 0 * h1
  have hg1 : g 1 * (u 0 * w 1 - u 1 * w 0) = 0 := by linear_combination u 0 * h1 - u 1 * h0
  intro i; fin_cases i
  · exact (mul_eq_zero.mp hg0).resolve_right hd
  · exact (mul_eq_zero.mp hg1).resolve_right hd

private theorem wedge2_add_left {m : ℕ} (u v w : Fin m → ℝ) :
    wedge2 (u + v) w = wedge2 u w + wedge2 v w := by
  simp only [wedge2_def, CliffordAlgebra.bivector_def, map_add, add_mul, mul_add, smul_sub,
    smul_add]; abel

private theorem wedge2_neg_left {m : ℕ} (u v : Fin m → ℝ) :
    wedge2 (-u) v = -wedge2 u v := by
  simp only [wedge2_def, CliffordAlgebra.bivector_def, map_neg, neg_mul, mul_neg, smul_sub,
    smul_neg]; abel

private theorem wedge2_neg_right {m : ℕ} (u v : Fin m → ℝ) :
    wedge2 u (-v) = -wedge2 u v := by rw [wedge2_swap, wedge2_neg_left, wedge2_swap, neg_neg]

/-- Counterexample to the tautological outer-product-null-space hypothesis `NO(x) = NO(x)`: in
$\mathbb{R}^2$, $x = (e_1)$, $y = (e_1 + e_2)$, and $z = e_2$ give linearly independent pairs
$(x_1, z)$ and $(y_1, z)$ with $x_1 \wedge z = y_1 \wedge z$ and `opns (wedgeVecs x) =
opns (wedgeVecs x)`, yet `wedgeVecs x ≠ wedgeVecs y` (repaired when `opns (wedgeVecs x) =
opns (wedgeVecs y)` by `wedgeVecs_eq_of_opns_eq`). -/
theorem wedgeVecs_opns_self_typo_counterexample :
    let x : Fin 1 → Fin 2 → ℝ := ![stdVec 2 0]
    let y : Fin 1 → Fin 2 → ℝ := ![stdVec 2 0 + stdVec 2 1]
    let z : Fin 2 → ℝ := stdVec 2 1
    LinearIndependent ℝ (Fin.snoc x z) ∧ LinearIndependent ℝ (Fin.snoc y z) ∧
      wedgeVecs (Fin.snoc x z) = wedgeVecs (Fin.snoc y z) ∧
      opns (wedgeVecs x) = opns (wedgeVecs x) ∧ wedgeVecs x ≠ wedgeVecs y := by
  intro x y z
  have hsnoc_x : Fin.snoc x z = ![stdVec 2 0, stdVec 2 1] := by ext i j; fin_cases i <;> rfl
  have hsnoc_y : Fin.snoc y z = ![stdVec 2 0 + stdVec 2 1, stdVec 2 1] := by
    ext i j; fin_cases i <;> rfl
  have hlix : LinearIndependent ℝ (Fin.snoc x z) := by
    rw [hsnoc_x]; exact linearIndependent_pair2 (by simp [stdVec_apply])
  have hliy : LinearIndependent ℝ (Fin.snoc y z) := by
    rw [hsnoc_y]; exact linearIndependent_pair2 (by simp [stdVec_apply])
  have hw : wedgeVecs (Fin.snoc x z) = wedgeVecs (Fin.snoc y z) := by
    rw [hsnoc_x, hsnoc_y, wedgeVecs_fin_two, wedgeVecs_fin_two, wedge2_add_left, wedge2_self,
      add_zero]
  refine ⟨hlix, hliy, hw, rfl, fun hxy ↦ ?_⟩
  have hinj : stdVec 2 0 = stdVec 2 0 + stdVec 2 1 :=
    ι_injective (euclideanForm 2) (by simpa [x, y, wedgeVecs_fin_one] using hxy)
  have h1 := congrFun hinj 1; simp [stdVec_apply] at h1

private theorem pseudoscalar_two_eq : pseudoscalar 2 = eVec 2 0 * eVec 2 1 := by
  simp [pseudoscalar_def, List.finRange_succ]

private theorem extMul_pseudoscalarDual_pseudoscalar_two (A : GeometricAlgebra 2) :
    extMul A (pseudoscalarDual (pseudoscalar 2)) = -A := by
  have hdual : pseudoscalarDual (pseudoscalar 2) = (-1 : ℝ) • (1 : GeometricAlgebra 2) := by
    rw [pseudoscalarDual_def, pseudoscalar_mul_self, Algebra.algebraMap_eq_smul_one]; norm_num
  have hone : extMul A (1 : GeometricAlgebra 2) = A := by
    apply (equivExterior (euclideanForm 2)).injective
    rw [equivExterior_extMul, show (1 : GeometricAlgebra 2) = algebraMap ℝ _ 1 from rfl,
      equivExterior_algebraMap, Algebra.algebraMap_eq_smul_one, one_smul, mul_one]
  rw [hdual, extMul_smul, hone, neg_one_smul]

private theorem hyperplaneNormal_of_dual_eq {A : GeometricAlgebra 2} {w : Fin 2 → ℝ}
    (hw : euclideanForm 2 w = 1) (hcalc : (-A) * pseudoscalar 2 = ι (euclideanForm 2) w) :
    hyperplaneNormal A (pseudoscalar 2) = w := by
  rw [hyperplaneNormal_def, extMul_pseudoscalarDual_pseudoscalar_two, pseudoscalarDual_def,
    hcalc, ιInv_ι, unitize_def, hw, Real.sqrt_one, inv_one, one_smul]

private theorem hyperplaneNormal_eVec_two_zero :
    hyperplaneNormal (eVec 2 0) (pseudoscalar 2) = -stdVec 2 1 :=
  hyperplaneNormal_of_dual_eq (by rw [QuadraticMap.map_neg]; exact euclideanForm_stdVec 2 1)
    (by rw [pseudoscalar_two_eq, neg_mul, ← mul_assoc, eVec_mul_self 2 0, one_mul, eVec_def,
      map_neg])

private theorem hyperplaneNormal_eVec_two_one :
    hyperplaneNormal (eVec 2 1) (pseudoscalar 2) = stdVec 2 0 :=
  hyperplaneNormal_of_dual_eq (euclideanForm_stdVec 2 0) (by
    rw [pseudoscalar_two_eq, neg_mul, ← mul_assoc, eVec_mul_eVec_of_ne (by decide : (1 : Fin 2) ≠
      0), neg_mul, neg_neg, mul_assoc, eVec_mul_self 2 1, mul_one, eVec_def])

private theorem hyperplaneNormal_neg_eVec_two_zero :
    hyperplaneNormal (-eVec 2 0) (pseudoscalar 2) = stdVec 2 1 :=
  hyperplaneNormal_of_dual_eq (euclideanForm_stdVec 2 1)
    (by rw [neg_neg, pseudoscalar_two_eq, ← mul_assoc, eVec_mul_self 2 0, one_mul, eVec_def])

private theorem stdBasis2_wedge_and_prefix :
    LinearIndependent ℝ ![stdVec 2 0, stdVec 2 1] ∧
      wedgeVecs ![stdVec 2 0, stdVec 2 1] = pseudoscalar 2 ∧
      wedgePrefix ![stdVec 2 0, stdVec 2 1] 1 (by decide) = eVec 2 0 := by
  refine ⟨linearIndependent_pair2 (by simp [stdVec_apply]), ?_, ?_⟩
  · rw [wedgeVecs_fin_two, wedge2_of_isOrtho (isOrtho_stdVec (by decide)), pseudoscalar_two_eq,
      eVec_def, eVec_def]
  · rw [wedgePrefix_def, show (fun i : Fin 1 ↦ (![stdVec 2 0, stdVec 2 1] : Fin 2 → Fin 2 → ℝ)
        (Fin.castLE (by decide) i)) = ![stdVec 2 0] from by ext i; fin_cases i; rfl,
      wedgeVecs_fin_one, eVec_def]

/-- Non-antipodal counterexample for the reversed factor order
$\widehat{1 + \hat H_V^* \hat H_W^*}$: for $x = (e_1, e_2)$ and $y = (e_2, -e_1)$ in
$\mathbb{R}^2$, both bases are orthonormal with $x_1 \wedge x_2 = y_1 \wedge y_2$ and
$n_V + n_W \neq 0$, yet `rotorBetweenUnits n_W n_V` maps $x_1$ to $-y_1 \neq y_1$, whereas
`algorRotor x y` maps $x_i$ to $y_i$ for every $i$. -/
theorem algor_reversed_factor_counterexample :
    let x : Fin 2 → Fin 2 → ℝ := ![stdVec 2 0, stdVec 2 1]
    let y : Fin 2 → Fin 2 → ℝ := ![stdVec 2 1, -stdVec 2 0]
    let nV : Fin 2 → ℝ := hyperplaneNormal (wedgePrefix x 1 (by decide))
      (wedgePrefix y 2 (by decide))
    let nW : Fin 2 → ℝ := hyperplaneNormal (wedgePrefix y 1 (by decide))
      (wedgePrefix y 2 (by decide))
    LinearIndependent ℝ x ∧ LinearIndependent ℝ y ∧
      (∀ i j, x i ⬝ᵥ x j = y i ⬝ᵥ y j) ∧ wedgeVecs x = wedgeVecs y ∧ nV + nW ≠ 0 ∧
      rotorBetweenUnits nW nV * ι (euclideanForm 2) (x 0) * star (rotorBetweenUnits nW nV) =
        ι (euclideanForm 2) (-y 0) ∧
      rotorBetweenUnits nW nV * ι (euclideanForm 2) (x 0) * star (rotorBetweenUnits nW nV) ≠
        ι (euclideanForm 2) (y 0) ∧
      ∀ i, spinVectorAction (euclideanForm 2) (algorRotor x y) (x i) = y i := by
  intro x y nV nW
  obtain ⟨hlix, hwx, hpref_x1⟩ := stdBasis2_wedge_and_prefix
  have hliy : LinearIndependent ℝ y := linearIndependent_pair2 (by simp [stdVec_apply])
  have hdot : ∀ i j, x i ⬝ᵥ x j = y i ⬝ᵥ y j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [x, y, dotProduct, stdVec_apply]
  have hwy : wedgeVecs y = pseudoscalar 2 := by
    rw [show y = ![stdVec 2 1, -stdVec 2 0] from rfl, wedgeVecs_fin_two, wedge2_neg_right,
      wedge2_swap, neg_neg, wedge2_of_isOrtho (isOrtho_stdVec (by decide)), pseudoscalar_two_eq,
      eVec_def, eVec_def]
  have hw : wedgeVecs x = wedgeVecs y := hwx.trans hwy.symm
  have hpref_y1 : wedgePrefix y 1 (by decide) = eVec 2 1 := by
    rw [wedgePrefix_def, show (fun i : Fin 1 ↦ y (Fin.castLE (by decide) i)) = ![stdVec 2 1] from
      by ext i; fin_cases i; rfl, wedgeVecs_fin_one, eVec_def]
  have hnV : nV = -stdVec 2 1 := by
    dsimp only [nV]; rw [hpref_x1, wedgePrefix_self, hwy, hyperplaneNormal_eVec_two_zero]
  have hnW : nW = stdVec 2 0 := by
    dsimp only [nW]; rw [hpref_y1, wedgePrefix_self, hwy, hyperplaneNormal_eVec_two_one]
  have hne : nV + nW ≠ 0 := fun h0 ↦ by
    have h1 := congrFun h0 0; simp [hnV, hnW, stdVec_apply] at h1
  have hnW_norm : euclideanForm 2 nW = 1 := by rw [hnW]; exact euclideanForm_stdVec 2 0
  have hnV_norm : euclideanForm 2 nV = 1 := by
    rw [hnV, QuadraticMap.map_neg]; exact euclideanForm_stdVec 2 1
  have hconj : rotorBetweenUnits nW nV * ι (euclideanForm 2) (x 0) *
      star (rotorBetweenUnits nW nV) = ι (euclideanForm 2) (-y 0) := by
    have hι := congrArg (ι (euclideanForm 2))
      (spinVectorAction_spinRotorBetweenUnits_left hnW_norm hnV_norm (add_comm nV nW ▸ hne))
    rw [ι_spinVectorAction_apply, coe_spinRotorBetweenUnits] at hι
    simpa [x, y, hnW, hnV] using hι
  have hneq : rotorBetweenUnits nW nV * ι (euclideanForm 2) (x 0) *
      star (rotorBetweenUnits nW nV) ≠ ι (euclideanForm 2) (y 0) := by
    rw [hconj]; intro heq; have hv := congrFun (ι_injective (euclideanForm 2) heq) 1
    simp only [y, Matrix.cons_val_zero, Pi.neg_apply, stdVec_apply, ↓reduceIte] at hv; linarith
  exact ⟨hlix, hliy, hdot, hw, hne, hconj, hneq, spinVectorAction_algorRotor_eq hlix hliy hdot hw⟩

/-- Antipodal counterexample in $\mathbb{R}^2$: for $x = (e_1, e_2)$ and $y = (-e_1, -e_2)$, all
oriented-isometry hypotheses hold, yet $n_V + n_W = 0$ so both $1 + \iota n_V \, \iota n_W = 0$
and $1 + \iota n_W \, \iota n_V = 0$ lie outside `spinGroup (euclideanForm 2)`, whereas
`algorRotor x y` belongs to `spinGroup (euclideanForm 2)` and sends $x_i$ to $y_i$ for every $i$.
-/
theorem algor_antipodal_vanishing_counterexample :
    let x : Fin 2 → Fin 2 → ℝ := ![stdVec 2 0, stdVec 2 1]
    let y : Fin 2 → Fin 2 → ℝ := ![-stdVec 2 0, -stdVec 2 1]
    let nV : Fin 2 → ℝ := hyperplaneNormal (wedgePrefix x 1 (by decide))
      (wedgePrefix y 2 (by decide))
    let nW : Fin 2 → ℝ := hyperplaneNormal (wedgePrefix y 1 (by decide))
      (wedgePrefix y 2 (by decide))
    LinearIndependent ℝ x ∧ LinearIndependent ℝ y ∧
      (∀ i j, x i ⬝ᵥ x j = y i ⬝ᵥ y j) ∧ wedgeVecs x = wedgeVecs y ∧ nV + nW = 0 ∧
      1 + ι (euclideanForm 2) nV * ι (euclideanForm 2) nW = 0 ∧
      1 + ι (euclideanForm 2) nW * ι (euclideanForm 2) nV = 0 ∧
      1 + ι (euclideanForm 2) nV * ι (euclideanForm 2) nW ∉ spinGroup (euclideanForm 2) ∧
      1 + ι (euclideanForm 2) nW * ι (euclideanForm 2) nV ∉ spinGroup (euclideanForm 2) ∧
      (algorRotor x y : GeometricAlgebra 2) ∈ spinGroup (euclideanForm 2) ∧
      ∀ i, spinVectorAction (euclideanForm 2) (algorRotor x y) (x i) = y i := by
  intro x y nV nW
  obtain ⟨hlix, hwx, hpref_x1⟩ := stdBasis2_wedge_and_prefix
  have hliy : LinearIndependent ℝ y := linearIndependent_pair2 (by simp [stdVec_apply])
  have hdot : ∀ i j, x i ⬝ᵥ x j = y i ⬝ᵥ y j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [x, y, dotProduct, stdVec_apply]
  have hwy : wedgeVecs y = pseudoscalar 2 := by
    rw [show y = ![-stdVec 2 0, -stdVec 2 1] from rfl, wedgeVecs_fin_two, wedge2_neg_left,
      wedge2_neg_right, neg_neg, wedge2_of_isOrtho (isOrtho_stdVec (by decide)),
      pseudoscalar_two_eq, eVec_def, eVec_def]
  have hw : wedgeVecs x = wedgeVecs y := hwx.trans hwy.symm
  have hpref_y1 : wedgePrefix y 1 (by decide) = -eVec 2 0 := by
    rw [wedgePrefix_def, show (fun i : Fin 1 ↦ y (Fin.castLE (by decide) i)) = ![-stdVec 2 0] from
      by ext i; fin_cases i; rfl, wedgeVecs_fin_one, map_neg, eVec_def]
  have hnV : nV = -stdVec 2 1 := by
    dsimp only [nV]; rw [hpref_x1, wedgePrefix_self, hwy, hyperplaneNormal_eVec_two_zero]
  have hnW : nW = stdVec 2 1 := by
    dsimp only [nW]; rw [hpref_y1, wedgePrefix_self, hwy, hyperplaneNormal_neg_eVec_two_zero]
  have hanti : nV + nW = 0 := by rw [hnV, hnW, neg_add_cancel]
  have hvw0 : 1 + ι (euclideanForm 2) nV * ι (euclideanForm 2) nW = 0 := by
    rw [hnV, hnW, map_neg, ← eVec_def, neg_mul, eVec_mul_self, add_neg_cancel]
  have hwv0 : 1 + ι (euclideanForm 2) nW * ι (euclideanForm 2) nV = 0 := by
    rw [hnV, hnW, map_neg, ← eVec_def, mul_neg, eVec_mul_self, add_neg_cancel]
  have hzero_not_spin : (0 : GeometricAlgebra 2) ∉ spinGroup (euclideanForm 2) := fun hmem ↦
    zero_ne_one (zero_mul (star (0 : GeometricAlgebra 2)) ▸ spinGroup.mul_star_self_of_mem hmem)
  exact ⟨hlix, hliy, hdot, hw, hanti, hvw0, hwv0, hvw0 ▸ hzero_not_spin, hwv0 ▸ hzero_not_spin,
    (algorRotor x y).2, spinVectorAction_algorRotor_eq hlix hliy hdot hw⟩

/-! ### 4. GA Horizontal ODE Signs (`\eqref{rr1GA}`, L1013; `\eqref{xlGA}`, L1113) -/

/-- Along the unit-speed $(3,6)$ geodesic `canonicalGeodesic36 1 1 0` at $t = \pi / 2$, the
bivector velocity in $\mathbb{G}_3$ equals $+\frac{1}{2} x(t) \wedge h(t)$ and is strictly
distinct from $-\frac{1}{2} x(t) \wedge h(t)$. -/
theorem geodesic36_bivec_deriv_sign :
    let q := canonicalGeodesic36 1 1 0; let p := canonicalCovector36 1 1 0
    let h := horCoord36 q p; let t := Real.pi / 2
    TauCeti.IsNormalSubRiemannianExtremalOn frame36 q p Set.univ ∧
      (∀ τ, TauCeti.subRiemannianHamiltonian frame36 (q τ) (p τ) = 1 / 2) ∧ q 0 = 0 ∧
      embed36Bivec (deriv (fun τ ↦ (q τ).2) t) = (1 / 2 : ℝ) • wedge2 (q t).1 (h t) ∧
      embed36Bivec (deriv (fun τ ↦ (q τ).2) t) ≠ -(1 / 2 : ℝ) • wedge2 (q t).1 (h t) := by
  intro q p h t
  obtain ⟨hext, hham, hq0⟩ :=
    isNormalExtremal_canonicalGeodesic36 (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1)
  obtain ⟨_, _, hdx, hdz, _, _⟩ := (normalExtremal_frame36_iff q p Set.univ).mp hext t trivial
  have hbiv := (embed36_deriv_of_baseSystem36 hdx hdz).2
  refine ⟨hext, hham, hq0, hbiv, ?_⟩
  rw [hbiv]; intro heq
  have hinj : (1 / 2 : ℝ) • ((q t).1 ⨯₃ h t) = -((1 / 2 : ℝ) • ((q t).1 ⨯₃ h t)) := by
    have h36 : embed36 (0, (1 / 2 : ℝ) • ((q t).1 ⨯₃ h t)) =
        embed36 (0, -((1 / 2 : ℝ) • ((q t).1 ⨯₃ h t))) := by
      rw [embed36_def, embed36_def, embed36Vec_zero, zero_add, zero_add, embed36Bivec_smul,
        embed36Bivec_crossProduct, ← neg_smul, embed36Bivec_smul, embed36Bivec_crossProduct]
      simpa [neg_smul] using heq
    exact congrArg Prod.snd (embed36_injective h36)
  have h2 := congrFun hinj 2
  have hht : h t = ![1, 0, 0] := by
    dsimp only [h, q, p, t]; rw [horCoord36_canonicalGeodesic36 (by norm_num : (1 : ℝ) ≠ 0)]
    ext i; fin_cases i <;> simp
  have hqt : (q t).1 = ![1, 1, 0] := by
    dsimp only [q, t]; rw [canonicalGeodesic36_def]; ext i; fin_cases i <;> simp
  rw [hqt, hht] at h2
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, cross_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at h2
  linarith

/-- Along the unit-speed $(4,7)$ geodesic `canonicalGeodesic47 1 1 0 0` at $t = \pi$, the bivector
velocity in $\mathbb{G}_4$ equals $+\frac{1}{2}(x(t) \wedge \bar h(t) + \ell(t) \wedge h_0(t))$
and is strictly distinct from $-(x(t) \wedge \bar h(t) + \ell(t) \wedge h_0(t))$. -/
theorem geodesic47_bivec_deriv_sign :
    let q := canonicalGeodesic47 1 1 0 0; let h := fiberSol47 1 1 0 0 ![1, 0, 0] ![0, 1, 0]
    let h0 := fun τ ↦ h τ 0; let hbar := fun τ (j : Fin 3) ↦ h τ j.succ; let t := Real.pi
    (∃ p, TauCeti.IsNormalSubRiemannianExtremalOn frame47 q p Set.univ ∧
        (∀ τ, horCoord47 q p τ = h τ) ∧
        (∀ τ, TauCeti.subRiemannianHamiltonian frame47 (q τ) (p τ) = 1 / 2)) ∧ q 0 = 0 ∧
      embed47Bivec (deriv (fun τ ↦ (q τ).2.2) t) =
        (1 / 2 : ℝ) • (wedge2 (embed47X (q t).1) (embed47L (hbar t)) +
          wedge2 (embed47L (q t).2.1) (embed47X (h0 t))) ∧
      embed47Bivec (deriv (fun τ ↦ (q τ).2.2) t) ≠
        -(wedge2 (embed47X (q t).1) (embed47L (hbar t)) +
          wedge2 (embed47L (q t).2.1) (embed47X (h0 t))) := by
  intro q h h0 hbar t
  obtain ⟨p, hext, hhor, _, hham⟩ :=
    canonicalGeodesic47_isNormalExtremal (by norm_num : (0 : ℝ) < 1)
      (by norm_num : (1 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) + (0 : ℝ) ^ 2 = 1)
  obtain ⟨_, _, _, _, hdy, _, _⟩ := (normalExtremal_frame47_iff q p Set.univ).mp hext t trivial
  have hdy' : deriv (fun τ ↦ (q τ).2.2) t =
      (1 / 2 : ℝ) • ((q t).1 • hbar t - h0 t • (q t).2.1) := by rw [hdy, hhor t]
  have hbiv : embed47Bivec (deriv (fun τ ↦ (q τ).2.2) t) =
      (1 / 2 : ℝ) • (wedge2 (embed47X (q t).1) (embed47L (hbar t)) +
        wedge2 (embed47L (q t).2.1) (embed47X (h0 t))) := by rw [hdy', embed47_horizontal_ode]
  refine ⟨⟨p, hext, hhor, hham⟩, canonicalGeodesic47_zero 1 1 0 0, hbiv, ?_⟩
  rw [hbiv]; intro heq
  set v : Fin 3 → ℝ := (q t).1 • hbar t - h0 t • (q t).2.1
  have hW : wedge2 (embed47X (q t).1) (embed47L (hbar t)) +
      wedge2 (embed47L (q t).2.1) (embed47X (h0 t)) = embed47Bivec v := by
    have h2 := congrArg ((2 : ℝ) • ·) (embed47_horizontal_ode (q t).1 (h0 t) (q t).2.1 (hbar t))
    simpa [v, embed47Bivec_smul, smul_smul] using h2.symm
  rw [hW, ← embed47Bivec_smul, show -embed47Bivec v = embed47Bivec (-v) from by
    simpa using (embed47Bivec_smul (-1 : ℝ) v).symm] at heq
  have hvinj : (1 / 2 : ℝ) • v = -v := by
    have h47 : embed47 (0, 0, (1 / 2 : ℝ) • v) = embed47 (0, 0, -v) := by
      have h0_cons : (Fin.cons (0 : ℝ) (0 : Fin 3 → ℝ) : Fin 4 → ℝ) = 0 := by
        ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
      simpa [embed47_def, h0_cons] using heq
    exact congrArg (fun r ↦ r.2.2) (embed47_injective h47)
  have hv0 : v 0 = 2 := by
    dsimp only [v, q, hbar, h0, h, t]
    simp only [canonicalGeodesic47_def, fiberSol47_def, one_mul, zero_mul, add_zero, sub_zero,
      Real.cos_pi, Real.sin_pi, zero_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Fin.cons_zero, Fin.cons_succ, Matrix.cons_val_zero]
    norm_num
  have hc0 := congrFun hvinj 0
  simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul, hv0] at hc0; linarith

/-! ### 5. $M/SO(3)$ Geodesic Invariant Formulas (`\label{prop4}`, `\eqref{inv}`, L1090–1097) -/

/-- Literal transcription of the printed expression for $z \cdot z$ on $M/SO(3)$. -/
noncomputable def compiledInv36NormZ (K D C₃ t : ℝ) : ℝ :=
  -(D ^ 2 / (4 * K ^ 4)) *
    ((4 * C₃ ^ 2 * K ^ 2 - 4 * C₃ ^ 2 - D ^ 2) * Real.cos (K * t) ^ 2 +
      2 * K * C₃ ^ 2 * (2 * t * (K - 1) * Real.sin (K * t) + t ^ 2 * K - 4) *
        Real.cos (K * t) -
      2 * K * t * (4 * C₃ ^ 2 + D ^ 2) * Real.sin (K * t) +
      t ^ 2 * (2 * C₃ ^ 2 + D ^ 2) * K ^ 2 + D ^ 2 + 8 * C₃ ^ 2)
/-- Definitional unfolding of `compiledInv36NormZ`. -/
theorem compiledInv36NormZ_def (K D C₃ t : ℝ) :
    compiledInv36NormZ K D C₃ t =
      -(D ^ 2 / (4 * K ^ 4)) *
        ((4 * C₃ ^ 2 * K ^ 2 - 4 * C₃ ^ 2 - D ^ 2) * Real.cos (K * t) ^ 2 +
          2 * K * C₃ ^ 2 * (2 * t * (K - 1) * Real.sin (K * t) + t ^ 2 * K - 4) *
            Real.cos (K * t) -
          2 * K * t * (4 * C₃ ^ 2 + D ^ 2) * Real.sin (K * t) +
          t ^ 2 * (2 * C₃ ^ 2 + D ^ 2) * K ^ 2 + D ^ 2 + 8 * C₃ ^ 2) := by rfl

/-- Literal transcription of the printed expression for $(x \wedge z)^*$ on $M/SO(3)$. -/
noncomputable def compiledInv36Mixed (K D C₃ t : ℝ) : ℝ :=
  (D ^ 2 * C₃ / (2 * K ^ 3)) *
    ((-2 * K + 2) * Real.cos (K * t) ^ 2 + (2 * K + 2) * Real.cos (K * t) +
      K ^ 2 * t ^ 2 + K * t * Real.sin (K * t) - 4)
/-- Definitional unfolding of `compiledInv36Mixed`. -/
theorem compiledInv36Mixed_def (K D C₃ t : ℝ) :
    compiledInv36Mixed K D C₃ t = (D ^ 2 * C₃ / (2 * K ^ 3)) *
      ((-2 * K + 2) * Real.cos (K * t) ^ 2 + (2 * K + 2) * Real.cos (K * t) +
        K ^ 2 * t ^ 2 + K * t * Real.sin (K * t) - 4) := by rfl

/-- At $K = 2 > 0$, $D = 3 / 5 > 0$, $C_3 = 4 / 5$ ($D^2 + C_3^2 = 1$), and $t = \pi / 2 > 0$,
both `compiledInv36NormZ` and `compiledInv36Mixed` disagree with `invariants36` along
`canonicalGeodesic36` (repaired by `invariants36_canonicalGeodesic36`). -/
theorem compiledInv36_disagrees_with_canonicalGeodesic36 :
    (0 : ℝ) < 2 ∧ (0 : ℝ) < 3 / 5 ∧ (3 / 5 : ℝ) ^ 2 + (4 / 5 : ℝ) ^ 2 = 1 ∧ 0 < Real.pi / 2 ∧
      compiledInv36NormZ 2 (3 / 5) (4 / 5) (Real.pi / 2) ≠
        (invariants36 (canonicalGeodesic36 2 (3 / 5) (4 / 5) (Real.pi / 2))).2.1 ∧
      compiledInv36Mixed 2 (3 / 5) (4 / 5) (Real.pi / 2) ≠
        (invariants36 (canonicalGeodesic36 2 (3 / 5) (4 / 5) (Real.pi / 2))).2.2 := by
  have hinv := invariants36_canonicalGeodesic36 (by norm_num : (2 : ℝ) ≠ 0)
    (3 / 5) (4 / 5) (Real.pi / 2)
  have h2pi : (2 : ℝ) * (Real.pi / 2) = Real.pi := by ring
  refine ⟨by norm_num, by norm_num, by norm_num, by positivity, ?_, ?_⟩
  · have htrue := congrArg (fun p ↦ p.2.1) hinv; dsimp only at htrue
    rw [htrue, compiledInv36NormZ_def, h2pi, Real.cos_pi, Real.sin_pi]; intro heq; linarith
  · have htrue := congrArg (fun p ↦ p.2.2) hinv; dsimp only at htrue
    rw [htrue, compiledInv36Mixed_def, h2pi, Real.cos_pi, Real.sin_pi]; intro heq; linarith

/-! ### 6. $N/SO(3)$ Geodesic Invariant Formulas (`\label{prop5}`, `\eqref{inv2}`, L1196–1201) -/

/-- Literal transcription of the printed expression for $(\ell \cdot y) e_1$ on $N/SO(3)$. -/
noncomputable def compiledInv47Mixed (K C₁ C₂ C t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ((C₁ ^ 2 + C₂ ^ 2) * (C₁ * Real.sin (K * t) + C₂ * (1 - Real.cos (K * t))) *
      (K * t - Real.cos (K * t)) + (C ^ 2 / K) * t *
      (C₁ * (2 * Real.sin (K * t) - K * t * Real.cos (K * t) - K * t) +
        C₂ * (2 - 2 * Real.cos (K * t) - K * t * Real.sin (K * t))))
/-- Definitional unfolding of `compiledInv47Mixed`. -/
theorem compiledInv47Mixed_def (K C₁ C₂ C t : ℝ) :
    compiledInv47Mixed K C₁ C₂ C t = (1 / 2 : ℝ) *
      ((C₁ ^ 2 + C₂ ^ 2) * (C₁ * Real.sin (K * t) + C₂ * (1 - Real.cos (K * t))) *
        (K * t - Real.cos (K * t)) + (C ^ 2 / K) * t *
        (C₁ * (2 * Real.sin (K * t) - K * t * Real.cos (K * t) - K * t) +
          C₂ * (2 - 2 * Real.cos (K * t) - K * t * Real.sin (K * t)))) := by rfl

/-- Literal transcription of the printed expression for $y \cdot y$ on $N/SO(3)$. -/
noncomputable def compiledInv47NormY (K C₁ C₂ C t : ℝ) : ℝ :=
  (1 / 4 : ℝ) * ((C₁ ^ 2 + C₂ ^ 2) ^ 2 * (K * t - Real.cos (K * t)) ^ 2 + (C ^ 2 / K ^ 2) *
      (C₁ * (2 * Real.sin (K * t) - K * t * Real.cos (K * t) - K * t) +
        C₂ * (2 - 2 * Real.cos (K * t) - K * t * Real.sin (K * t))) ^ 2)
/-- Definitional unfolding of `compiledInv47NormY`. -/
theorem compiledInv47NormY_def (K C₁ C₂ C t : ℝ) :
    compiledInv47NormY K C₁ C₂ C t = (1 / 4 : ℝ) *
      ((C₁ ^ 2 + C₂ ^ 2) ^ 2 * (K * t - Real.cos (K * t)) ^ 2 + (C ^ 2 / K ^ 2) *
        (C₁ * (2 * Real.sin (K * t) - K * t * Real.cos (K * t) - K * t) +
          C₂ * (2 - 2 * Real.cos (K * t) - K * t * Real.sin (K * t))) ^ 2) := by rfl

/-- At $K = 1 > 0$, $C_1 = 1 \neq 0$, $C_2 = C = 0$ ($K^2(C_1^2 + C_2^2) + C^2 = 1$), and
$t = \pi / 2 > 0$, both `compiledInv47Mixed` and `compiledInv47NormY` disagree with `invariants47`
along `canonicalGeodesic47` (repaired by `invariants47_canonicalGeodesic47`). -/
theorem compiledInv47_disagrees_with_canonicalGeodesic47 :
    (0 : ℝ) < 1 ∧ (1 : ℝ) ≠ 0 ∧
      (1 : ℝ) ^ 2 * ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) + (0 : ℝ) ^ 2 = 1 ∧ 0 < Real.pi / 2 ∧
      compiledInv47Mixed 1 1 0 0 (Real.pi / 2) ≠
        (invariants47 (canonicalGeodesic47 1 1 0 0 (Real.pi / 2))).2.2.1 ∧
      compiledInv47NormY 1 1 0 0 (Real.pi / 2) ≠
        (invariants47 (canonicalGeodesic47 1 1 0 0 (Real.pi / 2))).2.2.2 := by
  have hinv := invariants47_canonicalGeodesic47 (by norm_num : (1 : ℝ) ≠ 0) 1 0 0 (Real.pi / 2)
  refine ⟨by norm_num, by norm_num, by norm_num, by positivity, ?_, ?_⟩
  · have htrue := congrArg (fun p ↦ p.2.2.1) hinv; dsimp only at htrue
    rw [htrue, compiledInv47Mixed_def]
    simp only [one_mul, Real.sin_pi_div_two, Real.cos_pi_div_two]; intro heq
    linarith [Real.two_le_pi]
  · have htrue := congrArg (fun p ↦ p.2.2.2) hinv; dsimp only at htrue
    rw [htrue, compiledInv47NormY_def]
    simp only [one_mul, Real.sin_pi_div_two, Real.cos_pi_div_two]; intro heq
    nlinarith [Real.two_le_pi, sq_nonneg (Real.pi / 2 - 1)]

/-! ### 7. $SO(3)$ Alignment Frame in Proof of Proposition `\label{geodesics}` (L1049–1059) -/

/-- First planar vector $\bar v_1 = (C_1^2 + C_2^2)^{-1/2} (-C_1 v_1 + C_2 v_2)$ from the printed
$(3,6)$ geodesic alignment argument. -/
noncomputable def compiledBarV1 (v₁ v₂ : Fin 3 → ℝ) (C₁ C₂ : ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (C₁ ^ 2 + C₂ ^ 2))⁻¹ • (-C₁ • v₁ + C₂ • v₂)
/-- Definitional unfolding of `compiledBarV1`. -/
theorem compiledBarV1_def (v₁ v₂ : Fin 3 → ℝ) (C₁ C₂ : ℝ) :
    compiledBarV1 v₁ v₂ C₁ C₂ = (Real.sqrt (C₁ ^ 2 + C₂ ^ 2))⁻¹ • (-C₁ • v₁ + C₂ • v₂) := by rfl

/-- Second planar vector $\bar v_2 = (C_1^2 + C_2^2)^{-1/2} (C_2 v_1 + C_1 v_2)$ from the printed
$(3,6)$ geodesic alignment argument. -/
noncomputable def compiledBarV2 (v₁ v₂ : Fin 3 → ℝ) (C₁ C₂ : ℝ) : Fin 3 → ℝ :=
  (Real.sqrt (C₁ ^ 2 + C₂ ^ 2))⁻¹ • (C₂ • v₁ + C₁ • v₂)
/-- Definitional unfolding of `compiledBarV2`. -/
theorem compiledBarV2_def (v₁ v₂ : Fin 3 → ℝ) (C₁ C₂ : ℝ) :
    compiledBarV2 v₁ v₂ C₁ C₂ = (Real.sqrt (C₁ ^ 2 + C₂ ^ 2))⁻¹ • (C₂ • v₁ + C₁ • v₂) := by rfl

/-- Handedness obstruction: for any right-handed frame `(v₁, v₂, v₃)` with `v₃ ⬝ᵥ v₃ = 1` and
`v₁ ⨯₃ v₂ = v₃` and any `(C₁, C₂)` with `Real.sqrt (C₁ ^ 2 + C₂ ^ 2) ≠ 0`, the cross product
`compiledBarV1 v₁ v₂ C₁ C₂ ⨯₃ compiledBarV2 v₁ v₂ C₁ C₂` equals `-v₃` (so its inner product with
`v₃` is `-1`), and no `R ∈ SO(3)` maps `(e₁, e₂, e₃)` to `(compiledBarV1, compiledBarV2, v₃)`. -/
theorem compiledBarV_handedness_obstruction {v₁ v₂ v₃ : Fin 3 → ℝ}
    (hv₃ : v₃ ⬝ᵥ v₃ = 1) (hcr : v₁ ⨯₃ v₂ = v₃) {C₁ C₂ : ℝ}
    (hD : Real.sqrt (C₁ ^ 2 + C₂ ^ 2) ≠ 0) :
    (compiledBarV1 v₁ v₂ C₁ C₂ ⨯₃ compiledBarV2 v₁ v₂ C₁ C₂) ⬝ᵥ v₃ = -1 ∧
      ¬ ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        R.1 *ᵥ stdVec 3 0 = compiledBarV1 v₁ v₂ C₁ C₂ ∧
        R.1 *ᵥ stdVec 3 1 = compiledBarV2 v₁ v₂ C₁ C₂ ∧ R.1 *ᵥ stdVec 3 2 = v₃ := by
  set D := Real.sqrt (C₁ ^ 2 + C₂ ^ 2) with hD_def
  have hD_sq : D ^ 2 = C₁ ^ 2 + C₂ ^ 2 := by rw [hD_def]; exact Real.sq_sqrt (by positivity)
  have hcr21 : v₂ ⨯₃ v₁ = -v₃ := by rw [← cross_anticomm, hcr]
  have hbar_cr : compiledBarV1 v₁ v₂ C₁ C₂ ⨯₃ compiledBarV2 v₁ v₂ C₁ C₂ = -v₃ := by
    rw [compiledBarV1_def, compiledBarV2_def, ← hD_def]
    simp only [map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, map_neg,
      LinearMap.neg_apply, cross_self, hcr, hcr21, smul_zero, add_zero, smul_neg, neg_smul,
      smul_smul]
    ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
    field_simp [hD]; rw [hD_sq]; ring
  have hdot : (compiledBarV1 v₁ v₂ C₁ C₂ ⨯₃ compiledBarV2 v₁ v₂ C₁ C₂) ⬝ᵥ v₃ = -1 := by
    rw [hbar_cr, neg_dotProduct, hv₃]
  refine ⟨hdot, ?_⟩; rintro ⟨R, hR0, hR1, hR2⟩
  have hstd_cr : stdVec 3 0 ⨯₃ stdVec 3 1 = stdVec 3 2 := by
    ext i; fin_cases i <;> simp [stdVec_apply, cross_apply]
  have hR_cr : (R.1 *ᵥ stdVec 3 0) ⨯₃ (R.1 *ᵥ stdVec 3 1) = R.1 *ᵥ stdVec 3 2 := by
    rw [mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2, hstd_cr]
  rw [hR0, hR1, hR2] at hR_cr; rw [hR_cr, hv₃] at hdot; norm_num at hdot

/-- Concrete specialization on `(e₁, e₂, e₃)` with `C₁ = 1, C₂ = 0` (`D = 1 > 0`). -/
theorem compiledBarV_stdVec_counterexample :
    0 < Real.sqrt ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) ∧
      (compiledBarV1 (stdVec 3 0) (stdVec 3 1) 1 0 ⨯₃
        compiledBarV2 (stdVec 3 0) (stdVec 3 1) 1 0) ⬝ᵥ stdVec 3 2 = -1 ∧
      ¬ ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        R.1 *ᵥ stdVec 3 0 = compiledBarV1 (stdVec 3 0) (stdVec 3 1) 1 0 ∧
        R.1 *ᵥ stdVec 3 1 = compiledBarV2 (stdVec 3 0) (stdVec 3 1) 1 0 ∧
        R.1 *ᵥ stdVec 3 2 = stdVec 3 2 := by
  have hpos : 0 < Real.sqrt ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) := by norm_num
  have hv3 : stdVec 3 2 ⬝ᵥ stdVec 3 2 = 1 := by
    rw [dotProduct_self_eq_euclideanForm]; exact euclideanForm_stdVec 3 2
  have hcr : stdVec 3 0 ⨯₃ stdVec 3 1 = stdVec 3 2 := by
    ext i; fin_cases i <;> simp [stdVec_apply, cross_apply]
  exact ⟨hpos, compiledBarV_handedness_obstruction hv3 hcr hpos.ne'⟩

/-- Repaired $SO(3)$ alignment for $(3,6)$ horizontal momenta: for any right-handed orthonormal
basis `(v₁, v₂, v₃)` and `(C₁, C₂)` with `D = √(C₁² + C₂²) ≠ 0`, setting
`u₁ = D⁻¹ • (-C₂ • v₁ + C₁ • v₂)` and `u₂ = D⁻¹ • (C₁ • v₁ + C₂ • v₂)` produces a genuine matrix
`R ∈ SO(3)` aligning `(e₁, e₂, e₃)` with `(u₁, u₂, -v₃)` and `fiberSol36` with
`R *ᵥ (D sin(Kt), D cos(Kt), -C₃)`. -/
theorem repaired_barV_so3_alignment {v₁ v₂ v₃ : Fin 3 → ℝ}
    (h11 : v₁ ⬝ᵥ v₁ = 1) (h22 : v₂ ⬝ᵥ v₂ = 1) (h12 : v₁ ⬝ᵥ v₂ = 0)
    (hcr : v₁ ⨯₃ v₂ = v₃) {C₁ C₂ : ℝ} (hD : Real.sqrt (C₁ ^ 2 + C₂ ^ 2) ≠ 0) (K C₃ : ℝ) :
    let D := Real.sqrt (C₁ ^ 2 + C₂ ^ 2); let u₁ := D⁻¹ • (-C₂ • v₁ + C₁ • v₂)
    let u₂ := D⁻¹ • (C₁ • v₁ + C₂ • v₂)
    ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      R.1 *ᵥ stdVec 3 0 = u₁ ∧ R.1 *ᵥ stdVec 3 1 = u₂ ∧ R.1 *ᵥ stdVec 3 2 = -v₃ ∧
      ∀ t : ℝ, R.1 *ᵥ ![D * Real.sin (K * t), D * Real.cos (K * t), -C₃] =
        fiberSol36 v₁ v₂ v₃ K C₁ C₂ C₃ t := by
  intro D u₁ u₂; have hD0 : D ≠ 0 := hD
  have hD_sq : D ^ 2 = C₁ ^ 2 + C₂ ^ 2 := Real.sq_sqrt (by positivity)
  have h21 : v₂ ⬝ᵥ v₁ = 0 := by rw [dotProduct_comm]; exact h12
  have hcr21 : v₂ ⨯₃ v₁ = -v₃ := by rw [← cross_anticomm, hcr]
  have hu11 : u₁ ⬝ᵥ u₁ = 1 := by
    simp only [u₁, dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct, smul_eq_mul,
      h11, h22, h12, h21]; field_simp [hD0]; rw [hD_sq]; ring
  have hu22 : u₂ ⬝ᵥ u₂ = 1 := by
    simp only [u₂, dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct, smul_eq_mul,
      h11, h22, h12, h21]; field_simp [hD0]; rw [hD_sq]; ring
  have hu12 : u₁ ⬝ᵥ u₂ = 0 := by
    simp only [u₁, u₂, dotProduct_smul, smul_dotProduct, dotProduct_add, add_dotProduct,
      smul_eq_mul, h11, h22, h12, h21]; ring
  have hucr : u₁ ⨯₃ u₂ = -v₃ := by
    simp only [u₁, u₂, map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, map_neg,
      LinearMap.neg_apply, cross_self, hcr, hcr21, smul_zero, add_zero, smul_neg, neg_smul,
      smul_smul]
    ext i; simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
    field_simp [hD0]; rw [hD_sq]; ring
  let R : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    ⟨ofFrame u₁ u₂, ofFrame_mem_iff.mpr ⟨hu11, hu22, hu12⟩⟩
  have hmul (a b c : ℝ) : R.1 *ᵥ ![a, b, c] = a • u₁ + b • u₂ + c • (u₁ ⨯₃ u₂) := by
    ext i
    simp only [R, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ofFrame_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring
  refine ⟨R, ?_, ?_, ?_, fun t ↦ ?_⟩
  · rw [show stdVec 3 0 = ![1, 0, 0] from by ext i; fin_cases i <;> simp [stdVec_apply], hmul]
    simp
  · rw [show stdVec 3 1 = ![0, 1, 0] from by ext i; fin_cases i <;> simp [stdVec_apply], hmul]
    simp
  · rw [show stdVec 3 2 = ![0, 0, 1] from by ext i; fin_cases i <;> simp [stdVec_apply], hmul,
      hucr]; simp
  · rw [hmul, hucr, fiberSol36_def]; ext i
    simp only [u₁, u₂, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hD0]; ring

end Papers.arxiv_2111_11088
