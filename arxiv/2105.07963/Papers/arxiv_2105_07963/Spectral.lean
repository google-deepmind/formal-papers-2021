module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephan Mohr, Yuji Nakatsukasa, Carolina
   Urzúa-Torres, "Full operator preconditioning and the accuracy of solving linear systems",
   arXiv:2105.07963v1, https://arxiv.org/abs/2105.07963v1, DOI:
   https://doi.org/10.1093/imanum/drad104. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevDeriv
public import PaperLib.Analysis.OrthogonalPolynomials.GegenbauerClassical
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Moments

/-!
# Spectral Methods: Chebyshev Tau/Bordering and Ultraspherical Conversion Matrices (Section 4.1–4.2)

Formalization of Sections 4.1 and 4.2 (first half) of Mohr, Nakatsukasa, and Urzúa-Torres,
*Full operator preconditioning and the accuracy of solving linear systems* (`arXiv:2105.07963v1`,
`main_plain.tex`, lines 982–1215):

1. **Normalized differential operators & Chebyshev tau/bordering discretization (Sec. 4.1)**:
   `diffOpFun`, `diffOpPoly`, `eval_diffOpPoly`, the model second-order Dirichlet problem
   `exampleSpectralOp` / `exampleSpectralPoly`, Chebyshev projection `chebyshevProjCoeff`,
   unpreconditioned matrix `chebyshevGalerkinMatrix`, boundary-bordered matrix
   `chebyshevBorderedMatrix`, Chebyshev convolution identity `chebyshev_convolution`, and
   multiplication matrix `chebyshevMulMatrix` with exact bandwidth `2 * deg(a) + 1`
   (`chebyshevMulMatrix_eq_zero_of_band`).
2. **Ultraspherical calculus & conversion matrices (Sec. 4.2)**:
   `coeff_gegenbauerPoly_self_nat`, `derivative_gegenbauerPoly_eq`,
   `derivative_chebyshevT_eq_gegenbauer`, `iterate_derivative_T_of_lt`,
   `iterate_derivative_T_eq_gegenbauer`, `ultrasphericalDiffMatrix` ($\mathbf{D}_\lambda$),
   `convMatrixS0` ($\mathbf{S}_0$), `convMatrixS` ($\mathbf{S}_\lambda$),
   `convStepMatrix`, `T_eq_sum_convMatrixS0`, `gegenbauerPoly_eq_sum_convMatrixS`, and chained
   conversion `convChain`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2105_07963`:
* `diffOpFun`, `diffOpPoly`, `eval_diffOpPoly`, `exampleSpectralOp`, `exampleSpectralPoly`.
* `chebyshevProjCoeff`, `chebyshevProjCoeff_sum_T`, `chebyshevGalerkinMatrix`,
  `chebyshevBorderedMatrix`, `chebyshevBorderedRhs`, `chebyshev_convolution`,
  `chebyshevMulMatrix`, `chebyshevMulMatrix_eq_zero_of_band`, `chebyshevMulMatrix_mulVec_single`.
* `coeff_gegenbauerPoly_self_nat`, `derivative_gegenbauerPoly_eq`,
  `derivative_chebyshevT_eq_gegenbauer`, `iterate_derivative_T_of_lt`,
  `iterate_derivative_T_eq_gegenbauer`, `ultrasphericalDiffMatrix`,
  `iterate_derivative_T_eq_sum_ultrasphericalDiffMatrix`, `two_mul_T_eq_gegenbauer_one_sub`,
  `convMatrixS0`, `convMatrixS`, `convStepMatrix`, `T_eq_sum_convMatrixS0`,
  `gegenbauerPoly_eq_sum_convMatrixS`, `convChain`, `convChain_eq_zero_of_not_band`.

## Source correspondence

`main_plain.tex`, Section 4 (``):
* Sec. 4.1 (``,
  ``, ``): `diffOpFun`, `diffOpPoly`,
  `chebyshevGalerkinMatrix`, `chebyshevBorderedMatrix`, `chebyshev_convolution`,
  `chebyshevMulMatrix`.
* Sec. 4.2 (``, ``,
  ``): `ultrasphericalDiffMatrix`, `convMatrixS0`,
  `convMatrixS`, `convChain`.

## Formalization Notes

None in Sections 4.1–4.2 conversion calculus; see `Papers/arxiv_2105_07963/SpectralFOP.lean` for
the Section 4.3 (`line 1327`) erratum.
-/

@[expose] public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2105_07963

open MeasureTheory Polynomial

/-! ### 1. Differential Operators, Chebyshev Tau Matrices, and Convolution -/

section ChebyshevSpectral

private lemma iterate_derivative_add' (k : ℕ) (p q : ℝ[X]) :
    derivative^[k] (p + q) = derivative^[k] p + derivative^[k] q := by
  induction k generalizing p q with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply, derivative_add, ih]

/-- Linear differential operator of order `N` in normalized form
`L(u)(x) = u^(N)(x) + ∑ r < N, a r x * u^(r)(x)` acting on real functions `u : ℝ → ℝ`. -/
noncomputable def diffOpFun (N : ℕ) (a : Fin N → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  iteratedDeriv N u x + ∑ r : Fin N, a r x * iteratedDeriv r.1 u x

/-- Definitional expansion of `diffOpFun`. -/
theorem diffOpFun_def (N : ℕ) (a : Fin N → ℝ → ℝ) (u : ℝ → ℝ) (x : ℝ) :
    diffOpFun N a u x = iteratedDeriv N u x + ∑ r : Fin N, a r x * iteratedDeriv r.1 u x :=
  rfl

/-- Polynomial differential operator `L(p) = derivative^[N] p + ∑ r < N, a r * derivative^[r] p`. -/
noncomputable def diffOpPoly (N : ℕ) (a : Fin N → ℝ[X]) : ℝ[X] →ₗ[ℝ] ℝ[X] where
  toFun p := Polynomial.derivative^[N] p + ∑ r : Fin N, a r * Polynomial.derivative^[r.1] p
  map_add' p q := by
    simp only [iterate_derivative_add']
    have hsum : ∑ r : Fin N, a r * (derivative^[r.1] p + derivative^[r.1] q) =
        (∑ r : Fin N, a r * derivative^[r.1] p) + ∑ r : Fin N, a r * derivative^[r.1] q := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ ↦ mul_add _ _ _
    rw [hsum]
    abel
  map_smul' c p := by
    simp only [iterate_derivative_smul, RingHom.id_apply, smul_add, Finset.smul_sum, mul_smul_comm]

/-- Definitional expansion of `diffOpPoly`. -/
theorem diffOpPoly_apply (N : ℕ) (a : Fin N → ℝ[X]) (p : ℝ[X]) :
    diffOpPoly N a p =
      Polynomial.derivative^[N] p + ∑ r : Fin N, a r * Polynomial.derivative^[r.1] p :=
  rfl

/-- Pointwise bridge between `diffOpPoly` and `diffOpFun` via `Polynomial.iteratedDeriv_eval`. -/
theorem eval_diffOpPoly (N : ℕ) (a : Fin N → ℝ[X]) (p : ℝ[X]) (x : ℝ) :
    (diffOpPoly N a p).eval x =
      diffOpFun N (fun r y ↦ (a r).eval y) (fun y ↦ p.eval y) x := by
  simp only [diffOpPoly_apply, diffOpFun_def, eval_add, eval_finsetSum, eval_mul,
    Polynomial.iteratedDeriv_eval]

/-- The model differential operator `u'' + 10 u' + 100 x u` of Section 4 (`eq:example-spectral`). -/
noncomputable def exampleSpectralOp (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  diffOpFun 2 ![fun y ↦ 100 * y, fun _ ↦ 10] u x

/-- Polynomial form `u'' + 10 u' + 100 x u` of `eq:example-spectral`. -/
noncomputable def exampleSpectralPoly : ℝ[X] →ₗ[ℝ] ℝ[X] :=
  diffOpPoly 2 ![C 100 * X, C 10]

/-- Explicit expansion of `exampleSpectralOp` at any `x : ℝ`. -/
theorem exampleSpectralOp_eq (u : ℝ → ℝ) (x : ℝ) :
    exampleSpectralOp u x = iteratedDeriv 2 u x + 10 * iteratedDeriv 1 u x + 100 * x * u x := by
  simp only [exampleSpectralOp, diffOpFun_def, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.val_zero, Fin.val_one, iteratedDeriv_zero]
  ring

/-- `exampleSpectralPoly` acts on `1 - X^2` (satisfying `u(±1) = 0`) as
`-2 - 20 X + 100 X * (1 - X^2)`. -/
theorem exampleSpectralPoly_dirichlet_witness :
    let u : ℝ[X] := 1 - X ^ 2
    u.eval (-1) = 0 ∧ u.eval 1 = 0 ∧
      exampleSpectralPoly u = -C 2 - C 20 * X + C 100 * X * (1 - X ^ 2) := by
  refine ⟨by simp, by simp, ?_⟩
  simp only [exampleSpectralPoly, diffOpPoly_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Function.iterate_zero, id_eq,
    Function.iterate_succ_apply']
  simp only [derivative_sub, derivative_one, derivative_X_pow, derivative_C, zero_sub,
    derivative_neg, derivative_mul]
  norm_num
  rw [← mul_assoc, ← C_mul]
  norm_num
  ring

/-- `i`-th Chebyshev coefficient `(T_i, f)_{L²(ρ⁰)} / ‖T_i‖²_{L²(ρ⁰)}`. -/
noncomputable def chebyshevProjCoeff (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  (∫ x, (Chebyshev.T ℝ i).eval x * f x ∂Chebyshev.measureT) / TauCeti.chebyshevTNormSq i

/-- Definitional expansion of `chebyshevProjCoeff`. -/
theorem chebyshevProjCoeff_def (f : ℝ → ℝ) (i : ℕ) :
    chebyshevProjCoeff f i =
      (∫ x, (Chebyshev.T ℝ i).eval x * f x ∂Chebyshev.measureT) / TauCeti.chebyshevTNormSq i :=
  rfl

/-- Chebyshev projection extracts the exact coefficient from any finite `T_k` expansion. -/
theorem chebyshevProjCoeff_sum_T (s : Finset ℕ) (c : ℕ → ℝ) (i : ℕ) :
    chebyshevProjCoeff (fun x ↦ ∑ k ∈ s, c k * (Chebyshev.T ℝ k).eval x) i =
      if i ∈ s then c i else 0 := by
  rw [chebyshevProjCoeff_def]
  have hint : ∀ k ∈ s,
      Integrable (fun x ↦ (Chebyshev.T ℝ i).eval x * (c k * (Chebyshev.T ℝ k).eval x))
        Chebyshev.measureT := fun k _ ↦ by
    have h : (fun x ↦ (Chebyshev.T ℝ i).eval x * (c k * (Chebyshev.T ℝ k).eval x)) =
        fun x ↦ (C (c k) * Chebyshev.T ℝ i * Chebyshev.T ℝ k).eval x := by
      ext x; simp [eval_mul, eval_C]; ring
    rw [h]
    exact TauCeti.integrable_eval_measureT _
  have hfun : (fun x ↦ (Chebyshev.T ℝ i).eval x * ∑ k ∈ s, c k * (Chebyshev.T ℝ k).eval x) =
      fun x ↦ ∑ k ∈ s, (Chebyshev.T ℝ i).eval x * (c k * (Chebyshev.T ℝ k).eval x) := by
    ext x; rw [Finset.mul_sum]
  rw [hfun, MeasureTheory.integral_finsetSum s hint]
  have hterm :
      ∑ k ∈ s, ∫ x, (Chebyshev.T ℝ i).eval x * (c k * (Chebyshev.T ℝ k).eval x)
        ∂Chebyshev.measureT =
      ∑ k ∈ s, (if k = i then c i * TauCeti.chebyshevTNormSq i else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (fun x ↦ (Chebyshev.T ℝ i).eval x * (c k * (Chebyshev.T ℝ k).eval x)) =
        fun x ↦ c k * ((Chebyshev.T ℝ i).eval x * (Chebyshev.T ℝ k).eval x) := by ext x; ring
    rw [hmul, integral_const_mul, TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite]
    split_ifs with hik1 hik2 hik2
    · subst hik1; ring
    · omega
    · omega
    · simp
  rw [hterm, Finset.sum_ite_eq']
  split_ifs with hi
  · have hne : TauCeti.chebyshevTNormSq i ≠ 0 := TauCeti.chebyshevTNormSq_ne_zero i
    field_simp [hne]
  · simp

/-- Unpreconditioned Chebyshev spectral matrix `L[i, j] = (T_i, L T_j)_{L²(ρ⁰)} / ‖T_i‖²`. -/
noncomputable def chebyshevGalerkinMatrix (N : ℕ) (a : Fin N → ℝ[X]) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    chebyshevProjCoeff (fun x ↦ (diffOpPoly N a (Chebyshev.T ℝ j.1)).eval x) i.1

/-- Boundary-bordered spectral matrix `A` (`n × n`) placing the `N` boundary rows `B(T_k)` above the
first `n - N` rows of `Lmat`. -/
noncomputable def chebyshevBorderedMatrix (n N : ℕ) (B : ℝ[X] →ₗ[ℝ] Fin N → ℝ)
    (Lmat : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if h : (i : ℕ) < N then B (Chebyshev.T ℝ j.1) ⟨i.1, h⟩
    else Lmat ⟨i.1 - N, by omega⟩ j

/-- Entrywise expansion of `chebyshevBorderedMatrix`. -/
@[simp, grind =]
theorem chebyshevBorderedMatrix_apply (n N : ℕ) (B : ℝ[X] →ₗ[ℝ] Fin N → ℝ)
    (Lmat : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    chebyshevBorderedMatrix n N B Lmat i j =
      if h : (i : ℕ) < N then B (Chebyshev.T ℝ j.1) ⟨i.1, h⟩
      else Lmat ⟨i.1 - N, by omega⟩ j := rfl

/-- Bordered right-hand-side vector `(c; f_0, …, f_{n - N - 1})` matching `chebyshevBorderedMatrix`.
-/
noncomputable def chebyshevBorderedRhs (n N : ℕ) (c : Fin N → ℝ) (f : ℝ → ℝ) : Fin n → ℝ :=
  fun i ↦ if h : (i : ℕ) < N then c ⟨i.1, h⟩ else chebyshevProjCoeff f (i.1 - N)

/-- Action of `chebyshevGalerkinMatrix N a n` on Chebyshev coefficient vector `c : Fin n → ℝ`:
row `i` computes the `i`-th Chebyshev coefficient of `L(∑ j, c j • T_j)`. -/
theorem chebyshevGalerkinMatrix_mulVec_apply (N : ℕ) (a : Fin N → ℝ[X]) (n : ℕ)
    (c : Fin n → ℝ) (i : Fin n) :
    (chebyshevGalerkinMatrix N a n *ᵥ c) i =
      chebyshevProjCoeff
        (fun x ↦ (diffOpPoly N a (∑ j : Fin n, c j • Chebyshev.T ℝ j.1)).eval x) i.1 := by
  simp only [Matrix.mulVec, dotProduct, chebyshevGalerkinMatrix, Matrix.of_apply,
    chebyshevProjCoeff_def, map_sum, map_smul, eval_finsetSum, eval_smul, smul_eq_mul]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable
        (fun x ↦ (Chebyshev.T ℝ i.1).eval x * (c j * (diffOpPoly N a (Chebyshev.T ℝ j.1)).eval x))
        Chebyshev.measureT := fun j _ ↦ by
    have hpoly : (fun x ↦ (Chebyshev.T ℝ i.1).eval x *
        (c j * (diffOpPoly N a (Chebyshev.T ℝ j.1)).eval x)) =
        fun x ↦ (C (c j) * Chebyshev.T ℝ i.1 * diffOpPoly N a (Chebyshev.T ℝ j.1)).eval x := by
      ext x; simp [eval_mul, eval_C]; ring
    rw [hpoly]
    exact TauCeti.integrable_eval_measureT _
  have hfun : (fun x ↦ (Chebyshev.T ℝ i.1).eval x *
      ∑ j : Fin n, c j * (diffOpPoly N a (Chebyshev.T ℝ j.1)).eval x) =
      fun x ↦ ∑ j : Fin n, (Chebyshev.T ℝ i.1).eval x *
        (c j * (diffOpPoly N a (Chebyshev.T ℝ j.1)).eval x) := by
    ext x; rw [Finset.mul_sum]
  rw [hfun, MeasureTheory.integral_finsetSum Finset.univ hint, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hmul : (fun x ↦ (Chebyshev.T ℝ i.1).eval x *
      (c j * (diffOpPoly N a (Chebyshev.T ℝ j.1)).eval x)) =
      fun x ↦ c j * ((Chebyshev.T ℝ i.1).eval x *
        (diffOpPoly N a (Chebyshev.T ℝ j.1)).eval x) := by ext x; ring
  rw [hmul, integral_const_mul]
  ring

/-- **Bordered linear system equivalence (`main_plain.tex` lines 1071–1096)**: for `N ≤ n`,
solving `chebyshevBorderedMatrix n N B Lmat *ᵥ c = rhs` is equivalent to satisfying the `N`
boundary conditions `B (∑ j, c j • T_j) = rhs_top` together with the first `n - N` rows of
`Lmat *ᵥ c`. -/
theorem chebyshevBorderedMatrix_mulVec_eq_rhs_iff {n N : ℕ} (hN : N ≤ n)
    (B : ℝ[X] →ₗ[ℝ] Fin N → ℝ) (Lmat : Matrix (Fin n) (Fin n) ℝ)
    (c : Fin n → ℝ) (rhs : Fin n → ℝ) :
    chebyshevBorderedMatrix n N B Lmat *ᵥ c = rhs ↔
      B (∑ j : Fin n, c j • Chebyshev.T ℝ j.1) =
        (fun i : Fin N ↦ rhs ⟨i.1, lt_of_lt_of_le i.2 hN⟩) ∧
      ∀ k : Fin (n - N), (Lmat *ᵥ c) ⟨k.1, by omega⟩ = rhs ⟨N + k.1, by omega⟩ := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext i
      have hi := congrFun h ⟨i.1, lt_of_lt_of_le i.2 hN⟩
      have hlt : i.1 < N := i.2
      simp only [Matrix.mulVec, dotProduct, chebyshevBorderedMatrix, Matrix.of_apply,
        dite_eq_left, hlt, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        at hi ⊢
      refine (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans hi
    · intro k
      have hk := congrFun h ⟨N + k.1, by omega⟩
      have hnot : ¬ (N + k.1 < N) := by omega
      simp only [Matrix.mulVec, dotProduct, chebyshevBorderedMatrix, Matrix.of_apply, hnot,
        Nat.add_sub_cancel_left] at hk ⊢
      exact hk
  · rintro ⟨hB, hL⟩
    ext i
    by_cases hi : (i : ℕ) < N
    · have hBi := congrFun hB ⟨i.1, hi⟩
      simp only [Matrix.mulVec, dotProduct, chebyshevBorderedMatrix, Matrix.of_apply,
        dite_eq_left, hi, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        at hBi ⊢
      exact (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _).trans hBi
    · have hk := hL ⟨i.1 - N, by omega⟩
      have hid : (⟨N + (i.1 - N), by omega⟩ : Fin n) = i :=
        Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_lt hi))
      rw [hid] at hk
      simp only [Matrix.mulVec, dotProduct, chebyshevBorderedMatrix, Matrix.of_apply, hi]
      exact hk

/-- **Chebyshev tau / bordering discretization equivalence (`main_plain.tex` lines 1053–1096)**:
for `N ≤ n`, `chebyshevBorderedMatrix n N B (chebyshevGalerkinMatrix N a n) *ᵥ c =
chebyshevBorderedRhs n N bdry f` iff `u = ∑ j, c j • T_j` satisfies `B u = bdry` and the
Chebyshev projections of `L u` and `f` agree on modes `0, …, n - N - 1`. -/
theorem chebyshevBorderedMatrix_galerkin_eq_rhs_iff {n N : ℕ} (hN : N ≤ n)
    (B : ℝ[X] →ₗ[ℝ] Fin N → ℝ) (a : Fin N → ℝ[X])
    (bdry : Fin N → ℝ) (f : ℝ → ℝ) (c : Fin n → ℝ) :
    chebyshevBorderedMatrix n N B (chebyshevGalerkinMatrix N a n) *ᵥ c =
        chebyshevBorderedRhs n N bdry f ↔
      B (∑ j : Fin n, c j • Chebyshev.T ℝ j.1) = bdry ∧
      ∀ k : Fin (n - N),
        chebyshevProjCoeff
          (fun x ↦ (diffOpPoly N a (∑ j : Fin n, c j • Chebyshev.T ℝ j.1)).eval x) k.1 =
          chebyshevProjCoeff f k.1 := by
  rw [chebyshevBorderedMatrix_mulVec_eq_rhs_iff hN]
  refine and_congr ?_ ?_
  · have hrhs : (fun i : Fin N ↦ chebyshevBorderedRhs n N bdry f ⟨i.1, lt_of_lt_of_le i.2 hN⟩) =
        bdry := by
      ext i
      simp [chebyshevBorderedRhs, i.2]
    rw [hrhs]
  · refine forall_congr' fun k ↦ ?_
    have hnot : ¬ (N + k.1 < N) := by omega
    simp only [chebyshevBorderedRhs, Nat.add_sub_cancel_left,
      chebyshevGalerkinMatrix_mulVec_apply]
    rw [dite_eq_right hnot]

/-- **Dirichlet boundary-bordered witness for `eq:example-spectral`**: for `n = 3, N = 2`, the
Dirichlet polynomial `u = 1 - X^2 = (1/2) T_0 - (1/2) T_2` solves the `3 × 3` bordered Chebyshev
system `A *ᵥ ![1/2, 0, -1/2] = b` for `u'' + 10 u' + 100 x u = -2 - 20 x + 100 x (1 - x^2)` with
`u(-1) = u(1) = 0`. -/
theorem exampleSpectral_chebyshevBordered_witness :
    let B : ℝ[X] →ₗ[ℝ] Fin 2 → ℝ :=
      { toFun := fun p ↦ ![p.eval (-1), p.eval 1]
        map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r p ↦ by ext i; fin_cases i <;> simp }
    let c : Fin 3 → ℝ := ![1 / 2, 0, -(1 / 2)]
    let f : ℝ → ℝ := fun x ↦ -2 - 20 * x + 100 * x * (1 - x ^ 2)
    chebyshevBorderedMatrix 3 2 B (chebyshevGalerkinMatrix 2 ![C 100 * X, C 10] 3) *ᵥ c =
      chebyshevBorderedRhs 3 2 ![0, 0] f := by
  dsimp only
  rw [chebyshevBorderedMatrix_galerkin_eq_rhs_iff (by norm_num : 2 ≤ 3)]
  have hu : (∑ j : Fin 3, (![1 / 2, 0, -(1 / 2)] : Fin 3 → ℝ) j • Chebyshev.T ℝ j.1) =
      1 - X ^ 2 := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.cast_zero, Nat.cast_ofNat, Chebyshev.T_zero, Chebyshev.T_two, zero_smul, add_zero,
      smul_eq_C_mul]
    ext k
    simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one]
    rcases k with _ | _ | _ | k <;> norm_num
  rw [hu]
  refine ⟨?_, ?_⟩
  · ext i
    fin_cases i <;> simp
  · intro k
    fin_cases k
    congr 1
    ext x
    have hw := exampleSpectralPoly_dirichlet_witness.2.2
    change (exampleSpectralPoly (1 - X ^ 2)).eval x = _
    rw [hw]
    simp only [eval_add, eval_sub, eval_neg, eval_mul, eval_C, eval_X, eval_pow, eval_one]

/-- Chebyshev convolution formula `2 T_m T_k = T_{m + k} + T_{|m - k|}`
(`eq:chebyshev-convolution`). -/
theorem chebyshev_convolution (m k : ℕ) :
    (2 : ℝ[X]) * (Chebyshev.T ℝ m * Chebyshev.T ℝ k) =
      Chebyshev.T ℝ (m + k) + Chebyshev.T ℝ (Int.natAbs ((m : ℤ) - k)) := by
  have h := Chebyshev.T_mul_T_nat_real m k
  have h2 := congrArg ((2 : ℝ) • ·) h
  rw [smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul] at h2
  simpa [smul_eq_C_mul, C_ofNat] using h2

/-- Pointwise Chebyshev convolution identity `2 T_m(x) T_k(x) = T_{m + k}(x) + T_{|m - k|}(x)`. -/
theorem eval_chebyshev_convolution (m k : ℕ) (x : ℝ) :
    2 * ((Chebyshev.T ℝ m).eval x * (Chebyshev.T ℝ k).eval x) =
      (Chebyshev.T ℝ (m + k)).eval x +
        (Chebyshev.T ℝ (Int.natAbs ((m : ℤ) - k))).eval x := by
  have h := congrArg (eval x) (chebyshev_convolution m k)
  simpa [eval_mul, eval_add, eval_ofNat] using h

/-- Chebyshev multiplication matrix `M(a)[i, j] = (T_i, a T_j)_{L²(ρ⁰)} / ‖T_i‖²`. -/
noncomputable def chebyshevMulMatrix (a : ℝ[X]) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ chebyshevProjCoeff (fun x ↦ (a * Chebyshev.T ℝ j.1).eval x) i.1

/-- Entrywise expansion of `chebyshevMulMatrix`. -/
@[simp, grind =]
theorem chebyshevMulMatrix_apply (a : ℝ[X]) (n : ℕ) (i j : Fin n) :
    chebyshevMulMatrix a n i j = chebyshevProjCoeff (fun x ↦ (a * Chebyshev.T ℝ j.1).eval x) i.1 :=
  rfl

/-- Multiplication matrix of the zero polynomial vanishes identically. -/
@[simp]
theorem chebyshevMulMatrix_zero (n : ℕ) : chebyshevMulMatrix 0 n = 0 := by
  ext i j
  simp [chebyshevMulMatrix_apply, chebyshevProjCoeff_def]

/-- **Bandedness of Chebyshev multiplication matrices**: `M(a)[i, j] = 0` whenever
`Int.natAbs ((i : ℤ) - (j : ℤ)) > a.natDegree` (bandwidth `2 * a.natDegree + 1`). -/
theorem chebyshevMulMatrix_eq_zero_of_band (a : ℝ[X]) (n : ℕ) {i j : Fin n}
    (hij : a.natDegree < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    chebyshevMulMatrix a n i j = 0 := by
  let d := a.natDegree
  have ha_mem : a ∈ Polynomial.degreeLE ℝ d :=
    Polynomial.mem_degreeLE.mpr Polynomial.degree_le_natDegree
  have ha_sum := Chebyshev.eq_sum_chebyshevReprCoeff_mul_T ha_mem
  let α : Fin (d + 1) → ℝ := fun m ↦ Chebyshev.chebyshevReprCoeff d a ha_mem m
  have hprod : a * Chebyshev.T ℝ j.1 = ∑ m : Fin (d + 1),
      C (α m / 2) * (Chebyshev.T ℝ ((m.1 + j.1 : ℕ) : ℤ) +
        Chebyshev.T ℝ (Int.natAbs ((m.1 : ℤ) - j.1))) := by
    calc
      a * Chebyshev.T ℝ j.1 = (∑ m : Fin (d + 1), C (α m) * Chebyshev.T ℝ m.1) *
          Chebyshev.T ℝ j.1 := by rw [ha_sum]
      _ = ∑ m : Fin (d + 1), C (α m) * (Chebyshev.T ℝ m.1 * Chebyshev.T ℝ j.1) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun m _ ↦ ?_; ring
      _ = ∑ m : Fin (d + 1), C (α m / 2) * (Chebyshev.T ℝ ((m.1 + j.1 : ℕ) : ℤ) +
            Chebyshev.T ℝ (Int.natAbs ((m.1 : ℤ) - j.1))) := by
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [Chebyshev.T_mul_T_nat_real, smul_eq_C_mul, ← mul_assoc, ← C_mul]
          congr 2; ring
  have hzero_term : ∀ m : Fin (d + 1),
      ∫ x, (Chebyshev.T ℝ i.1).eval x *
          (C (α m / 2) * (Chebyshev.T ℝ ((m.1 + j.1 : ℕ) : ℤ) +
            Chebyshev.T ℝ (Int.natAbs ((m.1 : ℤ) - j.1)))).eval x
          ∂Chebyshev.measureT = 0 := fun m ↦ by
    have hm_le : m.1 ≤ d := Nat.le_of_lt_succ m.isLt
    have hne1 : i.1 ≠ m.1 + j.1 := by omega
    have hne2 : i.1 ≠ Int.natAbs ((m.1 : ℤ) - j.1) := by omega
    have hfun : (fun x ↦ (Chebyshev.T ℝ i.1).eval x *
          (C (α m / 2) * (Chebyshev.T ℝ ((m.1 + j.1 : ℕ) : ℤ) +
            Chebyshev.T ℝ (Int.natAbs ((m.1 : ℤ) - j.1)))).eval x) =
        fun x ↦ (α m / 2) * ((Chebyshev.T ℝ i.1).eval x *
            (Chebyshev.T ℝ ((m.1 + j.1 : ℕ) : ℤ)).eval x) +
          (α m / 2) * ((Chebyshev.T ℝ i.1).eval x *
            (Chebyshev.T ℝ (Int.natAbs ((m.1 : ℤ) - j.1))).eval x) := by
      ext x; simp only [eval_mul, eval_C, eval_add]; ring
    rw [hfun, integral_add]
    · rw [integral_const_mul, integral_const_mul,
        TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite,
        TauCeti.integral_eval_T_real_mul_eval_T_real_measureT_eq_ite]
      simp [hne1, hne2]
    · exact (TauCeti.integrable_eval_measureT
        (C (α m / 2) * Chebyshev.T ℝ i.1 * Chebyshev.T ℝ ((m.1 + j.1 : ℕ) : ℤ))).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only [eval_mul, eval_C]; ring)
    · exact (TauCeti.integrable_eval_measureT
        (C (α m / 2) * Chebyshev.T ℝ i.1 *
          Chebyshev.T ℝ (Int.natAbs ((m.1 : ℤ) - j.1)))).congr
        (Filter.Eventually.of_forall fun x ↦ by simp only [eval_mul, eval_C]; ring)
  change chebyshevProjCoeff (fun x ↦ (a * Chebyshev.T ℝ j.1).eval x) i.1 = 0
  rw [chebyshevProjCoeff_def]
  have hfun : (fun x ↦ (Chebyshev.T ℝ i.1).eval x * (a * Chebyshev.T ℝ j.1).eval x) =
      fun x ↦ ∑ m : Fin (d + 1), (Chebyshev.T ℝ i.1).eval x *
        (C (α m / 2) * (Chebyshev.T ℝ ((m.1 + j.1 : ℕ) : ℤ) +
          Chebyshev.T ℝ (Int.natAbs ((m.1 : ℤ) - j.1)))).eval x := by
    ext x; rw [hprod, eval_finsetSum, Finset.mul_sum]
  rw [hfun, MeasureTheory.integral_finsetSum Finset.univ]
  · rw [Finset.sum_eq_zero fun m _ ↦ hzero_term m, zero_div]
  · intro m _
    exact (TauCeti.integrable_eval_measureT
      (Chebyshev.T ℝ i.1 * (C (α m / 2) * (Chebyshev.T ℝ ((m.1 + j.1 : ℕ) : ℤ) +
        Chebyshev.T ℝ (Int.natAbs ((m.1 : ℤ) - j.1)))))).congr
      (Filter.Eventually.of_forall fun x ↦ by simp only [eval_mul, eval_C, eval_add])

/-- Exact polynomial representation of `chebyshevMulMatrix a n` whenever
`j.1 + a.natDegree < n`: multiplying `T_j` by `a` recovers `a * T_j` in `{T_0, …, T_{n - 1}}`. -/
theorem chebyshevMulMatrix_mulVec_single (a : ℝ[X]) (n : ℕ) {j : Fin n}
    (hj : j.1 + a.natDegree < n) :
    ∑ i : Fin n, chebyshevMulMatrix a n i j • Chebyshev.T ℝ i.1 = a * Chebyshev.T ℝ j.1 := by
  let p : ℝ[X] := a * Chebyshev.T ℝ j.1
  have hp_deg : p.natDegree ≤ n - 1 := by
    refine natDegree_mul_le.trans ?_
    have hTdeg : (Chebyshev.T ℝ j.1).natDegree = j.1 := by simp
    omega
  have hp_mem : p ∈ Polynomial.degreeLE ℝ ((n - 1 : ℕ) : WithBot ℕ) :=
    Polynomial.mem_degreeLE.mpr
      (le_trans Polynomial.degree_le_natDegree (WithBot.coe_le_coe.mpr hp_deg))
  have h_ex :
      p = ∑ i : Fin n, C (chebyshevProjCoeff (fun x ↦ p.eval x) i.1) * Chebyshev.T ℝ i.1 := by
    have h0 := Chebyshev.eq_sum_chebyshevReprCoeff_mul_T hp_mem
    have hfin : n = (n - 1) + 1 := by omega
    let e : Fin ((n - 1) + 1) ≃ Fin n := finCongr hfin.symm
    have h1 : p = ∑ i : Fin n,
        C (Chebyshev.chebyshevReprCoeff (n - 1) p hp_mem (e.symm i)) * Chebyshev.T ℝ i.1 := by
      conv_lhs => rw [h0]
      refine Fintype.sum_equiv e _ _ fun m ↦ ?_
      simp [e]
    have hc : ∀ i : Fin n,
        chebyshevProjCoeff (fun x ↦ p.eval x) i.1 =
          Chebyshev.chebyshevReprCoeff (n - 1) p hp_mem (e.symm i) := fun i ↦ by
      have hp_eval : (fun x ↦ p.eval x) =
          fun x ↦ ∑ k : Fin n,
            Chebyshev.chebyshevReprCoeff (n - 1) p hp_mem (e.symm k) *
              (Chebyshev.T ℝ k.1).eval x := by
        ext x; conv_lhs => rw [h1]; simp [eval_finsetSum, eval_mul, eval_C]
      rw [hp_eval, show (fun x ↦ ∑ k : Fin n,
          Chebyshev.chebyshevReprCoeff (n - 1) p hp_mem (e.symm k) *
            (Chebyshev.T ℝ k.1).eval x) =
          fun x ↦ ∑ k ∈ Finset.range n,
            (if hk : k < n then
              Chebyshev.chebyshevReprCoeff (n - 1) p hp_mem (e.symm ⟨k, hk⟩) else 0) *
              (Chebyshev.T ℝ k).eval x from by
        ext x; rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [k.isLt]]
      rw [chebyshevProjCoeff_sum_T]
      simp [i.isLt]
    conv_lhs => rw [h1]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc i]
  simp only [p, eval_mul] at h_ex
  simpa [chebyshevMulMatrix, smul_eq_C_mul] using h_ex.symm

end ChebyshevSpectral

/-! ### 2. Ultraspherical Calculus and Conversion Matrices -/

section UltrasphericalCalculus

/-- Factorial leading-coefficient formula for `C_k^(λ)` (`λ ≥ 1`, `main_plain.tex` line 1154):
`[X^k] C_k^(λ)(X) = 2^k * (λ + k - 1)! / ((λ - 1)! * k!)`. -/
theorem coeff_gegenbauerPoly_self_nat {lam : ℕ} (hlam : 1 ≤ lam) (k : ℕ) :
    (gegenbauerPoly ℝ (lam : ℝ) k).coeff k =
      (2 : ℝ) ^ k * ((lam + k - 1).factorial : ℝ) /
        (((lam - 1).factorial : ℝ) * (k.factorial : ℝ)) := by
  rw [coeff_gegenbauerPoly_self]
  have hpoch : (ascPochhammer ℝ k).eval (lam : ℝ) * ((lam - 1).factorial : ℝ) =
      ((lam + k - 1).factorial : ℝ) := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [ascPochhammer_succ_eval, mul_right_comm, ih,
        show lam + (m + 1) - 1 = (lam + m - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      have hcast : (((lam + m - 1 + 1 : ℕ) : ℝ)) = (lam : ℝ) + (m : ℝ) := by
        have : lam + m - 1 + 1 = lam + m := by omega
        rw [this]; push_cast; ring
      rw [hcast]; ring
  have hmul : (k.factorial : ℝ) * Ring.choose ((k : ℝ) + (lam : ℝ) - 1) k =
      (ascPochhammer ℝ k).eval (lam : ℝ) := by
    have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (lam : ℝ) k
    simpa [nsmul_eq_mul, Ring.multichoose_eq, ascPochhammer_smeval_eq_eval, add_comm] using h
  have h1 : Ring.choose ((k : ℝ) + (lam : ℝ) - 1) k =
      ((lam + k - 1).factorial : ℝ) / (((lam - 1).factorial : ℝ) * (k.factorial : ℝ)) := by
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hl_ne : ((lam - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : (k.factorial : ℝ) * ((lam - 1).factorial : ℝ) *
        Ring.choose ((k : ℝ) + (lam : ℝ) - 1) k = ((lam + k - 1).factorial : ℝ) := by
      calc
        (k.factorial : ℝ) * ((lam - 1).factorial : ℝ) *
            Ring.choose ((k : ℝ) + (lam : ℝ) - 1) k
          = ((lam - 1).factorial : ℝ) * ((k.factorial : ℝ) *
              Ring.choose ((k : ℝ) + (lam : ℝ) - 1) k) := by ring
        _ = (ascPochhammer ℝ k).eval (lam : ℝ) * ((lam - 1).factorial : ℝ) := by
            rw [hmul, mul_comm]
        _ = ((lam + k - 1).factorial : ℝ) := hpoch
    field_simp [hk_ne, hl_ne]
    linarith [h2]
  rw [h1]; ring

/-- Ultraspherical derivative identity `eq:ultraspherical-derivative` (`C_0^λ' = 0` and
`(C_k^λ)' = 2λ C_{k - 1}^{λ + 1}` for `k ≥ 1`). -/
theorem derivative_gegenbauerPoly_eq {K : Type*} [Field K] [CharZero K] (lam : K) (k : ℕ) :
    (gegenbauerPoly K lam k).derivative =
      if k = 0 then 0 else Polynomial.C (2 * lam) * gegenbauerPoly K (lam + 1) (k - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    simp [derivative_gegenbauerPoly]

/-- Chebyshev-to-ultraspherical first-derivative identity `eq:ultraspherical-derivative`:
`T_0' = 0` and `T_k' = k C_{k - 1}^{(1)}` for `k ≥ 1`. -/
theorem derivative_chebyshevT_eq_gegenbauer {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    (Chebyshev.T K k).derivative =
      if k = 0 then 0 else Polynomial.C (k : K) * gegenbauerPoly K 1 (k - 1) := by
  cases k with
  | zero => simp
  | succ m =>
    have h := Chebyshev.T_derivative_eq_U (R := K) (m + 1 : ℤ)
    rw [show ((m + 1 : ℤ) - 1) = (m : ℤ) by ring] at h
    rw [show (Chebyshev.T K (m + 1 : ℕ)).derivative = (Chebyshev.T K (m + 1 : ℤ)).derivative
      by norm_cast]
    rw [h, ← gegenbauerPoly_one_eq_chebyshevU]
    simp

/-- Vanishing of `derivative^[lam] (T K k)` whenever `k < lam`. -/
theorem iterate_derivative_T_of_lt {K : Type*} [Field K] [CharZero K] {lam k : ℕ} (hk : k < lam) :
    Polynomial.derivative^[lam] (Chebyshev.T K k) = 0 := by
  refine iterate_derivative_eq_zero (lt_of_le_of_lt ?_ hk)
  have h2 : NeZero (2 : K) := ⟨by norm_num⟩
  have hdeg := Chebyshev.natDegree_T (R := K) (k : ℤ)
  simp

/-- Exact `λ`-fold derivative identity (`1 ≤ lam ≤ k`) connecting Chebyshev and order-`λ`
ultraspherical polynomials:
`derivative^[lam] (T K k) = C (2^(lam - 1) * (lam - 1)! * k) * gegenbauerPoly K lam (k - lam)`. -/
theorem iterate_derivative_T_eq_gegenbauer {K : Type*} [Field K] [CharZero K]
    {lam k : ℕ} (hlam : 1 ≤ lam) (hk : lam ≤ k) :
    Polynomial.derivative^[lam] (Chebyshev.T K k) =
      Polynomial.C ((2 : K) ^ (lam - 1) * ((lam - 1).factorial : K) * (k : K)) *
        gegenbauerPoly K (lam : K) (k - lam) := by
  obtain ⟨r, rfl⟩ : ∃ r, lam = r + 1 := ⟨lam - 1, by omega⟩
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [Function.iterate_add_apply, Function.iterate_one,
    derivative_chebyshevT_eq_gegenbauer, ite_eq_right_iff.mpr fun h ↦ by omega,
    Nat.succ_sub_one, iterate_derivative_C_mul,
    iterate_derivative_gegenbauerPoly (1 : K) (by omega), ← mul_assoc, ← C_mul]
  have hpoch : (ascPochhammer K r).eval (1 : K) = (r.factorial : K) := by
    clear hlam hk
    induction r with
    | zero => simp
    | succ s ih =>
      rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ, Nat.cast_mul]
      push_cast; ring
  rw [hpoch, show (1 : K) + (r : K) = ((r + 1 : ℕ) : K) by push_cast; ring,
    show r + 1 - 1 = r by omega, show m - r = m + 1 - (r + 1) by omega]
  congr 2; ring

/-- `λ`-fold Chebyshev-to-ultraspherical differentiation matrix `D_λ` (`n × n`). -/
noncomputable def ultrasphericalDiffMatrix (lam n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if lam = 0 then 1
  else Matrix.of fun i j ↦
    if j.1 = i.1 + lam then
      (2 : ℝ) ^ (lam - 1) * ((lam - 1).factorial : ℝ) * (j.1 : ℝ)
    else 0

@[simp]
theorem ultrasphericalDiffMatrix_zero (n : ℕ) : ultrasphericalDiffMatrix 0 n = 1 := by
  simp [ultrasphericalDiffMatrix]

theorem ultrasphericalDiffMatrix_of_ne_zero {lam : ℕ} (hlam : lam ≠ 0) (n : ℕ) (i j : Fin n) :
    ultrasphericalDiffMatrix lam n i j =
      if j.1 = i.1 + lam then
        (2 : ℝ) ^ (lam - 1) * ((lam - 1).factorial : ℝ) * (j.1 : ℝ)
      else 0 := by
  simp [ultrasphericalDiffMatrix, hlam]

/-- Single off-diagonal sparsity of `D_λ` (`lam ≥ 1`): entry `(i, j)` is zero unless `j = i + lam`.
-/
theorem ultrasphericalDiffMatrix_eq_zero_of_ne {lam n : ℕ} (hlam : 1 ≤ lam) {i j : Fin n}
    (hij : j.1 ≠ i.1 + lam) :
    ultrasphericalDiffMatrix lam n i j = 0 := by
  simp [ultrasphericalDiffMatrix, show lam ≠ 0 by omega, hij]

/-- Exact basis action of `D_λ` (`1 ≤ lam`): for `j : Fin n`,
`derivative^[lam] (T ℝ j) = ∑ i : Fin n, D_λ[i, j] • gegenbauerPoly ℝ lam i`. -/
theorem iterate_derivative_T_eq_sum_ultrasphericalDiffMatrix {lam n : ℕ} (hlam : 1 ≤ lam)
    (j : Fin n) :
    Polynomial.derivative^[lam] (Chebyshev.T ℝ j.1) =
      ∑ i : Fin n, ultrasphericalDiffMatrix lam n i j • gegenbauerPoly ℝ (lam : ℝ) i.1 := by
  by_cases hj : j.1 < lam
  · rw [iterate_derivative_T_of_lt hj]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [ultrasphericalDiffMatrix_eq_zero_of_ne hlam (by omega), zero_smul]
  · have hj_ge : lam ≤ j.1 := Nat.le_of_not_lt hj
    let i₀ : Fin n := ⟨j.1 - lam, by omega⟩
    have hi₀ : j.1 = i₀.1 + lam := by dsimp [i₀]; omega
    rw [Fintype.sum_eq_single i₀ fun i hi ↦ ?_]
    · rw [iterate_derivative_T_eq_gegenbauer hlam hj_ge]
      simp [ultrasphericalDiffMatrix, show lam ≠ 0 by omega, hi₀, smul_eq_C_mul]
    · have hne : j.1 ≠ i.1 + lam := fun h ↦ hi (Fin.ext (by dsimp [i₀]; omega))
      rw [ultrasphericalDiffMatrix_eq_zero_of_ne hlam hne, zero_smul]

/-- Chebyshev-to-`C^{(1)}` polynomial shift identity: `2 T_k = C_k^{(1)} - C_{k - 2}^{(1)}` for
`k ≥ 2`. -/
theorem two_mul_T_eq_gegenbauer_one_sub {K : Type*} [Field K] [CharZero K] {k : ℕ} (hk : 2 ≤ k) :
    (2 : K[X]) * Chebyshev.T K k = gegenbauerPoly K 1 k - gegenbauerPoly K 1 (k - 2) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h := Chebyshev.two_mul_T_eq_U_sub_U K (m : ℤ)
  rw [gegenbauerPoly_one_eq_chebyshevU, gegenbauerPoly_one_eq_chebyshevU]
  simpa [Nat.cast_add, Nat.cast_ofNat] using h

private lemma gegenbauer_shift_poly {K : Type*} [Field K] [CharZero K] (lam : K) (n : ℕ) :
    (Polynomial.C ((n : K) + lam) * gegenbauerPoly K lam n =
      Polynomial.C lam * (gegenbauerPoly K (lam + 1) n -
        if n < 2 then 0 else gegenbauerPoly K (lam + 1) (n - 2))) ∧
    (Polynomial.C ((n : K) + 2 * lam) * gegenbauerPoly K lam n =
      Polynomial.C (2 * lam) * (gegenbauerPoly K (lam + 1) n -
        if n = 0 then 0 else X * gegenbauerPoly K (lam + 1) (n - 1))) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => constructor <;> simp
    | 1 =>
      constructor
      · simp only [Nat.cast_one, show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero,
          gegenbauerPoly_one, map_add, map_mul, map_ofNat, map_one]; ring
      · simp only [Nat.cast_one, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self, gegenbauerPoly_one,
          gegenbauerPoly_zero, mul_one, map_add, map_mul, map_ofNat, map_one]; ring
    | k + 2 =>
      have hn2 : (Polynomial.C ((k : K) + 2) : K[X]) ≠ 0 := by
        rw [Ne, C_eq_zero]; exact_mod_cast Nat.succ_ne_zero (k + 1)
      have hrec0 := gegenbauerPoly_recurrence K lam k
      have hrec1 := gegenbauerPoly_recurrence K (lam + 1) k
      rw [smul_eq_C_mul] at hrec0 hrec1
      have hA1 := (ih (k + 1) (by omega)).1
      have hB0 := (ih k (by omega)).2
      have hcore : Polynomial.C ((k : K) + 2) * gegenbauerPoly K lam (k + 2) =
          Polynomial.C (2 * lam) * (X * gegenbauerPoly K (lam + 1) (k + 1) -
            gegenbauerPoly K (lam + 1) k) := by
        have hstep : Polynomial.C (2 * ((k : K) + 1 + lam)) * X * gegenbauerPoly K lam (k + 1) =
            Polynomial.C 2 * X *
              (Polynomial.C (((k + 1 : ℕ) : K) + lam) * gegenbauerPoly K lam (k + 1)) := by
          simp only [Nat.cast_add, Nat.cast_one, map_mul, map_add, map_ofNat, map_one]; ring
        rw [hrec0, hstep, hA1, hB0]
        rcases k with _ | k'
        · simp only [Nat.zero_add, show (1 : ℕ) < 2 by omega, ↓reduceIte, sub_zero,
            gegenbauerPoly_zero, map_mul, map_ofNat]; ring
        · simp only [show ¬(k' + 1 + 1 < 2) by omega, ↓reduceIte,
            show k' + 1 + 1 - 2 = k' by omega, Nat.succ_ne_zero,
            show k' + 1 - 1 = k' by omega, map_mul, map_ofNat]; ring
      constructor
      · simp only [show ¬(k + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel,
          show ((k + 2 : ℕ) : K) + lam = (k : K) + 2 + lam by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : Polynomial.C ((k : K) + 2) * (gegenbauerPoly K (lam + 1) (k + 2) -
            gegenbauerPoly K (lam + 1) k) =
            Polynomial.C (2 * ((k : K) + 2 + lam)) * (X * gegenbauerPoly K (lam + 1) (k + 1) -
              gegenbauerPoly K (lam + 1) k) := by
          rw [mul_sub, hrec1]; simp only [map_mul, map_add, map_ofNat, map_one]; ring
        simp only [map_mul, map_add, map_ofNat] at hcore hdiff ⊢
        linear_combination (Polynomial.C (k : K) + 2 + Polynomial.C lam) * hcore -
          Polynomial.C lam * hdiff
      · simp only [Nat.succ_ne_zero, ↓reduceIte, show k + 2 - 1 = k + 1 by omega,
          show ((k + 2 : ℕ) : K) + 2 * lam = (k : K) + 2 + 2 * lam by push_cast; ring]
        apply mul_left_cancel₀ hn2
        have hdiff : Polynomial.C ((k : K) + 2) * (gegenbauerPoly K (lam + 1) (k + 2) -
            X * gegenbauerPoly K (lam + 1) (k + 1)) =
            Polynomial.C ((k : K) + 2 + 2 * lam) * (X * gegenbauerPoly K (lam + 1) (k + 1) -
              gegenbauerPoly K (lam + 1) k) := by
          rw [mul_sub, hrec1]; simp only [map_mul, map_add, map_ofNat, map_one]; ring
        linear_combination Polynomial.C ((k : K) + 2 + 2 * lam) * hcore -
          Polynomial.C (2 * lam) * hdiff

/-- Chebyshev-to-`C^{(1)}` conversion matrix `S_0` (`eq:conversion-matrix-chebyshev`). -/
noncomputable def convMatrixS0 (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then if i.1 = 0 then 1 else 1 / 2
    else if j.1 = i.1 + 2 then -(1 / 2)
    else 0

/-- Ultraspherical conversion matrix `S_λ` from `C^{(λ)}` to `C^{(λ + 1)}`
(`eq:conversion-matrix-ultrasphericals`). -/
noncomputable def convMatrixS (lam : ℝ) (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 then lam / (lam + i.1)
    else if j.1 = i.1 + 2 then -(lam / (lam + i.1 + 2))
    else 0

/-- Step conversion matrix (`S_0` at `m = 0`, `S_m` at `m ≥ 1`). -/
noncomputable def convStepMatrix (m n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  if m = 0 then convMatrixS0 n else convMatrixS (m : ℝ) n

@[simp]
theorem convStepMatrix_zero (n : ℕ) : convStepMatrix 0 n = convMatrixS0 n := by
  simp [convStepMatrix]

theorem convStepMatrix_of_ne_zero {m : ℕ} (hm : m ≠ 0) (n : ℕ) :
    convStepMatrix m n = convMatrixS (m : ℝ) n := by
  simp [convStepMatrix, hm]

/-- Upper-bidiagonal sparsity of `convStepMatrix m n`: nonzero entries occur only at `j = i` or
`j = i + 2`. -/
theorem convStepMatrix_eq_zero_of_ne (m n : ℕ) {i j : Fin n}
    (h1 : j.1 ≠ i.1) (h2 : j.1 ≠ i.1 + 2) :
    convStepMatrix m n i j = 0 := by
  by_cases hm : m = 0
  · simp [convStepMatrix, hm, convMatrixS0, Ne.symm h1, h2]
  · simp [convStepMatrix, hm, convMatrixS, Ne.symm h1, h2]

/-- Exact basis-conversion action of `S_0`: `T_j = ∑ i, S_0[i, j] • C_i^{(1)}`. -/
theorem T_eq_sum_convMatrixS0 (n : ℕ) (j : Fin n) :
    Chebyshev.T ℝ j.1 = ∑ i : Fin n, convMatrixS0 n i j • gegenbauerPoly ℝ 1 i.1 := by
  by_cases hj0 : j.1 = 0
  · rw [Fintype.sum_eq_single j fun i hi ↦ by
      have hne1 : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
      have hne2 : j.1 ≠ i.1 + 2 := by omega
      simp [convMatrixS0, hne1, hne2]]
    simp [convMatrixS0, hj0]
  · by_cases hj1 : j.1 = 1
    · rw [Fintype.sum_eq_single j fun i hi ↦ by
        have hne1 : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
        have hne2 : j.1 ≠ i.1 + 2 := by omega
        simp [convMatrixS0, hne1, hne2]]
      simp only [convMatrixS0, Matrix.of_apply, ↓reduceIte, hj1, one_ne_zero, gegenbauerPoly_one,
        mul_one, smul_eq_C_mul]
      rw [show Chebyshev.T ℝ (1 : ℕ) = Chebyshev.T ℝ (1 : ℤ) by norm_cast, Chebyshev.T_one,
        ← mul_assoc, ← C_mul]
      norm_num
    · have hj2 : 2 ≤ j.1 := by omega
      let i₂ : Fin n := ⟨j.1 - 2, by omega⟩
      have hsub := two_mul_T_eq_gegenbauer_one_sub (K := ℝ) hj2
      have hT : Chebyshev.T ℝ j.1 = (1 / 2 : ℝ) • gegenbauerPoly ℝ 1 j.1 -
          (1 / 2 : ℝ) • gegenbauerPoly ℝ 1 i₂.1 := by
        have h := congrArg ((1 / 2 : ℝ) • ·) hsub
        rw [smul_eq_C_mul, ← mul_assoc, ← C_ofNat, ← C_mul] at h
        simpa [i₂, smul_sub] using h
      have hsum : ∑ i : Fin n, convMatrixS0 n i j • gegenbauerPoly ℝ 1 i.1 =
          convMatrixS0 n j j • gegenbauerPoly ℝ 1 j.1 +
            convMatrixS0 n i₂ j • gegenbauerPoly ℝ 1 i₂.1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
            ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [i₂] at this; omega, Finset.mem_univ i₂⟩)]
        have hrest : ∑ i ∈ (Finset.univ.erase j).erase i₂,
            convMatrixS0 n i j • gegenbauerPoly ℝ 1 i.1 = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hi1 : i ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
          have hi2 : i ≠ i₂ := Finset.ne_of_mem_erase hi
          have hne1 : i.1 ≠ j.1 := fun h ↦ hi1 (Fin.ext h)
          have hne2 : j.1 ≠ i.1 + 2 := fun h ↦ hi2 (Fin.ext (by dsimp [i₂]; omega))
          simp [convMatrixS0, hne1, hne2]
        rw [hrest, add_zero]
      have hd1 : convMatrixS0 n j j = 1 / 2 := by simp [convMatrixS0, hj0]
      have hd2 : convMatrixS0 n i₂ j = -(1 / 2) := by
        have heq : j.1 = i₂.1 + 2 := by dsimp [i₂]; omega
        simp [convMatrixS0, heq]
      rw [hT, hsum, hd1, hd2, sub_eq_add_neg, neg_smul]

/-- Exact basis-conversion action of `S_λ` (`0 < lam`):
`C_j^(λ) = ∑ i, S_λ[i, j] • C_i^{(λ + 1)}`. -/
theorem gegenbauerPoly_eq_sum_convMatrixS {lam : ℝ} (hlam : 0 < lam) (n : ℕ) (j : Fin n) :
    gegenbauerPoly ℝ lam j.1 =
      ∑ i : Fin n, convMatrixS lam n i j • gegenbauerPoly ℝ (lam + 1) i.1 := by
  have hsh := (gegenbauer_shift_poly lam j.1).1
  have hpos : (j.1 : ℝ) + lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) j.1]
  by_cases hj2 : j.1 < 2
  · simp only [hj2, ↓reduceIte, sub_zero] at hsh
    have hC : gegenbauerPoly ℝ lam j.1 =
        (lam / (lam + j.1)) • gegenbauerPoly ℝ (lam + 1) j.1 := by
      have h := congrArg (C ((j.1 : ℝ) + lam)⁻¹ * ·) hsh
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hpos, C_1, one_mul, ← mul_assoc, ← C_mul] at h
      simpa [smul_eq_C_mul, div_eq_inv_mul, add_comm] using h
    rw [hC, Fintype.sum_eq_single j fun i hi ↦ by
      have hne1 : i.1 ≠ j.1 := fun h ↦ hi (Fin.ext h)
      have hne2 : j.1 ≠ i.1 + 2 := by omega
      simp [convMatrixS, hne1, hne2]]
    simp [convMatrixS]
  · simp only [hj2, ↓reduceIte] at hsh
    let i₂ : Fin n := ⟨j.1 - 2, by omega⟩
    have hC : gegenbauerPoly ℝ lam j.1 =
        (lam / (lam + j.1)) • gegenbauerPoly ℝ (lam + 1) j.1 +
          (-(lam / (lam + i₂.1 + 2))) • gegenbauerPoly ℝ (lam + 1) i₂.1 := by
      have h := congrArg (C ((j.1 : ℝ) + lam)⁻¹ * ·) hsh
      rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hpos, C_1, one_mul, ← mul_assoc, ← C_mul] at h
      have hcast2 : ((j.1 - 2 : ℕ) : ℝ) + 2 = (j.1 : ℝ) := by
        exact_mod_cast (show j.1 - 2 + 2 = j.1 by omega)
      dsimp [i₂]
      rw [h, smul_eq_C_mul, smul_eq_C_mul, mul_sub,
        show lam + ((j.1 - 2 : ℕ) : ℝ) + 2 = (j.1 : ℝ) + lam by linarith,
        C_neg, neg_mul, sub_eq_add_neg]
      simp only [div_eq_inv_mul, add_comm]
    have hsum : ∑ i : Fin n, convMatrixS lam n i j • gegenbauerPoly ℝ (lam + 1) i.1 =
        convMatrixS lam n j j • gegenbauerPoly ℝ (lam + 1) j.1 +
          convMatrixS lam n i₂ j • gegenbauerPoly ℝ (lam + 1) i₂.1 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr
          ⟨fun h ↦ by have := congrArg Fin.val h; dsimp [i₂] at this; omega, Finset.mem_univ i₂⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase j).erase i₂,
          convMatrixS lam n i j • gegenbauerPoly ℝ (lam + 1) i.1 = 0 := by
        refine Finset.sum_eq_zero fun i hi ↦ ?_
        have hi1 : i ≠ j := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)
        have hi2 : i ≠ i₂ := Finset.ne_of_mem_erase hi
        have hne1 : i.1 ≠ j.1 := fun h ↦ hi1 (Fin.ext h)
        have hne2 : j.1 ≠ i.1 + 2 := fun h ↦ hi2 (Fin.ext (by dsimp [i₂]; omega))
        simp [convMatrixS, hne1, hne2]
      rw [hrest, add_zero]
    have hd1 : convMatrixS lam n j j = lam / (lam + j.1) := by simp [convMatrixS]
    have hd2 : convMatrixS lam n i₂ j = -(lam / (lam + i₂.1 + 2)) := by
      have heq : j.1 = i₂.1 + 2 := by dsimp [i₂]; omega
      simp [convMatrixS, heq]
    rw [hC, hsum, hd1, hd2]

/-- Chained ultraspherical conversion matrix `S_{r + steps - 1} * … * S_r` converting order-`r`
(`0` denotes Chebyshev `T`) to order-`(r + steps)` ultraspherical coefficients. -/
noncomputable def convChain (r steps n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  match steps with
  | 0 => 1
  | s + 1 => convStepMatrix (r + s) n * convChain r s n

@[simp]
theorem convChain_zero (r n : ℕ) : convChain r 0 n = 1 := rfl

theorem convChain_succ (r s n : ℕ) :
    convChain r (s + 1) n = convStepMatrix (r + s) n * convChain r s n := rfl

/-- Sparsity of `convChain r steps n`: nonzero entries satisfy `i ≤ j` and `j ≤ i + 2 * steps`. -/
theorem convChain_eq_zero_of_not_band (r steps n : ℕ) {i j : Fin n}
    (h : ¬ (i.1 ≤ j.1 ∧ j.1 ≤ i.1 + 2 * steps)) :
    convChain r steps n i j = 0 := by
  induction steps generalizing i j with
  | zero =>
    have hne : i ≠ j := fun heq ↦ h (by subst heq; omega)
    simp [convChain, hne]
  | succ s ih =>
    rw [convChain, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : k.1 ≤ j.1 ∧ j.1 ≤ k.1 + 2 * s
    · have hbad : k.1 ≠ i.1 ∧ k.1 ≠ i.1 + 2 := by omega
      rw [convStepMatrix_eq_zero_of_ne (r + s) n hbad.1 hbad.2, zero_mul]
    · rw [ih hk, mul_zero]

end UltrasphericalCalculus

end Papers.arxiv_2105_07963
