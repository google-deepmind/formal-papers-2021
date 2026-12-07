module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rami Mochaourab, Sugandh Sinha, Stanley
   Greenstein, Panagiotis Papapetrou, "Robust Explanations for Private Support Vector Machines",
   arXiv:2102.03785 (v2), https://arxiv.org/abs/2102.03785. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_03785.Counterfactual
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Counterexamples Documenting Source Discrepancies (`arXiv:2102.03785v2`)

This module provides public, zero-`sorry`, standard-Lean-axioms counterexample theorems backing
each entry in `README.md#formalization-notes` for Rami Mochaourab, Sugandh Sinha, Stanley
Greenstein, and Panagiotis Papapetrou, *"Robust Explanations for Private Support Vector Machines"*
(`arXiv:2102.03785v2`):

1. **Erratum 1 — Eq. (9) vs. Eq. (13) in dimension $F \ge 2$ (`paper.tex:240-244`)**:
   - The paper models $\boldsymbol{\xi} = \tilde{\boldsymbol{w}} - \boldsymbol{\mu}$ with
     coordinatewise i.i.d. Laplace noise $\mu_i \sim \mathrm{Lap}(0, \lambda)$ (Eq. (9)) and
     asserts in Eq. (13) that $\boldsymbol{\xi} \sim \mathrm{mvLap}(\tilde{\boldsymbol{w}},
     2\lambda^2 \boldsymbol{I})$, which is elliptically symmetric.
   - While Eq. (9) and Eq. (13) coincide in dimension $F = 1$
     (`mvLaplaceIsoMeasure_eq_laplaceEuclideanMeasure_fin_one`), for $F = 2$ and every
     $\lambda > 0$ the i.i.d. coordinate Laplace law `InformationTheory.laplaceEuclideanMeasure`
     is **not** elliptically symmetric
     (`not_isEllipticallySymmetric_laplaceEuclideanMeasure_fin_two`) and therefore differs from
     `mvLaplaceIsoMeasure` (`laplaceEuclideanMeasure_ne_mvLaplaceIsoMeasure_fin_two`).
2. **Erratum 2 — Spurious $\sqrt{2}$ factor in Proposition 1 (`paper.tex:250-264`, Eq. (16b))**:
   - Under $\boldsymbol{\xi} \sim \mathrm{mvLap}(\tilde{\boldsymbol{w}}, 2\lambda^2 \boldsymbol{I})$
     (exact covariance $2\lambda^2\boldsymbol{I}$, `covMatrix_mvLaplaceIsoMeasure`), every 1D
     projection $\langle \boldsymbol{v}, \boldsymbol{\xi} \rangle$ has law
     $\mathrm{Lap}(\langle \boldsymbol{v}, \tilde{\boldsymbol{w}} \rangle,
     \lambda \|\boldsymbol{v}\|)$, so the exact deterministic equivalent of Eq. (15b) is
     $y'\phi(\boldsymbol{x})^\top\tilde{\boldsymbol{w}} - \lambda\ln(2(1-p))\|\phi(\boldsymbol{x})\|
     \le 0$ (`isRobustProbFeasible_iff_robustConstraintFun_nonpos`).
   - `counterexample_prop1_literal_constraint_fin_one` exhibits an explicit 1D instance
     ($L = F = 1$, $\phi = \mathrm{id}$, $\tilde{w} = 4/5$, $\lambda = 1$, $p = 3/4$, $y' = 1$,
     $x = -1$) — where Eq. (9) and Eq. (13) coincide identically — satisfying the chance
     constraint (15b) yet violating the literal Eq. (16b) inequality with $\lambda\sqrt{2}$.
   - `counterexample_prop1_literal_optimization_fin_two` exhibits an explicit 2D linear SVM
     instance ($L = F = 2$, $\phi = \mathrm{id}$, Euclidean distance
     $d(\boldsymbol{x}, \boldsymbol{x}') = \|\boldsymbol{x} - \boldsymbol{x}'\|$,
     $\tilde{\boldsymbol{w}} = (9/10, 0)$, $\boldsymbol{x}' = (1/10, 1)$, $y' = 1 =
     h(\boldsymbol{x}', \tilde{\boldsymbol{w}})$, $\lambda = 1$, $p = 3/4$) in which
     $\boldsymbol{x}^* = \boldsymbol{0}$ is the unique optimal solution of the literal Eq. (16)
     minimization problem, yet fails to be optimal for the chance-constrained problem Eq. (15).

## Main declarations

- `Papers.«arxiv-2102.03785».not_isEllipticallySymmetric_laplaceEuclideanMeasure_fin_two`
- `Papers.«arxiv-2102.03785».laplaceEuclideanMeasure_ne_mvLaplaceIsoMeasure_fin_two`
- `Papers.«arxiv-2102.03785».counterexample_prop1_literal_constraint_fin_one`
- `Papers.«arxiv-2102.03785».counterexample_prop1_literal_optimization_fin_two`

## Source correspondence

- Eq. (9) vs. `\label{eq:xi}` Eq. (13) (`paper.tex:240-244`):
  `not_isEllipticallySymmetric_laplaceEuclideanMeasure_fin_two`,
  `laplaceEuclideanMeasure_ne_mvLaplaceIsoMeasure_fin_two`
- Proposition 1 `\label{prop:chanceConst}`, Eq. (15)–(16) (`paper.tex:250-264`):
  `counterexample_prop1_literal_constraint_fin_one`,
  `counterexample_prop1_literal_optimization_fin_two`
-/

public section

namespace Papers.arxiv_2102_03785

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal RealInnerProductSpace

/-! ### Erratum 1: Coordinatewise i.i.d. Laplace (Eq. (9)) vs. Multivariate Laplace (Eq. (13)) -/

/-- Norm of the characteristic function of a 1D Laplace distribution
`TauCeti.Probability.laplaceMeasure m b` with `b > 0`: `‖charFun‖ = 1 / (1 + b^2 * t^2)`. -/
private lemma norm_charFun_laplaceMeasure {m b : ℝ} (hb : 0 < b) (t : ℝ) :
    ‖charFun (TauCeti.Probability.laplaceMeasure m b) t‖ = 1 / (1 + b ^ 2 * t ^ 2) := by
  rw [TauCeti.Probability.charFun_laplaceMeasure hb m t, norm_div]
  have hnum : ‖Complex.exp (Complex.I * (m : ℂ) * (t : ℂ))‖ = 1 := by
    have hmul : Complex.I * (m : ℂ) * (t : ℂ) = ((m * t : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hmul, Complex.norm_exp_ofReal_mul_I]
  have hden_pos : 0 < 1 + b ^ 2 * t ^ 2 := by positivity
  have hden : ‖(1 : ℂ) + (b : ℂ) ^ 2 * (t : ℂ) ^ 2‖ = 1 + b ^ 2 * t ^ 2 := by
    have hcast : (1 : ℂ) + (b : ℂ) ^ 2 * (t : ℂ) ^ 2 = ((1 + b ^ 2 * t ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  rw [hnum, hden]

/-- Norm of the characteristic function of `InformationTheory.laplaceEuclideanMeasure wTilde lam`
on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma norm_charFun_laplaceEuclideanMeasure_fin_two
    (wTilde : EuclideanSpace ℝ (Fin 2)) {lam : ℝ} (hlam : 0 < lam)
    (t : EuclideanSpace ℝ (Fin 2)) :
    ‖charFun (InformationTheory.laplaceEuclideanMeasure wTilde lam) t‖ =
      1 / ((1 + lam ^ 2 * (t 0) ^ 2) * (1 + lam ^ 2 * (t 1) ^ 2)) := by
  have : ∀ i : Fin 2, IsProbabilityMeasure (TauCeti.Probability.laplaceMeasure (wTilde i) lam) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_laplaceMeasure hlam (wTilde i)
  rw [InformationTheory.laplaceEuclideanMeasure_def, InformationTheory.laplacePiMeasure_def,
    MeasureTheory.charFun_pi, Fin.prod_univ_two, norm_mul,
    norm_charFun_laplaceMeasure hlam (t 0), norm_charFun_laplaceMeasure hlam (t 1),
    one_div_mul_one_div]

/-- For a spherically symmetric measure `Q` on `EuclideanSpace ℝ (Fin F)`, `charFun Q` depends
only on the Euclidean norm: `‖u‖ = ‖v‖ → charFun Q u = charFun Q v`. -/
private lemma charFun_eq_of_norm_eq_of_isSphericallySymmetric {F : ℕ}
    {Q : Measure (EuclideanSpace ℝ (Fin F))}
    (hQ : ProbabilityTheory.IsSphericallySymmetric Q)
    {u v : EuclideanSpace ℝ (Fin F)} (huv : ‖u‖ = ‖v‖) :
    charFun Q u = charFun Q v := by
  obtain ⟨U, hUu⟩ := ProbabilityTheory.exists_linearIsometryEquiv_apply_eq_of_norm_eq huv
  have hmap : Q.map U.symm = Q := hQ.map_eq U.symm
  rw [← hUu]
  conv_lhs => rw [← hmap]
  rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply,
    integral_map U.symm.continuous.measurable.aemeasurable (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have hinner : ⟪U.symm z, u⟫ = ⟪z, U u⟫ := by
    simpa using (U.symm.inner_map_eq_flip z u)
  rw [hinner]

/-- Norm of the characteristic function of an elliptical transform `Q.map (ellipticalTransform m P)`
at `t` equals `‖charFun Q (P.transpose.toEuclideanLin t)‖`. -/
private lemma norm_charFun_map_ellipticalTransform {F : ℕ}
    (Q : Measure (EuclideanSpace ℝ (Fin F))) (m : EuclideanSpace ℝ (Fin F))
    (P : Matrix (Fin F) (Fin F) ℝ) (t : EuclideanSpace ℝ (Fin F)) :
    ‖charFun (Q.map (ProbabilityTheory.ellipticalTransform m P)) t‖ =
      ‖charFun Q (Matrix.toEuclideanLin P.transpose t)‖ := by
  have htrans : Q.map (ProbabilityTheory.ellipticalTransform m P) =
      (Q.map P.toEuclideanLin).map (· + m) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  rw [htrans, MeasureTheory.charFun_map_add_const, norm_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  congr 1
  rw [MeasureTheory.charFun_apply, MeasureTheory.charFun_apply,
    integral_map (by fun_prop) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  congr 1
  have hinner : ⟪P.toEuclideanLin z, t⟫ = ⟪z, P.transpose.toEuclideanLin t⟫ := by
    rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hinner]

/-- **Erratum 1 Counterexample (Eq. (9) is not elliptically symmetric in $F = 2$,
`paper.tex:240-244`)**: for any location $\tilde{\boldsymbol{w}} \in \mathbb{R}^2$ and positive
scale $\lambda > 0$, the coordinatewise i.i.d. Laplace distribution
`InformationTheory.laplaceEuclideanMeasure wTilde lam` (Eq. (9)) is **not** elliptically
symmetric.

Proof: if it equaled `Q.map (ellipticalTransform m P)` for a spherically symmetric probability
measure `Q`, then along the rays `s • e₀` and `s • (e₀ + e₁)` the characteristic function norms
`1 / (1 + λ² s²)` and `1 / (1 + λ² s²)²` would force `(1 + λ² s²)² = 1 + λ² c² s²` for a single
constant `c = ‖Pᵀ (e₀ + e₁)‖ / ‖Pᵀ e₀‖` and all `s > 0`, which is impossible (evaluating at
`s = 1/λ` yields `c² = 3`, while `s = 2/λ` yields `25 = 1 + 4c² = 13`). -/
theorem not_isEllipticallySymmetric_laplaceEuclideanMeasure_fin_two
    (wTilde : EuclideanSpace ℝ (Fin 2)) {lam : ℝ} (hlam : 0 < lam) :
    ¬ ProbabilityTheory.IsEllipticallySymmetric
        (InformationTheory.laplaceEuclideanMeasure wTilde lam) := by
  rintro ⟨m, P, Q, hQprob, hQsph, hEq⟩
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let d : EuclideanSpace ℝ (Fin 2) := e0 + e1
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanLin P.transpose
  have hchar_eq : ∀ t : EuclideanSpace ℝ (Fin 2),
      ‖charFun Q (L t)‖ =
        1 / ((1 + lam ^ 2 * (t 0) ^ 2) * (1 + lam ^ 2 * (t 1) ^ 2)) := fun t ↦ by
    rw [← norm_charFun_map_ellipticalTransform Q m P t, ← hEq,
      norm_charFun_laplaceEuclideanMeasure_fin_two wTilde hlam t]
  have hLe0_ne : ‖L e0‖ ≠ 0 := by
    intro h0
    have hL0 : L e0 = 0 := norm_eq_zero.mp h0
    have h1 := hchar_eq ((lam⁻¹) • e0)
    have hmap0 : L ((lam⁻¹) • e0) = 0 := by rw [map_smul, hL0, smul_zero]
    rw [hmap0, MeasureTheory.charFun_zero, probReal_univ,
      Complex.ofReal_one, norm_one] at h1
    have hcoord0 : (((lam⁻¹) • e0 : EuclideanSpace ℝ (Fin 2)) 0) = lam⁻¹ := by
      simp [e0]
    have hcoord1 : (((lam⁻¹) • e0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by
      simp [e0]
    rw [hcoord0, hcoord1] at h1
    have hsimp : lam ^ 2 * (lam⁻¹) ^ 2 = 1 := by field_simp [hlam.ne']
    rw [hsimp] at h1
    norm_num at h1
  have hLe0_pos : 0 < ‖L e0‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hLe0_ne)
  let c : ℝ := ‖L d‖ / ‖L e0‖
  have hc_nonneg : 0 ≤ c := div_nonneg (norm_nonneg _) hLe0_pos.le
  have hpoly : ∀ s : ℝ, 0 < s → (1 + lam ^ 2 * s ^ 2) ^ 2 = 1 + lam ^ 2 * (c * s) ^ 2 := by
    intro s hs
    have hnorm_eq : ‖L (s • d)‖ = ‖L ((c * s) • e0)‖ := by
      rw [map_smul, map_smul, norm_smul, norm_smul, Real.norm_of_nonneg hs.le,
        Real.norm_of_nonneg (mul_nonneg hc_nonneg hs.le)]
      dsimp only [c]
      field_simp [hLe0_ne]
    have hcf := congrArg (‖·‖) (charFun_eq_of_norm_eq_of_isSphericallySymmetric hQsph hnorm_eq)
    rw [hchar_eq (s • d), hchar_eq ((c * s) • e0)] at hcf
    have hd0 : ((s • d : EuclideanSpace ℝ (Fin 2)) 0) = s := by simp [d, e0, e1]
    have hd1 : ((s • d : EuclideanSpace ℝ (Fin 2)) 1) = s := by simp [d, e0, e1]
    have he00 : (((c * s) • e0 : EuclideanSpace ℝ (Fin 2)) 0) = c * s := by simp [e0]
    have he01 : (((c * s) • e0 : EuclideanSpace ℝ (Fin 2)) 1) = 0 := by simp [e0]
    rw [hd0, hd1, he00, he01] at hcf
    simp only [one_div] at hcf
    have hinv := inv_inj.mp hcf
    nlinarith
  have h1 := hpoly (lam⁻¹) (inv_pos.mpr hlam)
  have h2 := hpoly (2 * lam⁻¹) (mul_pos zero_lt_two (inv_pos.mpr hlam))
  have hcancel1 : lam ^ 2 * (lam⁻¹) ^ 2 = 1 := by field_simp [hlam.ne']
  have hcancel2 : lam ^ 2 * (c * lam⁻¹) ^ 2 = c ^ 2 := by field_simp [hlam.ne']
  have hcancel3 : lam ^ 2 * (2 * lam⁻¹) ^ 2 = 4 := by field_simp [hlam.ne']; ring
  have hcancel4 : lam ^ 2 * (c * (2 * lam⁻¹)) ^ 2 = 4 * c ^ 2 := by field_simp [hlam.ne']; ring
  rw [hcancel1, hcancel2] at h1
  rw [hcancel3, hcancel4] at h2
  linarith

/-- **Erratum 1 Corollary (Eq. (9) $\ne$ Eq. (13) in $F = 2$, `paper.tex:240-244`)**: for any
location $\tilde{\boldsymbol{w}} \in \mathbb{R}^2$ and positive noise scale $\lambda > 0$, the
coordinatewise i.i.d. Laplace law `InformationTheory.laplaceEuclideanMeasure wTilde lam` (Eq. (9))
and the isotropic multivariate Laplace law `mvLaplaceIsoMeasure wTilde lam` (Eq. (13)) are
distinct probability measures on `EuclideanSpace ℝ (Fin 2)`. -/
theorem laplaceEuclideanMeasure_ne_mvLaplaceIsoMeasure_fin_two
    (wTilde : EuclideanSpace ℝ (Fin 2)) {lam : ℝ} (hlam : 0 < lam) :
    InformationTheory.laplaceEuclideanMeasure wTilde lam ≠
      mvLaplaceIsoMeasure wTilde lam := by
  intro hEq
  exact not_isEllipticallySymmetric_laplaceEuclideanMeasure_fin_two wTilde hlam
    (hEq ▸ isEllipticallySymmetric_mvLaplaceIsoMeasure wTilde lam)

/-! ### Erratum 2: Spurious $\sqrt{2}$ Factor in Proposition 1 (Eq. (15) vs. Literal Eq. (16)) -/

/-- Auxiliary numerical bound $\frac{4}{5} < \sqrt{2} \ln 2$. -/
private lemma four_fifths_lt_sqrt_two_mul_log_two :
    (4 / 5 : ℝ) < Real.sqrt 2 * Real.log 2 := by
  have hlog : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsqrt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- Auxiliary numerical bound $\frac{9}{10} < \sqrt{2} \ln 2$. -/
private lemma nine_tenths_lt_sqrt_two_mul_log_two :
    (9 / 10 : ℝ) < Real.sqrt 2 * Real.log 2 := by
  have hlog : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hsqrt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

/-- **Erratum 2 Counterexample — Constraint Level (1D, `paper.tex:250-264`, Proposition 1)**:
in dimension $L = F = 1$ with linear feature map $\phi = \mathrm{id}$, $\tilde{w} = 4/5$,
$\lambda = 1$, confidence $p = 3/4 \in [1/2, 1)$, binary label $y' = 1$, and point $x = -1$:
1. Eq. (9) and Eq. (13) coincide identically (`mvLaplaceIsoMeasure wTilde 1 =
   InformationTheory.laplaceEuclideanMeasure wTilde 1`), so the counterexample holds under both
   noise models;
2. $x = -1$ satisfies the chance constraint $\Pr[y' f_\phi(x, \xi) \le 0] \ge 3/4$
   (`IsRobustProbFeasible`) and the sharp repaired constraint `robustConstraintFun ≤ 0`;
3. $x = -1$ **violates** the paper's literal Eq. (16b) inequality
   $y'\phi(x)^\top\tilde{w} - \lambda\sqrt{2}\ln(2(1-p))\|\phi(x)\| \le 0$
   (`0 < paperLiteralRobustConstraintFun`). -/
theorem counterexample_prop1_literal_constraint_fin_one :
    let wTilde : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (4 / 5)
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (-1)
    let lam : ℝ := 1
    let y' : ℝ := 1
    let p : ℝ := 3 / 4
    mvLaplaceIsoMeasure wTilde lam =
        InformationTheory.laplaceEuclideanMeasure wTilde lam ∧
      IsBinaryLabel y' ∧
      IsRobustProbFeasible id wTilde lam y' p x ∧
      0 < paperLiteralRobustConstraintFun id wTilde lam y' p x := by
  intro wTilde x lam y' p
  have heq : mvLaplaceIsoMeasure wTilde lam =
      InformationTheory.laplaceEuclideanMeasure wTilde lam :=
    mvLaplaceIsoMeasure_eq_laplaceEuclideanMeasure_fin_one wTilde (by norm_num)
  have hinner : ⟪x, wTilde⟫ = -(4 / 5 : ℝ) := by
    simp [x, wTilde, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  have hnorm : ‖x‖ = 1 := by
    simp [x, PiLp.norm_single]
  have hlog_eq : Real.log (2 * (1 - p)) = -Real.log 2 := by
    have h2p : (2 : ℝ) * (1 - p) = 2⁻¹ := by dsimp only [p]; norm_num
    rw [h2p, Real.log_inv]
  have hfeas : IsRobustProbFeasible id wTilde lam y' p x := by
    rw [isRobustProbFeasible_iff_robustConstraintFun_nonpos id wTilde isBinaryLabel_one
      (by norm_num) (by norm_num) (by norm_num) x,
      robustConstraintFun_apply, id_eq, hinner, hnorm, hlog_eq]
    dsimp only [y', lam]
    linarith [Real.log_two_lt_d9]
  have hlit_pos : 0 < paperLiteralRobustConstraintFun id wTilde lam y' p x := by
    rw [paperLiteralRobustConstraintFun_apply, id_eq, hinner, hnorm, hlog_eq]
    dsimp only [y', lam]
    linarith [four_fifths_lt_sqrt_two_mul_log_two]
  exact ⟨heq, isBinaryLabel_one, hfeas, hlit_pos⟩

/-- **Erratum 2 Counterexample — Optimization Problem Level (2D, `paper.tex:250-264`,
Proposition 1)**: in dimension $L = F = 2$ with linear SVM $\phi = \mathrm{id}$, convex Euclidean
distance $d(\boldsymbol{x}, \boldsymbol{x}') = \|\boldsymbol{x} - \boldsymbol{x}'\|$, perturbed
weights $\tilde{\boldsymbol{w}} = (9/10, 0)$, instance $\boldsymbol{x}' = (1/10, 1)$ with
$y' = h(\boldsymbol{x}', \tilde{\boldsymbol{w}}) = 1$, noise scale $\lambda = 1$, and confidence
$p = 3/4 \in [1/2, 1)$:
1. Every point satisfying the paper's literal Eq. (16b) inequality is $\boldsymbol{0}$, so
   $\boldsymbol{x}^* = \boldsymbol{0}$ is the unique optimal solution of literal Eq. (16);
2. Yet $\boldsymbol{x}_1 = (-1/4, 1/8)$ satisfies the chance constraint Eq. (15b) and is strictly
   closer to $\boldsymbol{x}'$ than $\boldsymbol{0}$ is ($\|\boldsymbol{x}_1 - \boldsymbol{x}'\| <
   \|\boldsymbol{0} - \boldsymbol{x}'\|$), so $\boldsymbol{0}$ is **not** an optimal solution of
   Eq. (15) (`¬ IsRobustCounterfactualExplanation`).

This proves that the literal optimization equivalence stated in Proposition 1 (`paper.tex:250-264`)
fails under all standing paper hypotheses, and is repaired by removing the spurious $\sqrt{2}$
factor (`isRobustCounterfactualExplanation_iff`). -/
theorem counterexample_prop1_literal_optimization_fin_two :
    let d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun a b ↦ ‖a - b‖
    let wTilde : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (9 / 10)
    let x' : EuclideanSpace ℝ (Fin 2) :=
      (1 / 10 : ℝ) • EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
    let lam : ℝ := 1
    let y' : ℝ := 1
    let p : ℝ := 3 / 4
    IsBinaryLabel y' ∧
      svmClassify id x' wTilde = y' ∧
      (∀ x : EuclideanSpace ℝ (Fin 2),
        paperLiteralRobustConstraintFun id wTilde lam y' p x ≤ 0 ↔ x = 0) ∧
      (paperLiteralRobustConstraintFun id wTilde lam y' p 0 ≤ 0 ∧
        ∀ x : EuclideanSpace ℝ (Fin 2),
          paperLiteralRobustConstraintFun id wTilde lam y' p x ≤ 0 → d 0 x' ≤ d x x') ∧
      ¬ IsRobustCounterfactualExplanation d id wTilde lam x' y' p 0 := by
  intro d wTilde x' lam y' p
  have hlog_eq : Real.log (2 * (1 - p)) = -Real.log 2 := by
    have h2p : (2 : ℝ) * (1 - p) = 2⁻¹ := by dsimp only [p]; norm_num
    rw [h2p, Real.log_inv]
  have hw_norm : ‖wTilde‖ = 9 / 10 := by
    simp [wTilde, PiLp.norm_single]
  have hx'_class : svmClassify id x' wTilde = y' := by
    dsimp only [y']
    rw [svmClassify_eq_one_iff, svmScore_apply, id_eq]
    have hinner : ⟪x', wTilde⟫ = 9 / 100 := by
      simp [x', wTilde, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      norm_num
    rw [hinner]
    norm_num
  have hlit_iff : ∀ x : EuclideanSpace ℝ (Fin 2),
      paperLiteralRobustConstraintFun id wTilde lam y' p x ≤ 0 ↔ x = 0 := by
    intro x
    constructor
    · intro hx
      rw [paperLiteralRobustConstraintFun_apply, id_eq, hlog_eq] at hx
      dsimp only [y', lam] at hx
      have hcs : -(‖x‖ * ‖wTilde‖) ≤ ⟪x, wTilde⟫ := by
        have habs := abs_real_inner_le_norm x wTilde
        linarith [(abs_le.mp habs).1]
      rw [hw_norm] at hcs
      have hgap : (0 : ℝ) < Real.sqrt 2 * Real.log 2 - 9 / 10 := by
        linarith [nine_tenths_lt_sqrt_two_mul_log_two]
      have hnorm0 : ‖x‖ ≤ 0 := by nlinarith
      exact norm_eq_zero.mp (le_antisymm hnorm0 (norm_nonneg x))
    · rintro rfl
      simp [paperLiteralRobustConstraintFun_apply]
  have hlit_opt : paperLiteralRobustConstraintFun id wTilde lam y' p 0 ≤ 0 ∧
      ∀ x : EuclideanSpace ℝ (Fin 2),
        paperLiteralRobustConstraintFun id wTilde lam y' p x ≤ 0 → d 0 x' ≤ d x x' := by
    refine ⟨(hlit_iff 0).mpr rfl, fun x hx ↦ ?_⟩
    rw [(hlit_iff x).mp hx]
  have hnot_opt : ¬ IsRobustCounterfactualExplanation d id wTilde lam x' y' p 0 := by
    intro hopt
    let x1 : EuclideanSpace ℝ (Fin 2) :=
      (-1 / 4 : ℝ) • EuclideanSpace.single 0 1 + (1 / 8 : ℝ) • EuclideanSpace.single 1 1
    have hx1_inner : ⟪x1, wTilde⟫ = -9 / 40 := by
      simp [x1, wTilde, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      norm_num
    have hx1_norm_sq : ‖x1‖ ^ 2 = 5 / 64 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x1]
      norm_num
    have hx1_norm_lt : ‖x1‖ < 3 / 10 := by
      have hsq : ‖x1‖ ^ 2 < (3 / 10 : ℝ) ^ 2 := by rw [hx1_norm_sq]; norm_num
      nlinarith [norm_nonneg x1]
    have hx1_feas : IsRobustProbFeasible id wTilde lam y' p x1 := by
      rw [isRobustProbFeasible_iff_robustConstraintFun_nonpos id wTilde isBinaryLabel_one
        (by norm_num) (by norm_num) (by norm_num) x1,
        robustConstraintFun_apply, id_eq, hx1_inner, hlog_eq]
      dsimp only [y', lam]
      have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog_lt : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
      nlinarith [norm_nonneg x1]
    have hle : d 0 x' ≤ d x1 x' :=
      ((isRobustCounterfactualExplanation_def ..).mp hopt).2 x1 hx1_feas
    have hd0_sq : (d 0 x') ^ 2 = 101 / 100 := by
      dsimp only [d]
      rw [zero_sub, norm_neg, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x']
      norm_num
    have hd1_sq : (d x1 x') ^ 2 = 2842 / 3200 := by
      dsimp only [d]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [x1, x']
      norm_num
    have hsq_le : (d 0 x') ^ 2 ≤ (d x1 x') ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    linarith
  exact ⟨isBinaryLabel_one, hx'_class, hlit_iff, hlit_opt, hnot_opt⟩

end Papers.arxiv_2102_03785
