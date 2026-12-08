module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Agranovsky, "Domains with
   radical-polynomial X-ray transform", arXiv:2102.12275 (v1), https://arxiv.org/abs/2102.12275.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_12275.Defs
public import Papers.arxiv_2102_12275.AnalyticContinuation
public import Papers.arxiv_2102_12275.DegreeUpperBound
public import Papers.arxiv_2102_12275.Prerequisites.Analysis.RadonTransform.RadicalPolynomial
public import PaperLib.Geometry.Convex.EllipsoidSections
public import PaperLib.Geometry.Euclidean.SmoothBoundary
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic

/-!
# Counterexample Witnesses for Source Discrepancies in `arXiv:2102.12275v1`

This module constructs self-contained, genuine-carrier counterexamples (under standard Lean
axioms) refuting the five mathematical misstatements identified in Mark Agranovsky's paper
*"Domains with radical-polynomial X-ray transform"* (`arXiv:2102.12275v1`):

1. `erratum_ellipsoid_sectional_degree_two` & `erratum_ellipsoid_sectional_degree_three`:
   Section 1 (`CHORDS-proc1.tex:138`) states that an ellipsoid in $\mathbb{R}^n$ has sectional
   volume a polynomial of degree $(n-1)/2$ (odd $n$) or square root of a polynomial of degree
   $n-1$ (even $n$). For the closed unit ball in $\mathbb{R}^2$ and $\mathbb{R}^3$, the actual
   polynomial degrees are $2(n-1) = 2 \neq 1$ and $n-1 = 2 \neq 1$, respectively.
2. `erratum_theorem_main2_missing_constant_term`:
   Theorem `\label{T:Main2}` (`CHORDS-proc1.tex:180`) writes
   $P_{L,\xi}(t) = \sum_{j=1}^N a_j t^j$, omitting the $j = 0$ constant term; on the closed unit
   disk with a line meeting the interior at $t = 0$, the chord length at $t = 0$ is $2 > 0$,
   contradicting $P(0) = 0$.
3. `erratum_lemma_growth_unbounded_at_zero`:
   Lemma `\label{L:growth}` (`CHORDS-proc1.tex:396-399`) asserts global boundedness of
   $F^a(t)/t$ on $U$ without excluding $0 \in \overline{U}$; on the closed unit disk with
   $Q(x_0, x_1) = x_0^2 + x_1^2 - 1$, $\xi_0 = e_1$, and $t_0 = 0$, all hypotheses of
   `\label{L:path}` and `\label{L:growth}` hold on
   $U = \{t \in \mathbb{C} \mid |\mathrm{Re}\,t| < 1\}$, yet
   $F^a(t)_0 / t = -(1 - t^2)^{1/2}/t$ is unbounded on $U \setminus \{0\}$.
4. `erratum_moment_factor_missing_square`:
   Section 7 (`CHORDS-proc1.tex:523-525`) writes $G(\xi) = d(\xi)\, C(\xi)$ after the
   substitution $s = C(\xi)\, v$, omitting the Jacobian factor $C(\xi)$; on the closed disk of
   radius $2$, $d(\xi) = 2$ and $C(\xi) = 2$, so the true moment factor is
   $d C^2 = 8 \neq 4 = d C$.
5. `erratum_remark_k_sections_nonconvex_torus`:
   Remark 1.2 (`\label{R:R}`, `CHORDS-proc1.tex:139-142`) asserts without assuming convexity that
   the $k$-section version of Conjecture 1.1 immediately follows by applying Conjecture 1.1 to
   $(k + 1)$-dimensional affine hyperplane intersections; a smooth compact connected solid torus
   in $\mathbb{R}^3$ satisfies all geometric hypotheses of Conjecture 1.1 yet admits 2D sections
   through interior points that are disconnected or fail $C^\infty$ boundary regularity.
-/

public section

namespace Papers.arxiv_2102_12275

open InnerProductSpace MeasureTheory Set
open scoped InnerProductSpace Polynomial RealInnerProductSpace

/-! ### 1. Erratum 1: Ellipsoid sectional-volume polynomial degrees (`CHORDS-proc1.tex:138`) -/

section ErratumEllipsoidDegree

/-- **Erratum 1a (`CHORDS-proc1.tex:138`, Sec. 1)**: On the closed unit disk in $\mathbb{R}^2$
(an ellipsoid with radical-polynomial Radon transform of order $2$), the unique polynomial $P$
matching $A_K(\xi, t)^2$ on $|t| \le 1$ has `P.natDegree = 2 ≠ 2 - 1`, refuting the paper's
claimed degree $n - 1 = 1$ for even $n = 2$. -/
theorem erratum_ellipsoid_sectional_degree_two :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let ξ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ‖ξ‖ = 1 ∧ Convex.IsEllipsoid K ∧
      MeasureTheory.HasRadicalPolynomialRadonTransform K 2 ∧
      (∃! P : ℝ[X],
        ∀ t : ℝ, |t| ≤ 1 → MeasureTheory.sectionalVolume K ξ t ^ 2 = P.eval t) ∧
      (∀ P : ℝ[X],
        (∀ t : ℝ, |t| ≤ 1 → MeasureTheory.sectionalVolume K ξ t ^ 2 = P.eval t) →
          P.natDegree = 2 ∧ P.natDegree ≠ 2 - 1) := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let ξ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hξ : ‖ξ‖ = 1 := by simp [ξ]
  obtain ⟨_, ⟨P₀, hdeg₀, hne₀, hIcc₀, _⟩, hRad⟩ :=
    MeasureTheory.sectionalVolume_closedBall_fin_two_witness hξ
  have huniq : ∀ P : ℝ[X],
      (∀ t : ℝ, |t| ≤ 1 → MeasureTheory.sectionalVolume K ξ t ^ 2 = P.eval t) → P = P₀ := by
    intro P hP
    refine Polynomial.eq_of_infinite_eval_eq P P₀ ?_
    refine (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun t ht ↦ ?_
    have hle : |t| ≤ 1 := (abs_lt.mpr ht).le
    exact (hP t hle).symm.trans (hIcc₀ t hle)
  refine ⟨hξ, Convex.isEllipsoid_closedBall_one, hRad, ⟨P₀, hIcc₀, huniq⟩, fun P hP ↦ ?_⟩
  have heq : P = P₀ := huniq P hP
  subst heq
  exact ⟨hdeg₀, hne₀⟩

/-- **Erratum 1b (`CHORDS-proc1.tex:138`, Sec. 1)**: On the closed unit ball in $\mathbb{R}^3$
(a polynomially integrable ellipsoid), the unique polynomial $P$ matching $A_K(\xi, t)$ on
$\{t \mid A_K(\xi, t) \neq 0\}$ has `P.natDegree = 2 ≠ (3 - 1) / 2`, refuting the paper's claimed
degree $(n - 1) / 2 = 1$ for odd $n = 3$. -/
theorem erratum_ellipsoid_sectional_degree_three :
    let K : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
    let ξ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    ‖ξ‖ = 1 ∧ Convex.IsEllipsoid K ∧
      MeasureTheory.IsPolynomiallyIntegrable K ∧
      (∃! P : ℝ[X],
        ∀ t : ℝ, MeasureTheory.sectionalVolume K ξ t ≠ 0 →
          MeasureTheory.sectionalVolume K ξ t = P.eval t) ∧
      (∀ P : ℝ[X],
        (∀ t : ℝ, MeasureTheory.sectionalVolume K ξ t ≠ 0 →
          MeasureTheory.sectionalVolume K ξ t = P.eval t) →
          P.natDegree = 2 ∧ P.natDegree ≠ (3 - 1) / 2) := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := Metric.closedBall 0 1
  let ξ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  have hξ : ‖ξ‖ = 1 := by simp [ξ]
  obtain ⟨hval, ⟨P₀, hdeg₀, hne₀, _, hnz₀⟩, hPI⟩ :=
    MeasureTheory.sectionalVolume_closedBall_fin_three_witness hξ
  have huniq : ∀ P : ℝ[X],
      (∀ t : ℝ, MeasureTheory.sectionalVolume K ξ t ≠ 0 →
        MeasureTheory.sectionalVolume K ξ t = P.eval t) → P = P₀ := by
    intro P hP
    refine Polynomial.eq_of_infinite_eval_eq P P₀ ?_
    refine (Set.Ioo_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun t ht ↦ ?_
    have hle : |t| ≤ 1 := (abs_lt.mpr ht).le
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hsec : MeasureTheory.sectionalVolume K ξ t = Real.pi * (1 - t ^ 2) := hval t hle
    have hne : MeasureTheory.sectionalVolume K ξ t ≠ 0 := by
      rw [hsec]
      exact mul_ne_zero Real.pi_pos.ne' hpos.ne'
    exact (hP t hne).symm.trans (hnz₀ t hne)
  refine ⟨hξ, Convex.isEllipsoid_closedBall_one, hPI, ⟨P₀, hnz₀, huniq⟩, fun P hP ↦ ?_⟩
  have heq : P = P₀ := huniq P hP
  subst heq
  exact ⟨hdeg₀, hne₀⟩

end ErratumEllipsoidDegree

/-! ### 2. Erratum 2: Missing `j = 0` term in `\label{T:Main2}` (`CHORDS-proc1.tex:180`) -/

section ErratumMain2ConstantTerm

/-- **Erratum 2 (`CHORDS-proc1.tex:180`, `\label{T:Main2}`)**: On the closed unit disk in
$\mathbb{R}^2$ (which satisfies all hypotheses of Theorem `\label{T:Main2}` with $m = 2$), taking
the interior line through $p_0 = 0$ in direction $v = e_0$ and normal shift $\xi = e_1$, no
polynomial $P$ with zero constant term (`P.coeff 0 = 0`) can represent
$\mathrm{chordLength}\,K\,(p_0 + t\xi)\,v^m$ near $t = 0$. -/
theorem erratum_theorem_main2_missing_constant_term :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let p₀ : EuclideanSpace ℝ (Fin 2) := 0
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let ξ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    Convex.IsConvexBody K ∧ IsSmoothSemiAlgebraicBoundary K ∧
      HasRadicalPolynomialChords K 2 ∧
      ‖v‖ = 1 ∧ ‖ξ‖ = 1 ∧ p₀ + (0 : ℝ) • v ∈ interior K ∧
      ¬ ∃ (m : ℕ) (δ : ℝ) (P : ℝ[X]),
        0 < m ∧ 0 < δ ∧ P.coeff 0 = 0 ∧
          ∀ t : ℝ, |t| < δ → chordLength K (p₀ + t • ξ) v ^ m = P.eval t := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let p₀ : EuclideanSpace ℝ (Fin 2) := 0
  let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let ξ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hv : ‖v‖ = 1 := by simp [v]
  have hξ : ‖ξ‖ = 1 := by simp [ξ]
  have hint : p₀ + (0 : ℝ) • v ∈ interior K := by
    rw [zero_smul, add_zero, interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact Metric.mem_ball_self one_pos
  obtain ⟨hK_body, hK_smooth, hK_rad⟩ := closedBall_zero_one_witness
  refine ⟨hK_body, hK_smooth, hK_rad, hv, hξ, hint, ?_⟩
  rintro ⟨m, δ, P, _, hδ, hcoeff0, hP⟩
  have h0 : |0| < δ := by simpa using hδ
  have heq := hP 0 h0
  have hset : {s : ℝ | (p₀ + (0 : ℝ) • ξ) + s • v ∈ K} = Set.Icc (-1) 1 := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, p₀, zero_smul, add_zero, zero_add, K,
      Metric.mem_closedBall, dist_zero_right, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_le]
  have hchord : chordLength K (p₀ + (0 : ℝ) • ξ) v = 2 := by
    rw [chordLength_apply, hset, Measure.real_def, Real.volume_Icc]
    norm_num
  rw [hchord, ← Polynomial.coeff_zero_eq_eval_zero, hcoeff0] at heq
  have hpos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  linarith

end ErratumMain2ConstantTerm

/-! ### 3. Erratum 3: Unboundedness of `F^a(t)/t` at `0 ∈ U` in `\label{L:growth}` -/

section ErratumGrowthAtZero

private lemma irreducible_of_ringEquiv_err {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {x : R} (hx : Irreducible x) : Irreducible (e x) := by
  refine ⟨fun hu ↦ hx.not_isUnit ?_, fun a b hab ↦ ?_⟩
  · rw [← e.symm_apply_apply x]
    exact hu.map e.symm.toRingHom.toMonoidHom
  · have hmul : x = e.symm a * e.symm b := by rw [← map_mul, ← hab, e.symm_apply_apply]
    rcases hx.isUnit_or_isUnit hmul with ha | hb
    · left
      rw [← e.apply_symm_apply a]
      exact ha.map e.toRingHom.toMonoidHom
    · right
      rw [← e.apply_symm_apply b]
      exact hb.map e.toRingHom.toMonoidHom

private noncomputable def mvToPolyPolyℂErr : MvPolynomial (Fin 2) ℂ →+* (ℂ[X])[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.X, Polynomial.C Polynomial.X]

private noncomputable def polyPolyToMvℂErr : (ℂ[X])[X] →+* MvPolynomial (Fin 2) ℂ :=
  Polynomial.eval₂RingHom (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1))
    (MvPolynomial.X 0)

private lemma polyPolyToMvℂErr_mvToPolyPolyℂErr (Q : MvPolynomial (Fin 2) ℂ) :
    polyPolyToMvℂErr (mvToPolyPolyℂErr Q) = Q := by
  have hcomp : polyPolyToMvℂErr.comp mvToPolyPolyℂErr = RingHom.id _ :=
    MvPolynomial.ringHom_ext (fun a ↦ by simp [mvToPolyPolyℂErr, polyPolyToMvℂErr])
      fun i ↦ by fin_cases i <;> simp [mvToPolyPolyℂErr, polyPolyToMvℂErr]
  exact RingHom.congr_fun hcomp Q

private lemma mvToPolyPolyℂErr_polyPolyToMvℂErr (P : (ℂ[X])[X]) :
    mvToPolyPolyℂErr (polyPolyToMvℂErr P) = P := by
  have hcomp : mvToPolyPolyℂErr.comp polyPolyToMvℂErr = RingHom.id (ℂ[X])[X] := by
    refine Polynomial.ringHom_ext (fun r ↦ ?_) (by simp [mvToPolyPolyℂErr, polyPolyToMvℂErr])
    have hinner :
        ((mvToPolyPolyℂErr.comp polyPolyToMvℂErr).comp Polynomial.C : ℂ[X] →+* (ℂ[X])[X]) =
          Polynomial.C :=
      Polynomial.ringHom_ext (fun a ↦ by simp [mvToPolyPolyℂErr, polyPolyToMvℂErr])
        (by simp [mvToPolyPolyℂErr, polyPolyToMvℂErr])
    exact RingHom.congr_fun hinner r
  exact RingHom.congr_fun hcomp P

private lemma irreducible_circle_mvPoly_err :
    Irreducible (MvPolynomial.map Complex.ofRealHom
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ)) := by
  let e : MvPolynomial (Fin 2) ℂ ≃+* (ℂ[X])[X] :=
    { toFun := mvToPolyPolyℂErr
      invFun := polyPolyToMvℂErr
      left_inv := polyPolyToMvℂErr_mvToPolyPolyℂErr
      right_inv := mvToPolyPolyℂErr_polyPolyToMvℂErr
      map_mul' := mvToPolyPolyℂErr.map_mul
      map_add' := mvToPolyPolyℂErr.map_add }
  set P : (ℂ[X])[X] := (Polynomial.X : (ℂ[X])[X]) ^ 2 +
    Polynomial.C ((Polynomial.X : ℂ[X]) ^ 2 - 1)
  have heq : e (MvPolynomial.map Complex.ofRealHom
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ)) = P := by
    rw [map_sub, map_add, map_pow, map_pow, map_one, MvPolynomial.map_X, MvPolynomial.map_X]
    change mvToPolyPolyℂErr (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) = P
    rw [map_sub, map_add, map_pow, map_pow, map_one]
    dsimp [mvToPolyPolyℂErr, P]
    rw [MvPolynomial.eval₂_X, MvPolynomial.eval₂_X]
    simp
    ring
  suffices hirr : Irreducible P by
    have hsym : e.symm P = MvPolynomial.map Complex.ofRealHom
        (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) := by
      rw [← heq, e.symm_apply_apply]
    exact hsym ▸ irreducible_of_ringEquiv_err e.symm hirr
  have hP_monic : P.Monic := by dsimp [P]; monicity!
  have hP_deg : P.natDegree = 2 := by dsimp [P]; compute_degree!
  refine ⟨fun hu ↦ by have := Polynomial.natDegree_eq_zero_of_isUnit hu; omega, fun A B hAB ↦ ?_⟩
  have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
    rw [← Polynomial.leadingCoeff_mul, ← hAB, hP_monic.leadingCoeff]
  have hAu : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨B.leadingCoeff, hlc⟩
  have hBu : IsUnit B.leadingCoeff :=
    isUnit_iff_exists_inv.mpr ⟨A.leadingCoeff, by rw [mul_comm, hlc]⟩
  have hdeg_sum : A.natDegree + B.natDegree = 2 := by
    rw [← Polynomial.natDegree_mul (fun h ↦ by simp [h] at hlc) (fun h ↦ by simp [h] at hlc),
      ← hAB, hP_deg]
  by_cases hdA : A.natDegree = 0
  · left
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdA]
    exact Polynomial.isUnit_C.mpr (by rwa [Polynomial.leadingCoeff, hdA] at hAu)
  · by_cases hdB : B.natDegree = 0
    · right
      rw [Polynomial.eq_C_of_natDegree_eq_zero hdB]
      exact Polynomial.isUnit_C.mpr (by rwa [Polynomial.leadingCoeff, hdB] at hBu)
    · exfalso
      have hdA1 : A.natDegree = 1 := by omega
      obtain ⟨u, hu⟩ := hAu
      let r : ℂ[X] := -((u⁻¹ : (ℂ[X])ˣ) : ℂ[X]) * A.coeff 0
      have hA_root : A.eval r = 0 := by
        have hA1 : A.coeff 1 = A.leadingCoeff := by rw [← hdA1, Polynomial.leadingCoeff]
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one hdA1.le, hA1, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C, ← hu]
        dsimp [r]
        rw [← mul_assoc, mul_neg, Units.mul_inv, neg_mul, one_mul, neg_add_cancel]
      have hP_root : P.eval r = 0 := by rw [hAB, Polynomial.eval_mul, hA_root, zero_mul]
      have hr_sq : r ^ 2 = 1 - (Polynomial.X : ℂ[X]) ^ 2 := by
        dsimp [P] at hP_root
        rw [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          at hP_root
        linear_combination hP_root
      have hr0 : r ≠ 0 := fun hr_zero ↦ by
        have h0 := congrArg (Polynomial.eval (0 : ℂ)) hr_sq
        rw [hr_zero] at h0
        norm_num at h0
      have hr_deg : r.natDegree = 1 := by
        have h2 : 2 * r.natDegree = (1 - (Polynomial.X : ℂ[X]) ^ 2).natDegree := by
          rw [← Polynomial.natDegree_pow', hr_sq]
          intro hlc0
          exact hr0 (Polynomial.leadingCoeff_eq_zero.mp (by
            simpa [Polynomial.leadingCoeff_pow] using hlc0))
        have hdeg_rhs : (1 - (Polynomial.X : ℂ[X]) ^ 2).natDegree = 2 := by compute_degree!
        omega
      have hr_ev : ∀ z : ℂ, z = 1 ∨ z = -1 → r.eval z = 0 := fun z hz ↦ sq_eq_zero_iff.mp (by
        have h := congrArg (Polynomial.eval z) hr_sq
        rcases hz with rfl | rfl <;> simpa [Polynomial.eval_pow] using h)
      have hcard : ({(1 : ℂ), -1} : Finset ℂ).card ≤ r.roots.card :=
        (Finset.card_le_card fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hr0]
          exact hr_ev z hz).trans r.roots.toFinset_card_le
      rw [Finset.card_pair (by norm_num)] at hcard
      have := hcard.trans (Polynomial.card_roots' r)
      omega

private lemma one_sub_sq_mem_slitPlane {t : ℂ} (ht : -1 < t.re ∧ t.re < 1) :
    1 - t ^ 2 ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  have him : (1 - t ^ 2).im = -2 * t.re * t.im := by
    simp [sq]
    ring
  have hre : (1 - t ^ 2).re = 1 - t.re ^ 2 + t.im ^ 2 := by
    simp [sq]
    ring
  by_cases h0 : (1 - t ^ 2).im = 0
  · left
    rw [him] at h0
    rcases mul_eq_zero.mp h0 with h1 | htim
    · have htre : t.re = 0 := by linarith
      rw [hre, htre]
      nlinarith [sq_nonneg t.im]
    · rw [hre, htim]
      nlinarith [ht.1, ht.2]
  · exact Or.inr h0

private lemma one_sub_sq_cpow_half_sq {t : ℂ} (ht : -1 < t.re ∧ t.re < 1) :
    ((1 - t ^ 2) ^ (1 / 2 : ℂ)) ^ 2 = 1 - t ^ 2 := by
  have hsp : 1 - t ^ 2 ∈ Complex.slitPlane := one_sub_sq_mem_slitPlane ht
  have hne : 1 - t ^ 2 ≠ 0 := Complex.slitPlane_ne_zero hsp
  rw [sq, ← Complex.cpow_add (1 / 2 : ℂ) (1 / 2 : ℂ) hne]
  have h1 : (1 / 2 : ℂ) + (1 / 2 : ℂ) = 1 := by ring
  rw [h1, Complex.cpow_one]

private lemma leadingHomog_circle :
    leadingHomog (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1 : MvPolynomial (Fin 2) ℝ) =
      MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 := by
  let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
  have hdeg_le : Q.totalDegree ≤ 2 := by
    change
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - (1 : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 2
    rw [sub_eq_add_neg, show -(1 : MvPolynomial (Fin 2) ℝ) = MvPolynomial.C (-1) by simp]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
      · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
      · exact (MvPolynomial.totalDegree_pow _ _).trans (by simp)
    · rw [MvPolynomial.totalDegree_C]
      exact Nat.zero_le 2
  have hQ_coeff : Q.coeff (Finsupp.single 0 2) = 1 := by
    have hX0 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ) =
        MvPolynomial.monomial (Finsupp.single 0 2) 1 := MvPolynomial.X_pow_eq_monomial
    have hX1 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) =
        MvPolynomial.monomial (Finsupp.single 1 2) 1 := MvPolynomial.X_pow_eq_monomial
    have h01 : Finsupp.single (1 : Fin 2) 2 ≠ Finsupp.single (0 : Fin 2) 2 := by
      intro h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      simp at h0
    have h00 : Finsupp.single (0 : Fin 2) 2 ≠ 0 := by
      intro h
      have h0 := congrArg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
      simp at h0
    dsimp [Q]
    rw [hX0, hX1]
    change (MvPolynomial.monomial (Finsupp.single 0 2) (1 : ℝ)).coeff (Finsupp.single 0 2) +
        (MvPolynomial.monomial (Finsupp.single 1 2) (1 : ℝ)).coeff (Finsupp.single 0 2) -
        (1 : MvPolynomial (Fin 2) ℝ).coeff (Finsupp.single 0 2) = 1
    rw [MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_one]
    simp [h01, h00.symm]
  have hdeg_ge : 2 ≤ Q.totalDegree := by
    have hmem : Finsupp.single (0 : Fin 2) 2 ∈ Q.support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hQ_coeff]; norm_num)
    have hle := MvPolynomial.le_totalDegree hmem
    simpa [Finsupp.sum_single_index] using hle
  have hdeg : Q.totalDegree = 2 := le_antisymm hdeg_le hdeg_ge
  rw [leadingHomog_def, hdeg]
  have hhom0 : (MvPolynomial.X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).pow 2
  have hhom1 : (MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 2 := by
    simpa using (MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2)).pow 2
  change MvPolynomial.homogeneousComponent 2 (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1) =
    MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  rw [map_sub, map_add, MvPolynomial.homogeneousComponent_eq_self hhom0,
    MvPolynomial.homogeneousComponent_eq_self hhom1,
    MvPolynomial.homogeneousComponent_eq_zero (n := 2) (φ := (1 : MvPolynomial (Fin 2) ℝ))
      (by simp),
    sub_zero]

/-- **Erratum 3 (`CHORDS-proc1.tex:396-399`, `\label{L:growth}`)**: On the closed unit disk in
$\mathbb{R}^2$ with $Q(x_0, x_1) = x_0^2 + x_1^2 - 1$, direction $\xi_0 = e_1$, basepoint
$t_0 = 0$, $a = (-1, 0)$, and $b = (1, 0)$, the vertical ray $T = i\,[0, \infty)$, strip
$U = \{t \in \mathbb{C} \mid -1 < \mathrm{Re}\,t < 1\}$, and analytic branches
$F^a(t) = (-(1 - t^2)^{1/2}, t)$, $F^b(t) = ((1 - t^2)^{1/2}, t)$ satisfy every hypothesis of
`\label{L:path}` and `\label{L:growth}` (including non-asymptoticity of $Q$ in direction $\xi_0$),
yet $F^a(t)_0 / t$ is unbounded on $U \setminus \{0\}$ because $0 \in U$. -/
theorem erratum_lemma_growth_unbounded_at_zero :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
    let ξ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let t₀ : ℝ := 0
    let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
    let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let T : Set ℂ := (fun r : ℝ ↦ (r : ℂ) * Complex.I) '' Set.Ici 0
    let U : Set ℂ := {t : ℂ | -1 < t.re ∧ t.re < 1}
    let F_a : ℂ → Fin 2 → ℂ := fun t ↦ ![-(1 - t ^ 2) ^ (1 / 2 : ℂ), t]
    let F_b : ℂ → Fin 2 → ℂ := fun t ↦ ![(1 - t ^ 2) ^ (1 / 2 : ℂ), t]
    Convex.IsConvexBody K ∧
      Irreducible (MvPolynomial.map Complex.ofRealHom Q) ∧
      (∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0) ∧
      (∀ x ∈ frontier K, ∃ i : Fin 2,
        MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) ≠ 0) ∧
      ‖ξ₀‖ = 1 ∧ a ∈ frontier K ∧ b ∈ frontier K ∧ a ≠ b ∧
      ⟪a, ξ₀⟫_ℝ = t₀ ∧ ⟪b, ξ₀⟫_ℝ = t₀ ∧
      ⟪perpUnit2 ξ₀, polyGrad Q a⟫_ℝ ≠ 0 ∧ ⟪perpUnit2 ξ₀, polyGrad Q b⟫_ℝ ≠ 0 ∧
      T ⊆ U ∧ (t₀ : ℂ) ∈ T ∧ IsPathConnected T ∧ (∀ R : ℝ, ∃ t ∈ T, R ≤ ‖t‖) ∧
      IsOpen U ∧ IsConnected U ∧ Convex ℝ U ∧ (0 : ℂ) ∈ U ∧
      AnalyticOnNhd ℂ F_a U ∧ AnalyticOnNhd ℂ F_b U ∧
      (∀ t ∈ U, F_a t ∈ complexLine ξ₀ t ∩ complexCurve Q ∧
        F_b t ∈ complexLine ξ₀ t ∩ complexCurve Q) ∧
      (∀ t : ℝ, (t : ℂ) ∈ U →
        F_a (t : ℂ) ∈ toComplexVec '' frontier K ∧
        F_b (t : ℂ) ∈ toComplexVec '' frontier K) ∧
      F_a (t₀ : ℂ) = toComplexVec a ∧ F_b (t₀ : ℂ) = toComplexVec b ∧
      Q ≠ 0 ∧ MvPolynomial.eval (WithLp.ofLp (perpUnit2 ξ₀)) (leadingHomog Q) ≠ 0 ∧
      ¬ ∃ C : ℝ, ∀ t ∈ U, t ≠ 0 → ‖F_a t 0 / t‖ ≤ C := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let Q : MvPolynomial (Fin 2) ℝ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1
  let ξ₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let t₀ : ℝ := 0
  let a : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 0]
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let T : Set ℂ := (fun r : ℝ ↦ (r : ℂ) * Complex.I) '' Set.Ici 0
  let U : Set ℂ := {t : ℂ | -1 < t.re ∧ t.re < 1}
  let F_a : ℂ → Fin 2 → ℂ := fun t ↦ ![-(1 - t ^ 2) ^ (1 / 2 : ℂ), t]
  let F_b : ℂ → Fin 2 → ℂ := fun t ↦ ![(1 - t ^ 2) ^ (1 / 2 : ℂ), t]
  have hfr_sq : ∀ x : EuclideanSpace ℝ (Fin 2), x ∈ frontier K →
      x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 1 := fun x hx ↦ by
    rw [show K = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 from rfl,
      frontier_closedBall 0 one_ne_zero, Metric.mem_sphere, dist_zero_right] at hx
    have hsq := congrArg (· ^ 2) hx
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq
  have hpderiv : ∀ i : Fin 2, MvPolynomial.pderiv i Q = 2 * MvPolynomial.X i := fun i ↦ by
    fin_cases i <;>
      · dsimp [Q]; rw [pow_two, pow_two]; simp [map_sub, map_add, MvPolynomial.pderiv_X]; ring
  have hQ_zero : ∀ x ∈ frontier K, MvPolynomial.eval (WithLp.ofLp x) Q = 0 := fun x hx ↦ by
    simp [Q, hfr_sq x hx]
  have hQ_grad : ∀ x ∈ frontier K, ∃ i : Fin 2,
      MvPolynomial.eval (WithLp.ofLp x) (MvPolynomial.pderiv i Q) ≠ 0 := fun x hx ↦ by
    have hsq := hfr_sq x hx
    by_cases hx0 : x.ofLp 0 = 0
    · refine ⟨1, ?_⟩
      have hx1 : x.ofLp 1 ≠ 0 := fun h1 ↦ by rw [hx0, h1] at hsq; norm_num at hsq
      rw [hpderiv 1]
      simp [hx1]
    · exact ⟨0, by rw [hpderiv 0]; simp [hx0]⟩
  have hξ₀ : ‖ξ₀‖ = 1 := by simp [ξ₀]
  have ha_fr : a ∈ frontier K := by
    rw [show K = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 from rfl,
      frontier_closedBall 0 one_ne_zero, Metric.mem_sphere, dist_zero_right]
    have hsq : ‖a‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [a]
    nlinarith [norm_nonneg a]
  have hb_fr : b ∈ frontier K := by
    rw [show K = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 from rfl,
      frontier_closedBall 0 one_ne_zero, Metric.mem_sphere, dist_zero_right]
    have hsq : ‖b‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [b]
    nlinarith [norm_nonneg b]
  have hab : a ≠ b := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) h
    simp only [a, b, Matrix.cons_val_zero] at h0
    norm_num at h0
  have ha_line : ⟪a, ξ₀⟫_ℝ = t₀ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [a, ξ₀, t₀]
  have hb_line : ⟪b, ξ₀⟫_ℝ = t₀ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [b, ξ₀, t₀]
  have ha_trans : ⟪perpUnit2 ξ₀, polyGrad Q a⟫_ℝ ≠ 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one, polyGrad_apply_ofLp, hpderiv 0, hpderiv 1, a,
      ξ₀]
  have hb_trans : ⟪perpUnit2 ξ₀, polyGrad Q b⟫_ℝ ≠ 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one, polyGrad_apply_ofLp, hpderiv 0, hpderiv 1, b,
      ξ₀]
  have hTU : T ⊆ U := by
    rintro _ ⟨r, _, rfl⟩
    simp [U]
  have ht₀_T : (t₀ : ℂ) ∈ T := ⟨0, Set.self_mem_Ici, by simp [t₀]⟩
  have hT_path : IsPathConnected T :=
    ((convex_Ici (0 : ℝ)).isPathConnected ⟨0, Set.self_mem_Ici⟩).image (by fun_prop)
  have hT_unbdd : ∀ R : ℝ, ∃ t ∈ T, R ≤ ‖t‖ := fun R ↦ by
    refine ⟨((max 0 R : ℝ) : ℂ) * Complex.I, ⟨max 0 R, le_max_left 0 R, rfl⟩, ?_⟩
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (le_max_left 0 R)]
    exact le_max_right 0 R
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU_conv : Convex ℝ U := by
    rintro t₁ ht₁ t₂ ht₂ u v hu hv huv
    have hre : (u • t₁ + v • t₂).re = u * t₁.re + v * t₂.re := by
      simp [Complex.real_smul]
    refine ⟨?_, ?_⟩ <;> rw [hre]
    · rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        subst hv1
        linarith [ht₂.1]
      · nlinarith [ht₁.1, ht₂.1, hv, huv]
    · rcases eq_or_lt_of_le hu with rfl | hu_pos
      · have hv1 : v = 1 := by linarith
        subst hv1
        linarith [ht₂.2]
      · nlinarith [ht₁.2, ht₂.2, hv, huv]
  have h0_U : (0 : ℂ) ∈ U := by simp [U]
  have hU_conn : IsConnected U := ⟨⟨0, h0_U⟩, hU_conv.isPreconnected⟩
  have hroot_diff : DifferentiableOn ℂ (fun t : ℂ ↦ (1 - t ^ 2) ^ (1 / 2 : ℂ)) U := by
    intro t ht
    have hbase : HasDerivAt (fun z : ℂ ↦ 1 - z ^ 2) (-(2 * t)) t := by
      have hd := (hasDerivAt_const t (1 : ℂ)).sub (hasDerivAt_pow 2 t)
      exact (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by simp)).congr_deriv
        (by ring)
    exact (hbase.cpow_const (one_sub_sq_mem_slitPlane ht)).differentiableAt.differentiableWithinAt
  have hroot_an : AnalyticOnNhd ℂ (fun t : ℂ ↦ (1 - t ^ 2) ^ (1 / 2 : ℂ)) U :=
    hroot_diff.analyticOnNhd hU_open
  have hFa_an : AnalyticOnNhd ℂ F_a U := by
    rw [analyticOnNhd_pi_iff]
    intro i
    fin_cases i
    · simpa [F_a] using hroot_an.fun_neg
    · simpa [F_a] using (analyticOnNhd_id : AnalyticOnNhd ℂ (fun t : ℂ ↦ t) U)
  have hFb_an : AnalyticOnNhd ℂ F_b U := by
    rw [analyticOnNhd_pi_iff]
    intro i
    fin_cases i
    · simpa [F_b] using hroot_an
    · simpa [F_b] using (analyticOnNhd_id : AnalyticOnNhd ℂ (fun t : ℂ ↦ t) U)
  have hLineCurve : ∀ t ∈ U,
      F_a t ∈ complexLine ξ₀ t ∩ complexCurve Q ∧
      F_b t ∈ complexLine ξ₀ t ∩ complexCurve Q := fun t ht ↦ by
    have hsq := one_sub_sq_cpow_half_sq ht
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [mem_complexLine_iff]
      simp [ξ₀, F_a]
    · rw [mem_complexCurve_iff]
      simp only [Q, map_sub, map_add, map_pow, map_one, MvPolynomial.map_X,
        MvPolynomial.eval_X, F_a, Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq, hsq]
      ring
    · rw [mem_complexLine_iff]
      simp [ξ₀, F_b]
    · rw [mem_complexCurve_iff]
      simp only [Q, map_sub, map_add, map_pow, map_one, MvPolynomial.map_X,
        MvPolynomial.eval_X, F_b, Matrix.cons_val_zero, Matrix.cons_val_one, hsq]
      ring
  have hReal : ∀ t : ℝ, (t : ℂ) ∈ U →
      F_a (t : ℂ) ∈ toComplexVec '' frontier K ∧
      F_b (t : ℂ) ∈ toComplexVec '' frontier K := fun t ht ↦ by
    have htre : -1 < t ∧ t < 1 := by simpa [U] using ht
    have hnn : 0 ≤ 1 - t ^ 2 := by nlinarith [htre.1, htre.2]
    have hcpow : (1 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ) = (Real.sqrt (1 - t ^ 2) : ℂ) := by
      have hcast : (1 - (t : ℂ) ^ 2) = ((1 - t ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have hexp : (1 / 2 : ℂ) = ((1 / (2 : ℝ) : ℝ) : ℂ) := by norm_num
      rw [hcast, hexp, ← Complex.ofReal_cpow hnn (1 / (2 : ℝ)), Real.sqrt_eq_rpow]
    have hmem_a : WithLp.toLp 2 ![-Real.sqrt (1 - t ^ 2), t] ∈ frontier K := by
      rw [show K = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 from rfl,
        frontier_closedBall 0 one_ne_zero, Metric.mem_sphere, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![-Real.sqrt (1 - t ^ 2), t]‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [Real.sq_sqrt hnn]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![-Real.sqrt (1 - t ^ 2), t])]
    have hmem_b : WithLp.toLp 2 ![Real.sqrt (1 - t ^ 2), t] ∈ frontier K := by
      rw [show K = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 from rfl,
        frontier_closedBall 0 one_ne_zero, Metric.mem_sphere, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![Real.sqrt (1 - t ^ 2), t]‖ ^ 2 = 1 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp [Real.sq_sqrt hnn]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.sqrt (1 - t ^ 2), t])]
    refine ⟨⟨WithLp.toLp 2 ![-Real.sqrt (1 - t ^ 2), t], hmem_a, ?_⟩,
      ⟨WithLp.toLp 2 ![Real.sqrt (1 - t ^ 2), t], hmem_b, ?_⟩⟩
    · ext i
      fin_cases i
      · rw [toComplexVec_apply]
        change ((-Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) = -(1 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ)
        rw [hcpow, Complex.ofReal_neg]
      · simp [F_a, toComplexVec_apply]
    · ext i
      fin_cases i
      · rw [toComplexVec_apply]
        change ((Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) = (1 - (t : ℂ) ^ 2) ^ (1 / 2 : ℂ)
        exact hcpow.symm
      · simp [F_b, toComplexVec_apply]
  have hInit_a : F_a (t₀ : ℂ) = toComplexVec a := by
    ext i
    fin_cases i <;> simp [F_a, t₀, a, toComplexVec_apply]
  have hInit_b : F_b (t₀ : ℂ) = toComplexVec b := by
    ext i
    fin_cases i <;> simp [F_b, t₀, b, toComplexVec_apply]
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    apply irreducible_circle_mvPoly_err.ne_zero
    change MvPolynomial.map Complex.ofRealHom Q = 0
    rw [h0, map_zero]
  have hQ_nonasymp :
      MvPolynomial.eval (WithLp.ofLp (perpUnit2 ξ₀)) (leadingHomog Q) ≠ 0 := by
    change MvPolynomial.eval (WithLp.ofLp (perpUnit2 ξ₀))
      (leadingHomog (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 - 1)) ≠ 0
    rw [leadingHomog_circle]
    simp [perpUnit2_ofLp_zero, perpUnit2_ofLp_one, ξ₀]
  have hunbdd : ¬ ∃ C : ℝ, ∀ t ∈ U, t ≠ 0 → ‖F_a t 0 / t‖ ≤ C := by
    rintro ⟨C, hC⟩
    let ε : ℝ := (2 * (|C| + 1) + 2)⁻¹
    have hden_pos : 0 < 2 * (|C| + 1) + 2 := by positivity
    have hden_gt2 : 2 < 2 * (|C| + 1) + 2 := by linarith [abs_nonneg C]
    have hε_pos : 0 < ε := inv_pos.mpr hden_pos
    have hε_lt : ε < 1 / 2 := by
      dsimp [ε]
      rw [one_div]
      exact (inv_strictAnti₀ zero_lt_two hden_gt2)
    have hε_U : (ε : ℂ) ∈ U := by
      simp only [U, Set.mem_ofPred_eq, Complex.ofReal_re]
      exact ⟨by linarith, by linarith⟩
    have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_pos.ne'
    have hnn : 0 ≤ 1 - ε ^ 2 := by nlinarith
    have hcpow : (1 - (ε : ℂ) ^ 2) ^ (1 / 2 : ℂ) = (Real.sqrt (1 - ε ^ 2) : ℂ) := by
      have hcast : (1 - (ε : ℂ) ^ 2) = ((1 - ε ^ 2 : ℝ) : ℂ) := by push_cast; ring
      have hexp : (1 / 2 : ℂ) = ((1 / (2 : ℝ) : ℝ) : ℂ) := by norm_num
      rw [hcast, hexp, ← Complex.ofReal_cpow hnn (1 / (2 : ℝ)), Real.sqrt_eq_rpow]
    have hsqrt_ge : 1 / 2 ≤ Real.sqrt (1 - ε ^ 2) := by
      have hsq : (1 / 2 : ℝ) ^ 2 ≤ 1 - ε ^ 2 := by nlinarith
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt hsq
    have hnorm_num : ‖F_a (ε : ℂ) 0‖ = Real.sqrt (1 - ε ^ 2) := by
      simp only [F_a, Matrix.cons_val_zero, norm_neg, hcpow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
    have hdiv_ge : |C| + 2 ≤ ‖F_a (ε : ℂ) 0 / (ε : ℂ)‖ := by
      rw [norm_div, hnorm_num, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε_pos]
      have h1 : (1 / 2) / ε ≤ Real.sqrt (1 - ε ^ 2) / ε :=
        div_le_div_of_nonneg_right hsqrt_ge hε_pos.le
      have h2 : (1 / 2) / ε = |C| + 2 := by
        dsimp [ε]
        rw [div_inv_eq_mul]
        ring
      linarith
    have hle := hC (ε : ℂ) hε_U hε_ne
    linarith [le_abs_self C]
  exact ⟨isConvexBody_closedBall_zero_one_two, irreducible_circle_mvPoly_err, hQ_zero, hQ_grad,
    hξ₀, ha_fr, hb_fr, hab, ha_line, hb_line, ha_trans, hb_trans, hTU, ht₀_T, hT_path, hT_unbdd,
    hU_open, hU_conn, hU_conv, h0_U, hFa_an, hFb_an, hLineCurve, hReal, hInit_a, hInit_b,
    hQ_ne, hQ_nonasymp, hunbdd⟩

end ErratumGrowthAtZero

/-! ### 4. Erratum 4: Omitted square on `C(ξ)` in `G(ξ) = d(ξ) C(ξ)` (`CHORDS-proc1.tex:525`) -/

section ErratumMomentFactor

/-- **Erratum 4 (`CHORDS-proc1.tex:523-525`, Sec. 7)**: On the closed disk
$K = \overline{B}(0, 2)$ with direction $\xi = e_0$, we have $\rho_+(\xi) = 2$,
$\rho_-(\xi) = -2$, $C(\xi) = 2$, and
$A_K(\xi, t) = d\sqrt{(\rho_+(\xi) - t)(t - \rho_-(\xi))}$ on $[-2, 2]$ with $d = 2$. Under the
substitution $t = C(\xi)\,v$, the zeroth moment $\int_{\mathbb{R}} A_K(\xi, t)\,dt$ equals
$(d\,C(\xi)^2)\,\alpha_0 = 8\alpha_0$, refuting the paper's formula $G(\xi)\,\alpha_0$ with
$G(\xi) = d(\xi)\,C(\xi) = 4$. -/
theorem erratum_moment_factor_missing_square :
    let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
    let ξ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let d : ℝ := 2
    let C : ℝ := (rhoPos K ξ - rhoNeg K ξ) / 2
    let α₀ : ℝ := ∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2)
    ‖ξ‖ = 1 ∧ rhoPos K ξ = 2 ∧ rhoNeg K ξ = -2 ∧ C = 2 ∧ 0 < α₀ ∧
      (∀ t ∈ Set.Icc (-2 : ℝ) 2,
        planarChordLength K ξ t =
          d * Real.sqrt ((rhoPos K ξ - t) * (t - rhoNeg K ξ))) ∧
      (∫ t : ℝ, planarChordLength K ξ t) = (d * C ^ 2) * α₀ ∧
      (d * C) * α₀ ≠ ∫ t : ℝ, planarChordLength K ξ t := by
  let K : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 2
  let ξ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let d : ℝ := 2
  let C : ℝ := (rhoPos K ξ - rhoNeg K ξ) / 2
  let α₀ : ℝ := ∫ v in (-1 : ℝ)..1, Real.sqrt (1 - v ^ 2)
  have hξ : ‖ξ‖ = 1 := by simp [ξ]
  have hK_body : Convex.IsConvexBody K :=
    Convex.isConvexBody_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (by norm_num)
  have hmem_pos : (2 : ℝ) • ξ ∈ K := by
    simp [K, Metric.mem_closedBall, dist_zero_right, norm_smul, hξ]
  have hmem_neg : (-2 : ℝ) • ξ ∈ K := by
    simp [K, Metric.mem_closedBall, dist_zero_right, norm_smul, hξ]
  have hbdd_above : BddAbove ((fun x ↦ ⟪x, ξ⟫_ℝ) '' K) := by
    refine ⟨2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hnorm : ‖x‖ ≤ 2 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
    have hcs := abs_real_inner_le_norm x ξ
    rw [hξ, mul_one] at hcs
    exact (abs_le.mp (hcs.trans hnorm)).2
  have hbdd_below : BddBelow ((fun x ↦ ⟪x, ξ⟫_ℝ) '' K) := by
    refine ⟨-2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hnorm : ‖x‖ ≤ 2 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
    have hcs := abs_real_inner_le_norm x ξ
    rw [hξ, mul_one] at hcs
    exact (abs_le.mp (hcs.trans hnorm)).1
  have hrhoPos : rhoPos K ξ = 2 := by
    rw [rhoPos_apply]
    refine le_antisymm (csSup_le ⟨2, (2 : ℝ) • ξ, hmem_pos, ?_⟩ ?_) ?_
    · dsimp only
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hξ]
      norm_num
    · rintro _ ⟨x, hx, rfl⟩
      have hnorm : ‖x‖ ≤ 2 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
      have hcs := abs_real_inner_le_norm x ξ
      rw [hξ, mul_one] at hcs
      exact (abs_le.mp (hcs.trans hnorm)).2
    · refine le_csSup hbdd_above ⟨(2 : ℝ) • ξ, hmem_pos, ?_⟩
      dsimp only
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hξ]
      norm_num
  have hrhoNeg : rhoNeg K ξ = -2 := by
    rw [rhoNeg_apply]
    refine le_antisymm ?_ (le_csInf ⟨-2, (-2 : ℝ) • ξ, hmem_neg, ?_⟩ ?_)
    · refine csInf_le hbdd_below ⟨(-2 : ℝ) • ξ, hmem_neg, ?_⟩
      dsimp only
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hξ]
      norm_num
    · dsimp only
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hξ]
      norm_num
    · rintro _ ⟨x, hx, rfl⟩
      have hnorm : ‖x‖ ≤ 2 := by simpa [K, Metric.mem_closedBall, dist_zero_right] using hx
      have hcs := abs_real_inner_le_norm x ξ
      rw [hξ, mul_one] at hcs
      exact (abs_le.mp (hcs.trans hnorm)).1
  have hC : C = 2 := by
    dsimp [C]
    rw [hrhoPos, hrhoNeg]
    norm_num
  have hα₀_pos : 0 < α₀ :=
    intervalIntegral.integral_pos (by norm_num : (-1 : ℝ) < 1) (by fun_prop)
      (fun v _ ↦ Real.sqrt_nonneg _) ⟨0, by norm_num, by norm_num⟩
  have hchord_Icc : ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      planarChordLength K ξ t = 2 * Real.sqrt (4 - t ^ 2) := fun t ht ↦ by
    have hnn : 0 ≤ 4 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hset : {s : ℝ | t • ξ + s • perpUnit2 ξ ∈ K} =
        Set.Icc (-Real.sqrt (4 - t ^ 2)) (Real.sqrt (4 - t ^ 2)) := by
      ext s
      rw [Set.mem_ofPred_eq, Set.mem_Icc]
      have horth : ⟪t • ξ, s • perpUnit2 ξ⟫_ℝ = 0 := by
        simp [inner_smul_left, inner_smul_right]
      have hnorm_sq : ‖t • ξ + s • perpUnit2 ξ‖ ^ 2 = t ^ 2 + s ^ 2 := by
        rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
          norm_perpUnit2, hξ, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one,
          sq_abs, sq_abs]
      have hmem_iff : t • ξ + s • perpUnit2 ξ ∈ K ↔ ‖t • ξ + s • perpUnit2 ξ‖ ^ 2 ≤ 4 := by
        rw [show K = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 from rfl,
          Metric.mem_closedBall, dist_zero_right]
        exact ⟨fun h ↦ by nlinarith [norm_nonneg (t • ξ + s • perpUnit2 ξ)],
          fun h ↦ by nlinarith [norm_nonneg (t • ξ + s • perpUnit2 ξ)]⟩
      rw [hmem_iff, hnorm_sq]
      constructor
      · intro hle
        have habs : |s| ≤ Real.sqrt (4 - t ^ 2) := by
          rw [← Real.sqrt_sq_eq_abs]
          exact Real.sqrt_le_sqrt (by linarith)
        exact abs_le.mp habs
      · rintro ⟨hlo, hhi⟩
        have habs : |s| ≤ Real.sqrt (4 - t ^ 2) := abs_le.mpr ⟨hlo, hhi⟩
        have hsq : s ^ 2 ≤ 4 - t ^ 2 := by
          have := sq_le_sq' (by linarith [Real.sqrt_nonneg (4 - t ^ 2), abs_nonneg s]) habs
          rwa [sq_abs, Real.sq_sqrt hnn] at this
        linarith
    rw [planarChordLength_apply, chordLength_apply, hset, Measure.real_def, Real.volume_Icc,
      show Real.sqrt (4 - t ^ 2) - -Real.sqrt (4 - t ^ 2) = 2 * Real.sqrt (4 - t ^ 2) by ring,
      ENNReal.toReal_ofReal (by positivity)]
  have hchord_rad : ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      planarChordLength K ξ t =
        d * Real.sqrt ((rhoPos K ξ - t) * (t - rhoNeg K ξ)) := fun t ht ↦ by
    rw [hchord_Icc t ht, hrhoPos, hrhoNeg]
    have hfac : (2 - t) * (t - -2) = 4 - t ^ 2 := by ring
    rw [hfac]
  have hind_eq : planarChordLength K ξ =
      (Set.Icc (-2 : ℝ) 2).indicator (fun t ↦ 2 * Real.sqrt (4 - t ^ 2)) := by
    ext t
    by_cases ht : t ∈ Set.Icc (-2 : ℝ) 2
    · rw [hchord_Icc t ht, Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem ht]
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with hlt | hgt
      · exact planarChordLength_eq_zero_of_lt_rhoNeg hK_body hξ (by rw [hrhoNeg]; exact hlt)
      · exact planarChordLength_eq_zero_of_rhoPos_lt hK_body hξ (by rw [hrhoPos]; exact hgt)
  have hint_eq : (∫ t : ℝ, planarChordLength K ξ t) = (d * C ^ 2) * α₀ := by
    rw [hind_eq, integral_indicator measurableSet_Icc,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by norm_num : (-2 : ℝ) ≤ 2)]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun t : ℝ ↦ 2 * Real.sqrt (4 - t ^ 2)) (a := -1) (b := 1) (c := 2) (by norm_num)
    have h2m : (2 : ℝ) * (-1 : ℝ) = -2 := by norm_num
    have h2p : (2 : ℝ) * (1 : ℝ) = 2 := by norm_num
    rw [h2m, h2p, smul_eq_mul] at hsub
    have hleft : (∫ v in (-1 : ℝ)..1, 2 * Real.sqrt (4 - (2 * v) ^ 2)) =
        4 * α₀ := by
      have hfun : (fun v : ℝ ↦ 2 * Real.sqrt (4 - (2 * v) ^ 2)) =
          fun v ↦ 4 * Real.sqrt (1 - v ^ 2) := by
        ext v
        have h1 : 4 - (2 * v) ^ 2 = 4 * (1 - v ^ 2) := by ring
        have hsqrt4 : Real.sqrt 4 = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h1, Real.sqrt_mul (by norm_num), hsqrt4]
        ring
      rw [hfun, intervalIntegral.integral_const_mul]
    rw [hleft] at hsub
    have hval : (∫ t in (-2 : ℝ)..2, 2 * Real.sqrt (4 - t ^ 2)) = 8 * α₀ := by
      linarith
    rw [hval, hC]
    dsimp [d]
    ring
  have hne : (d * C) * α₀ ≠ ∫ t : ℝ, planarChordLength K ξ t := by
    rw [hint_eq, hC]
    dsimp [d]
    linarith
  exact ⟨hξ, hrhoPos, hrhoNeg, hC, hα₀_pos, hchord_rad, hint_eq, hne⟩

end ErratumMomentFactor

/-! ### 5. Erratum 5: Non-convex smooth torus counterexample for Remark 1.2 (`\label{R:R}`) -/

section ErratumRemarkKSections

open scoped Gradient Topology

private def torusFun (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 + 3) ^ 2 -
    16 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)

private def torusGrad (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  let s := x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2
  WithLp.toLp 2 ![4 * (s - 5) * x.ofLp 0, 4 * (s - 5) * x.ofLp 1, 4 * (s + 3) * x.ofLp 2]

private lemma torusFun_contDiff : ContDiff ℝ (⊤ : WithTop ℕ∞) torusFun := by
  have hc (i : Fin 3) : ContDiff ℝ (⊤ : WithTop ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp i) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 3) ↦ x.ofLp i) =
        innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
      ext x; rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp
    rw [hfun]
    exact ContinuousLinearMap.contDiff _
  change ContDiff ℝ (⊤ : WithTop ℕ∞) fun x : EuclideanSpace ℝ (Fin 3) ↦
    (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 + 3) ^ 2 -
      16 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)
  exact ((((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2) |>.add contDiff_const
    |>.pow 2).sub (contDiff_const.mul (((hc 0).pow 2).add ((hc 1).pow 2)))

private lemma torusFun_hasGradientAt (x : EuclideanSpace ℝ (Fin 3)) :
    HasGradientAt torusFun (torusGrad x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hf (i : Fin 3) : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp i)
      (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))) x := by
    have hfun : (fun z : EuclideanSpace ℝ (Fin 3) ↦ z.ofLp i) =
        innerSL ℝ (EuclideanSpace.single i (1 : ℝ)) := by
      ext z; rw [innerSL_apply_apply, EuclideanSpace.inner_single_left]; simp
    rw [hfun]
    exact ContinuousLinearMap.hasFDerivAt _
  have hsum2 := ((hf 0).pow 2).add ((hf 1).pow 2)
  have hsum3 := (hsum2.add ((hf 2).pow 2)).add (hasFDerivAt_const (3 : ℝ) x)
  have hd0 := (hsum3.pow 2).sub (hsum2.const_mul 16)
  have hd : HasFDerivAt torusFun _ x :=
    hd0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by dsimp [torusFun])
  refine hd.congr_fderiv ?_
  ext v
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, nsmul_eq_mul, innerSL_apply_apply,
    InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left,
    RCLike.conj_to_real]
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [torusGrad, show (2 - 1 : ℕ) = 1 from rfl]
  ring

private lemma torusGrad_ne_zero_of_torusFun_eq_zero {x : EuclideanSpace ℝ (Fin 3)}
    (hx : torusFun x = 0) : torusGrad x ≠ 0 := by
  intro h0
  have h0_0 : (torusGrad x).ofLp 0 = 0 := by rw [h0]; rfl
  have h0_1 : (torusGrad x).ofLp 1 = 0 := by rw [h0]; rfl
  have h0_2 : (torusGrad x).ofLp 2 = 0 := by rw [h0]; rfl
  dsimp [torusGrad] at h0_0 h0_1 h0_2
  have hx2 : x.ofLp 2 = 0 := by
    have hs3 : 0 < 4 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 + 3) := by positivity
    exact (mul_eq_zero.mp h0_2).resolve_left hs3.ne'
  dsimp [torusFun] at hx
  by_cases hx0 : x.ofLp 0 = 0 ∧ x.ofLp 1 = 0
  · rw [hx0.1, hx0.2, hx2] at hx
    norm_num at hx
  · have hsum_ne : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 ≠ 0 := fun hs0 ↦ by
      have hsq0 : x.ofLp 0 ^ 2 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
      have hsq1 : x.ofLp 1 ^ 2 = 0 := by nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
      exact hx0 ⟨sq_eq_zero_iff.mp hsq0, sq_eq_zero_iff.mp hsq1⟩
    have hs5 : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 - 5 = 0 := by
      by_cases h0ne : x.ofLp 0 ≠ 0
      · have hm := (mul_eq_zero.mp h0_0).resolve_right h0ne
        linarith
      · have h1ne : x.ofLp 1 ≠ 0 := fun h1 ↦ hx0 ⟨not_not.mp h0ne, h1⟩
        have hm := (mul_eq_zero.mp h0_1).resolve_right h1ne
        linarith
    rw [hx2, zero_pow two_ne_zero, add_zero] at hs5
    have hxy : x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 = 5 := by linarith
    rw [hx2, zero_pow two_ne_zero, add_zero, hxy] at hx
    norm_num at hx

private lemma mem_torus_iff_cyl {x : EuclideanSpace ℝ (Fin 3)} :
    torusFun x ≤ 0 ↔
      (Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) - 2) ^ 2 + x.ofLp 2 ^ 2 ≤ 1 := by
  let r : ℝ := Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hid : torusFun x =
      (r ^ 2 + x.ofLp 2 ^ 2 + 3 + 4 * r) *
        ((r - 2) ^ 2 + x.ofLp 2 ^ 2 - 1) := by
    dsimp [torusFun]
    rw [← hr_sq]
    ring
  have hpos : 0 < r ^ 2 + x.ofLp 2 ^ 2 + 3 + 4 * r := by positivity
  rw [hid]
  exact ⟨fun h ↦ sub_nonpos.mp (nonpos_of_mul_nonpos_right h hpos),
    fun h ↦ mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr h)⟩

private lemma torusFun_hasDerivAt_along_grad (x : EuclideanSpace ℝ (Fin 3)) :
    HasDerivAt (fun s : ℝ ↦ torusFun (x + s • torusGrad x)) (‖torusGrad x‖ ^ 2) 0 := by
  have hline : HasDerivAt (fun s : ℝ ↦ x + s • torusGrad x) (torusGrad x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (torusGrad x)).const_add x
  have hf : HasFDerivAt torusFun
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) (torusGrad x))
      (x + (0 : ℝ) • torusGrad x) := by
    simpa using hasGradientAt_iff_hasFDerivAt.mp (torusFun_hasGradientAt x)
  exact (hf.comp_hasDerivAt 0 hline).congr_deriv (by
    rw [InnerProductSpace.toDual_apply_apply, real_inner_self_eq_norm_sq])

private lemma torus_interior_eq :
    interior {x : EuclideanSpace ℝ (Fin 3) | torusFun x ≤ 0} =
      {x : EuclideanSpace ℝ (Fin 3) | torusFun x < 0} := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {x | torusFun x ≤ 0}
  refine Subset.antisymm (fun x hx ↦ ?_) ?_
  · have hxK : torusFun x ≤ 0 := interior_subset hx
    rcases hxK.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have hgrad_ne : torusGrad x ≠ 0 := torusGrad_ne_zero_of_torusFun_eq_zero heq
      have hderiv_pos : 0 < ‖torusGrad x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne)
      have hderiv := torusFun_hasDerivAt_along_grad x
      have htend : Filter.Tendsto (fun s : ℝ ↦ (torusFun (x + s • torusGrad x) - 0) / s)
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 (‖torusGrad x‖ ^ 2)) := by
        have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun s hs ↦ ne_of_gt hs
        exact ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
          (nhdsWithin_mono 0 hsub)).congr fun s ↦ by simp [slope_def_field, heq]
      have hev_pos : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          0 < torusFun (x + s • torusGrad x) := by
        filter_upwards [htend.eventually (Ioi_mem_nhds hderiv_pos),
          self_mem_nhdsWithin] with s hs_gt hs_pos
        rw [Set.mem_Ioi] at hs_pos
        have hmul : 0 < ((torusFun (x + s • torusGrad x) - 0) / s) * s := mul_pos hs_gt hs_pos
        rwa [div_mul_cancel₀ _ hs_pos.ne', sub_zero] at hmul
      obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      have hev_mem : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Ioi 0),
          x + s • torusGrad x ∈ Metric.ball x r := by
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
        refine ⟨r / ‖torusGrad x‖, div_pos hr_pos (norm_pos_iff.mpr hgrad_ne),
          fun s hs_ball hs_pos ↦ ?_⟩
        rw [Set.mem_Ioi] at hs_pos
        rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hs_ball
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
        exact (lt_div_iff₀ (norm_pos_iff.mpr hgrad_ne)).mp hs_ball
      obtain ⟨s, hs_pos, hs_ball⟩ := (hev_pos.and hev_mem).exists
      have hmemK : torusFun (x + s • torusGrad x) ≤ 0 := interior_subset (hr_sub hs_ball)
      linarith
  · exact interior_maximal (fun _ hx ↦ le_of_lt (show torusFun _ < 0 from hx))
      (isOpen_lt torusFun_contDiff.continuous continuous_const)

private lemma torus_closure_interior_eq :
    closure (interior {x : EuclideanSpace ℝ (Fin 3) | torusFun x ≤ 0}) =
      {x : EuclideanSpace ℝ (Fin 3) | torusFun x ≤ 0} := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {x | torusFun x ≤ 0}
  have hK_closed : IsClosed K := isClosed_le torusFun_contDiff.continuous continuous_const
  refine Subset.antisymm (hK_closed.closure_subset_iff.mpr interior_subset) fun x hx ↦ ?_
  rw [torus_interior_eq]
  have hx' : torusFun x ≤ 0 := hx
  rcases hx'.lt_or_eq with hlt | heq
  · exact subset_closure hlt
  · have hgrad_ne : torusGrad x ≠ 0 := torusGrad_ne_zero_of_torusFun_eq_zero heq
    have hderiv_pos : 0 < ‖torusGrad x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgrad_ne)
    have hderiv := torusFun_hasDerivAt_along_grad x
    have htend : Filter.Tendsto (fun s : ℝ ↦ (torusFun (x + s • torusGrad x) - 0) / s)
        (nhdsWithin 0 (Set.Iio 0)) (𝓝 (‖torusGrad x‖ ^ 2)) := by
      have hsub : Set.Iio (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun s hs ↦ ne_of_lt hs
      exact ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono 0 hsub)).congr fun s ↦ by simp [slope_def_field, heq]
    have hev_neg : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Iio 0),
        torusFun (x + s • torusGrad x) < 0 := by
      filter_upwards [htend.eventually (Ioi_mem_nhds hderiv_pos),
        self_mem_nhdsWithin] with s hs_gt hs_neg
      rw [Set.mem_Iio] at hs_neg
      have hmul : ((torusFun (x + s • torusGrad x) - 0) / s) * s < 0 :=
        mul_neg_of_pos_of_neg hs_gt hs_neg
      rwa [div_mul_cancel₀ _ hs_neg.ne, sub_zero] at hmul
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hev_ball : ∀ᶠ s in nhdsWithin (0 : ℝ) (Set.Iio 0),
        dist x (x + s • torusGrad x) < ε := by
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
      refine ⟨ε / ‖torusGrad x‖, div_pos hε (norm_pos_iff.mpr hgrad_ne),
        fun s hs_ball hs_neg ↦ ?_⟩
      rw [Set.mem_Iio] at hs_neg
      rw [Real.dist_eq, sub_zero] at hs_ball
      rw [dist_self_add_right, norm_smul, Real.norm_eq_abs]
      exact (lt_div_iff₀ (norm_pos_iff.mpr hgrad_ne)).mp hs_ball
    obtain ⟨s, hs_lt, hs_ball⟩ := (hev_neg.and hev_ball).exists
    exact ⟨x + s • torusGrad x, hs_lt, hs_ball⟩

private lemma torus_isPathConnected :
    IsPathConnected {x : EuclideanSpace ℝ (Fin 3) | torusFun x ≤ 0} := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {x | torusFun x ≤ 0}
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
  have hp₀ : p₀ ∈ K := by norm_num [K, torusFun, p₀]
  let ιL : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun u ↦ WithLp.toLp 2 ![u.ofLp 0, u.ofLp 1, 0]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp }
  let ι : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) := ιL
  have hι_cont : Continuous ι := ιL.continuous_of_finiteDimensional
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  have hsph : IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
    isPathConnected_sphere hrank 0 (by norm_num : (0 : ℝ) ≤ 2)
  have hC_pc : IsPathConnected (ι '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 2) :=
    hsph.image' hι_cont.continuousOn
  have hC_sub : ι '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 ⊆ K := by
    rintro _ ⟨u, hu, rfl⟩
    rw [Metric.mem_sphere, dist_zero_right] at hu
    have hsq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 4 := by
      have h := congrArg (· ^ 2) hu
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h
      simp only [Real.norm_eq_abs, sq_abs] at h
      linarith
    change torusFun (ι u) ≤ 0
    simp only [torusFun, ι, ιL, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hsq]
    norm_num
  have hp₀_C : p₀ ∈ ι '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    refine ⟨WithLp.toLp 2 ![2, 0], ?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖WithLp.toLp 2 ![(2 : ℝ), 0]‖ ^ 2 = 2 ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
        simp
      nlinarith [norm_nonneg (WithLp.toLp 2 ![(2 : ℝ), 0])]
    · ext i; fin_cases i <;> simp [ι, ιL, p₀]
  refine ⟨p₀, hp₀, fun x hx ↦ ?_⟩
  have hcyl := mem_torus_iff_cyl.mp hx
  let r : ℝ := Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)
  have hr_sq : r ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := Real.sq_sqrt (by positivity)
  have hr_ge : 1 ≤ r := by nlinarith [sq_nonneg (x.ofLp 2)]
  have hr_pos : 0 < r := by linarith
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2 * x.ofLp 0 / r, 2 * x.ofLp 1 / r]
  have hu_sph : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hsq : ‖u‖ ^ 2 = 4 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp only [u, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hid : (2 * x.ofLp 0 / r) ^ 2 + (2 * x.ofLp 1 / r) ^ 2 =
          4 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) / r ^ 2 := by ring
      rw [hid, ← hr_sq]
      field_simp [hr_pos.ne']
    nlinarith [norm_nonneg u]
  let y : EuclideanSpace ℝ (Fin 3) := ι u
  have hy_C : y ∈ ι '' Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 2 := ⟨u, hu_sph, rfl⟩
  have hxy_joined : JoinedIn K x y := by
    refine ⟨⟨⟨fun t : unitInterval ↦ (1 - (t : ℝ)) • x + (t : ℝ) • y, by fun_prop⟩,
      by simp, by simp⟩, fun t₀ ↦ ?_⟩
    let t : ℝ := t₀
    have ht : t ∈ Icc (0 : ℝ) 1 := ⟨t₀.2.1, t₀.2.2⟩
    change torusFun ((1 - t) • x + t • y) ≤ 0
    rw [mem_torus_iff_cyl]
    let α : ℝ := (1 - t) + 2 * t / r
    have hα_nn : 0 ≤ α := by
      have h1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have h2 : 0 ≤ 2 * t / r := by positivity [ht.1]
      linarith
    have hc0 : ((1 - t) • x + t • y).ofLp 0 = α * x.ofLp 0 := by
      simp [y, ι, ιL, u, α]; ring
    have hc1 : ((1 - t) • x + t • y).ofLp 1 = α * x.ofLp 1 := by
      simp [y, ι, ιL, u, α]; ring
    have hc2 : ((1 - t) • x + t • y).ofLp 2 = (1 - t) * x.ofLp 2 := by
      simp [y, ι, ιL]
    have hrad : Real.sqrt (((1 - t) • x + t • y).ofLp 0 ^ 2 +
        ((1 - t) • x + t • y).ofLp 1 ^ 2) = (1 - t) * r + 2 * t := by
      rw [hc0, hc1, show (α * x.ofLp 0) ^ 2 + (α * x.ofLp 1) ^ 2 =
          α ^ 2 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) by ring,
        ← hr_sq, ← mul_pow, Real.sqrt_sq (mul_nonneg hα_nn (Real.sqrt_nonneg _))]
      dsimp [α]
      rw [show Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) = r from rfl]
      field_simp [hr_pos.ne']
    rw [hrad, hc2]
    have heq : (((1 - t) * r + 2 * t) - 2) ^ 2 + ((1 - t) * x.ofLp 2) ^ 2 =
        (1 - t) ^ 2 * ((r - 2) ^ 2 + x.ofLp 2 ^ 2) := by ring
    rw [heq]
    have h1t_le : (1 - t) ^ 2 ≤ 1 := by
      nlinarith [ht.1, ht.2]
    exact (mul_le_of_le_one_right (sq_nonneg _) hcyl).trans h1t_le
  exact ((hC_pc.joinedIn p₀ hp₀_C y hy_C).mono hC_sub).trans hxy_joined.symm

private noncomputable def torusPlane02 : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).toLinearMap

private noncomputable def torusPlane12 : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).toLinearMap

private noncomputable def torusSliceEquiv02 :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] torusPlane02 where
  toFun y := ⟨WithLp.toLp 2 ![y.ofLp 0, 0, y.ofLp 1], by
    simp [torusPlane02, LinearMap.mem_ker]⟩
  invFun w := WithLp.toLp 2 ![w.1.ofLp 0, w.1.ofLp 2]
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv w := by
    apply Subtype.ext; ext i
    have hw : w.1.ofLp 1 = 0 := by simpa [torusPlane02, LinearMap.mem_ker] using w.2
    fin_cases i <;> simp [hw]
  map_add' y₁ y₂ := by apply Subtype.ext; ext i; fin_cases i <;> simp
  map_smul' c y := by apply Subtype.ext; ext i; fin_cases i <;> simp
  norm_map' y := by
    change ‖WithLp.toLp 2 ![y.ofLp 0, (0 : ℝ), y.ofLp 1]‖ = ‖y‖
    have hsq : ‖WithLp.toLp 2 ![y.ofLp 0, (0 : ℝ), y.ofLp 1]‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def torusSliceEquiv12 :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] torusPlane12 where
  toFun y := ⟨WithLp.toLp 2 ![0, y.ofLp 0, y.ofLp 1], by
    simp [torusPlane12, LinearMap.mem_ker]⟩
  invFun w := WithLp.toLp 2 ![w.1.ofLp 1, w.1.ofLp 2]
  left_inv y := by ext i; fin_cases i <;> rfl
  right_inv w := by
    apply Subtype.ext; ext i
    have hw : w.1.ofLp 0 = 0 := by simpa [torusPlane12, LinearMap.mem_ker] using w.2
    fin_cases i <;> simp [hw]
  map_add' y₁ y₂ := by apply Subtype.ext; ext i; fin_cases i <;> simp
  map_smul' c y := by apply Subtype.ext; ext i; fin_cases i <;> simp
  norm_map' y := by
    change ‖WithLp.toLp 2 ![(0 : ℝ), y.ofLp 0, y.ofLp 1]‖ = ‖y‖
    have hsq : ‖WithLp.toLp 2 ![(0 : ℝ), y.ofLp 0, y.ofLp 1]‖ ^ 2 = ‖y‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [Real.norm_eq_abs, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma hasDerivAt_comp_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : E → ℝ} {y₀ v : E} (hρ : DifferentiableAt ℝ ρ y₀) :
    HasDerivAt (fun t : ℝ ↦ ρ (y₀ + t • v)) ((fderiv ℝ ρ y₀) v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ y₀ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y₀
  have hf : HasFDerivAt ρ (fderiv ℝ ρ y₀) (y₀ + (0 : ℝ) • v) := by
    simpa using hρ.hasFDerivAt
  exact hf.comp_hasDerivAt 0 hline

/-- **Erratum 5 (`CHORDS-proc1.tex:139-142`, `\label{R:R}`)**: Without assuming convexity, a
smooth compact connected body $K \subset \mathbb{R}^3$ satisfying every geometric hypothesis of
Conjecture 1.1 (`CHORDS-proc1.tex:135-137`, namely compactness, nonempty interior, connectedness,
$K = \overline{\mathrm{int}(K)}$, and $C^\infty$ boundary regularity
`EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞) (interior K)` — in fact even
$C^\omega$ regularity `HasSmoothBoundary ⊤ (interior K)`) can fail to inherit either
connectedness or boundary smoothness on $2$-dimensional affine sections through interior points,
as exhibited by the smooth solid torus
$K = \{x \in \mathbb{R}^3 \mid (\|x\|^2 + 3)^2 - 16(x_0^2 + x_1^2) \le 0\}$, which admits a
$2$-dimensional slice failing `EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞)`
(indeed failing even $C^1$ local defining functions at the nodal point $(1, 0, 0)$). -/
theorem erratum_remark_k_sections_nonconvex_torus :
    let K : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x | (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 + 3) ^ 2 -
        16 * (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) ≤ 0}
    IsCompact K ∧ (interior K).Nonempty ∧ IsConnected K ∧ closure (interior K) = K ∧
      EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞) (interior K) ∧
      ¬ Convex ℝ K ∧
      (∃ (p : EuclideanSpace ℝ (Fin 3)) (W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
          (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] W),
        p ∈ interior K ∧ Module.finrank ℝ W = 2 ∧
          ¬ IsConnected (Convex.twoDimAffineSection K p W) ∧
          ¬ IsConnected {y : EuclideanSpace ℝ (Fin 2) | p + (e y : EuclideanSpace ℝ (Fin 3)) ∈ K}) ∧
      (∃ (p : EuclideanSpace ℝ (Fin 3)) (W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
          (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] W),
        p ∈ interior K ∧ Module.finrank ℝ W = 2 ∧
          ¬ EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞)
            (interior {y : EuclideanSpace ℝ (Fin 2) |
              p + (e y : EuclideanSpace ℝ (Fin 3)) ∈ K})) := by
  let K : Set (EuclideanSpace ℝ (Fin 3)) := {x | torusFun x ≤ 0}
  have hK_closed : IsClosed K := isClosed_le torusFun_contDiff.continuous continuous_const
  have hK_sub : K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3 := fun x hx ↦ by
    have hcyl := mem_torus_iff_cyl.mp hx
    let r : ℝ := Real.sqrt (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2)
    have hr_sq : r ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 := Real.sq_sqrt (by positivity)
    have hr_le : r ≤ 3 := by nlinarith [sq_nonneg (x.ofLp 2)]
    have hnorm_sq : ‖x‖ ^ 2 ≤ (3 : ℝ) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
      simp only [Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg r]
    rw [Metric.mem_closedBall, dist_zero_right]
    nlinarith [norm_nonneg x]
  have hK_compact : IsCompact K := (isCompact_closedBall 0 3).of_isClosed_subset hK_closed hK_sub
  let p₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(2 : ℝ), 0, 0]
  have hp₀_int : p₀ ∈ interior K := by
    rw [show K = {x | torusFun x ≤ 0} from rfl, torus_interior_eq]
    norm_num [torusFun, p₀]
  have hK_ne : (interior K).Nonempty := ⟨p₀, hp₀_int⟩
  have hK_conn : IsConnected K := torus_isPathConnected.isConnected
  have hK_cl : closure (interior K) = K := torus_closure_interior_eq
  have hK_smooth_omega : EuclideanGeometry.HasSmoothBoundary (⊤ : WithTop ℕ∞) (interior K) := by
    refine ⟨isOpen_interior, fun x hx ↦ ⟨hx, Set.univ, torusFun, isOpen_univ, mem_univ x,
      torusFun_contDiff.contDiffOn, ?_, fun y _ ↦ ?_⟩⟩
    · have hxK : x ∈ K := by
        rw [← hK_cl]
        exact hx.1
      have hx_not_int : x ∉ interior K := by
        simpa [interior_interior] using hx.2
      have hx0 : torusFun x = 0 := by
        have hle : torusFun x ≤ 0 := hxK
        have hnlt : ¬ torusFun x < 0 := fun hlt ↦ hx_not_int (by
          rw [show K = {z | torusFun z ≤ 0} from rfl, torus_interior_eq]; exact hlt)
        linarith
      rw [(torusFun_hasGradientAt x).gradient]
      exact torusGrad_ne_zero_of_torusFun_eq_zero hx0
    · rw [show K = {z | torusFun z ≤ 0} from rfl, torus_interior_eq]
      rfl
  have hK_smooth :
      EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞) (interior K) :=
    hK_smooth_omega.of_le le_top
  have hK_not_conv : ¬ Convex ℝ K := fun hconv ↦ by
    let q₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(-2 : ℝ), 0, 0]
    have hp₀_K : p₀ ∈ K := interior_subset hp₀_int
    have hq₀_K : q₀ ∈ K := by norm_num [K, torusFun, q₀]
    have hmid : ((1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • q₀) ∈ K :=
      hconv hp₀_K hq₀_K (by norm_num) (by norm_num) (by norm_num)
    have hzero : (1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • q₀ = 0 := by
      ext i; fin_cases i <;> simp [p₀, q₀]
    rw [hzero] at hmid
    norm_num [K, torusFun] at hmid
  have hdisconn_wit :
      ∃ (p : EuclideanSpace ℝ (Fin 3)) (W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
          (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] W),
        p ∈ interior K ∧ Module.finrank ℝ W = 2 ∧
          ¬ IsConnected (Convex.twoDimAffineSection K p W) ∧
          ¬ IsConnected {y : EuclideanSpace ℝ (Fin 2) |
            p + (e y : EuclideanSpace ℝ (Fin 3)) ∈ K} := by
    let K₀₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y | p₀ + (torusSliceEquiv02 y : EuclideanSpace ℝ (Fin 3)) ∈ K}
    have hnot_K₀₂ : ¬ IsConnected K₀₂ := by
      intro hconn
      let U₁ : Set (EuclideanSpace ℝ (Fin 2)) := {y | -2 < y.ofLp 0}
      let U₂ : Set (EuclideanSpace ℝ (Fin 2)) := {y | y.ofLp 0 < -2}
      have hU₁ : IsOpen U₁ :=
        isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous
      have hU₂ : IsOpen U₂ :=
        isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).continuous continuous_const
      have hsub : K₀₂ ⊆ U₁ ∪ U₂ := fun y hy ↦ by
        by_cases heq : y.ofLp 0 = -2
        · exfalso
          let z := p₀ + (torusSliceEquiv02 y : EuclideanSpace ℝ (Fin 3))
          have hy' : torusFun z ≤ 0 := hy
          have hz0 : z.ofLp 0 = 0 := by simp [z, p₀, torusSliceEquiv02, heq]
          have hz1 : z.ofLp 1 = 0 := by simp [z, p₀, torusSliceEquiv02]
          dsimp only [torusFun] at hy'
          rw [hz0, hz1] at hy'
          nlinarith [sq_nonneg (z.ofLp 2)]
        · rcases lt_or_gt_of_ne heq with hlt | hgt
          · exact Or.inr hlt
          · exact Or.inl hgt
      have hne1 : (K₀₂ ∩ U₁).Nonempty := ⟨0, by
        refine ⟨?_, by simp [U₁]⟩
        change p₀ + (torusSliceEquiv02 0 : EuclideanSpace ℝ (Fin 3)) ∈ K
        simpa [map_zero] using interior_subset hp₀_int⟩
      have hne2 : (K₀₂ ∩ U₂).Nonempty := ⟨WithLp.toLp 2 ![(-4 : ℝ), 0], by
        refine ⟨?_, by simp [U₂]; norm_num⟩
        change torusFun (p₀ + (torusSliceEquiv02 (WithLp.toLp 2 ![(-4 : ℝ), 0]) :
          EuclideanSpace ℝ (Fin 3))) ≤ 0
        have heq : p₀ + (torusSliceEquiv02 (WithLp.toLp 2 ![(-4 : ℝ), 0]) :
            EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![(-2 : ℝ), 0, 0] := by
          ext i; fin_cases i <;> simp [p₀, torusSliceEquiv02]; norm_num
        rw [heq]
        norm_num [torusFun]⟩
      obtain ⟨y, _, hy1, hy2⟩ := hconn.isPreconnected U₁ U₂ hU₁ hU₂ hsub hne1 hne2
      change -2 < y.ofLp 0 at hy1
      change y.ofLp 0 < -2 at hy2
      linarith
    refine ⟨p₀, torusPlane02, torusSliceEquiv02, hp₀_int, ?_, fun hsec ↦ hnot_K₀₂ ?_, hnot_K₀₂⟩
    · rw [← torusSliceEquiv02.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    · have himg : torusSliceEquiv02.symm '' Convex.twoDimAffineSection K p₀ torusPlane02 = K₀₂ := by
        ext y
        simp only [Set.mem_image, Convex.mem_twoDimAffineSection_iff, K₀₂]
        constructor
        · rintro ⟨w, hw, rfl⟩
          simpa using hw
        · intro hy
          exact ⟨torusSliceEquiv02 y, hy, torusSliceEquiv02.symm_apply_apply y⟩
      rw [← himg]
      exact hsec.image _ torusSliceEquiv02.symm.continuous.continuousOn
  have hnonsmooth_wit :
      ∃ (p : EuclideanSpace ℝ (Fin 3)) (W : Submodule ℝ (EuclideanSpace ℝ (Fin 3)))
          (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] W),
        p ∈ interior K ∧ Module.finrank ℝ W = 2 ∧
          ¬ EuclideanGeometry.HasSmoothBoundary ((⊤ : ℕ∞) : WithTop ℕ∞)
            (interior {y : EuclideanSpace ℝ (Fin 2) |
              p + (e y : EuclideanSpace ℝ (Fin 3)) ∈ K}) := by
    let p₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![(1 : ℝ), Real.sqrt 3, 0]
    have hp₁_int : p₁ ∈ interior K := by
      rw [show K = {x | torusFun x ≤ 0} from rfl, torus_interior_eq]
      change torusFun p₁ < 0
      dsimp only [torusFun, p₁]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    let K₁₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y | p₁ + (torusSliceEquiv12 y : EuclideanSpace ℝ (Fin 3)) ∈ K}
    let u : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun y ↦ torusFun (p₁ + (torusSliceEquiv12 y : EuclideanSpace ℝ (Fin 3)))
    have hu_cont : Continuous u := by
      have hlin : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
          p₁ + (torusSliceEquiv12 y : EuclideanSpace ℝ (Fin 3))) :=
        continuous_const.add (torusPlane12.subtypeL.continuous.comp torusSliceEquiv12.continuous)
      exact torusFun_contDiff.continuous.comp hlin
    have hO_sub : {y : EuclideanSpace ℝ (Fin 2) | u y < 0} ⊆ interior K₁₂ :=
      interior_maximal (fun _ hy ↦ le_of_lt (show u _ < 0 from hy))
        (isOpen_lt hu_cont continuous_const)
    let y_star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-Real.sqrt 3, (0 : ℝ)]
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hu_e₀ : ∀ t : ℝ, u (y_star + t • e₀) = t ^ 4 - 8 * t ^ 2 := fun t ↦ by
      have hpt : p₁ + (torusSliceEquiv12 (y_star + t • e₀) : EuclideanSpace ℝ (Fin 3)) =
          WithLp.toLp 2 ![(1 : ℝ), t, 0] := by
        ext i; fin_cases i <;> simp [p₁, torusSliceEquiv12, y_star, e₀]
      change torusFun (p₁ + (torusSliceEquiv12 (y_star + t • e₀) :
        EuclideanSpace ℝ (Fin 3))) = t ^ 4 - 8 * t ^ 2
      rw [hpt]
      dsimp only [torusFun]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hu_e₁ : ∀ s : ℝ, u (y_star + s • e₁) = s ^ 4 + 8 * s ^ 2 := fun s ↦ by
      have hpt : p₁ + (torusSliceEquiv12 (y_star + s • e₁) : EuclideanSpace ℝ (Fin 3)) =
          WithLp.toLp 2 ![(1 : ℝ), 0, s] := by
        ext i; fin_cases i <;> simp [p₁, torusSliceEquiv12, y_star, e₁]
      change torusFun (p₁ + (torusSliceEquiv12 (y_star + s • e₁) :
        EuclideanSpace ℝ (Fin 3))) = s ^ 4 + 8 * s ^ 2
      rw [hpt]
      dsimp only [torusFun]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hmem_e₀ : ∀ t : ℝ, t ≠ 0 → |t| < 2 → y_star + t • e₀ ∈ interior K₁₂ :=
      fun t ht0 ht2 ↦ hO_sub <| by
        change u (y_star + t • e₀) < 0
        rw [hu_e₀]
        have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_ne_zero ht0
        have ht_sq_lt : t ^ 2 < 4 := by nlinarith [abs_lt.mp ht2]
        nlinarith
    have hnot_e₁ : ∀ s : ℝ, s ≠ 0 → y_star + s • e₁ ∉ K₁₂ := fun s hs hmem ↦ by
      change u (y_star + s • e₁) ≤ 0 at hmem
      rw [hu_e₁] at hmem
      have hs_sq_pos : 0 < s ^ 2 := sq_pos_of_ne_zero hs
      nlinarith [sq_nonneg (s ^ 2)]
    have hy_cl : y_star ∈ closure (interior K₁₂) := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let t : ℝ := min (ε / 2) 1
      have ht_pos : 0 < t := lt_min (half_pos hε) one_pos
      have ht2 : |t| < 2 := by
        rw [abs_of_pos ht_pos]
        exact (min_le_right _ _).trans_lt (by norm_num)
      refine ⟨y_star + t • e₀, hmem_e₀ t ht_pos.ne' ht2, ?_⟩
      rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have he₀ : ‖e₀‖ = 1 := by simp [e₀]
      rw [he₀, mul_one]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    have hy_not_int : y_star ∉ interior (interior K₁₂) := fun hy ↦ by
      rw [interior_interior] at hy
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y_star hy
      let s : ℝ := r / 2
      have hs_pos : 0 < s := half_pos hr
      have hs_ball : y_star + s • e₁ ∈ Metric.ball y_star r := by
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hs_pos.le]
        have he₁ : ‖e₁‖ = 1 := by simp [e₁]
        rw [he₁, mul_one]
        exact half_lt_self hr
      exact hnot_e₁ s hs_pos.ne' (interior_subset (hball hs_ball))
    have hy_fr : y_star ∈ frontier (interior K₁₂) := ⟨hy_cl, hy_not_int⟩
    refine ⟨p₁, torusPlane12, torusSliceEquiv12, hp₁_int, ?_, fun hSm ↦ ?_⟩
    · rw [← torusSliceEquiv12.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
    · obtain ⟨_, U, ρ, hU, hyU, hρ_cd, hρ_grad, hρ_iff⟩ :=
        (EuclideanGeometry.hasSmoothBoundary_iff.mp hSm).2 y_star hy_fr
      have hdef :
          EuclideanGeometry.IsLocalDefiningFun ((⊤ : ℕ∞) : WithTop ℕ∞) (interior K₁₂)
            U ρ y_star :=
        ⟨hU, hyU, hρ_cd, hρ_grad, hρ_iff⟩
      have h1le : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by
        exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤)
      have hρ0 : ρ y_star = 0 := hdef.eq_zero_at h1le isOpen_interior hy_fr
      have hρ_diff : DifferentiableAt ℝ ρ y_star :=
        ((hρ_cd.of_le h1le).differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hyU)
      have hmax0 : IsLocalMax (fun t : ℝ ↦ ρ (y_star + t • e₀)) 0 := by
        have hcont0 : Continuous (fun t : ℝ ↦ y_star + t • e₀) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have htend0 : Filter.Tendsto (fun t : ℝ ↦ y_star + t • e₀) (𝓝 (0 : ℝ)) (𝓝 y_star) := by
          simpa using hcont0.tendsto (0 : ℝ)
        have hev_U : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), y_star + t • e₀ ∈ U :=
          htend0.eventually (hU.mem_nhds hyU)
        have hev_ball : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t ∈ Metric.ball (0 : ℝ) 2 :=
          Metric.ball_mem_nhds 0 (by norm_num)
        filter_upwards [hev_U, hev_ball] with t htU htball
        simp only [zero_smul, add_zero]
        by_cases ht0 : t = 0
        · simp [ht0]
        · have ht2 : |t| < 2 := by simpa [Metric.mem_ball, Real.dist_eq] using htball
          exact ((hρ_iff _ htU).mp (hmem_e₀ t ht0 ht2)).le.trans_eq hρ0.symm
      have hmin1 : IsLocalMin (fun s : ℝ ↦ ρ (y_star + s • e₁)) 0 := by
        have hcont1 : Continuous (fun s : ℝ ↦ y_star + s • e₁) :=
          continuous_const.add (continuous_id.smul continuous_const)
        have htend1 : Filter.Tendsto (fun s : ℝ ↦ y_star + s • e₁) (𝓝 (0 : ℝ)) (𝓝 y_star) := by
          simpa using hcont1.tendsto (0 : ℝ)
        have hev_U : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), y_star + s • e₁ ∈ U :=
          htend1.eventually (hU.mem_nhds hyU)
        filter_upwards [hev_U] with s hsU
        simp only [zero_smul, add_zero]
        by_cases hs0 : s = 0
        · simp [hs0]
        · have hs_not_int : y_star + s • e₁ ∉ interior K₁₂ :=
            fun hmem ↦ hnot_e₁ s hs0 (interior_subset hmem)
          have hnot_lt : ¬ ρ (y_star + s • e₁) < 0 := fun hlt ↦
            hs_not_int ((hρ_iff _ hsU).mpr hlt)
          linarith
      have hfd0 : (fderiv ℝ ρ y_star) e₀ = 0 :=
        hmax0.hasDerivAt_eq_zero (hasDerivAt_comp_line hρ_diff)
      have hfd1 : (fderiv ℝ ρ y_star) e₁ = 0 :=
        hmin1.hasDerivAt_eq_zero (hasDerivAt_comp_line hρ_diff)
      have hfd_zero : fderiv ℝ ρ y_star = 0 := by
        ext v
        have hv : v = v.ofLp 0 • e₀ + v.ofLp 1 • e₁ := by
          ext i; fin_cases i <;> simp [e₀, e₁]
        conv_lhs => rw [hv, map_add, map_smul, map_smul, hfd0, hfd1]
        simp
      have hgrad0 : ∇ ρ y_star = 0 := by
        rw [gradient, hfd_zero, map_zero]
      exact hρ_grad hgrad0
  exact ⟨hK_compact, hK_ne, hK_conn, hK_cl, hK_smooth, hK_not_conv, hdisconn_wit, hnonsmooth_wit⟩

end ErratumRemarkKSections

end Papers.arxiv_2102_12275

