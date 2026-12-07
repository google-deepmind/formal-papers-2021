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

public import Papers.arxiv_2105_00355.SemigroupCauchy

/-!
# Cauchy Problems of Lévy–Leblond Type (Section 4.3, Theorem 4.2, and Figure 2)

Formalization of Section 4.3 (`Theorem 4.2` / `LevyLeblondSolutions`, eqs.
`HarmonicConjugatesTheta`, `CauchyFractionalDiracAlpha`, `CauchyFractionalRLt`,
`CauchySemidiscreteComponentsAlpha`, `CauchySemidiscreteComponentsAlphaRL`, and Figure 2 /
`MainResultsPicture`) of Nelson Faustino, *On fractional semidiscrete Dirac operators of
Lévy-Leblond type* (`arXiv:2105.00355v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2105_00355.levyLeblondAnsatz`,
  `Papers.arxiv_2105_00355.levyLeblondSemigroup`,
  `Papers.arxiv_2105_00355.levyLeblondSolution`: the Witt ansatz
  $\Phi_0 = \mathfrak{f}^\dagger\mathfrak{f}\,\iota(\Phi_0^{[0]}) +
  \mathfrak{f}^\dagger\,\iota(\Phi_0^{[2]})$, analytic semigroup orbit
  $\Phi(x, t) = \exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi_0(x)$, and harmonic-conjugate
  solution $\Psi(x, t) = \Phi(x, t) - \mathfrak{f} e^{i\theta} D_h \Phi(x, t)$.
* `Papers.arxiv_2105_00355.discreteDirac_wittF_mul_wittFDag`,
  `Papers.arxiv_2105_00355.levyLeblondSemigroup_eq_witt`,
  `Papers.arxiv_2105_00355.levyLeblondSolution_wittComp`,
  `Papers.arxiv_2105_00355.levyLeblondSolution_eq_wittSum`,
  `Papers.arxiv_2105_00355.levyLeblondSolution_zero_t`: commutation with $\mathfrak{f}
  \mathfrak{f}^\dagger$, Witt-component decomposition matching Figure 2, and initial condition.
* `Papers.arxiv_2105_00355.summable_norm_wittComp_levyLeblondSolution`,
  `Papers.arxiv_2105_00355.differentiableAt_wittComp_levyLeblondSolution`,
  `Papers.arxiv_2105_00355.summable_norm_deriv_wittComp_levyLeblondSolution`,
  `Papers.arxiv_2105_00355.isRiemannLiouvilleRegularAt_wittComp_levyLeblondSolution`:
  $\ell_1$ summability, differentiability, and right-sided Riemann–Liouville regularity of all
  four Witt components of $\Psi$.
* `Papers.arxiv_2105_00355.levyLeblondSolutions_spaceFractional`,
  `Papers.arxiv_2105_00355.levyLeblondSolutions_timeFractional`,
  `Papers.arxiv_2105_00355.levyLeblondSolutions`,
  `Papers.arxiv_2105_00355.levyLeblondSolutions_of_two_le`: **Theorem 4.2** for both
  space-fractional and time-fractional Lévy–Leblond Cauchy problems, including the unconditional
  $n \ge 2$ theorem.
* `Papers.arxiv_2105_00355.levyLeblondSolutions_rl_integral_not_integrable_counterexample`:
  propagation of the $n = 1, \alpha = 4/5$ non-integrability counterexample to Theorem 4.2.
* `Papers.arxiv_2105_00355.levyLeblondSolutions_nonvacuous_two_dim`: non-degenerate
  intended-domain joint-satisfiability witness in dimension $n = 2$.

## Source correspondence

* Section 4.3, Theorem 4.2 (`LevyLeblondSolutions`), eqs. `HarmonicConjugatesTheta`,
  `CauchyFractionalDiracAlpha`, `CauchyFractionalRLt`, `CauchySemidiscreteComponentsAlpha`,
  `CauchySemidiscreteComponentsAlphaRL`, and Figure 2 (`MainResultsPicture`,
  `LevyLeblond_Preprint.tex:838-968`): `levyLeblondAnsatz`, `levyLeblondSemigroup`,
  `levyLeblondSolution`, `discreteDirac_wittF_mul_wittFDag`, `levyLeblondSemigroup_eq_witt`,
  `levyLeblondSolution_wittComp`, `levyLeblondSolution_eq_wittSum`, `levyLeblondSolution_zero_t`,
  `levyLeblondSolutions_spaceFractional`, `levyLeblondSolutions_timeFractional`,
  `levyLeblondSolutions`, `levyLeblondSolutions_of_two_le`.

## Formalization Notes

* Section 4.3, Theorem 4.2 (`LevyLeblond_Preprint.tex:869-876`, `arXiv:2105.00355v2`): the
  time-fractional Lévy–Leblond Cauchy problem inherits the $n = 1$ right-sided Riemann–Liouville
  tail-integral divergence from Theorem 4.1 (`Erratum 5`). For $n = 1$, $h > 0$, $\alpha = 4/5$,
  $\theta = 0$, $\Phi_0^{[0]} = \delta_0 \otimes 1$, and $\Phi_0^{[2]} = 0$, the tail integral
  of $\Psi(0, \cdot)$ and of its $0$-th Witt component diverges
  (`levyLeblondSolutions_rl_integral_not_integrable_counterexample`). The space-fractional Cauchy
  problem holds unconditionally for all $n \ge 1$ (`levyLeblondSolutions_spaceFractional`), the
  time-fractional problem holds under `SemigroupTimeFractionalAdmissible`
  (`levyLeblondSolutions_timeFractional`, `levyLeblondSolutions`), and both hold unconditionally
  for every $n \ge 2$ (`levyLeblondSolutions_of_two_le`).
-/

public section
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff
namespace Papers.arxiv_2105_00355

open MeasureTheory Filter Set

private abbrev ClN (n : ℕ) := ClComplex n n
private abbrev ClS (n : ℕ) := ClComplex (n + 1) (n + 1)
private abbrev Lat (n : ℕ) (h : ℝ) := latticeSubgroup n h

/-! ### 1. Ansatz and Lévy–Leblond Solution Constructions -/

/-- Witt initial-data ansatz
$\Phi_0(x) = \mathfrak{f}^\dagger \mathfrak{f}\,\iota(\Phi_0^{[0]}(x)) +
\mathfrak{f}^\dagger\,\iota(\Phi_0^{[2]}(x))$. -/
noncomputable def levyLeblondAnsatz {n : ℕ} {h : ℝ}
    (Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n)
    (x : latticeSubgroup n h) : ClComplex (n + 1) (n + 1) :=
  wittFDag n * wittF n * embedSpatial n (Φ₀0 x) + wittFDag n * embedSpatial n (Φ₀2 x)

/-- Unfolding equation for `levyLeblondAnsatz`. -/
theorem levyLeblondAnsatz_def {n : ℕ} {h : ℝ}
    (Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) :
    levyLeblondAnsatz Φ₀0 Φ₀2 x =
      wittFDag n * wittF n * embedSpatial n (Φ₀0 x) + wittFDag n * embedSpatial n (Φ₀2 x) := by
  rfl

@[simp, grind =] theorem levyLeblondAnsatz_apply {n : ℕ} {h : ℝ}
    (Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n) (x : latticeSubgroup n h) :
    levyLeblondAnsatz Φ₀0 Φ₀2 x =
      wittFDag n * wittF n * embedSpatial n (Φ₀0 x) + wittFDag n * embedSpatial n (Φ₀2 x) := by
  rfl

/-- Analytic semigroup orbit $\Phi(x, t) = \exp(-t e^{i\theta}(-\Delta_h)^\alpha)\Phi_0(x)$
applied to `levyLeblondAnsatz Φ₀0 Φ₀2`. -/
noncomputable def levyLeblondSemigroup {n : ℕ} (h α θ : ℝ)
    (Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n)
    (x : latticeSubgroup n h) (t : ℝ) : ClComplex (n + 1) (n + 1) :=
  fractionalSemigroup h α θ t (levyLeblondAnsatz Φ₀0 Φ₀2) x

/-- Unfolding equation for `levyLeblondSemigroup`. -/
theorem levyLeblondSemigroup_def {n : ℕ} (h α θ : ℝ)
    (Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n)
    (x : latticeSubgroup n h) (t : ℝ) :
    levyLeblondSemigroup h α θ Φ₀0 Φ₀2 x t =
      fractionalSemigroup h α θ t (levyLeblondAnsatz Φ₀0 Φ₀2) x := by
  rfl

@[simp, grind =] theorem levyLeblondSemigroup_apply {n : ℕ} (h α θ : ℝ)
    (Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n)
    (x : latticeSubgroup n h) (t : ℝ) :
    levyLeblondSemigroup h α θ Φ₀0 Φ₀2 x t =
      fractionalSemigroup h α θ t (levyLeblondAnsatz Φ₀0 Φ₀2) x := by
  rfl

/-- Harmonic-conjugate solution
$\Psi(x, t) = \Phi(x, t) - \mathfrak{f} e^{i\theta} D_h \Phi(x, t)$ of the fractional
Lévy–Leblond Cauchy problems. -/
noncomputable def levyLeblondSolution {n : ℕ} (h α θ : ℝ)
    (Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n)
    (x : latticeSubgroup n h) (t : ℝ) : ClComplex (n + 1) (n + 1) :=
  levyLeblondSemigroup h α θ Φ₀0 Φ₀2 x t -
    wittF n * (Complex.exp (Complex.I * θ) •
      discreteDirac h (fun y ↦ levyLeblondSemigroup h α θ Φ₀0 Φ₀2 y t) x)

/-- Unfolding equation for `levyLeblondSolution`. -/
theorem levyLeblondSolution_def {n : ℕ} (h α θ : ℝ)
    (Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n)
    (x : latticeSubgroup n h) (t : ℝ) :
    levyLeblondSolution h α θ Φ₀0 Φ₀2 x t =
      levyLeblondSemigroup h α θ Φ₀0 Φ₀2 x t -
        wittF n * (Complex.exp (Complex.I * θ) •
          discreteDirac h (fun y ↦ levyLeblondSemigroup h α θ Φ₀0 Φ₀2 y t) x) := by
  rfl

@[simp, grind =] theorem levyLeblondSolution_apply {n : ℕ} (h α θ : ℝ)
    (Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n)
    (x : latticeSubgroup n h) (t : ℝ) :
    levyLeblondSolution h α θ Φ₀0 Φ₀2 x t =
      levyLeblondSemigroup h α θ Φ₀0 Φ₀2 x t -
        wittF n * (Complex.exp (Complex.I * θ) •
          discreteDirac h (fun y ↦ levyLeblondSemigroup h α θ Φ₀0 Φ₀2 y t) x) := by
  rfl

/-- Scalar extraction identity showing $\mathfrak{f}(e^{i\theta} D_h \Phi) =
e^{i\theta}(\mathfrak{f} D_h \Phi)$ in `levyLeblondSolution`. -/
theorem levyLeblondSolution_eq_sub_smul {n : ℕ} (h α θ : ℝ)
    (Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n)
    (x : latticeSubgroup n h) (t : ℝ) :
    levyLeblondSolution h α θ Φ₀0 Φ₀2 x t =
      levyLeblondSemigroup h α θ Φ₀0 Φ₀2 x t -
        Complex.exp (Complex.I * θ) •
          (wittF n * discreteDirac h (fun y ↦ levyLeblondSemigroup h α θ Φ₀0 Φ₀2 y t) x) := by
  rw [levyLeblondSolution_def, mul_smul_comm]

/-! ### 2. Commutation and Witt-Component Decomposition -/

/-- Commutation $D_h(\mathfrak{f}\mathfrak{f}^\dagger \Psi) =
\mathfrak{f}\mathfrak{f}^\dagger D_h \Psi$, complementing `wittF_mul_discreteDirac` and
`wittFDag_mul_discreteDirac`. -/
theorem discreteDirac_wittF_mul_wittFDag {n : ℕ} (h : ℝ)
    (Ψ : latticeSubgroup n h → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h) :
    discreteDirac h (fun y ↦ (wittF n * wittFDag n) * Ψ y) x =
      (wittF n * wittFDag n) * discreteDirac h Ψ x :=
  (wittF_mul_wittFDag_mul_discreteDirac h Ψ x).symm

private lemma wittFDag_mul_wittF_eq_one_sub (n : ℕ) :
    wittFDag n * wittF n = 1 - wittF n * wittFDag n :=
  eq_sub_of_add_eq' (wittF_mul_wittFDag_add n)

private lemma wittComp_levyLeblondAnsatz {n : ℕ} {h : ℝ}
    (Φ₀0 Φ₀2 : Lat n h → ClN n) (x : Lat n h) :
    wittComp n 0 (levyLeblondAnsatz Φ₀0 Φ₀2 x) = Φ₀0 x ∧
    wittComp n 1 (levyLeblondAnsatz Φ₀0 Φ₀2 x) = 0 ∧
    wittComp n 2 (levyLeblondAnsatz Φ₀0 Φ₀2 x) = Φ₀2 x ∧
    wittComp n 3 (levyLeblondAnsatz Φ₀0 Φ₀2 x) = -Φ₀0 x := by
  have hrew : levyLeblondAnsatz Φ₀0 Φ₀2 x =
      embedSpatial n (Φ₀0 x) - wittF n * wittFDag n * embedSpatial n (Φ₀0 x) +
        wittFDag n * embedSpatial n (Φ₀2 x) := by
    rw [levyLeblondAnsatz_def, wittFDag_mul_wittF_eq_one_sub, sub_mul, one_mul]
  rw [hrew]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- $\ell_1$ summability of `levyLeblondAnsatz Φ₀0 Φ₀2` from $\ell_1$ summability of its spatial
components. -/
theorem summable_norm_levyLeblondAnsatz {n : ℕ} {h : ℝ}
    {Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n}
    (hΦ₀0 : Summable (fun x ↦ ‖Φ₀0 x‖)) (hΦ₀2 : Summable (fun x ↦ ‖Φ₀2 x‖)) :
    Summable (fun x : latticeSubgroup n h ↦ ‖levyLeblondAnsatz Φ₀0 Φ₀2 x‖) := by
  have hle (a : ClS n) (v : ClN n) : ‖a * embedSpatial n v‖ ≤ ‖clMulLeftCLM a‖ * ‖v‖ := by
    simpa [clMulLeftCLM_apply] using (clMulLeftCLM a).le_opNorm (embedSpatial n v)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_)
    ((hΦ₀0.mul_left ‖clMulLeftCLM (wittFDag n * wittF n)‖).add
      (hΦ₀2.mul_left ‖clMulLeftCLM (wittFDag n)‖))
  rw [levyLeblondAnsatz_def]
  exact (norm_add_le _ _).trans (add_le_add (hle _ _) (hle _ _))

private lemma fractionalSemigroup_zero_fun {n : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ t : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    (x : Lat n h) :
    fractionalSemigroup h α θ t (fun _ : Lat n h ↦ (0 : E)) x = 0 := by
  have hz : Summable (fun _ : Lat n h ↦ ‖(0 : E)‖) := by simp
  have hmap := map_fractionalSemigroup_of_summable hα θ t (0 : E →L[ℂ] E) hz x
  simpa only [zero_apply] using hmap.symm

private lemma fractionalSemigroup_neg_fun {n : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ t : ℝ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    {Φ : Lat n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖)) (x : Lat n h) :
    fractionalSemigroup h α θ t (fun y ↦ -Φ y) x = -fractionalSemigroup h α θ t Φ x := by
  have hmap := map_fractionalSemigroup_of_summable hα θ t (-ContinuousLinearMap.id ℂ E) hΦ x
  simpa only [neg_apply, ContinuousLinearMap.id_apply] using hmap.symm

/-- Witt decomposition of the analytic semigroup orbit $\Phi(x, t) =
\mathfrak{f}^\dagger\mathfrak{f}\,\iota(\Psi^{[0]}(x, t)) +
\mathfrak{f}^\dagger\,\iota(\Psi^{[2]}(x, t))$. -/
theorem levyLeblondSemigroup_eq_witt {n : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ : ℝ)
    {Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n}
    (hΦ₀0 : Summable (fun x ↦ ‖Φ₀0 x‖)) (hΦ₀2 : Summable (fun x ↦ ‖Φ₀2 x‖))
    (x : latticeSubgroup n h) (t : ℝ) :
    levyLeblondSemigroup h α θ Φ₀0 Φ₀2 x t =
      wittFDag n * wittF n * embedSpatial n (fractionalSemigroup h α θ t Φ₀0 x) +
        wittFDag n * embedSpatial n (fractionalSemigroup h α θ t Φ₀2 x) := by
  have hAns := summable_norm_levyLeblondAnsatz hΦ₀0 hΦ₀2
  rw [eq_iff_forall_wittComp_eq]
  intro m
  rw [levyLeblondSemigroup_def, wittComp_fractionalSemigroup hα θ t m hAns x,
    wittFDag_mul_wittF_eq_one_sub, sub_mul, one_mul]
  match m with
  | 0 =>
    simp_rw [(wittComp_levyLeblondAnsatz Φ₀0 Φ₀2 _).1]
    simp only [map_add, map_sub, wittComp_embedSpatial, wittComp_wittFDag_mul_embedSpatial,
      wittComp_wittF_mul_wittFDag_mul_embedSpatial, ↓reduceIte, Fin.reduceEq, sub_zero, add_zero]
  | 1 =>
    simp_rw [(wittComp_levyLeblondAnsatz Φ₀0 Φ₀2 _).2.1]
    rw [fractionalSemigroup_zero_fun hα θ t x]
    simp only [map_add, map_sub, wittComp_embedSpatial, wittComp_wittFDag_mul_embedSpatial,
      wittComp_wittF_mul_wittFDag_mul_embedSpatial, Fin.reduceEq, ↓reduceIte, sub_zero, add_zero]
  | 2 =>
    simp_rw [(wittComp_levyLeblondAnsatz Φ₀0 Φ₀2 _).2.2.1]
    simp only [map_add, map_sub, wittComp_embedSpatial, wittComp_wittFDag_mul_embedSpatial,
      wittComp_wittF_mul_wittFDag_mul_embedSpatial, Fin.reduceEq, ↓reduceIte, sub_zero, zero_add]
  | 3 =>
    simp_rw [(wittComp_levyLeblondAnsatz Φ₀0 Φ₀2 _).2.2.2]
    rw [fractionalSemigroup_neg_fun hα θ t hΦ₀0 x]
    simp only [map_add, map_sub, wittComp_embedSpatial, wittComp_wittFDag_mul_embedSpatial,
      wittComp_wittF_mul_wittFDag_mul_embedSpatial, Fin.reduceEq, ↓reduceIte, zero_sub, add_zero]

/-- Four-component Witt expansion of `levyLeblondSolution`,
$\Psi = \iota(\Psi^{[0]}) + \mathfrak{f}\,\iota(\Psi^{[1]}) +
\mathfrak{f}^\dagger\,\iota(\Psi^{[2]}) + \mathfrak{f}\mathfrak{f}^\dagger\,\iota(\Psi^{[3]})$. -/
theorem levyLeblondSolution_eq_wittSum {n : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ : ℝ)
    {Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n}
    (hΦ₀0 : Summable (fun x ↦ ‖Φ₀0 x‖)) (hΦ₀2 : Summable (fun x ↦ ‖Φ₀2 x‖))
    (x : latticeSubgroup n h) (t : ℝ) :
    levyLeblondSolution h α θ Φ₀0 Φ₀2 x t =
      embedSpatial n (fractionalSemigroup h α θ t Φ₀0 x) +
        wittF n * embedSpatial n
          (-(Complex.exp (Complex.I * θ) •
            discreteDiracSpatial h (fractionalSemigroup h α θ t Φ₀0) x)) +
        wittFDag n * embedSpatial n (fractionalSemigroup h α θ t Φ₀2 x) +
        wittF n * wittFDag n * embedSpatial n
          (Complex.exp (Complex.I * θ) •
              discreteDiracSpatial h (fractionalSemigroup h α θ t Φ₀2) x -
            fractionalSemigroup h α θ t Φ₀0 x) := by
  let Ψ0 : Lat n h → ClN n := fractionalSemigroup h α θ t Φ₀0
  let Ψ2 : Lat n h → ClN n := fractionalSemigroup h α θ t Φ₀2
  have hfΦ (y : Lat n h) :
      wittF n * levyLeblondSemigroup h α θ Φ₀0 Φ₀2 y t =
        wittF n * embedSpatial n (Ψ0 y) + (wittF n * wittFDag n) * embedSpatial n (Ψ2 y) := by
    rw [levyLeblondSemigroup_eq_witt hα θ hΦ₀0 hΦ₀2 y t, mul_add, ← mul_assoc, ← mul_assoc,
      wittF_mul_wittFDag_mul_wittF_assoc, ← mul_assoc]
  have hconj :
      -(wittF n * (Complex.exp (Complex.I * θ) •
          discreteDirac h (fun y ↦ levyLeblondSemigroup h α θ Φ₀0 Φ₀2 y t) x)) =
        wittF n * embedSpatial n (-(Complex.exp (Complex.I * θ) • discreteDiracSpatial h Ψ0 x)) +
          wittF n * wittFDag n * embedSpatial n
            (Complex.exp (Complex.I * θ) • discreteDiracSpatial h Ψ2 x) := by
    rw [mul_smul_comm, wittF_mul_discreteDirac, smul_neg, neg_neg]
    simp_rw [hfΦ]
    rw [discreteDirac_add,
      show discreteDirac h (fun y ↦ wittF n * embedSpatial n (Ψ0 y)) x =
        -(wittF n * discreteDirac h (fun y ↦ embedSpatial n (Ψ0 y)) x) by
          rw [wittF_mul_discreteDirac, neg_neg],
      discreteDirac_wittF_mul_wittFDag, discreteDirac_embedSpatial, discreteDirac_embedSpatial,
      smul_add, smul_neg, map_neg, map_smul, map_smul, mul_neg, mul_smul_comm, mul_smul_comm]
  rw [levyLeblondSolution_def, sub_eq_add_neg, hconj,
    levyLeblondSemigroup_eq_witt hα θ hΦ₀0 hΦ₀2 x t, wittFDag_mul_wittF_eq_one_sub, sub_mul,
    one_mul, map_sub, mul_sub]
  dsimp only [Ψ0, Ψ2]
  abel

/-- Exact evaluation of all four Witt components of `levyLeblondSolution`. -/
theorem levyLeblondSolution_wittComp {n : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ : ℝ)
    {Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n}
    (hΦ₀0 : Summable (fun x ↦ ‖Φ₀0 x‖)) (hΦ₀2 : Summable (fun x ↦ ‖Φ₀2 x‖))
    (x : latticeSubgroup n h) (t : ℝ) :
    wittComp n 0 (levyLeblondSolution h α θ Φ₀0 Φ₀2 x t) =
        fractionalSemigroup h α θ t Φ₀0 x ∧
    wittComp n 1 (levyLeblondSolution h α θ Φ₀0 Φ₀2 x t) =
        -(Complex.exp (Complex.I * θ) •
          discreteDiracSpatial h (fractionalSemigroup h α θ t Φ₀0) x) ∧
    wittComp n 2 (levyLeblondSolution h α θ Φ₀0 Φ₀2 x t) =
        fractionalSemigroup h α θ t Φ₀2 x ∧
    wittComp n 3 (levyLeblondSolution h α θ Φ₀0 Φ₀2 x t) =
        Complex.exp (Complex.I * θ) •
            discreteDiracSpatial h (fractionalSemigroup h α θ t Φ₀2) x -
          fractionalSemigroup h α θ t Φ₀0 x := by
  rw [levyLeblondSolution_eq_wittSum hα θ hΦ₀0 hΦ₀2 x t]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [map_add, wittComp_embedSpatial, wittComp_wittF_mul_embedSpatial,
      wittComp_wittFDag_mul_embedSpatial, wittComp_wittF_mul_wittFDag_mul_embedSpatial,
      ↓reduceIte, Fin.reduceEq, add_zero, zero_add]

/-- Initial condition at $t = 0$ for `levyLeblondSolution`:
$\Psi(x, 0) = \Phi_0(x) - \mathfrak{f} e^{i\theta} D_h \Phi_0(x)$. -/
theorem levyLeblondSolution_zero_t {n : ℕ} {h : ℝ} (hh : 0 < h) (α θ : ℝ)
    {Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n}
    (hΦ₀0 : Summable (fun x ↦ ‖Φ₀0 x‖)) (hΦ₀2 : Summable (fun x ↦ ‖Φ₀2 x‖))
    (x : latticeSubgroup n h) :
    levyLeblondSolution h α θ Φ₀0 Φ₀2 x 0 =
      levyLeblondAnsatz Φ₀0 Φ₀2 x -
        wittF n * (Complex.exp (Complex.I * θ) •
          discreteDirac h (levyLeblondAnsatz Φ₀0 Φ₀2) x) := by
  have hAns := summable_norm_levyLeblondAnsatz hΦ₀0 hΦ₀2
  have h0 (y : Lat n h) : levyLeblondSemigroup h α θ Φ₀0 Φ₀2 y 0 = levyLeblondAnsatz Φ₀0 Φ₀2 y :=
    fractionalSemigroup_zero_t hh α θ hAns y
  rw [levyLeblondSolution_def, h0 x]
  simp_rw [h0]

/-! ### 3. Regularity and $\ell_1$ Propagation for Witt Components -/

private lemma hasDerivAt_mul_left_spatial {n : ℕ} (a : ClN n) {f : ℝ → ClN n} {f' : ClN n}
    {t : ℝ} (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ a * f s) (a * f') t := by
  simpa [Function.comp_def, clMulLeftCLM_apply] using
    ((clMulLeftCLM a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_discreteDiracSpatial {n : ℕ} (h : ℝ) {Φ : Lat n h → ℝ → ClN n}
    {x : Lat n h} {t : ℝ} (hdiff : ∀ y, DifferentiableAt ℝ (Φ y) t) :
    HasDerivAt (fun s ↦ discreteDiracSpatial h (fun y ↦ Φ y s) x)
      (discreteDiracSpatial h (fun y ↦ deriv (Φ y) t) x) t := by
  rw [show (fun s ↦ discreteDiracSpatial h (fun y ↦ Φ y s) x) = fun s ↦ _ from
      funext fun s ↦ discreteDiracSpatial_def h _ x, discreteDiracSpatial_def]
  exact (HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_mul_left_spatial (eSpatialNeg n j)
      (((hdiff _).hasDerivAt.fun_sub (hdiff _).hasDerivAt).fun_const_smul (2 * h : ℂ)⁻¹)).fun_add
    (HasDerivAt.fun_sum fun j _ ↦ hasDerivAt_mul_left_spatial (eSpatialPos n j)
      (((((hdiff _).hasDerivAt.fun_const_smul (2 : ℂ)).fun_sub
        (hdiff _).hasDerivAt).fun_sub (hdiff _).hasDerivAt).fun_const_smul (2 * h : ℂ)⁻¹))

/-- $\ell_1$ summability of all four Witt components of `levyLeblondSolution`. -/
theorem summable_norm_wittComp_levyLeblondSolution {n : ℕ} {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (θ t : ℝ)
    {Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n}
    (hΦ₀0 : Summable (fun x ↦ ‖Φ₀0 x‖)) (hΦ₀2 : Summable (fun x ↦ ‖Φ₀2 x‖)) (m : Fin 4) :
    Summable (fun x : latticeSubgroup n h ↦
      ‖wittComp n m (levyLeblondSolution h α θ Φ₀0 Φ₀2 x t)‖) := by
  have hS0 := summable_norm_fractionalSemigroup hh hα0 hα1 θ t hΦ₀0
  have hS2 := summable_norm_fractionalSemigroup hh hα0 hα1 θ t hΦ₀2
  have hD0 := summable_discreteDiracSpatial hS0
  have hD2 := summable_discreteDiracSpatial hS2
  match m with
  | 0 => simp_rw [(levyLeblondSolution_wittComp hα0.le θ hΦ₀0 hΦ₀2 _ t).1]; exact hS0
  | 1 =>
    simp_rw [(levyLeblondSolution_wittComp hα0.le θ hΦ₀0 hΦ₀2 _ t).2.1, norm_neg, norm_smul,
      mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hD0
  | 2 => simp_rw [(levyLeblondSolution_wittComp hα0.le θ hΦ₀0 hΦ₀2 _ t).2.2.1]; exact hS2
  | 3 =>
    simp_rw [(levyLeblondSolution_wittComp hα0.le θ hΦ₀0 hΦ₀2 _ t).2.2.2]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (hD2.add hS0)
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Time differentiability of all four Witt components of `levyLeblondSolution`. -/
theorem differentiableAt_wittComp_levyLeblondSolution {n : ℕ} {h α : ℝ} (hα : 0 ≤ α) (θ : ℝ)
    {Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n}
    (hΦ₀0 : Summable (fun x ↦ ‖Φ₀0 x‖)) (hΦ₀2 : Summable (fun x ↦ ‖Φ₀2 x‖))
    (x : latticeSubgroup n h) (m : Fin 4) (t : ℝ) :
    DifferentiableAt ℝ (fun s : ℝ ↦ wittComp n m (levyLeblondSolution h α θ Φ₀0 Φ₀2 x s)) t := by
  have hd0 (y : Lat n h) : DifferentiableAt ℝ (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀0 y) t :=
    ((contDiff_fractionalSemigroup hα θ hΦ₀0 y).differentiable (by simp) t)
  have hd2 (y : Lat n h) : DifferentiableAt ℝ (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀2 y) t :=
    ((contDiff_fractionalSemigroup hα θ hΦ₀2 y).differentiable (by simp) t)
  match m with
  | 0 => simp_rw [(levyLeblondSolution_wittComp hα θ hΦ₀0 hΦ₀2 x _).1]; exact hd0 x
  | 1 =>
    simp_rw [(levyLeblondSolution_wittComp hα θ hΦ₀0 hΦ₀2 x _).2.1]
    exact ((hasDerivAt_discreteDiracSpatial h hd0 (x := x)).fun_const_smul _).neg.differentiableAt
  | 2 => simp_rw [(levyLeblondSolution_wittComp hα θ hΦ₀0 hΦ₀2 x _).2.2.1]; exact hd2 x
  | 3 =>
    simp_rw [(levyLeblondSolution_wittComp hα θ hΦ₀0 hΦ₀2 x _).2.2.2]
    exact (((hasDerivAt_discreteDiracSpatial h hd2 (x := x)).fun_const_smul _).sub
      (hd0 x).hasDerivAt).differentiableAt

/-- $\ell_1$ summability of the time derivatives of all four Witt components of
`levyLeblondSolution`. -/
theorem summable_norm_deriv_wittComp_levyLeblondSolution {n : ℕ} {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (θ t : ℝ)
    {Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n}
    (hΦ₀0 : Summable (fun x ↦ ‖Φ₀0 x‖)) (hΦ₀2 : Summable (fun x ↦ ‖Φ₀2 x‖)) (m : Fin 4) :
    Summable (fun x : latticeSubgroup n h ↦
      ‖deriv (fun s : ℝ ↦ wittComp n m (levyLeblondSolution h α θ Φ₀0 Φ₀2 x s)) t‖) := by
  have hd0 (y : Lat n h) : DifferentiableAt ℝ (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀0 y) t :=
    ((contDiff_fractionalSemigroup hα0.le θ hΦ₀0 y).differentiable (by simp) t)
  have hd2 (y : Lat n h) : DifferentiableAt ℝ (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀2 y) t :=
    ((contDiff_fractionalSemigroup hα0.le θ hΦ₀2 y).differentiable (by simp) t)
  have hdt0 := summable_norm_deriv_fractionalSemigroup hh hα0 hα1 θ t hΦ₀0
  have hdt2 := summable_norm_deriv_fractionalSemigroup hh hα0 hα1 θ t hΦ₀2
  have hDdt0 := summable_discreteDiracSpatial hdt0
  have hDdt2 := summable_discreteDiracSpatial hdt2
  match m with
  | 0 => simp_rw [(levyLeblondSolution_wittComp hα0.le θ hΦ₀0 hΦ₀2 _ _).1]; exact hdt0
  | 1 =>
    simp_rw [(levyLeblondSolution_wittComp hα0.le θ hΦ₀0 hΦ₀2 _ _).2.1]
    refine hDdt0.congr fun x ↦ ?_
    rw [(((hasDerivAt_discreteDiracSpatial h hd0 (x := x)).fun_const_smul
      (Complex.exp (Complex.I * θ))).fun_neg).deriv, norm_neg, norm_smul, mul_comm Complex.I,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  | 2 => simp_rw [(levyLeblondSolution_wittComp hα0.le θ hΦ₀0 hΦ₀2 _ _).2.2.1]; exact hdt2
  | 3 =>
    simp_rw [(levyLeblondSolution_wittComp hα0.le θ hΦ₀0 hΦ₀2 _ _).2.2.2]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) (hDdt2.add hdt0)
    rw [((((hasDerivAt_discreteDiracSpatial h hd2 (x := x)).fun_const_smul
      (Complex.exp (Complex.I * θ))).fun_sub (hd0 x).hasDerivAt)).deriv]
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    rw [norm_smul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Closure of `IsRiemannLiouvilleRegularAt` under the spatial discrete Dirac operator
`discreteDiracSpatial`. -/
theorem IsRiemannLiouvilleRegularAt.discreteDiracSpatial {n : ℕ} (h β : ℝ)
    {Φ : latticeSubgroup n h → ℝ → ClComplex n n} {x : latticeSubgroup n h} {t : ℝ}
    (hreg : ∀ y, IsRiemannLiouvilleRegularAt β (Φ y) t) :
    IsRiemannLiouvilleRegularAt β
      (fun s : ℝ ↦ Papers.arxiv_2105_00355.discreteDiracSpatial h (fun y ↦ Φ y s) x) t := by
  let LN (j : Fin n) := clMulLeftCLM (eSpatialNeg n j)
  let LP (j : Fin n) := clMulLeftCLM (eSpatialPos n j)
  have hfn : (fun s : ℝ ↦ Papers.arxiv_2105_00355.discreteDiracSpatial h (fun y ↦ Φ y s) x) =
      fun s ↦ (∑ j : Fin n, LN j ((2 * h : ℂ)⁻¹ •
        (Φ (x + latticeStep n h j) s - Φ (x - latticeStep n h j) s))) +
        ∑ j : Fin n, LP j ((2 * h : ℂ)⁻¹ •
          ((2 : ℂ) • Φ x s - Φ (x + latticeStep n h j) s - Φ (x - latticeStep n h j) s)) :=
    funext fun s ↦ by rw [discreteDiracSpatial_def]; simp [LN, LP, clMulLeftCLM_apply]
  rw [hfn]
  refine (IsRiemannLiouvilleRegularAt.sum Finset.univ fun j _ ↦ ?_).add
    (IsRiemannLiouvilleRegularAt.sum Finset.univ fun j _ ↦ ?_)
  · exact (((hreg _).sub (hreg _)).const_smul (2 * h : ℂ)⁻¹).comp_clm (LN j)
  · exact (((((hreg x).const_smul (2 : ℂ)).sub (hreg _)).sub (hreg _)).const_smul
      (2 * h : ℂ)⁻¹).comp_clm (LP j)

/-- Right-sided Riemann–Liouville regularity of all four Witt components of
`levyLeblondSolution` under `SemigroupTimeFractionalAdmissible`. -/
theorem isRiemannLiouvilleRegularAt_wittComp_levyLeblondSolution {n : ℕ} {h α : ℝ} (hn : 1 ≤ n)
    (hh : 0 < h) (hα0 : 0 < α) (hα1 : α ≤ 1) {θ : ℝ} (hθ : |θ| ≤ α * Real.pi / 2)
    {Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n}
    (hΦ₀0 : IsRapidDecayLattice Φ₀0) (hΦ₀2 : IsRapidDecayLattice Φ₀2)
    (hadm0 : SemigroupTimeFractionalAdmissible h α Φ₀0)
    (hadm2 : SemigroupTimeFractionalAdmissible h α Φ₀2)
    (x : latticeSubgroup n h) (m : Fin 4) (t : ℝ) :
    IsRiemannLiouvilleRegularAt α⁻¹
      (fun s : ℝ ↦ wittComp n m (levyLeblondSolution h α θ Φ₀0 Φ₀2 x s)) t := by
  have h0_l1 := hΦ₀0.summable_norm hh
  have h2_l1 := hΦ₀2.summable_norm hh
  have hreg0 (y : Lat n h) :
      IsRiemannLiouvilleRegularAt α⁻¹ (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀0 y) t :=
    isRiemannLiouvilleRegularAt_fractionalSemigroup hn hh hα0 hα1 hθ hΦ₀0 hadm0 y t
  have hreg2 (y : Lat n h) :
      IsRiemannLiouvilleRegularAt α⁻¹ (fun s : ℝ ↦ fractionalSemigroup h α θ s Φ₀2 y) t :=
    isRiemannLiouvilleRegularAt_fractionalSemigroup hn hh hα0 hα1 hθ hΦ₀2 hadm2 y t
  match m with
  | 0 => simp_rw [(levyLeblondSolution_wittComp hα0.le θ h0_l1 h2_l1 x _).1]; exact hreg0 x
  | 1 =>
    simp_rw [(levyLeblondSolution_wittComp hα0.le θ h0_l1 h2_l1 x _).2.1]
    exact ((IsRiemannLiouvilleRegularAt.discreteDiracSpatial h α⁻¹ hreg0).const_smul _).neg
  | 2 => simp_rw [(levyLeblondSolution_wittComp hα0.le θ h0_l1 h2_l1 x _).2.2.1]; exact hreg2 x
  | 3 =>
    simp_rw [(levyLeblondSolution_wittComp hα0.le θ h0_l1 h2_l1 x _).2.2.2]
    exact ((IsRiemannLiouvilleRegularAt.discreteDiracSpatial h α⁻¹ hreg2).const_smul _).sub
      (hreg0 x)

/-! ### 4. Theorem 4.2 (`LevyLeblondSolutions`) and Unconditional $n \ge 2$ Theorem -/

/-- Space-fractional part of **Theorem 4.2**: unconditionally for all $n \ge 1$, $h > 0$,
$0 < \alpha \le 1$, $|\theta| \le \alpha\pi/2$, and $\Phi_0^{[0]}, \Phi_0^{[2]} \in
\mathcal{S}(h\mathbb{Z}^n; \mathbb{C}\otimes\mathcal{C}\ell_{n,n})$, `levyLeblondSolution` solves
the space-fractional Lévy–Leblond Cauchy problem. -/
theorem levyLeblondSolutions_spaceFractional {n : ℕ} {h α : ℝ} (hn : 1 ≤ n) (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {θ : ℝ} (_hθ : |θ| ≤ α * Real.pi / 2)
    {Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n}
    (hΦ₀0 : IsRapidDecayLattice Φ₀0) (hΦ₀2 : IsRapidDecayLattice Φ₀2) :
    (∀ (x : latticeSubgroup n h) (t : ℝ), 0 ≤ t →
      spaceFractionalDirac h α θ (levyLeblondSolution h α θ Φ₀0 Φ₀2) x t = 0) ∧
    (∀ x : latticeSubgroup n h,
      levyLeblondSolution h α θ Φ₀0 Φ₀2 x 0 =
        levyLeblondAnsatz Φ₀0 Φ₀2 x -
          wittF n * (Complex.exp (Complex.I * θ) •
            discreteDirac h (levyLeblondAnsatz Φ₀0 Φ₀2) x)) := by
  have h0_l1 := hΦ₀0.summable_norm hh
  have h2_l1 := hΦ₀2.summable_norm hh
  refine ⟨fun x t _ ↦ ?_, fun x ↦ levyLeblondSolution_zero_t hh α θ h0_l1 h2_l1 x⟩
  refine ((spaceFractionalDirac_eq_zero_iff hn hh hα0 hα1 θ (levyLeblondSolution h α θ Φ₀0 Φ₀2) t
    (fun m ↦ ⟨summable_norm_wittComp_levyLeblondSolution hh hα0 hα1 θ t h0_l1 h2_l1 m,
      summable_norm_deriv_wittComp_levyLeblondSolution hh hα0 hα1 θ t h0_l1 h2_l1 m⟩)
    (fun y m ↦ differentiableAt_wittComp_levyLeblondSolution hα0.le θ h0_l1 h2_l1 y m t)).mpr
    fun y ↦ ?_) x
  have hwc (z : Lat n h) (s : ℝ) := levyLeblondSolution_wittComp hα0.le θ h0_l1 h2_l1 z s
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [(hwc _ _).1]
    exact deriv_fractionalSemigroup hh hα0 hα1 θ h0_l1 y t
  · simp_rw [(hwc _ _).2.2.1]
    exact deriv_fractionalSemigroup hh hα0 hα1 θ h2_l1 y t
  · simp_rw [(hwc _ _).1, (hwc y t).2.1]
  · simp_rw [(hwc _ _).2.2.1, (hwc y t).1, (hwc y t).2.2.2]

/-- Time-fractional part of **Theorem 4.2**: under `SemigroupTimeFractionalAdmissible` on
$\Phi_0^{[0]}$ and $\Phi_0^{[2]}$, `levyLeblondSolution` solves the time-fractional
Lévy–Leblond Cauchy problem. -/
theorem levyLeblondSolutions_timeFractional {n : ℕ} {h α : ℝ} (hn : 1 ≤ n) (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {θ : ℝ} (hθ : |θ| ≤ α * Real.pi / 2)
    {Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n}
    (hΦ₀0 : IsRapidDecayLattice Φ₀0) (hΦ₀2 : IsRapidDecayLattice Φ₀2)
    (hadm0 : SemigroupTimeFractionalAdmissible h α Φ₀0)
    (hadm2 : SemigroupTimeFractionalAdmissible h α Φ₀2) :
    (∀ (x : latticeSubgroup n h) (t : ℝ), 0 ≤ t →
      timeFractionalDirac h θ α⁻¹ (levyLeblondSolution h α θ Φ₀0 Φ₀2) x t = 0) ∧
    (∀ x : latticeSubgroup n h,
      levyLeblondSolution h α θ Φ₀0 Φ₀2 x 0 =
        levyLeblondAnsatz Φ₀0 Φ₀2 x -
          wittF n * (Complex.exp (Complex.I * θ) •
            discreteDirac h (levyLeblondAnsatz Φ₀0 Φ₀2) x)) := by
  have h0_l1 := hΦ₀0.summable_norm hh
  have h2_l1 := hΦ₀2.summable_norm hh
  have hS0 := (semigroupCauchySolver hn hh hα0 hα1 hθ hΦ₀0 hadm0).2.1
  have hS2 := (semigroupCauchySolver hn hh hα0 hα1 hθ hΦ₀2 hadm2).2.1
  refine ⟨fun x t ht ↦ ?_, fun x ↦ levyLeblondSolution_zero_t hh α θ h0_l1 h2_l1 x⟩
  refine ((timeFractionalDirac_eq_zero_iff h θ α⁻¹ (levyLeblondSolution h α θ Φ₀0 Φ₀2) t
    (fun y m ↦ isRiemannLiouvilleRegularAt_wittComp_levyLeblondSolution hn hh hα0 hα1 hθ hΦ₀0 hΦ₀2
      hadm0 hadm2 y m t)).mpr fun y ↦ ?_) x
  have hwc (z : Lat n h) (s : ℝ) := levyLeblondSolution_wittComp hα0.le θ h0_l1 h2_l1 z s
  have hdiv : ((θ : ℂ) * ((α⁻¹ : ℝ) : ℂ)) = ((θ : ℂ) / (α : ℂ)) := by
    rw [Complex.ofReal_inv, div_eq_mul_inv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp_rw [(hwc _ _).1, hdiv]
    exact hS0 y t ht
  · simp_rw [(hwc _ _).2.2.1, hdiv]
    exact hS2 y t ht
  · simp_rw [(hwc _ _).1, (hwc y t).2.1]
  · simp_rw [(hwc _ _).2.2.1, (hwc y t).1, (hwc y t).2.2.2]

/-- Combined **Theorem 4.2** (`LevyLeblondSolutions`): under `SemigroupTimeFractionalAdmissible`
on $\Phi_0^{[0]}$ and $\Phi_0^{[2]}$, `levyLeblondSolution` simultaneously solves both
space-fractional and time-fractional Lévy–Leblond Cauchy problems with initial datum
$\Phi_0 - \mathfrak{f} e^{i\theta} D_h \Phi_0$. -/
theorem levyLeblondSolutions {n : ℕ} {h α : ℝ} (hn : 1 ≤ n) (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {θ : ℝ} (hθ : |θ| ≤ α * Real.pi / 2)
    {Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n}
    (hΦ₀0 : IsRapidDecayLattice Φ₀0) (hΦ₀2 : IsRapidDecayLattice Φ₀2)
    (hadm0 : SemigroupTimeFractionalAdmissible h α Φ₀0)
    (hadm2 : SemigroupTimeFractionalAdmissible h α Φ₀2) :
    (∀ (x : latticeSubgroup n h) (t : ℝ), 0 ≤ t →
      spaceFractionalDirac h α θ (levyLeblondSolution h α θ Φ₀0 Φ₀2) x t = 0) ∧
    (∀ (x : latticeSubgroup n h) (t : ℝ), 0 ≤ t →
      timeFractionalDirac h θ α⁻¹ (levyLeblondSolution h α θ Φ₀0 Φ₀2) x t = 0) ∧
    (∀ x : latticeSubgroup n h,
      levyLeblondSolution h α θ Φ₀0 Φ₀2 x 0 =
        levyLeblondAnsatz Φ₀0 Φ₀2 x -
          wittF n * (Complex.exp (Complex.I * θ) •
            discreteDirac h (levyLeblondAnsatz Φ₀0 Φ₀2) x)) := by
  obtain ⟨hsp, hinit⟩ := levyLeblondSolutions_spaceFractional hn hh hα0 hα1 hθ hΦ₀0 hΦ₀2
  obtain ⟨htm, _⟩ := levyLeblondSolutions_timeFractional hn hh hα0 hα1 hθ hΦ₀0 hΦ₀2 hadm0 hadm2
  exact ⟨hsp, htm, hinit⟩

/-- Unconditional **Theorem 4.2** in every dimension $n \ge 2$: holds for every $h > 0$,
$0 < \alpha \le 1$, $|\theta| \le \alpha\pi/2$, and $\Phi_0^{[0]}, \Phi_0^{[2]} \in
\mathcal{S}(h\mathbb{Z}^n; \mathbb{C}\otimes\mathcal{C}\ell_{n,n})$ with no admissibility
hypothesis. -/
theorem levyLeblondSolutions_of_two_le {n : ℕ} (hn : 2 ≤ n) {h α : ℝ} (hh : 0 < h)
    (hα0 : 0 < α) (hα1 : α ≤ 1) {θ : ℝ} (hθ : |θ| ≤ α * Real.pi / 2)
    {Φ₀0 Φ₀2 : latticeSubgroup n h → ClComplex n n}
    (hΦ₀0 : IsRapidDecayLattice Φ₀0) (hΦ₀2 : IsRapidDecayLattice Φ₀2) :
    (∀ (x : latticeSubgroup n h) (t : ℝ), 0 ≤ t →
      spaceFractionalDirac h α θ (levyLeblondSolution h α θ Φ₀0 Φ₀2) x t = 0) ∧
    (∀ (x : latticeSubgroup n h) (t : ℝ), 0 ≤ t →
      timeFractionalDirac h θ α⁻¹ (levyLeblondSolution h α θ Φ₀0 Φ₀2) x t = 0) ∧
    (∀ x : latticeSubgroup n h,
      levyLeblondSolution h α θ Φ₀0 Φ₀2 x 0 =
        levyLeblondAnsatz Φ₀0 Φ₀2 x -
          wittF n * (Complex.exp (Complex.I * θ) •
            discreteDirac h (levyLeblondAnsatz Φ₀0 Φ₀2) x)) :=
  levyLeblondSolutions (by omega) hh hα0 hα1 hθ hΦ₀0 hΦ₀2
    (semigroupTimeFractionalAdmissible_of_two_le hn hα0 hα1 Φ₀0)
    (semigroupTimeFractionalAdmissible_of_two_le hn hα0 hα1 Φ₀2)

/-! ### 5. Erratum 5 Propagation to Theorem 4.2 ($n = 1, \alpha = 4/5$) -/

private lemma isRapidDecayLattice_single_zero {n : ℕ} (h : ℝ) :
    IsRapidDecayLattice (Pi.single (0 : Lat n h) (1 : ClN n)) := by
  rw [isRapidDecayLattice_iff_nat]
  intro k
  refine ⟨‖(1 : ClN n)‖, norm_nonneg _, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · simp [Pi.single_eq_of_ne hx]

/-- Propagation of the $n = 1, \alpha = 4/5$ non-integrability counterexample to Theorem 4.2:
for $h > 0$, $t \ge 0$, $\Phi_0^{[0]} = \delta_0 \otimes 1$, and $\Phi_0^{[2]} = 0$, all
hypotheses of Theorem 4.2 hold, yet the right-sided Riemann–Liouville tail integral integrand of
both `levyLeblondSolution` and its $0$-th Witt component fails to be integrable on $(t, \infty)$. -/
theorem levyLeblondSolutions_rl_integral_not_integrable_counterexample {h t : ℝ} (hh : 0 < h)
    (ht : 0 ≤ t) :
    let Φ₀0 : latticeSubgroup 1 h → ClComplex 1 1 := Pi.single 0 1
    let Φ₀2 : latticeSubgroup 1 h → ClComplex 1 1 := 0
    let ν : ℝ := (Nat.ceil (4 / 5 : ℝ)⁻¹ : ℝ) - (4 / 5 : ℝ)⁻¹
    IsRapidDecayLattice Φ₀0 ∧
    IsRapidDecayLattice Φ₀2 ∧
    (0 < (4 / 5 : ℝ) ∧ (4 / 5 : ℝ) ≤ 1) ∧
    |(0 : ℝ)| ≤ (4 / 5 : ℝ) * Real.pi / 2 ∧
    (¬ IntegrableOn (fun s : ℝ ↦
      gelfandShilov ν (s - t) •
        wittComp 1 0 (levyLeblondSolution h (4 / 5) 0 Φ₀0 Φ₀2 0 s)) (Ioi t)) ∧
    (¬ IntegrableOn (fun s : ℝ ↦
      gelfandShilov ν (s - t) •
        levyLeblondSolution h (4 / 5) 0 Φ₀0 Φ₀2 0 s) (Ioi t)) := by
  intro Φ₀0 Φ₀2 ν
  obtain ⟨hS0, hα, hθ, hnotInt⟩ :=
    semigroupCauchySolver_rl_integral_not_integrable_counterexample hh ht
  have hS2 : IsRapidDecayLattice Φ₀2 := isRapidDecayLattice_iff_nat.mpr fun _ ↦
    ⟨0, le_rfl, fun _ ↦ by simp [Φ₀2]⟩
  have h0_l1 : Summable (fun x : Lat 1 h ↦ ‖Φ₀0 x‖) := hS0.summable_norm hh
  have h2_l1 : Summable (fun x : Lat 1 h ↦ ‖Φ₀2 x‖) := hS2.summable_norm hh
  have hcomp_eq (s : ℝ) :
      wittComp 1 0 (levyLeblondSolution h (4 / 5) 0 Φ₀0 Φ₀2 0 s) =
        fractionalSemigroup h (4 / 5) 0 s Φ₀0 0 :=
    (levyLeblondSolution_wittComp (by norm_num : (0 : ℝ) ≤ 4 / 5) 0 h0_l1 h2_l1 0 s).1
  have hnotInt_comp : ¬ IntegrableOn (fun s : ℝ ↦
      gelfandShilov ν (s - t) •
        wittComp 1 0 (levyLeblondSolution h (4 / 5) 0 Φ₀0 Φ₀2 0 s)) (Ioi t) := by
    simpa only [hcomp_eq] using hnotInt
  refine ⟨hS0, hS2, hα, hθ, hnotInt_comp, fun hint ↦ hnotInt_comp ?_⟩
  let Lℝ : ClS 1 →L[ℝ] ClN 1 := (wittCompCLM 1 0).restrictScalars ℝ
  exact (Lℝ.integrable_comp hint).congr (Filter.Eventually.of_forall fun s ↦ by
    simp only [Lℝ, ContinuousLinearMap.coe_restrictScalars', wittCompCLM_apply]
    exact (wittComp 1 0).map_smul_of_tower (gelfandShilov ν (s - t)) _)

/-! ### 6. Non-Degenerate Intended-Domain Joint-Satisfiability Check -/

/-- Non-degenerate intended-domain witness in dimension $n = 2$: for $h = 1$, $\alpha = 3/4$,
$\theta = \pi / 6$, and nonzero $\Phi_0^{[0]} = \Phi_0^{[2]} = \delta_0 \otimes 1 \in
\mathcal{S}(\mathbb{Z}^2; \mathbb{C}\otimes\mathcal{C}\ell_{2,2})$, all hypotheses of
Theorem 4.2 hold jointly, the resulting `levyLeblondSolution` solves both Cauchy problems on
$\mathbb{Z}^2 \times [0, \infty)$, and $\Psi(0, 0) \neq 0$. -/
theorem levyLeblondSolutions_nonvacuous_two_dim :
    let Φ₀0 : latticeSubgroup 2 1 → ClComplex 2 2 := Pi.single 0 1
    let Φ₀2 : latticeSubgroup 2 1 → ClComplex 2 2 := Pi.single 0 1
    let Ψ := levyLeblondSolution (n := 2) 1 (3 / 4) (Real.pi / 6) Φ₀0 Φ₀2
    IsRapidDecayLattice Φ₀0 ∧
    IsRapidDecayLattice Φ₀2 ∧
    (0 < (1 : ℝ)) ∧
    (0 < (3 / 4 : ℝ) ∧ (3 / 4 : ℝ) ≤ 1) ∧
    |Real.pi / 6| ≤ (3 / 4 : ℝ) * Real.pi / 2 ∧
    (∀ (x : latticeSubgroup 2 1) (t : ℝ), 0 ≤ t →
      spaceFractionalDirac 1 (3 / 4) (Real.pi / 6) Ψ x t = 0) ∧
    (∀ (x : latticeSubgroup 2 1) (t : ℝ), 0 ≤ t →
      timeFractionalDirac 1 (Real.pi / 6) (3 / 4 : ℝ)⁻¹ Ψ x t = 0) ∧
    (∀ x : latticeSubgroup 2 1,
      Ψ x 0 = levyLeblondAnsatz Φ₀0 Φ₀2 x -
        wittF 2 * (Complex.exp (Complex.I * ((Real.pi / 6 : ℝ) : ℂ)) •
          discreteDirac 1 (levyLeblondAnsatz Φ₀0 Φ₀2) x)) ∧
    Ψ 0 0 ≠ 0 := by
  intro Φ₀0 Φ₀2 Ψ
  have hS0 : IsRapidDecayLattice Φ₀0 := isRapidDecayLattice_single_zero 1
  have hS2 : IsRapidDecayLattice Φ₀2 := isRapidDecayLattice_single_zero 1
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hα0 : (0 : ℝ) < 3 / 4 := by norm_num
  have hα1 : (3 / 4 : ℝ) ≤ 1 := by norm_num
  have hθ : |Real.pi / 6| ≤ (3 / 4 : ℝ) * Real.pi / 2 := by
    rw [abs_of_pos (by positivity)]
    linarith [Real.pi_pos]
  obtain ⟨hsp, htm, hinit⟩ :=
    levyLeblondSolutions_of_two_le (n := 2) le_rfl hh hα0 hα1 hθ hS0 hS2
  have hne : Ψ 0 0 ≠ 0 := by
    intro h0
    dsimp only [Ψ] at h0
    have hcomp :=
      (levyLeblondSolution_wittComp hα0.le (Real.pi / 6) (hS0.summable_norm hh)
        (hS2.summable_norm hh) 0 0).1
    rw [h0, map_zero, fractionalSemigroup_zero_t hh (3 / 4) (Real.pi / 6)
      (hS0.summable_norm hh) 0] at hcomp
    simp [Φ₀0] at hcomp
  exact ⟨hS0, hS2, hh, ⟨hα0, hα1⟩, hθ, hsp, htm, hinit, hne⟩

end Papers.arxiv_2105_00355
