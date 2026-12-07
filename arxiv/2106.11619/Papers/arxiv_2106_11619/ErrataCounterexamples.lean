module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maor Siboni, Pavel Sasorov, Baruch Meerson,
   "Fluctuations of a swarm of Brownian bees", arXiv:2106.11619 (v2),
   https://arxiv.org/abs/2106.11619, DOI: https://doi.org/10.1103/PhysRevE.104.054131. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11619.CenterOfMass
public import Papers.arxiv_2106_11619.ModeKernels
public import Papers.arxiv_2106_11619.SeriesIdentities

/-!
# Counterexamples and Sign-Factor Consistency Checks (`README.md#formalization-notes`)

Provides compiling Lean 4 counterexample and consistency-check theorems on the paper's actual
objects for `SSM_revision_final.tex` (`arXiv:2106.11619v2`):

1. **Fig. 1 caption (`SSM_revision_final.tex:267`)**: omits the $1 / N$ prefactor of Eq. `COM100`
   when stating the small-$\tau$ linear asymptotic of $g_X(\tau)$ at $N = 2500$.
2. **Eq. `L40` sign-factor consistency check (`SSM_revision_final.tex:344`)**: verifies that the
   alternating sign $(-1)^n$ present in Eqs. `LIN170` and `L40` is essential for the signs in
   Eqs. `L60`–`L80` (dropping $(-1)^n$ would invert odd-parity cross-mode terms with $n + m$ odd).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2106_11619

open Filter MeasureTheory ProbabilityTheory Set Real

/-- Counterexample to reading the Fig. 1 caption formula
$g_X(\tau) = 0.6346\dots - 2.4674\dots\,\tau$ without the $1/N$ prefactor of Eq. `COM100`: at
$N = 2500$ (the parameter of Fig. 1), the right-hand derivative of $g_X(\tau)$ at $\tau = 0^+$
is $-\pi^2 / (4 \cdot 2500) \ne -\pi^2 / 4$. -/
theorem fig1_caption_prefactor_counterexample :
    HasDerivWithinAt (comCovariance 2500) (-(Real.pi ^ 2 / (4 * 2500))) (Set.Ici 0) 0 ∧
      -(Real.pi ^ 2 / (4 * 2500)) ≠ -(Real.pi ^ 2 / 4) := by
  have hN : (2500 : ℝ) ≠ 0 := by norm_num
  have hscaled := (hasDerivWithinAt_comCovariance_zero_right hN).const_mul ((2500 : ℝ)⁻¹)
  have hfun : (fun y : ℝ ↦ (2500 : ℝ)⁻¹ * (2500 * comCovariance 2500 y)) =
      comCovariance 2500 := by
    ext τ
    field_simp [hN]
  rw [hfun] at hscaled
  refine ⟨?_, ?_⟩
  · convert hscaled using 1
    ring
  · intro heq
    have hpi2 : Real.pi ^ 2 = 0 := by linarith
    exact Real.pi_ne_zero (sq_eq_zero_iff.mp hpi2)

/-- Consistency check showing that Eqs. `L60` and `L80` require the $(-1)^n$ factor present in
Eq. `LIN170` (`SSM_revision_final.tex:258`) and Eq. `L40` (`SSM_revision_final.tex:344`):
omitting $(-1)^n$ flips the sign of the $(n, m) = (1, 2)$ branching space-time overlap relative to
the Eq. `L80` formula. -/
theorem eq_L40_sign_factor_counterexample :
    (∫ z, ((-1 : ℝ) ^ (1 : ℕ) * radiusBranchKernel 1 1 0 z) *
        ((-1 : ℝ) ^ (2 : ℕ) * radiusBranchKernel 1 2 0 z) ∂spaceTimeMeasure) ≠
      (8 / (Real.pi ^ 2 * 1)) *
        (Real.exp (-(if (0 : ℝ) ≤ 0 then eigenvalue 2 else eigenvalue 1) * |(0 : ℝ) - 0|) /
          (4 * ((1 : ℝ) ^ 2 + (2 : ℝ) ^ 2) - 2)) *
        radiusBranchingTerm 1 2 := by
  have hlin :
      (fun z : ℝ × ℝ ↦
        ((-1 : ℝ) ^ (1 : ℕ) * radiusBranchKernel 1 1 0 z) *
          ((-1 : ℝ) ^ (2 : ℕ) * radiusBranchKernel 1 2 0 z)) =
      fun z : ℝ × ℝ ↦ (-1 : ℝ) * (radiusBranchKernel 1 1 0 z * radiusBranchKernel 1 2 0 z) := by
    ext z
    ring
  rw [hlin, integral_const_mul,
    integral_radiusBranchKernel_mul_spaceTime zero_lt_one (by norm_num) (by norm_num) 0 0,
    ← radiusBranchingTerm_def]
  simp only [le_refl, ↓reduceIte, sub_self, abs_zero, mul_zero, Real.exp_zero, mul_one,
    Nat.cast_one, Nat.cast_ofNat, radiusBranchingTerm_def]
  intro heq
  norm_num at heq
  have hpos : 0 < 8 / Real.pi ^ 2 := by positivity
  linarith

end Papers.arxiv_2106_11619
