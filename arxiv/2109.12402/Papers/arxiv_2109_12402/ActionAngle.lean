module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanchit Chaturvedi, Jonathan Luk, "Phase
   mixing for solutions to 1D transport equation in a confining potential", arXiv:2109.12402,
   https://arxiv.org/abs/2109.12402, DOI: https://doi.org/10.3934/krm.2022002. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2109_12402.PhaseAngle

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.LinearAlgebra.Determinant.Prod

/-!
# Global Action-Angle Inverse, Coordinate Map, Jacobian, and Monotonicity

Formalization of the global action-angle inverse $\chi_\varepsilon(Q, K)$, forward and inverse
action-angle coordinate maps $(Q, K) \leftrightarrow (x, v)$, $Q$-derivatives
(Eq. (3.3)), the level-set characterization of $\{x = 0\}$ (Lemma 5.2),
the Jacobian determinant and 2D Lebesgue change-of-variables formula (Lemma 5.5), and
the small-$\varepsilon$ energy monotonicity of $x_\varepsilon(q, K)$ for Sanchit Chaturvedi and
Jonathan Luk, *Phase mixing for solutions to 1D transport equation in a confining potential*
(`arXiv:2109.12402v2`, `Glassey.VP.210924.tex`), in Lean with
standard axioms.

## Main declarations

- **Global inverse $\chi_\varepsilon(Q, K)$**: `Papers.arxiv_2109_12402.chiFromQK`,
  `Papers.arxiv_2109_12402.chiFromQK_def`, `Papers.arxiv_2109_12402.bijective_angleFromChi`,
  `Papers.arxiv_2109_12402.angleFromChi_chiFromQK`,
  `Papers.arxiv_2109_12402.chiFromQK_angleFromChi`,
  `Papers.arxiv_2109_12402.chiFromQK_zero`, `Papers.arxiv_2109_12402.chiFromQK_neg`,
  `Papers.arxiv_2109_12402.chiFromQK_add_pi`, `Papers.arxiv_2109_12402.chiFromQK_add_two_pi`,
  `Papers.arxiv_2109_12402.chiFromQK_pi_div_two`,
  `Papers.arxiv_2109_12402.chiFromQK_neg_pi_div_two`,
  `Papers.arxiv_2109_12402.chiFromQK_pi`, `Papers.arxiv_2109_12402.chiFromQK_eps_zero`,
  `Papers.arxiv_2109_12402.strictMono_chi_chiFromQK`,
  `Papers.arxiv_2109_12402.chiFromQK_mem_Icc_zero_pi_div_two`,
  `Papers.arxiv_2109_12402.chiFromQK_mem_Ico_zero_pi_div_two`,
  `Papers.arxiv_2109_12402.chiFromQK_mem_Ioo`,
  `Papers.arxiv_2109_12402.chiFromQK_mem_Ioo_neg_pi_pi`,
  `Papers.arxiv_2109_12402.chiFromQK_mem_Ioo_zero_two_pi`,
  `Papers.arxiv_2109_12402.chiFromQK_mem_Ioo_neg_pi_div_two_pi_div_two`,
  `Papers.arxiv_2109_12402.chiFromQK_mem_Ioo_zero_pi_div_two`,
  `Papers.arxiv_2109_12402.chiFromQK_mem_Ioc_neg_pi_pi`,
  `Papers.arxiv_2109_12402.contDiffOn_chiFromQK`,
  `Papers.arxiv_2109_12402.hasDerivAt_Q_chiFromQK`,
  `Papers.arxiv_2109_12402.deriv_K_chiFromQK_pi_div_two`.
- **Action-angle map $(Q, K) \leftrightarrow (x, v)$ and $\{x = 0\}$**:
  `Papers.arxiv_2109_12402.xFromQK`, `Papers.arxiv_2109_12402.xFromQK_def`,
  `Papers.arxiv_2109_12402.xFromQK_apply`, `Papers.arxiv_2109_12402.vFromQK`,
  `Papers.arxiv_2109_12402.vFromQK_def`, `Papers.arxiv_2109_12402.vFromQK_apply`,
  `Papers.arxiv_2109_12402.phaseFromActionAngle`,
  `Papers.arxiv_2109_12402.phaseFromActionAngle_def`,
  `Papers.arxiv_2109_12402.phaseFromActionAngle_apply`, `Papers.arxiv_2109_12402.xFromQK_neg`,
  `Papers.arxiv_2109_12402.xFromQK_add_pi`, `Papers.arxiv_2109_12402.xFromQK_add_two_pi`,
  `Papers.arxiv_2109_12402.xFromQK_pi_div_two`,
  `Papers.arxiv_2109_12402.xFromQK_neg_pi_div_two`,
  `Papers.arxiv_2109_12402.vFromQK_neg`, `Papers.arxiv_2109_12402.vFromQK_add_pi`,
  `Papers.arxiv_2109_12402.vFromQK_add_two_pi`, `Papers.arxiv_2109_12402.vFromQK_pi_div_two`,
  `Papers.arxiv_2109_12402.vFromQK_neg_pi_div_two`,
  `Papers.arxiv_2109_12402.xFromQK_nonneg_of_mem_Icc`,
  `Papers.arxiv_2109_12402.xFromQK_pos_of_mem_Ioo`,
  `Papers.arxiv_2109_12402.vFromQK_pos_of_mem_Ioo`,
  `Papers.arxiv_2109_12402.hamiltonian_phaseFromActionAngle`,
  `Papers.arxiv_2109_12402.contDiffOn_xFromQK`,
  `Papers.arxiv_2109_12402.contDiffOn_vFromQK`,
  `Papers.arxiv_2109_12402.contDiffOn_phaseFromActionAngle`,
  `Papers.arxiv_2109_12402.hasDerivAt_Q_xFromQK`,
  `Papers.arxiv_2109_12402.hasDerivAt_Q_vFromQK`,
  `Papers.arxiv_2109_12402.chiFromXV`, `Papers.arxiv_2109_12402.chiFromXV_def`,
  `Papers.arxiv_2109_12402.chiFromXV_apply`, `Papers.arxiv_2109_12402.angleFromXV`,
  `Papers.arxiv_2109_12402.angleFromXV_def`, `Papers.arxiv_2109_12402.angleFromXV_apply`,
  `Papers.arxiv_2109_12402.phaseFromActionAngle_angleFromXV`,
  `Papers.arxiv_2109_12402.angleFromXV_phaseFromActionAngle`,
  `Papers.arxiv_2109_12402.exists_int_angleFromXV_phaseFromActionAngle`,
  `Papers.arxiv_2109_12402.injOn_phaseFromActionAngle_Ioo`,
  `Papers.arxiv_2109_12402.injOn_phaseFromActionAngle_Ioo_zero_two_pi`,
  `Papers.arxiv_2109_12402.injOn_phaseFromActionAngle_Ioo_half`,
  `Papers.arxiv_2109_12402.lem_Q_at_pi_2`,
  `Papers.arxiv_2109_12402.lem_Q_at_pi_2_inter_empty`.
- **Jacobian, change of variables, and monotonicity**:
  `Papers.arxiv_2109_12402.det_fderiv_phaseFromActionAngle`,
  `Papers.arxiv_2109_12402.isUnit_det_fderiv_phaseFromActionAngle`,
  `Papers.arxiv_2109_12402.exists_openPartialHomeomorph_phaseFromActionAngle`,
  `Papers.arxiv_2109_12402.lem_jacobian_integral`,
  `Papers.arxiv_2109_12402.integral_Ioo_half_strip_eq_actionAngle`,
  `Papers.arxiv_2109_12402.integral_Ioo_quadrant_strip_eq_actionAngle`,
  `Papers.arxiv_2109_12402.lem_jacobian_discrepancy`,
  `Papers.arxiv_2109_12402.strictMonoOn_K_xFromQK_of_small_eps`.

## Source correspondence

- `Glassey.VP.210924.tex`:
  - Section 3.2 (Eq. (3.3), lines 407–439): `Papers.arxiv_2109_12402.chiFromQK`,
    `Papers.arxiv_2109_12402.xFromQK`, `Papers.arxiv_2109_12402.vFromQK`,
    `Papers.arxiv_2109_12402.phaseFromActionAngle`,
    `Papers.arxiv_2109_12402.hasDerivAt_Q_xFromQK`,
    `Papers.arxiv_2109_12402.hasDerivAt_Q_vFromQK`.
  - Section 5.1 (Lemma 5.2, lines 537–554): `Papers.arxiv_2109_12402.lem_Q_at_pi_2`,
    `Papers.arxiv_2109_12402.lem_Q_at_pi_2_inter_empty`.
  - Section 5.2 (Lemma 5.5, lines 603–609):
    `Papers.arxiv_2109_12402.det_fderiv_phaseFromActionAngle`,
    `Papers.arxiv_2109_12402.lem_jacobian_integral`,
    `Papers.arxiv_2109_12402.integral_Ioo_half_strip_eq_actionAngle`,
    `Papers.arxiv_2109_12402.integral_Ioo_quadrant_strip_eq_actionAngle`,
    `Papers.arxiv_2109_12402.lem_jacobian_discrepancy`.
  - Section 5.2 (Proposition 5.7, lines 649–666):
    `Papers.arxiv_2109_12402.strictMonoOn_K_xFromQK_of_small_eps`.

## Formalization Notes

- **Typographical intersection symbol in Lemma 5.2 (`Glassey.VP.210924.tex`,
  lines 538 and 541)**: Line 538 writes $\{x = 0\}$ using $\{Q = \pi/2\} \cap \{Q = -\pi/2\}$
  instead of a union. The intersection is empty
  (`Papers.arxiv_2109_12402.lem_Q_at_pi_2_inter_empty`),
  and the true correspondence is the union formalized in `Papers.arxiv_2109_12402.lem_Q_at_pi_2`.
- **Inverted Jacobian factor in Lemma 5.5 (`Glassey.VP.210924.tex`, lines 603–609,
  and Section 5.2, lines 643–686)**: The change of variables $(x, v) \mapsto (\chi, H)$ has
  Jacobian determinant magnitude $a(\chi, H)$ and $(\chi, H) \mapsto (Q, K)$ has determinant
  $c(H)/a(\chi, H)$, so $(Q, K) \mapsto (x, v)$ has Jacobian determinant $-c(K)^{-1}$
  (`Papers.arxiv_2109_12402.det_fderiv_phaseFromActionAngle`), yielding $dv\,dx =
  c(K)^{-1}\,dQ\,dK$
  (`Papers.arxiv_2109_12402.lem_jacobian_integral`) rather than $c(K)\,dQ\,dK$. On
  $S = \{0 < H_1 < 1\}$, `Papers.arxiv_2109_12402.lem_jacobian_discrepancy` proves
  $\int_S 1\,dx\,dv < 2\pi < \int_0^{2\pi}\!\int_0^1 c_1(K)\,dK\,dQ$.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Function
open scoped ContDiff Interval Topology Real

namespace Papers.arxiv_2109_12402

/-! ### 1. Global Inverse Angle Map chiFromQK -/

section ChiFromQK

/-- Global inverse $\chi_\varepsilon(Q, K)$ of $\chi \mapsto Q_\varepsilon(\chi, K)$ at fixed
energy $K$. -/
def chiFromQK (ε Q K : ℝ) : ℝ := Function.invFun (fun χ ↦ angleFromChi ε χ K) Q

/-- Definitional unfolding of `chiFromQK`. -/
theorem chiFromQK_def (ε Q K : ℝ) :
    chiFromQK ε Q K = Function.invFun (fun χ ↦ angleFromChi ε χ K) Q := rfl

/-- Bijectivity of $\chi \mapsto Q_\varepsilon(\chi, K)$ on $\mathbb{R}$ for $\varepsilon \ge 0$
and $K > 0$. -/
theorem bijective_angleFromChi {ε : ℝ} (hε : 0 ≤ ε) {K : ℝ} (hK : 0 < K) :
    Function.Bijective (fun χ ↦ angleFromChi ε χ K) := by
  refine ⟨(strictMono_angleFromChi hε hK).injective, ?_⟩
  have hcont : Continuous (fun χ ↦ angleFromChi ε χ K) :=
    continuous_iff_continuousAt.mpr fun χ ↦ (hasDerivAt_chi_angleFromChi hε χ hK).continuousAt
  exact hcont.surjective (tendsto_angleFromChi_atTop hε hK) (tendsto_angleFromChi_atBot hε hK)

/-- Right inverse identity $Q_\varepsilon(\chi_\varepsilon(Q, K), K) = Q$ for $\varepsilon \ge 0$
and $K > 0$. -/
theorem angleFromChi_chiFromQK {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    angleFromChi ε (chiFromQK ε Q K) K = Q :=
  Function.rightInverse_invFun (bijective_angleFromChi hε hK).surjective Q

/-- Left inverse identity $\chi_\varepsilon(Q_\varepsilon(\chi, K), K) = \chi$ for
$\varepsilon \ge 0$ and $K > 0$. -/
theorem chiFromQK_angleFromChi {ε : ℝ} (hε : 0 ≤ ε) (χ : ℝ) {K : ℝ} (hK : 0 < K) :
    chiFromQK ε (angleFromChi ε χ K) K = χ :=
  Function.leftInverse_invFun (bijective_angleFromChi hε hK).injective χ

/-- Origin value $\chi_\varepsilon(0, K) = 0$ for $\varepsilon \ge 0$ and $K > 0$. -/
theorem chiFromQK_zero {ε : ℝ} (hε : 0 ≤ ε) {K : ℝ} (hK : 0 < K) : chiFromQK ε 0 K = 0 := by
  calc chiFromQK ε 0 K = chiFromQK ε (angleFromChi ε 0 K) K := by rw [angleFromChi_zero]
    _ = 0 := chiFromQK_angleFromChi hε 0 hK

/-- Oddness $\chi_\varepsilon(-Q, K) = -\chi_\varepsilon(Q, K)$ for $\varepsilon \ge 0$ and
$K > 0$. -/
theorem chiFromQK_neg {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    chiFromQK ε (-Q) K = -chiFromQK ε Q K := by
  apply (strictMono_angleFromChi hε hK).injective; dsimp only
  rw [angleFromChi_chiFromQK hε (-Q) hK, angleFromChi_neg, angleFromChi_chiFromQK hε Q hK]

/-- Half-period shift $\chi_\varepsilon(Q + \pi, K) = \chi_\varepsilon(Q, K) + \pi$ for
$\varepsilon \ge 0$ and $K > 0$. -/
theorem chiFromQK_add_pi {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    chiFromQK ε (Q + Real.pi) K = chiFromQK ε Q K + Real.pi := by
  apply (strictMono_angleFromChi hε hK).injective; dsimp only
  rw [angleFromChi_chiFromQK hε (Q + Real.pi) hK, angleFromChi_add_pi hε,
    angleFromChi_chiFromQK hε Q hK]

/-- Period shift $\chi_\varepsilon(Q + 2\pi, K) = \chi_\varepsilon(Q, K) + 2\pi$ for
$\varepsilon \ge 0$ and $K > 0$. -/
theorem chiFromQK_add_two_pi {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    chiFromQK ε (Q + 2 * Real.pi) K = chiFromQK ε Q K + 2 * Real.pi := by
  apply (strictMono_angleFromChi hε hK).injective; dsimp only
  rw [angleFromChi_chiFromQK hε (Q + 2 * Real.pi) hK, angleFromChi_add_two_pi hε,
    angleFromChi_chiFromQK hε Q hK]

/-- Quarter-period value $\chi_\varepsilon(\pi/2, K) = \pi/2$ for $\varepsilon \ge 0$ and
$K > 0$. -/
theorem chiFromQK_pi_div_two {ε : ℝ} (hε : 0 ≤ ε) {K : ℝ} (hK : 0 < K) :
    chiFromQK ε (Real.pi / 2) K = Real.pi / 2 := by
  calc chiFromQK ε (Real.pi / 2) K
      = chiFromQK ε (angleFromChi ε (Real.pi / 2) K) K := by rw [angleFromChi_pi_div_two hε]
    _ = Real.pi / 2 := chiFromQK_angleFromChi hε (Real.pi / 2) hK

/-- Negative quarter-period value $\chi_\varepsilon(-\pi/2, K) = -\pi/2$ for $\varepsilon \ge 0$
and $K > 0$. -/
theorem chiFromQK_neg_pi_div_two {ε : ℝ} (hε : 0 ≤ ε) {K : ℝ} (hK : 0 < K) :
    chiFromQK ε (-(Real.pi / 2)) K = -(Real.pi / 2) := by
  rw [chiFromQK_neg hε _ hK, chiFromQK_pi_div_two hε hK]

/-- Half-period value $\chi_\varepsilon(\pi, K) = \pi$ for $\varepsilon \ge 0$ and $K > 0$. -/
theorem chiFromQK_pi {ε : ℝ} (hε : 0 ≤ ε) {K : ℝ} (hK : 0 < K) :
    chiFromQK ε Real.pi K = Real.pi := by
  calc chiFromQK ε Real.pi K = chiFromQK ε (angleFromChi ε Real.pi K) K := by
        rw [angleFromChi_pi hε]
    _ = Real.pi := chiFromQK_angleFromChi hε Real.pi hK

/-- Evaluation at $\varepsilon = 0$: $\chi_0(Q, K) = Q$ for $K > 0$. -/
theorem chiFromQK_eps_zero (Q : ℝ) {K : ℝ} (hK : 0 < K) : chiFromQK 0 Q K = Q := by
  calc chiFromQK 0 Q K = chiFromQK 0 (angleFromChi 0 Q K) K := by rw [angleFromChi_eps_zero Q hK]
    _ = Q := chiFromQK_angleFromChi le_rfl Q hK

/-- Strict monotonicity of $Q \mapsto \chi_\varepsilon(Q, K)$ on $\mathbb{R}$ for
$\varepsilon \ge 0$ and $K > 0$. -/
theorem strictMono_chi_chiFromQK {ε : ℝ} (hε : 0 ≤ ε) {K : ℝ} (hK : 0 < K) :
    StrictMono (fun Q ↦ chiFromQK ε Q K) := by
  intro Q₁ Q₂ hQ; by_contra hle; push Not at hle
  have hmono := (strictMono_angleFromChi hε hK).monotone hle
  rw [angleFromChi_chiFromQK hε Q₁ hK, angleFromChi_chiFromQK hε Q₂ hK] at hmono
  linarith

/-- Quarter-period closed interval preservation on $[0, \pi/2]$. -/
theorem chiFromQK_mem_Icc_zero_pi_div_two {ε : ℝ} (hε : 0 ≤ ε) {Q K : ℝ} (hK : 0 < K)
    (hQ : Q ∈ Set.Icc 0 (Real.pi / 2)) : chiFromQK ε Q K ∈ Set.Icc 0 (Real.pi / 2) := by
  have hm := (strictMono_chi_chiFromQK hε hK).monotone
  exact ⟨(chiFromQK_zero hε hK).symm.trans_le (hm hQ.1),
    (hm hQ.2).trans_eq (chiFromQK_pi_div_two hε hK)⟩

/-- Quarter-period half-open interval preservation on $[0, \pi/2)$. -/
theorem chiFromQK_mem_Ico_zero_pi_div_two {ε : ℝ} (hε : 0 ≤ ε) {Q K : ℝ} (hK : 0 < K)
    (hQ : Q ∈ Set.Ico 0 (Real.pi / 2)) : chiFromQK ε Q K ∈ Set.Ico 0 (Real.pi / 2) := by
  have hs := strictMono_chi_chiFromQK hε hK
  exact ⟨(chiFromQK_zero hε hK).symm.trans_le (hs.monotone hQ.1),
    (hs hQ.2).trans_eq (chiFromQK_pi_div_two hε hK)⟩

/-- General open interval transfer under $\chi_\varepsilon(\cdot, K)$. -/
theorem chiFromQK_mem_Ioo {ε : ℝ} (hε : 0 ≤ ε) {a b Q K : ℝ} (hK : 0 < K)
    (hQ : Q ∈ Set.Ioo (angleFromChi ε a K) (angleFromChi ε b K)) :
    chiFromQK ε Q K ∈ Set.Ioo a b := by
  have hs := strictMono_chi_chiFromQK hε hK
  exact ⟨(chiFromQK_angleFromChi hε a hK).symm.trans_lt (hs hQ.1),
    (hs hQ.2).trans_eq (chiFromQK_angleFromChi hε b hK)⟩

/-- Open interval preservation on $(-\pi, \pi)$. -/
theorem chiFromQK_mem_Ioo_neg_pi_pi {ε : ℝ} (hε : 0 ≤ ε) {Q K : ℝ} (hK : 0 < K)
    (hQ : Q ∈ Set.Ioo (-Real.pi) Real.pi) : chiFromQK ε Q K ∈ Set.Ioo (-Real.pi) Real.pi := by
  refine chiFromQK_mem_Ioo hε hK ?_
  rw [angleFromChi_neg, angleFromChi_pi hε]; exact hQ

/-- Open interval preservation on $(0, 2\pi)$. -/
theorem chiFromQK_mem_Ioo_zero_two_pi {ε : ℝ} (hε : 0 ≤ ε) {Q K : ℝ} (hK : 0 < K)
    (hQ : Q ∈ Set.Ioo 0 (2 * Real.pi)) : chiFromQK ε Q K ∈ Set.Ioo 0 (2 * Real.pi) := by
  refine chiFromQK_mem_Ioo hε hK ?_
  rw [angleFromChi_zero, show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring,
    angleFromChi_add_two_pi hε, angleFromChi_zero]
  exact ⟨hQ.1, by linarith [hQ.2]⟩

/-- Open interval preservation on $(-\pi/2, \pi/2)$. -/
theorem chiFromQK_mem_Ioo_neg_pi_div_two_pi_div_two {ε : ℝ} (hε : 0 ≤ ε) {Q K : ℝ} (hK : 0 < K)
    (hQ : Q ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) :
    chiFromQK ε Q K ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) := by
  refine chiFromQK_mem_Ioo hε hK ?_
  rw [neg_div, angleFromChi_neg_pi_div_two hε, angleFromChi_pi_div_two hε, ← neg_div]; exact hQ

/-- Open interval preservation on $(0, \pi/2)$. -/
theorem chiFromQK_mem_Ioo_zero_pi_div_two {ε : ℝ} (hε : 0 ≤ ε) {Q K : ℝ} (hK : 0 < K)
    (hQ : Q ∈ Set.Ioo 0 (Real.pi / 2)) : chiFromQK ε Q K ∈ Set.Ioo 0 (Real.pi / 2) := by
  refine chiFromQK_mem_Ioo hε hK ?_
  rw [angleFromChi_zero, angleFromChi_pi_div_two hε]; exact hQ

/-- Half-open interval preservation on $(-\pi, \pi]$. -/
theorem chiFromQK_mem_Ioc_neg_pi_pi {ε : ℝ} (hε : 0 ≤ ε) {Q K : ℝ} (hK : 0 < K)
    (hQ : Q ∈ Set.Ioc (-Real.pi) Real.pi) : chiFromQK ε Q K ∈ Set.Ioc (-Real.pi) Real.pi := by
  have hs := strictMono_chi_chiFromQK hε hK
  have h1 := hs hQ.1; have h2 := hs.monotone hQ.2; dsimp only at h1 h2
  rw [chiFromQK_neg hε _ hK, chiFromQK_pi hε hK] at h1
  rw [chiFromQK_pi hε hK] at h2
  exact ⟨h1, h2⟩

private lemma fderiv_angleFromChi_fst_apply {ε : ℝ} (hε : 0 ≤ ε) {χ K : ℝ} (hK : 0 < K) :
    fderiv ℝ (fun p : ℝ × ℝ ↦ angleFromChi ε p.1 p.2) (χ, K) (1, 0) =
      frequency ε K * invAngularSpeed ε χ K := by
  have hU : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ angleFromChi ε p.1 p.2) (χ, K) :=
    ((contDiffOn_angleFromChi hε (n := 1)).differentiableOn one_ne_zero (χ, K)
      ⟨mem_univ _, hK⟩).differentiableAt (hU.mem_nhds ⟨mem_univ _, hK⟩)
  have hpath : HasDerivAt (fun η : ℝ ↦ (η, K)) (1, 0) χ :=
    (hasDerivAt_id χ).prodMk (hasDerivAt_const χ K)
  have h1 := hd.hasFDerivAt.comp_hasDerivAt χ hpath
  exact h1.deriv.symm.trans (hasDerivAt_chi_angleFromChi hε χ hK).deriv

/-- Joint smoothness of $(Q, K) \mapsto \chi_\varepsilon(Q, K)$ on $\mathbb{R} \times (0, \infty)$
for $\varepsilon \ge 0$. -/
theorem contDiffOn_chiFromQK {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ∞} :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ chiFromQK ε p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) := by
  let U : Set (ℝ × ℝ) := Set.univ ×ˢ Set.Ioi (0 : ℝ)
  have hU : IsOpen U := isOpen_univ.prod isOpen_Ioi
  let Ψ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (angleFromChi ε p.1 p.2, p.2)
  let Φ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (chiFromQK ε p.1 p.2, p.2)
  let m : ℕ∞ := max n 1
  have hm_ge : (1 : WithTop ℕ∞) ≤ m := by exact_mod_cast le_max_right n 1
  have hn_le : (n : WithTop ℕ∞) ≤ m := by exact_mod_cast le_max_left n 1
  have hΨ_cd : ContDiffOn ℝ m Ψ U :=
    (contDiffOn_angleFromChi hε (n := m)).prodMk contDiffOn_snd
  have hΦ_at : ∀ q₀ ∈ U, ContDiffAt ℝ m Φ q₀ := by
    intro q₀ hq₀
    have hK₀ : 0 < q₀.2 := hq₀.2
    let p₀ : ℝ × ℝ := Φ q₀
    have hp₀ : p₀ ∈ U := ⟨mem_univ _, hK₀⟩
    have hdet : (fderiv ℝ Ψ p₀).det ≠ 0 := by
      have hcomp1 := ((contDiffOn_angleFromChi hε (n := 1)).differentiableOn one_ne_zero p₀
        hp₀).differentiableAt (hU.mem_nhds hp₀)
      have hpair : fderiv ℝ Ψ p₀ =
          (fderiv ℝ (fun p : ℝ × ℝ ↦ angleFromChi ε p.1 p.2) p₀).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ) :=
        (hcomp1.hasFDerivAt.prodMk hasFDerivAt_snd).fderiv
      have hf1 : fderiv ℝ Ψ p₀ (1, 0) =
          (frequency ε q₀.2 * invAngularSpeed ε (chiFromQK ε q₀.1 q₀.2) q₀.2, 0) := by
        rw [hpair, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd']
        exact Prod.ext (fderiv_angleFromChi_fst_apply hε hK₀) rfl
      have hf2 : (fderiv ℝ Ψ p₀ (0, 1)).2 = 1 := by
        rw [hpair, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_snd']
      rw [ContinuousLinearMap.det, LinearMap.det_finTwoProd]
      simp only [ContinuousLinearMap.coe_coe, hf1, hf2, mul_one, zero_mul, sub_zero]
      have hf_pos : 0 < frequency ε q₀.2 := lt_of_lt_of_le zero_lt_one (one_le_frequency hε q₀.2)
      exact (mul_pos hf_pos (invAngularSpeed_pos hε _ q₀.2)).ne'
    obtain ⟨Θ, hΘ, hp₀Θ, hΘU, hΘsymm⟩ := TauCeti.ContDiffOn.exists_openPartialHomeomorph
      hΨ_cd hU hp₀ hm_ge (ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hdet)
    have hq₀Θ : q₀ ∈ Θ.target := by
      have hΨp₀ : Ψ p₀ = q₀ := by ext <;> [exact angleFromChi_chiFromQK hε q₀.1 hK₀; rfl]
      rw [← hΨp₀, ← hΘ]; exact Θ.map_source hp₀Θ
    have hev : Φ =ᶠ[𝓝 q₀] Θ.symm := by
      filter_upwards [Θ.open_target.mem_nhds hq₀Θ] with q hq
      have hsq : Θ.symm q ∈ U := hΘU (Θ.map_target hq)
      have hrt : Ψ (Θ.symm q) = q := by rw [← hΘ]; exact Θ.right_inv hq
      ext
      · conv_lhs => rw [← hrt]
        exact chiFromQK_angleFromChi hε _ hsq.2
      · exact (congrArg Prod.snd hrt).symm
    exact (hΘsymm.contDiffAt (Θ.open_target.mem_nhds hq₀Θ)).congr_of_eventuallyEq hev
  have hΦ_on : ContDiffOn ℝ m Φ U := fun q hq ↦ (hΦ_at q hq).contDiffWithinAt
  exact contDiffOn_fst.comp (hΦ_on.of_le hn_le) fun _ _ ↦ mem_univ _

/-- Exact $Q$-derivative $\partial_Q \chi_\varepsilon(Q, K) = a_\varepsilon(\chi_\varepsilon(Q, K),
K) / c_\varepsilon(K)$ for $\varepsilon \ge 0$ and $K > 0$. -/
theorem hasDerivAt_Q_chiFromQK {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    HasDerivAt (fun q ↦ chiFromQK ε q K)
      (angularSpeed ε (chiFromQK ε Q K) K / frequency ε K) Q := by
  have hU : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hcd := ((contDiffOn_chiFromQK hε (n := 1)).differentiableOn one_ne_zero (Q, K)
    ⟨mem_univ Q, hK⟩).differentiableAt (hU.mem_nhds ⟨mem_univ Q, hK⟩)
  have hpath : DifferentiableAt ℝ (fun q : ℝ ↦ (q, K)) Q :=
    differentiableAt_id.prodMk (differentiableAt_const K)
  have hg_diff : DifferentiableAt ℝ (fun q ↦ chiFromQK ε q K) Q :=
    hcd.comp (f := fun q : ℝ ↦ (q, K)) Q hpath
  have hf_deriv := hasDerivAt_chi_angleFromChi hε (chiFromQK ε Q K) hK
  have hcomp := hf_deriv.comp Q hg_diff.hasDerivAt
  have hprod : frequency ε K * invAngularSpeed ε (chiFromQK ε Q K) K *
      deriv (fun q ↦ chiFromQK ε q K) Q = 1 :=
    (hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦
      (angleFromChi_chiFromQK hε q hK).symm)).unique (hasDerivAt_id Q)
  have hfreq_pos : 0 < frequency ε K := lt_of_lt_of_le zero_lt_one (one_le_frequency hε K)
  refine hg_diff.hasDerivAt.congr_deriv ?_
  rw [eq_div_iff hfreq_pos.ne']
  have ha_ne : angularSpeed ε (chiFromQK ε Q K) K ≠ 0 :=
    (angularSpeed_pos hε (chiFromQK ε Q K) K).ne'
  calc deriv (fun q ↦ chiFromQK ε q K) Q * frequency ε K
      = (frequency ε K * (angularSpeed ε (chiFromQK ε Q K) K)⁻¹ *
          deriv (fun q ↦ chiFromQK ε q K) Q) * angularSpeed ε (chiFromQK ε Q K) K := by
        field_simp [ha_ne]
    _ = 1 * angularSpeed ε (chiFromQK ε Q K) K := by rw [← invAngularSpeed_apply, hprod]
    _ = angularSpeed ε (chiFromQK ε Q K) K := one_mul _

/-- Vanishing of $\partial_K \chi_\varepsilon(\pi/2, K)$ for $\varepsilon \ge 0$ and $K > 0$. -/
theorem deriv_K_chiFromQK_pi_div_two {ε : ℝ} (hε : 0 ≤ ε) {K : ℝ} (hK : 0 < K) :
    deriv (fun k ↦ chiFromQK ε (Real.pi / 2) k) K = 0 := by
  have hev : (fun k ↦ chiFromQK ε (Real.pi / 2) k) =ᶠ[𝓝 K] fun _ ↦ Real.pi / 2 := by
    filter_upwards [isOpen_Ioi.mem_nhds hK] with k hk; exact chiFromQK_pi_div_two hε hk
  rw [hev.deriv_eq, deriv_const]

end ChiFromQK

/-! ### 2. Action-Angle Coordinates and Forward Map -/

section ActionAngleMap

/-- Spatial coordinate $x_\varepsilon(\chi_\varepsilon(Q, K), K)$ in action-angle variables. -/
def xFromQK (ε Q K : ℝ) : ℝ := xFromChiH ε (chiFromQK ε Q K) K

/-- Definitional unfolding of `xFromQK`. -/
theorem xFromQK_def (ε Q K : ℝ) : xFromQK ε Q K = xFromChiH ε (chiFromQK ε Q K) K := rfl

@[simp, grind =]
theorem xFromQK_apply (ε Q K : ℝ) : xFromQK ε Q K = xFromChiH ε (chiFromQK ε Q K) K := rfl

/-- Velocity coordinate $v(\chi_\varepsilon(Q, K), K)$ in action-angle variables. -/
def vFromQK (ε Q K : ℝ) : ℝ := vFromChiH (chiFromQK ε Q K) K

/-- Definitional unfolding of `vFromQK`. -/
theorem vFromQK_def (ε Q K : ℝ) : vFromQK ε Q K = vFromChiH (chiFromQK ε Q K) K := rfl

@[simp, grind =]
theorem vFromQK_apply (ε Q K : ℝ) : vFromQK ε Q K = vFromChiH (chiFromQK ε Q K) K := rfl

/-- Phase-space coordinate map $(Q, K) \mapsto (x_\varepsilon(Q, K), v_\varepsilon(Q, K))$. -/
def phaseFromActionAngle (ε : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (xFromQK ε p.1 p.2, vFromQK ε p.1 p.2)

/-- Definitional unfolding of `phaseFromActionAngle`. -/
theorem phaseFromActionAngle_def (ε : ℝ) (p : ℝ × ℝ) :
    phaseFromActionAngle ε p = (xFromQK ε p.1 p.2, vFromQK ε p.1 p.2) := rfl

@[simp, grind =]
theorem phaseFromActionAngle_apply (ε : ℝ) (p : ℝ × ℝ) :
    phaseFromActionAngle ε p = (xFromQK ε p.1 p.2, vFromQK ε p.1 p.2) := rfl

/-- Evenness of $x_\varepsilon(Q, K)$ in $Q$ for $\varepsilon \ge 0$ and $K > 0$. -/
theorem xFromQK_neg {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    xFromQK ε (-Q) K = xFromQK ε Q K := by
  rw [xFromQK_apply, chiFromQK_neg hε Q hK, xFromChiH_neg, xFromQK_apply]

/-- Half-period antisymmetry $x_\varepsilon(Q + \pi, K) = -x_\varepsilon(Q, K)$. -/
theorem xFromQK_add_pi {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    xFromQK ε (Q + Real.pi) K = -xFromQK ε Q K := by
  rw [xFromQK_apply, chiFromQK_add_pi hε Q hK, xFromChiH_add_pi, xFromQK_apply]

/-- $2\pi$-periodicity of $x_\varepsilon(Q, K)$ in $Q$. -/
theorem xFromQK_add_two_pi {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    xFromQK ε (Q + 2 * Real.pi) K = xFromQK ε Q K := by
  rw [xFromQK_apply, chiFromQK_add_two_pi hε Q hK, xFromChiH_add_two_pi, xFromQK_apply]

/-- Vanishing of $x_\varepsilon(\pi/2, K)$. -/
theorem xFromQK_pi_div_two {ε : ℝ} (hε : 0 ≤ ε) {K : ℝ} (hK : 0 < K) :
    xFromQK ε (Real.pi / 2) K = 0 := by
  rw [xFromQK_apply, chiFromQK_pi_div_two hε hK, xFromChiH_pi_div_two]

/-- Vanishing of $x_\varepsilon(-\pi/2, K)$. -/
theorem xFromQK_neg_pi_div_two {ε : ℝ} (hε : 0 ≤ ε) {K : ℝ} (hK : 0 < K) :
    xFromQK ε (-(Real.pi / 2)) K = 0 := by
  rw [xFromQK_apply, chiFromQK_neg_pi_div_two hε hK, xFromChiH_neg_pi_div_two]

/-- Oddness of $v_\varepsilon(Q, K)$ in $Q$ for $\varepsilon \ge 0$ and $K > 0$. -/
theorem vFromQK_neg {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    vFromQK ε (-Q) K = -vFromQK ε Q K := by
  rw [vFromQK_apply, chiFromQK_neg hε Q hK, vFromChiH_neg, vFromQK_apply]

/-- Half-period antisymmetry $v_\varepsilon(Q + \pi, K) = -v_\varepsilon(Q, K)$. -/
theorem vFromQK_add_pi {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    vFromQK ε (Q + Real.pi) K = -vFromQK ε Q K := by
  rw [vFromQK_apply, chiFromQK_add_pi hε Q hK, vFromChiH_add_pi, vFromQK_apply]

/-- $2\pi$-periodicity of $v_\varepsilon(Q, K)$ in $Q$. -/
theorem vFromQK_add_two_pi {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    vFromQK ε (Q + 2 * Real.pi) K = vFromQK ε Q K := by
  rw [vFromQK_apply, chiFromQK_add_two_pi hε Q hK, vFromChiH_add_two_pi, vFromQK_apply]

/-- Evaluation $v_\varepsilon(\pi/2, K) = \sqrt{2K}$. -/
theorem vFromQK_pi_div_two {ε : ℝ} (hε : 0 ≤ ε) {K : ℝ} (hK : 0 < K) :
    vFromQK ε (Real.pi / 2) K = Real.sqrt (2 * K) := by
  rw [vFromQK_apply, chiFromQK_pi_div_two hε hK, vFromChiH_pi_div_two]

/-- Evaluation $v_\varepsilon(-\pi/2, K) = -\sqrt{2K}$. -/
theorem vFromQK_neg_pi_div_two {ε : ℝ} (hε : 0 ≤ ε) {K : ℝ} (hK : 0 < K) :
    vFromQK ε (-(Real.pi / 2)) K = -Real.sqrt (2 * K) := by
  rw [vFromQK_apply, chiFromQK_neg_pi_div_two hε hK, vFromChiH_neg_pi_div_two]

/-- Nonnegativity of $x_\varepsilon(Q, K)$ for $Q \in [-\pi/2, \pi/2]$, $\varepsilon \ge 0$, and
$K > 0$. -/
theorem xFromQK_nonneg_of_mem_Icc {ε : ℝ} (hε : 0 ≤ ε) {Q K : ℝ} (hK : 0 < K)
    (hQ : Q ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2)) : 0 ≤ xFromQK ε Q K := by
  have hm := (strictMono_chi_chiFromQK hε hK).monotone
  have hχ : chiFromQK ε Q K ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨(chiFromQK_neg_pi_div_two hε hK).symm.trans_le (hm hQ.1),
      (hm hQ.2).trans_eq (chiFromQK_pi_div_two hε hK)⟩
  rw [xFromQK_apply, xFromChiH_apply, ← rectifySpaceInv_zero ε]
  exact (strictMono_rectifySpaceInv hε).monotone
    (mul_nonneg (Real.sqrt_nonneg _) (Real.cos_nonneg_of_mem_Icc hχ))

/-- Strict positivity of $x_\varepsilon(Q, K)$ for $Q \in (-\pi/2, \pi/2)$, $\varepsilon \ge 0$,
and $K > 0$. -/
theorem xFromQK_pos_of_mem_Ioo {ε : ℝ} (hε : 0 ≤ ε) {Q K : ℝ} (hK : 0 < K)
    (hQ : Q ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) : 0 < xFromQK ε Q K := by
  rw [← neg_div] at hQ
  have hχ := chiFromQK_mem_Ioo_neg_pi_div_two_pi_div_two hε hK hQ
  rw [neg_div] at hχ
  rw [xFromQK_apply, xFromChiH_apply, ← rectifySpaceInv_zero ε]
  exact strictMono_rectifySpaceInv hε
    (mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.cos_pos_of_mem_Ioo hχ))

/-- Strict positivity of $v_\varepsilon(Q, K)$ for $Q \in (0, \pi)$, $\varepsilon \ge 0$, and
$K > 0$. -/
theorem vFromQK_pos_of_mem_Ioo {ε : ℝ} (hε : 0 ≤ ε) {Q K : ℝ} (hK : 0 < K)
    (hQ : Q ∈ Set.Ioo 0 Real.pi) : 0 < vFromQK ε Q K := by
  have hs := strictMono_chi_chiFromQK hε hK
  have hχ : chiFromQK ε Q K ∈ Set.Ioo 0 Real.pi :=
    ⟨(chiFromQK_zero hε hK).symm.trans_lt (hs hQ.1), (hs hQ.2).trans_eq (chiFromQK_pi hε hK)⟩
  rw [vFromQK_apply, vFromChiH_apply]
  exact mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.sin_pos_of_mem_Ioo hχ)

/-- Hamiltonian conservation $H_\varepsilon(x_\varepsilon(Q, K), v_\varepsilon(Q, K)) = K$. -/
theorem hamiltonian_phaseFromActionAngle {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 ≤ K) :
    hamiltonian ε (xFromQK ε Q K) (vFromQK ε Q K) = K :=
  hamiltonian_xFromChiH_vFromChiH hε (chiFromQK ε Q K) hK

/-- Joint smoothness of $(Q, K) \mapsto x_\varepsilon(Q, K)$ on $\mathbb{R} \times (0, \infty)$. -/
theorem contDiffOn_xFromQK {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ∞} :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ xFromQK ε p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) :=
  (contDiffOn_xFromChiH hε (n := n)).comp ((contDiffOn_chiFromQK hε).prodMk contDiffOn_snd)
    fun _ hp ↦ ⟨mem_univ _, hp.2⟩

/-- Joint smoothness of $(Q, K) \mapsto v_\varepsilon(Q, K)$ on $\mathbb{R} \times (0, \infty)$. -/
theorem contDiffOn_vFromQK {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ∞} :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ vFromQK ε p.1 p.2) (Set.univ ×ˢ Set.Ioi 0) :=
  (contDiffOn_vFromChiH (n := n)).comp ((contDiffOn_chiFromQK hε).prodMk contDiffOn_snd)
    fun _ hp ↦ ⟨mem_univ _, hp.2⟩

/-- Joint smoothness of `phaseFromActionAngle ε` on $\mathbb{R} \times (0, \infty)$. -/
theorem contDiffOn_phaseFromActionAngle {ε : ℝ} (hε : 0 ≤ ε) {n : ℕ∞} :
    ContDiffOn ℝ n (phaseFromActionAngle ε) (Set.univ ×ˢ Set.Ioi 0) :=
  (contDiffOn_xFromQK hε).prodMk (contDiffOn_vFromQK hε)

/-- Exact $Q$-derivative $\partial_Q x_\varepsilon(Q, K) = -v_\varepsilon(Q, K) / c_\varepsilon(K)$.
-/
theorem hasDerivAt_Q_xFromQK {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    HasDerivAt (fun q ↦ xFromQK ε q K) (-vFromQK ε Q K / frequency ε K) Q := by
  have hc := (hasDerivAt_chi_xFromChiH hε (chiFromQK ε Q K) K).comp Q
    (hasDerivAt_Q_chiFromQK hε Q hK)
  refine hc.congr_deriv ?_
  have hs_pos : 0 < Real.sqrt (1 + ε * xFromChiH ε (chiFromQK ε Q K) K ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hd_pos : 0 < 1 + 2 * ε * xFromChiH ε (chiFromQK ε Q K) K ^ 2 := by positivity
  have hf_pos : 0 < frequency ε K := lt_of_lt_of_le zero_lt_one (one_le_frequency hε K)
  rw [angularSpeed_apply, vFromQK_apply]
  field_simp [hs_pos.ne', hd_pos.ne', hf_pos.ne']

/-- Exact $Q$-derivative $\partial_Q v_\varepsilon(Q, K) = \Phi_\varepsilon'(x_\varepsilon(Q, K))
/ c_\varepsilon(K)$. -/
theorem hasDerivAt_Q_vFromQK {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    HasDerivAt (fun q ↦ vFromQK ε q K)
      (confiningPotentialDeriv ε (xFromQK ε Q K) / frequency ε K) Q := by
  have hc := (hasDerivAt_chi_vFromChiH (chiFromQK ε Q K) K).comp Q
    (hasDerivAt_Q_chiFromQK hε Q hK)
  refine hc.congr_deriv ?_
  have hrect : xFromChiH ε (chiFromQK ε Q K) K *
      Real.sqrt (1 + ε * xFromChiH ε (chiFromQK ε Q K) K ^ 2) =
      Real.sqrt (2 * K) * Real.cos (chiFromQK ε Q K) := by
    rw [← rectifySpace_apply, xFromChiH_apply, rectifySpace_rectifySpaceInv hε]
  have hs_pos : 0 < Real.sqrt (1 + ε * xFromChiH ε (chiFromQK ε Q K) K ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hf_pos : 0 < frequency ε K := lt_of_lt_of_le zero_lt_one (one_le_frequency hε K)
  rw [angularSpeed_apply, xFromQK_apply, confiningPotentialDeriv_apply, ← hrect]
  field_simp [hs_pos.ne', hf_pos.ne']

/-- Forward intermediate phase angle $\chi_\varepsilon(x, v) = \arg(\psi_\varepsilon(x) + i v)$.
-/
def chiFromXV (ε : ℝ) (p : ℝ × ℝ) : ℝ := Complex.arg (rectifySpace ε p.1 + p.2 * Complex.I)

/-- Definitional unfolding of `chiFromXV`. -/
theorem chiFromXV_def (ε : ℝ) (p : ℝ × ℝ) :
    chiFromXV ε p = Complex.arg (rectifySpace ε p.1 + p.2 * Complex.I) := rfl

@[simp, grind =]
theorem chiFromXV_apply (ε : ℝ) (p : ℝ × ℝ) :
    chiFromXV ε p = Complex.arg (rectifySpace ε p.1 + p.2 * Complex.I) := rfl

/-- Forward action-angle angle coordinate $Q_\varepsilon(x, v)$. -/
def angleFromXV (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  angleFromChi ε (chiFromXV ε p) (hamiltonian ε p.1 p.2)

/-- Definitional unfolding of `angleFromXV`. -/
theorem angleFromXV_def (ε : ℝ) (p : ℝ × ℝ) :
    angleFromXV ε p = angleFromChi ε (chiFromXV ε p) (hamiltonian ε p.1 p.2) := rfl

@[simp, grind =]
theorem angleFromXV_apply (ε : ℝ) (p : ℝ × ℝ) :
    angleFromXV ε p = angleFromChi ε (chiFromXV ε p) (hamiltonian ε p.1 p.2) := rfl

private lemma norm_rectify_add_mul_I {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ × ℝ) :
    ‖(rectifySpace ε p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ =
      Real.sqrt (2 * hamiltonian ε p.1 p.2) := by
  have hnorm_sq : ‖(rectifySpace ε p.1 : ℂ) + (p.2 : ℂ) * Complex.I‖ ^ 2 =
      2 * hamiltonian ε p.1 p.2 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I, hamiltonian_apply]
    linarith [rectifySpace_sq_div_two hε p.1]
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]

private lemma xFromChiH_chiFromXV {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ × ℝ) :
    xFromChiH ε (chiFromXV ε p) (hamiltonian ε p.1 p.2) = p.1 := by
  let z : ℂ := (rectifySpace ε p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hcos := Complex.norm_mul_cos_arg z
  have hre : z.re = rectifySpace ε p.1 := by simp [z]
  rw [norm_rectify_add_mul_I hε, hre] at hcos
  rw [xFromChiH_apply, chiFromXV_apply, hcos, rectifySpaceInv_rectifySpace hε]

private lemma vFromChiH_chiFromXV {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ × ℝ) :
    vFromChiH (chiFromXV ε p) (hamiltonian ε p.1 p.2) = p.2 := by
  let z : ℂ := (rectifySpace ε p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hsin := Complex.norm_mul_sin_arg z
  have him : z.im = p.2 := by simp [z]
  rw [norm_rectify_add_mul_I hε, him] at hsin
  rw [vFromChiH_apply, chiFromXV_apply, hsin]

/-- Right inverse identity recovering $p \ne (0, 0)$ from $(Q_\varepsilon(p), H_\varepsilon(p))$.
-/
theorem phaseFromActionAngle_angleFromXV {ε : ℝ} (hε : 0 ≤ ε) {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    phaseFromActionAngle ε (angleFromXV ε p, hamiltonian ε p.1 p.2) = p := by
  have hK : 0 < hamiltonian ε p.1 p.2 :=
    (hamiltonian_pos_iff hε p.1 p.2).mpr (fun h ↦ hp (by simpa [Prod.ext_iff] using h))
  have hchi : chiFromQK ε (angleFromXV ε p) (hamiltonian ε p.1 p.2) = chiFromXV ε p := by
    rw [angleFromXV_apply, chiFromQK_angleFromChi hε _ hK]
  ext
  · rw [phaseFromActionAngle_apply, xFromQK_apply, hchi, xFromChiH_chiFromXV hε]
  · rw [phaseFromActionAngle_apply, vFromQK_apply, hchi, vFromChiH_chiFromXV hε]

private lemma rectify_phase_complex_eq {ε : ℝ} (hε : 0 ≤ ε) (Q K : ℝ) :
    (rectifySpace ε (xFromQK ε Q K) : ℂ) + (vFromQK ε Q K : ℂ) * Complex.I =
      (Real.sqrt (2 * K) : ℂ) *
        (Complex.cos (chiFromQK ε Q K) + Complex.sin (chiFromQK ε Q K) * Complex.I) := by
  have hx : rectifySpace ε (xFromQK ε Q K) = Real.sqrt (2 * K) * Real.cos (chiFromQK ε Q K) := by
    rw [xFromQK_apply, xFromChiH_apply, rectifySpace_rectifySpaceInv hε]
  rw [hx, vFromQK_apply, vFromChiH_apply]
  push_cast; ring

/-- Left inverse identity on $(-\pi, \pi] \times (0, \infty)$ for $\varepsilon \ge 0$. -/
theorem angleFromXV_phaseFromActionAngle {ε : ℝ} (hε : 0 ≤ ε) {Q K : ℝ} (hK : 0 < K)
    (hQ : Q ∈ Set.Ioc (-Real.pi) Real.pi) :
    (angleFromXV ε (phaseFromActionAngle ε (Q, K)),
      hamiltonian ε (xFromQK ε Q K) (vFromQK ε Q K)) = (Q, K) := by
  have hχ := chiFromQK_mem_Ioc_neg_pi_pi hε hK hQ
  have harg : chiFromXV ε (phaseFromActionAngle ε (Q, K)) = chiFromQK ε Q K := by
    rw [chiFromXV_apply, phaseFromActionAngle_apply, rectify_phase_complex_eq hε Q K]
    exact Complex.arg_mul_cos_add_sin_mul_I (Real.sqrt_pos.mpr (by linarith)) hχ
  ext
  · rw [angleFromXV_apply, phaseFromActionAngle_apply, hamiltonian_phaseFromActionAngle hε Q hK.le,
      show chiFromXV ε (xFromQK ε Q K, vFromQK ε Q K) = chiFromQK ε Q K from harg,
      angleFromChi_chiFromQK hε Q hK]
  · exact hamiltonian_phaseFromActionAngle hε Q hK.le

private lemma angleFromChi_add_two_pi_mul_int {ε : ℝ} (hε : 0 ≤ ε) (χ K : ℝ) (m : ℤ) :
    angleFromChi ε (χ + m * (2 * Real.pi)) K = angleFromChi ε χ K + m * (2 * Real.pi) := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [Int.cast_add, Int.cast_one, Int.cast_natCast]
    rw [Int.cast_natCast] at ih
    rw [show χ + ((k : ℝ) + 1) * (2 * Real.pi) = (χ + (k : ℝ) * (2 * Real.pi)) + 2 * Real.pi
      by ring, angleFromChi_add_two_pi hε, ih]; ring
  | pred k ih =>
    have hstep := angleFromChi_add_two_pi hε (χ + (-(k : ℝ) - 1) * (2 * Real.pi)) K
    rw [show χ + (-(k : ℝ) - 1) * (2 * Real.pi) + 2 * Real.pi =
      χ + (-(k : ℝ)) * (2 * Real.pi) by ring] at hstep
    rw [Int.cast_sub, Int.cast_neg, Int.cast_natCast, Int.cast_one]
    rw [Int.cast_neg, Int.cast_natCast] at ih
    linarith

/-- General $2\pi$-shift equivalence for the roundtrip $(Q, K) \mapsto (x, v) \mapsto (Q, K)$.
-/
theorem exists_int_angleFromXV_phaseFromActionAngle {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ)
    {K : ℝ} (hK : 0 < K) :
    ∃ m : ℤ, angleFromXV ε (phaseFromActionAngle ε (Q, K)) = Q + m * (2 * Real.pi) := by
  set χ := chiFromQK ε Q K
  set χ' := chiFromXV ε (phaseFromActionAngle ε (Q, K))
  let z : ℂ := (rectifySpace ε (xFromQK ε Q K) : ℂ) + (vFromQK ε Q K : ℂ) * Complex.I
  have hz : Complex.exp (χ' * Complex.I) = Complex.exp (χ * Complex.I) := by
    have hnorm : ‖z‖ = Real.sqrt (2 * K) :=
      (norm_rectify_add_mul_I hε (xFromQK ε Q K, vFromQK ε Q K)).trans
        (by rw [hamiltonian_phaseFromActionAngle hε Q hK.le])
    have hexp_lhs := Complex.norm_mul_exp_arg_mul_I z
    rw [hnorm, show z.arg = χ' from rfl] at hexp_lhs
    have hz_eq : z = (Real.sqrt (2 * K) : ℂ) * Complex.exp (χ * Complex.I) := by
      dsimp only [z]; rw [rectify_phase_complex_eq hε Q K, ← Complex.exp_mul_I]
    rw [hz_eq] at hexp_lhs
    exact mul_left_cancel₀
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by linarith)).ne') hexp_lhs
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hz
  have hχ' : χ' = χ + m * (2 * Real.pi) := by
    simpa [Complex.I_ne_zero, mul_div_assoc] using congrArg (fun w : ℂ ↦ (w / Complex.I).re) hm
  refine ⟨m, ?_⟩
  rw [angleFromXV_apply, phaseFromActionAngle_apply, hamiltonian_phaseFromActionAngle hε Q hK.le,
    show chiFromXV ε (xFromQK ε Q K, vFromQK ε Q K) = χ' from rfl, hχ',
    angleFromChi_add_two_pi_mul_int hε, angleFromChi_chiFromQK hε Q hK]

private lemma injOn_phaseFromActionAngle_Ioo_add_two_pi {ε : ℝ} (hε : 0 ≤ ε) (a : ℝ) :
    Set.InjOn (phaseFromActionAngle ε) (Set.Ioo a (a + 2 * Real.pi) ×ˢ Set.Ioi 0) := by
  rintro ⟨Q₁, K₁⟩ ⟨hQ₁, hK₁⟩ ⟨Q₂, K₂⟩ ⟨hQ₂, hK₂⟩ heq
  have hK : K₁ = K₂ := by
    calc K₁ = hamiltonian ε (xFromQK ε Q₁ K₁) (vFromQK ε Q₁ K₁) :=
          (hamiltonian_phaseFromActionAngle hε Q₁ hK₁.le).symm
      _ = hamiltonian ε (xFromQK ε Q₂ K₂) (vFromQK ε Q₂ K₂) := by
          have hx := congrArg Prod.fst heq; have hv := congrArg Prod.snd heq
          simp only [phaseFromActionAngle_apply] at hx hv; rw [hx, hv]
      _ = K₂ := hamiltonian_phaseFromActionAngle hε Q₂ hK₂.le
  subst hK
  obtain ⟨m₁, hm₁⟩ := exists_int_angleFromXV_phaseFromActionAngle hε Q₁ hK₁
  obtain ⟨m₂, hm₂⟩ := exists_int_angleFromXV_phaseFromActionAngle hε Q₂ hK₁
  have hQ_eq : Q₁ + (m₁ : ℝ) * (2 * Real.pi) = Q₂ + (m₂ : ℝ) * (2 * Real.pi) := by
    rw [← hm₁, ← hm₂, heq]
  have hm_zero : m₁ - m₂ = 0 := by
    by_contra hne
    have habs : |((m₁ - m₂ : ℤ) : ℝ)| * (2 * Real.pi) = |Q₂ - Q₁| := by
      rw [← abs_of_pos Real.two_pi_pos, ← abs_mul]; congr 1; push_cast; linarith
    have h1 : (1 : ℝ) ≤ |((m₁ - m₂ : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    have hlt : |Q₂ - Q₁| < 2 * Real.pi :=
      abs_sub_lt_iff.mpr ⟨by linarith [hQ₂.2, hQ₁.1], by linarith [hQ₁.2, hQ₂.1]⟩
    nlinarith [Real.two_pi_pos]
  have hm_eq : m₁ = m₂ := sub_eq_zero.mp hm_zero
  subst hm_eq
  ext <;> [linarith; rfl]

/-- Injectivity of `phaseFromActionAngle ε` on $(-\pi, \pi) \times (0, \infty)$. -/
theorem injOn_phaseFromActionAngle_Ioo {ε : ℝ} (hε : 0 ≤ ε) :
    Set.InjOn (phaseFromActionAngle ε) (Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioi 0) := by
  simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring] using
    injOn_phaseFromActionAngle_Ioo_add_two_pi hε (-Real.pi)

/-- Injectivity of `phaseFromActionAngle ε` on $(0, 2\pi) \times (0, \infty)$. -/
theorem injOn_phaseFromActionAngle_Ioo_zero_two_pi {ε : ℝ} (hε : 0 ≤ ε) :
    Set.InjOn (phaseFromActionAngle ε) (Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioi 0) := by
  simpa using injOn_phaseFromActionAngle_Ioo_add_two_pi hε 0

/-- Injectivity of `phaseFromActionAngle ε` on $(-\pi/2, \pi/2) \times (0, \infty)$. -/
theorem injOn_phaseFromActionAngle_Ioo_half {ε : ℝ} (hε : 0 ≤ ε) :
    Set.InjOn (phaseFromActionAngle ε) (Set.Ioo (-Real.pi / 2) (Real.pi / 2) ×ˢ Set.Ioi 0) := by
  have hsub : Set.Ioo (-Real.pi / 2) (Real.pi / 2) ×ˢ Set.Ioi (0 : ℝ) ⊆
      Set.Ioo (-Real.pi) Real.pi ×ˢ Set.Ioi (0 : ℝ) :=
    Set.prod_mono_left fun _ hQ ↦ ⟨by linarith [Real.pi_pos, hQ.1], by linarith [Real.pi_pos, hQ.2]⟩
  exact (injOn_phaseFromActionAngle_Ioo hε).mono hsub

/-- Characterization of $\{x = 0\}$ in action-angle coordinates: $x = 0$ iff $(x, v) = (0, 0)$,
$v > 0$ with $Q = \pi/2$, or $v < 0$ with $Q = -\pi/2$. -/
theorem lem_Q_at_pi_2 {ε : ℝ} (hε : 0 ≤ ε) (p : ℝ × ℝ) :
    p.1 = 0 ↔ p = (0, 0) ∨ (0 < p.2 ∧ angleFromXV ε p = Real.pi / 2) ∨
      (p.2 < 0 ∧ angleFromXV ε p = -(Real.pi / 2)) := by
  constructor
  · intro hx
    rcases lt_trichotomy p.2 0 with hv_neg | hv_zero | hv_pos
    · right; right; refine ⟨hv_neg, ?_⟩
      have harg : chiFromXV ε p = -(Real.pi / 2) := by
        rw [chiFromXV_apply, Complex.arg_eq_neg_pi_div_two_iff]; simp [hx, hv_neg]
      rw [angleFromXV_apply, harg, angleFromChi_neg_pi_div_two hε]
    · exact Or.inl (Prod.ext hx hv_zero)
    · right; left; refine ⟨hv_pos, ?_⟩
      have harg : chiFromXV ε p = Real.pi / 2 := by
        rw [chiFromXV_apply, Complex.arg_eq_pi_div_two_iff]; simp [hx, hv_pos]
      rw [angleFromXV_apply, harg, angleFromChi_pi_div_two hε]
  · rintro (rfl | ⟨hv_pos, hQ⟩ | ⟨hv_neg, hQ⟩)
    · rfl
    · have hp_ne : p ≠ (0, 0) := fun h ↦ hv_pos.ne' (congrArg Prod.snd h)
      have hK : 0 < hamiltonian ε p.1 p.2 :=
        (hamiltonian_pos_iff hε p.1 p.2).mpr (fun h ↦ hp_ne (by simpa [Prod.ext_iff] using h))
      have hrt := congrArg Prod.fst (phaseFromActionAngle_angleFromXV hε hp_ne)
      rw [phaseFromActionAngle_apply, hQ, xFromQK_pi_div_two hε hK] at hrt; exact hrt.symm
    · have hp_ne : p ≠ (0, 0) := fun h ↦ hv_neg.ne (congrArg Prod.snd h)
      have hK : 0 < hamiltonian ε p.1 p.2 :=
        (hamiltonian_pos_iff hε p.1 p.2).mpr (fun h ↦ hp_ne (by simpa [Prod.ext_iff] using h))
      have hrt := congrArg Prod.fst (phaseFromActionAngle_angleFromXV hε hp_ne)
      rw [phaseFromActionAngle_apply, hQ, xFromQK_neg_pi_div_two hε hK] at hrt; exact hrt.symm

/-- Disjointness $\{Q = \pi/2\} \cap \{Q = -\pi/2\} = \emptyset$. -/
theorem lem_Q_at_pi_2_inter_empty :
    {Q : ℝ | Q = Real.pi / 2} ∩ {Q : ℝ | Q = -(Real.pi / 2)} = ∅ := by
  ext Q; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
  intro h1 h2; linarith [Real.pi_pos]

end ActionAngleMap

/-! ### 3. Jacobian Determinant, Change of Variables (Lemma 5.5), and Discrepancy -/

section JacobianAndChangeOfVariables

/-- Exact Jacobian determinant
$\det D_{(Q, K)}(x_\varepsilon, v_\varepsilon) = -c_\varepsilon(K)^{-1}$ for $\varepsilon \ge 0$
and $K > 0$. -/
theorem det_fderiv_phaseFromActionAngle {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    (fderiv ℝ (phaseFromActionAngle ε) (Q, K)).det = -(frequency ε K)⁻¹ := by
  have hU : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hdiff : DifferentiableAt ℝ (phaseFromActionAngle ε) (Q, K) :=
    ((contDiffOn_phaseFromActionAngle hε (n := 1)).differentiableOn one_ne_zero (Q, K)
      ⟨mem_univ Q, hK⟩).differentiableAt (hU.mem_nhds ⟨mem_univ Q, hK⟩)
  let L := fderiv ℝ (phaseFromActionAngle ε) (Q, K)
  have hQ_arg : HasDerivAt (fun q : ℝ ↦ (q, K)) (1, 0) Q :=
    (hasDerivAt_id Q).prodMk (hasDerivAt_const Q K)
  have hQ_path := hdiff.hasFDerivAt.comp_hasDerivAt Q hQ_arg
  have hQ_exact : HasDerivAt (fun q ↦ phaseFromActionAngle ε (q, K))
      (-vFromQK ε Q K / frequency ε K,
        confiningPotentialDeriv ε (xFromQK ε Q K) / frequency ε K) Q :=
    (hasDerivAt_Q_xFromQK hε Q hK).prodMk (hasDerivAt_Q_vFromQK hε Q hK)
  have hL10 : L (1, 0) = (-vFromQK ε Q K / frequency ε K,
      confiningPotentialDeriv ε (xFromQK ε Q K) / frequency ε K) := hQ_path.unique hQ_exact
  have hK_arg : HasDerivAt (fun k : ℝ ↦ (Q, k)) (0, 1) K :=
    (hasDerivAt_const K Q).prodMk (hasDerivAt_id K)
  have hK_path := hdiff.hasFDerivAt.comp_hasDerivAt K hK_arg
  have hK_x := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt K hK_path
  have hK_v := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt K hK_path
  have hham_deriv : HasDerivAt (fun k ↦ hamiltonian ε (xFromQK ε Q k) (vFromQK ε Q k))
      (vFromQK ε Q K * (L (0, 1)).2 +
        confiningPotentialDeriv ε (xFromQK ε Q K) * (L (0, 1)).1) K := by
    have hv2 : HasDerivAt (fun k ↦ vFromQK ε Q k ^ 2 / 2)
        (vFromQK ε Q K * (L (0, 1)).2) K := by
      refine ((hK_v.pow 2).div_const 2).congr_deriv ?_
      dsimp only [Function.comp_apply, ContinuousLinearMap.coe_snd']
      change (2 * vFromQK ε Q K ^ (2 - 1) * (L (0, 1)).2) / 2 = vFromQK ε Q K * (L (0, 1)).2
      ring
    have hΦ := (hasDerivAt_confiningPotential ε (xFromQK ε Q K)).comp K hK_x
    exact hv2.add hΦ
  have hham_id : (fun k ↦ hamiltonian ε (xFromQK ε Q k) (vFromQK ε Q k)) =ᶠ[𝓝 K] id := by
    filter_upwards [isOpen_Ioi.mem_nhds hK] with k hk
    exact hamiltonian_phaseFromActionAngle hε Q hk.le
  have hham_one : vFromQK ε Q K * (L (0, 1)).2 +
      confiningPotentialDeriv ε (xFromQK ε Q K) * (L (0, 1)).1 = 1 :=
    hham_deriv.unique ((hasDerivAt_id K).congr_of_eventuallyEq hham_id)
  rw [ContinuousLinearMap.det, LinearMap.det_finTwoProd]
  change (L (1, 0)).1 * (L (0, 1)).2 - (L (1, 0)).2 * (L (0, 1)).1 = -(frequency ε K)⁻¹
  rw [hL10]
  calc (-vFromQK ε Q K / frequency ε K) * (L (0, 1)).2 -
        (confiningPotentialDeriv ε (xFromQK ε Q K) / frequency ε K) * (L (0, 1)).1
      = -(vFromQK ε Q K * (L (0, 1)).2 +
          confiningPotentialDeriv ε (xFromQK ε Q K) * (L (0, 1)).1) / frequency ε K := by ring
    _ = -1 / frequency ε K := by rw [hham_one]
    _ = -(frequency ε K)⁻¹ := by ring

/-- Invertibility of the Jacobian determinant of `phaseFromActionAngle ε`. -/
theorem isUnit_det_fderiv_phaseFromActionAngle {ε : ℝ} (hε : 0 ≤ ε) (Q : ℝ) {K : ℝ} (hK : 0 < K) :
    IsUnit (fderiv ℝ (phaseFromActionAngle ε) (Q, K)).det := by
  rw [det_fderiv_phaseFromActionAngle hε Q hK]
  have hf_pos : 0 < frequency ε K := lt_of_lt_of_le zero_lt_one (one_le_frequency hε K)
  exact (neg_ne_zero.mpr (inv_ne_zero hf_pos.ne')).isUnit

/-- Local $C^n$ inverse of `phaseFromActionAngle ε` around $(Q_0, K_0)$ with $K_0 > 0$. -/
theorem exists_openPartialHomeomorph_phaseFromActionAngle {ε : ℝ} (hε : 0 ≤ ε)
    {Q₀ K₀ : ℝ} (hK₀ : 0 < K₀) {n : ℕ∞} (hn : 1 ≤ n) :
    ∃ Θ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
      (Θ : ℝ × ℝ → ℝ × ℝ) = phaseFromActionAngle ε ∧
        (Q₀, K₀) ∈ Θ.source ∧ Θ.source ⊆ Set.univ ×ˢ Set.Ioi 0 ∧
        ContDiffOn ℝ n Θ.symm Θ.target := by
  have hn' : (1 : WithTop ℕ∞) ≤ n := by exact_mod_cast hn
  have hdet := (isUnit_det_fderiv_phaseFromActionAngle hε Q₀ hK₀).ne_zero
  exact TauCeti.ContDiffOn.exists_openPartialHomeomorph
    (contDiffOn_phaseFromActionAngle hε (n := n)) (isOpen_univ.prod isOpen_Ioi)
    ⟨mem_univ Q₀, hK₀⟩ hn'
    (ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ hdet)

private lemma integral_phaseFromActionAngle_set {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ε : ℝ} (hε : 0 ≤ ε) {S : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S)
    (hS_sub : S ⊆ Set.univ ×ˢ Set.Ioi 0) (hinj : Set.InjOn (phaseFromActionAngle ε) S)
    (g : ℝ × ℝ → E) :
    ∫ p in phaseFromActionAngle ε '' S, g p =
      ∫ p in S, (frequency ε p.2)⁻¹ • g (phaseFromActionAngle ε p) := by
  have hU : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hf' : ∀ p ∈ S, HasFDerivWithinAt (phaseFromActionAngle ε)
      (fderiv ℝ (phaseFromActionAngle ε) p) S p := fun p hp ↦
    (((contDiffOn_phaseFromActionAngle hε (n := 1)).differentiableOn one_ne_zero p
      (hS_sub hp)).differentiableAt (hU.mem_nhds (hS_sub hp))).hasFDerivAt.hasFDerivWithinAt
  have _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hS_meas hf' hinj g]
  refine setIntegral_congr_fun hS_meas fun p hp ↦ ?_
  have hf_pos : 0 < frequency ε p.2 := lt_of_lt_of_le zero_lt_one (one_le_frequency hε p.2)
  rw [det_fderiv_phaseFromActionAngle hε p.1 (hS_sub hp).2, abs_neg,
    abs_of_pos (inv_pos.mpr hf_pos)]

private lemma image_phaseFromActionAngle_Ioo_zero_two_pi_ae_eq_univ {ε : ℝ} (hε : 0 ≤ ε) :
    phaseFromActionAngle ε '' (Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioi 0) =ᵐ[volume] Set.univ := by
  have hsub : (phaseFromActionAngle ε '' (Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioi 0))ᶜ ⊆
      (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) : Set (ℝ × ℝ)) := by
    intro p hp; change p.2 = 0; by_contra hv_ne; apply hp
    have hp_ne : p ≠ (0, 0) := fun h ↦ hv_ne (congrArg Prod.snd h)
    have hK : 0 < hamiltonian ε p.1 p.2 :=
      (hamiltonian_pos_iff hε p.1 p.2).mpr (fun h ↦ hp_ne (by simpa [Prod.ext_iff] using h))
    have hs := strictMono_angleFromChi hε hK
    rcases lt_or_gt_of_ne hv_ne with hv_neg | hv_pos
    · have him : ((rectifySpace ε p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im < 0 := by
        simpa using hv_neg
      have harg : chiFromXV ε p ∈ Set.Ioo (-Real.pi) 0 :=
        ⟨Complex.neg_pi_lt_arg _, Complex.arg_neg_iff.mpr him⟩
      have h1 := hs harg.1; have h2 := hs harg.2; dsimp only at h1 h2
      rw [angleFromChi_neg, angleFromChi_pi hε, ← angleFromXV_apply] at h1
      rw [angleFromChi_zero, ← angleFromXV_apply] at h2
      refine ⟨(angleFromXV ε p + 2 * Real.pi, hamiltonian ε p.1 p.2),
        ⟨⟨by dsimp only; linarith [Real.pi_pos], by dsimp only; linarith⟩, hK⟩, ?_⟩
      rw [phaseFromActionAngle_apply, xFromQK_add_two_pi hε _ hK, vFromQK_add_two_pi hε _ hK]
      exact phaseFromActionAngle_angleFromXV hε hp_ne
    · have him : 0 < ((rectifySpace ε p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im := by
        simpa using hv_pos
      have hpos : 0 < chiFromXV ε p :=
        lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) fun h0 ↦ by
          have hzero := Complex.arg_eq_zero_iff.mp h0.symm; linarith [him, hzero.2]
      have h1 := hs hpos; have h2 := hs (Complex.arg_lt_pi_iff.mpr (Or.inr him.ne'))
      dsimp only at h1 h2
      rw [angleFromChi_zero] at h1; rw [angleFromChi_pi hε] at h2
      exact ⟨(angleFromXV ε p, hamiltonian ε p.1 p.2),
        ⟨⟨h1, h2.trans (by linarith [Real.pi_pos])⟩, hK⟩,
        phaseFromActionAngle_angleFromXV hε hp_ne⟩
  have _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hker : volume (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) : Set (ℝ × ℝ)) = 0 := by
    apply Measure.addHaar_submodule; rw [Ne, LinearMap.ker_eq_top]
    intro h; have h01 : (LinearMap.snd ℝ ℝ ℝ) (0, 1) = (0 : ℝ × ℝ →ₗ[ℝ] ℝ) (0, 1) := by rw [h]
    simp at h01
  simp only [ae_eq_univ]
  exact le_antisymm ((measure_mono hsub).trans (le_of_eq hker)) bot_le

/-- 2D Lebesgue change of variables in action-angle coordinates:
$\int_{\mathbb{R}^2} g\,dx\,dv = \int_0^{2\pi}\!\int_0^\infty c_\varepsilon(K)^{-1}
g(x_\varepsilon, v_\varepsilon)\,dK\,dQ$. -/
theorem lem_jacobian_integral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} (hε : 0 ≤ ε) (g : ℝ × ℝ → E) :
    ∫ p : ℝ × ℝ, g p =
      ∫ p in Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioi 0,
        (frequency ε p.2)⁻¹ • g (phaseFromActionAngle ε p) := by
  rw [← setIntegral_univ,
    setIntegral_congr_set (image_phaseFromActionAngle_Ioo_zero_two_pi_ae_eq_univ hε).symm]
  exact integral_phaseFromActionAngle_set hε (measurableSet_Ioo.prod measurableSet_Ioi)
    (fun _ hp ↦ ⟨mem_univ _, hp.2⟩) (injOn_phaseFromActionAngle_Ioo_zero_two_pi hε) g

private lemma integral_strip_eq_actionAngle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε : ℝ} (hε : 0 ≤ ε) {Qset : Set ℝ} (hQ_open : IsOpen Qset)
    (hQ_sub : Qset ⊆ Set.Ioo (-Real.pi / 2) (Real.pi / 2)) (x' : ℝ) (g : ℝ × ℝ → E) :
    ∫ p in phaseFromActionAngle ε '' {p ∈ Qset ×ˢ Set.Ioi 0 | xFromQK ε p.1 p.2 < x'}, g p =
      ∫ p in {p ∈ Qset ×ˢ Set.Ioi 0 | xFromQK ε p.1 p.2 < x'},
        (frequency ε p.2)⁻¹ • g (phaseFromActionAngle ε p) := by
  let S := {p ∈ Qset ×ˢ Set.Ioi 0 | xFromQK ε p.1 p.2 < x'}
  have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ xFromQK ε p.1 p.2) (Qset ×ˢ Set.Ioi 0) :=
    (contDiffOn_xFromQK hε (n := 0)).continuousOn.mono (Set.prod_mono_left fun _ _ ↦ mem_univ _)
  have hS_open : IsOpen S := hcont.isOpen_inter_preimage (hQ_open.prod isOpen_Ioi) isOpen_Iio
  have hsub : S ⊆ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ×ˢ Set.Ioi 0 :=
    fun _ hp ↦ ⟨hQ_sub hp.1.1, hp.1.2⟩
  exact integral_phaseFromActionAngle_set hε hS_open.measurableSet
    (fun _ hp ↦ ⟨mem_univ _, hp.1.2⟩) ((injOn_phaseFromActionAngle_Ioo_half hε).mono hsub) g

private lemma chiFromXV_re_pos {ε : ℝ} (hε : 0 ≤ ε) {x : ℝ} (hx : 0 < x) (v : ℝ) :
    0 < ((rectifySpace ε x : ℂ) + (v : ℂ) * Complex.I).re := by
  have hx_pos : 0 < rectifySpace ε x := by
    rw [← rectifySpace_zero ε]; exact strictMono_rectifySpace hε hx
  simpa using hx_pos

/-- Half-strip action-angle change of variables on $(0, x') \times \mathbb{R}$. -/
theorem integral_Ioo_half_strip_eq_actionAngle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ε : ℝ} (hε : 0 ≤ ε) (x' : ℝ) (g : ℝ × ℝ → E) :
    ∫ p in Set.Ioo 0 x' ×ˢ Set.univ, g p =
      ∫ p in {p ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ×ˢ Set.Ioi 0 | xFromQK ε p.1 p.2 < x'},
        (frequency ε p.2)⁻¹ • g (phaseFromActionAngle ε p) := by
  have himg : phaseFromActionAngle ε ''
      {p ∈ Set.Ioo (-Real.pi / 2) (Real.pi / 2) ×ˢ Set.Ioi 0 | xFromQK ε p.1 p.2 < x'} =
      Set.Ioo 0 x' ×ˢ Set.univ := by
    ext ⟨x, v⟩
    constructor
    · rintro ⟨⟨Q, K⟩, ⟨⟨hQ, hK⟩, hlt⟩, heq⟩
      simp only [phaseFromActionAngle_apply, Prod.mk.injEq] at heq
      rw [← heq.1]; rw [neg_div] at hQ
      exact ⟨⟨xFromQK_pos_of_mem_Ioo hε hK hQ, hlt⟩, mem_univ _⟩
    · rintro ⟨⟨hx0, hxx'⟩, _⟩
      have hp_ne : (x, v) ≠ (0, 0) := fun h ↦ hx0.ne' (congrArg Prod.fst h)
      have hK : 0 < hamiltonian ε x v :=
        (hamiltonian_pos_iff hε x v).mpr (fun h ↦ hp_ne (by simpa [Prod.ext_iff] using h))
      have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl (chiFromXV_re_pos hε hx0 v)))
      have hs := strictMono_angleFromChi hε hK
      have h1 := hs harg.1; have h2 := hs harg.2; dsimp only at h1 h2
      rw [angleFromChi_neg_pi_div_two hε] at h1; rw [angleFromChi_pi_div_two hε] at h2
      have hrt := phaseFromActionAngle_angleFromXV hε hp_ne
      refine ⟨(angleFromXV ε (x, v), hamiltonian ε x v), ⟨⟨?_, hK⟩, ?_⟩, hrt⟩
      · rw [neg_div]; exact ⟨h1, h2⟩
      · have hfst := congrArg Prod.fst hrt; rw [phaseFromActionAngle_apply] at hfst
        dsimp only at hfst ⊢; rwa [hfst]
  rw [← himg]
  exact integral_strip_eq_actionAngle hε isOpen_Ioo (fun _ h ↦ h) x' g

/-- First-quadrant strip action-angle change of variables on $(0, x') \times (0, \infty)$. -/
theorem integral_Ioo_quadrant_strip_eq_actionAngle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ε : ℝ} (hε : 0 ≤ ε) (x' : ℝ) (g : ℝ × ℝ → E) :
    ∫ p in Set.Ioo 0 x' ×ˢ Set.Ioi 0, g p =
      ∫ p in {p ∈ Set.Ioo 0 (Real.pi / 2) ×ˢ Set.Ioi 0 | xFromQK ε p.1 p.2 < x'},
        (frequency ε p.2)⁻¹ • g (phaseFromActionAngle ε p) := by
  have himg : phaseFromActionAngle ε ''
      {p ∈ Set.Ioo 0 (Real.pi / 2) ×ˢ Set.Ioi 0 | xFromQK ε p.1 p.2 < x'} =
      Set.Ioo 0 x' ×ˢ Set.Ioi 0 := by
    ext ⟨x, v⟩
    constructor
    · rintro ⟨⟨Q, K⟩, ⟨⟨hQ, hK⟩, hlt⟩, heq⟩
      simp only [phaseFromActionAngle_apply, Prod.mk.injEq] at heq; rw [← heq.1, ← heq.2]
      exact ⟨⟨xFromQK_pos_of_mem_Ioo hε hK ⟨by linarith [Real.pi_pos, hQ.1], hQ.2⟩, hlt⟩,
        vFromQK_pos_of_mem_Ioo hε hK ⟨hQ.1, by linarith [Real.pi_pos, hQ.2]⟩⟩
    · rintro ⟨⟨hx0, hxx'⟩, hv0⟩
      have hp_ne : (x, v) ≠ (0, 0) := fun h ↦ hx0.ne' (congrArg Prod.fst h)
      have hK : 0 < hamiltonian ε x v :=
        (hamiltonian_pos_iff hε x v).mpr (fun h ↦ hp_ne (by simpa [Prod.ext_iff] using h))
      have him : 0 < ((rectifySpace ε x : ℂ) + (v : ℂ) * Complex.I).im := by simpa using hv0
      have hpos : 0 < chiFromXV ε (x, v) :=
        lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) fun h0 ↦ by
          have hzero := Complex.arg_eq_zero_iff.mp h0.symm; linarith [him, hzero.2]
      have hlt := (abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr
        (Or.inl (chiFromXV_re_pos hε hx0 v)))).2
      have hs := strictMono_angleFromChi hε hK
      have h1 := hs hpos; have h2 := hs hlt; dsimp only at h1 h2
      rw [angleFromChi_zero] at h1; rw [angleFromChi_pi_div_two hε] at h2
      have hrt := phaseFromActionAngle_angleFromXV hε hp_ne
      refine ⟨(angleFromXV ε (x, v), hamiltonian ε x v), ⟨⟨⟨h1, h2⟩, hK⟩, ?_⟩, hrt⟩
      have hfst := congrArg Prod.fst hrt; rw [phaseFromActionAngle_apply] at hfst
      dsimp only at hfst ⊢; rwa [hfst]
  rw [← himg]
  exact integral_strip_eq_actionAngle hε isOpen_Ioo
    (fun _ h ↦ ⟨by linarith [Real.pi_pos, h.1], h.2⟩) x' g

private lemma continuous_chi_invAngularSpeed_local {ε : ℝ} (hε : 0 ≤ ε) (K : ℝ) :
    Continuous (fun χ : ℝ ↦ invAngularSpeed ε χ K) := by
  have hfun : (fun χ : ℝ ↦ invAngularSpeed ε χ K) =
      fun χ ↦ Real.sqrt (1 + ε * xFromChiH ε χ K ^ 2) / (1 + 2 * ε * xFromChiH ε χ K ^ 2) :=
    funext fun χ ↦ invAngularSpeed_eq_div ε χ K
  rw [hfun]
  have hx : Continuous (fun χ : ℝ ↦ xFromChiH ε χ K) := by
    simp_rw [xFromChiH_apply]
    exact (contDiff_rectifySpaceInv hε (n := ∞)).continuous.comp
      (continuous_const.mul Real.continuous_cos)
  have hne : ∀ χ : ℝ, 1 + 2 * ε * xFromChiH ε χ K ^ 2 ≠ 0 := fun χ ↦ by
    have hq : 0 ≤ ε * xFromChiH ε χ K ^ 2 := mul_nonneg hε (sq_nonneg _); linarith
  exact (Continuous.sqrt (continuous_const.add (continuous_const.mul (hx.pow 2)))).div
    (continuous_const.add (continuous_const.mul (hx.pow 2))) hne

private lemma one_lt_frequency_one {K : ℝ} (hK : 0 < K) : 1 < frequency 1 K := by
  have hx0_pos : 0 < xFromChiH 1 0 K := by
    rw [xFromChiH_apply, Real.cos_zero, mul_one, ← rectifySpaceInv_zero 1]
    exact strictMono_rectifySpaceInv zero_le_one (Real.sqrt_pos.mpr (by linarith))
  have hi0_lt : invAngularSpeed 1 0 K < 1 := by
    rw [invAngularSpeed_eq_div]
    have hden_pos : 0 < 1 + 2 * 1 * xFromChiH 1 0 K ^ 2 := by positivity
    rw [div_lt_one hden_pos, Real.sqrt_lt' hden_pos]
    have hx2 : 0 < xFromChiH 1 0 K ^ 2 := sq_pos_of_ne_zero hx0_pos.ne'
    nlinarith
  have hc := continuous_chi_invAngularSpeed_local zero_le_one K
  have hpos : 0 < ∫ χ in (0 : ℝ)..(2 * Real.pi), (1 - invAngularSpeed 1 χ K) :=
    intervalIntegral.integral_pos Real.two_pi_pos (continuous_const.sub hc).continuousOn
      (fun χ _ ↦ sub_nonneg.mpr (invAngularSpeed_le_one zero_le_one χ K))
      ⟨0, ⟨le_rfl, Real.two_pi_pos.le⟩, sub_pos.mpr hi0_lt⟩
  have hper_lt : periodIntegral 1 K < 2 * Real.pi := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hc.intervalIntegrable _ _)] at hpos
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      ← periodIntegral_def] at hpos
    linarith
  rw [frequency_def, one_lt_div (periodIntegral_pos zero_le_one K)]; exact hper_lt

/-- Counterexample demonstrating $dv\,dx \ne c(K)\,dQ\,dK$ on $S = \{0 < H_1 < 1\}$. -/
theorem lem_jacobian_discrepancy :
    let S : Set (ℝ × ℝ) := {p | 0 < hamiltonian 1 p.1 p.2 ∧ hamiltonian 1 p.1 p.2 < 1}
    (∫ _ in S, (1 : ℝ)) < 2 * Real.pi ∧
      2 * Real.pi < ∫ p in Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 1, frequency 1 p.2 := by
  intro S
  let A : Set (ℝ × ℝ) := Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioo 0 1
  have hA_meas : MeasurableSet A := measurableSet_Ioo.prod measurableSet_Ioo
  have hA_sub : A ⊆ Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioi 0 := Set.prod_mono_right fun _ h ↦ h.1
  have hA_vol : volume A = ENNReal.ofReal (2 * Real.pi) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo, sub_zero,
      sub_zero, ENNReal.ofReal_one, mul_one]
  have hA_ne_top : volume A ≠ ⊤ := by rw [hA_vol]; exact ENNReal.ofReal_ne_top
  have _ : IsFiniteMeasure (volume.restrict A) := ⟨by
    rw [Measure.restrict_apply_univ]; exact lt_of_le_of_ne le_top hA_ne_top⟩
  have hS_meas : MeasurableSet S := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ hamiltonian 1 p.1 p.2) :=
      (contDiff_hamiltonian 1 (n := ∞)).continuous
    exact (isOpen_Ioi.preimage hc).inter (isOpen_Iio.preimage hc) |>.measurableSet
  have hS_int : (∫ p in S, (1 : ℝ)) = ∫ p in A, (frequency 1 p.2)⁻¹ := by
    have h1 := lem_jacobian_integral zero_le_one (S.indicator fun _ ↦ (1 : ℝ))
    rw [integral_indicator hS_meas] at h1; rw [h1]
    have hcongr : EqOn
        (fun p : ℝ × ℝ ↦ (frequency 1 p.2)⁻¹ • S.indicator (fun _ ↦ (1 : ℝ))
          (phaseFromActionAngle 1 p))
        (A.indicator fun p : ℝ × ℝ ↦ (frequency 1 p.2)⁻¹)
        (Set.Ioo 0 (2 * Real.pi) ×ˢ Set.Ioi 0) := by
      rintro ⟨Q, K⟩ ⟨hQ, hK⟩; dsimp only
      by_cases hK1 : K < 1
      · have hpS : phaseFromActionAngle 1 (Q, K) ∈ S := by
          change 0 < hamiltonian 1 (xFromQK 1 Q K) (vFromQK 1 Q K) ∧
            hamiltonian 1 (xFromQK 1 Q K) (vFromQK 1 Q K) < 1
          rw [hamiltonian_phaseFromActionAngle zero_le_one Q hK.le]; exact ⟨hK, hK1⟩
        have hpA : (Q, K) ∈ A := ⟨hQ, hK, hK1⟩
        rw [Set.indicator_of_mem hpS, Set.indicator_of_mem hpA, smul_eq_mul, mul_one]
      · have hpS : phaseFromActionAngle 1 (Q, K) ∉ S := by
          change ¬(0 < hamiltonian 1 (xFromQK 1 Q K) (vFromQK 1 Q K) ∧
            hamiltonian 1 (xFromQK 1 Q K) (vFromQK 1 Q K) < 1)
          rw [hamiltonian_phaseFromActionAngle zero_le_one Q hK.le]; exact fun h ↦ hK1 h.2
        have hpA : (Q, K) ∉ A := fun h ↦ hK1 h.2.2
        rw [Set.indicator_of_notMem hpS, Set.indicator_of_notMem hpA, smul_zero]
    rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioi) hcongr,
      setIntegral_indicator hA_meas, inter_eq_right.mpr hA_sub]
  have hvol_one : (∫ _ in A, (1 : ℝ)) = 2 * Real.pi := by
    rw [setIntegral_const, Measure.real, hA_vol, ENNReal.toReal_ofReal Real.two_pi_pos.le,
      smul_eq_mul, mul_one]
  have hfreq_cont : ContinuousOn (fun p : ℝ × ℝ ↦ frequency 1 p.2) A :=
    (contDiffOn_frequency zero_le_one (n := 0)).continuousOn.comp continuousOn_snd
      fun _ hp ↦ hp.2.1
  have hinv_int : IntegrableOn (fun p : ℝ × ℝ ↦ (frequency 1 p.2)⁻¹) A := by
    refine Integrable.of_bound
      (((continuousOn_const.div hfreq_cont fun x _ ↦
        (lt_of_lt_of_le zero_lt_one (one_le_frequency zero_le_one x.2)).ne').congr
        fun _ _ ↦ inv_eq_one_div _).aestronglyMeasurable hA_meas) 1 ?_
    refine ae_restrict_of_forall_mem hA_meas fun p _ ↦ ?_
    have hf1 := one_le_frequency zero_le_one p.2
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
    exact inv_le_one_of_one_le₀ hf1
  have hfreq_int : IntegrableOn (fun p : ℝ × ℝ ↦ frequency 1 p.2) A := by
    refine Integrable.of_bound (hfreq_cont.aestronglyMeasurable hA_meas) 5 ?_
    refine ae_restrict_of_forall_mem hA_meas fun p hp ↦ ?_
    have hf1 := one_le_frequency zero_le_one p.2
    have hf5 := frequency_le_of_le zero_le_one hp.2.1.le hp.2.2.le
    rw [Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith
  have hA_pos : 0 < volume A := by rw [hA_vol]; exact ENNReal.ofReal_pos.mpr Real.two_pi_pos
  have hsub1 : IntegrableOn (fun p : ℝ × ℝ ↦ (1 : ℝ) - (frequency 1 p.2)⁻¹) A :=
    (integrableOn_const hA_ne_top).sub hinv_int
  have hsub2 : IntegrableOn (fun p : ℝ × ℝ ↦ frequency 1 p.2 - (1 : ℝ)) A :=
    hfreq_int.sub (integrableOn_const hA_ne_top)
  have hgap1 : 0 < ∫ p in A, ((1 : ℝ) - (frequency 1 p.2)⁻¹) := by
    have hsupp1 : Function.support (fun p : ℝ × ℝ ↦ (1 : ℝ) - (frequency 1 p.2)⁻¹) ∩ A = A :=
      inter_eq_right.mpr fun p hp ↦
        sub_ne_zero.mpr (inv_lt_one_of_one_lt₀ (one_lt_frequency_one hp.2.1)).ne'
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hA_meas fun p _ ↦
        sub_nonneg.mpr (inv_le_one_of_one_le₀ (one_le_frequency zero_le_one p.2))) hsub1).mpr ?_
    rw [hsupp1]; exact hA_pos
  have hgap2 : 0 < ∫ p in A, (frequency 1 p.2 - (1 : ℝ)) := by
    have hsupp2 : Function.support (fun p : ℝ × ℝ ↦ frequency 1 p.2 - (1 : ℝ)) ∩ A = A :=
      inter_eq_right.mpr fun p hp ↦ sub_ne_zero.mpr (one_lt_frequency_one hp.2.1).ne'
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem hA_meas fun p _ ↦
        sub_nonneg.mpr (one_le_frequency zero_le_one p.2)) hsub2).mpr ?_
    rw [hsupp2]; exact hA_pos
  rw [integral_sub (integrableOn_const hA_ne_top) hinv_int, hvol_one] at hgap1
  rw [integral_sub hfreq_int (integrableOn_const hA_ne_top), hvol_one] at hgap2
  exact ⟨by rw [hS_int]; linarith, by linarith⟩

end JacobianAndChangeOfVariables

/-! ### 4. Small-Epsilon Monotonicity of x_ε(q, K) in K -/

section SmallEpsMonotonicity

private lemma angleFromChi_eq_pi_div_two_sub {ε : ℝ} (hε : 0 ≤ ε) (χ K : ℝ) :
    angleFromChi ε χ K =
      Real.pi / 2 - frequency ε K * ∫ η in χ..(Real.pi / 2), invAngularSpeed ε η K := by
  have hc := continuous_chi_invAngularSpeed_local hε K
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := volume) 0 χ) (hc.intervalIntegrable (μ := volume) χ (Real.pi / 2))
  have hpi2 := angleFromChi_pi_div_two hε K
  rw [angleFromChi_apply] at hpi2 ⊢; rw [← hadj, mul_add] at hpi2; linarith

private lemma xFromChiH_sq_le_two_mul {ε : ℝ} (hε : 0 ≤ ε) (η : ℝ) {K b : ℝ}
    (hK : 0 ≤ K) (hKb : K ≤ b) : xFromChiH ε η K ^ 2 ≤ 2 * b := by
  have hax : |xFromChiH ε η K| ≤ Real.sqrt (2 * K) := by
    rw [xFromChiH_apply]
    calc |rectifySpaceInv ε (Real.sqrt (2 * K) * Real.cos η)|
        ≤ |Real.sqrt (2 * K) * Real.cos η| := abs_rectifySpaceInv_le hε _
      _ = Real.sqrt (2 * K) * |Real.cos η| := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      _ ≤ Real.sqrt (2 * K) := mul_le_of_le_one_right (Real.sqrt_nonneg _) (Real.abs_cos_le_one η)
  calc xFromChiH ε η K ^ 2 = |xFromChiH ε η K| ^ 2 := (sq_abs _).symm
    _ ≤ Real.sqrt (2 * K) ^ 2 := by nlinarith [abs_nonneg (xFromChiH ε η K)]
    _ = 2 * K := Real.sq_sqrt (by linarith)
    _ ≤ 2 * b := by linarith

private lemma invAngularSpeed_H_deriv_bound {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {K b : ℝ} (hK : 0 < K) (hKb : K ≤ b) (η : ℝ) :
    0 ≤ Real.cos η ^ 2 * (ε * (3 + 2 * ε * xFromChiH ε η K ^ 2)) /
        (Real.sqrt (1 + ε * xFromChiH ε η K ^ 2) * (1 + 2 * ε * xFromChiH ε η K ^ 2) ^ 3) ∧
      Real.cos η ^ 2 * (ε * (3 + 2 * ε * xFromChiH ε η K ^ 2)) /
        (Real.sqrt (1 + ε * xFromChiH ε η K ^ 2) * (1 + 2 * ε * xFromChiH ε η K ^ 2) ^ 3) ≤
        ε * (3 + 4 * b) := by
  have hxsq := xFromChiH_sq_le_two_mul hε0 η hK.le hKb
  have hden_ge : 1 ≤ Real.sqrt (1 + ε * xFromChiH ε η K ^ 2) *
      (1 + 2 * ε * xFromChiH ε η K ^ 2) ^ 3 := by
    have h1 : 1 ≤ Real.sqrt (1 + ε * xFromChiH ε η K ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [show 0 ≤ ε * xFromChiH ε η K ^ 2 by positivity])
    have h2 : 1 ≤ (1 + 2 * ε * xFromChiH ε η K ^ 2) ^ 3 :=
      one_le_pow₀ (by linarith [show 0 ≤ 2 * ε * xFromChiH ε η K ^ 2 by positivity])
    nlinarith
  have hnum_le : Real.cos η ^ 2 * (ε * (3 + 2 * ε * xFromChiH ε η K ^ 2)) ≤ ε * (3 + 4 * b) := by
    have hcos := Real.cos_sq_le_one η
    have h3 : ε * (3 + 2 * ε * xFromChiH ε η K ^ 2) ≤ ε * (3 + 4 * b) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hε0
    have hpos : 0 ≤ ε * (3 + 2 * ε * xFromChiH ε η K ^ 2) := by positivity
    nlinarith
  exact ⟨by positivity, (div_le_self (by positivity) hden_ge).trans hnum_le⟩

private lemma hasDerivAt_H_angleFromChi_eq {ε : ℝ} (hε : 0 ≤ ε) (χ : ℝ) {K : ℝ} (hK : 0 < K) :
    HasDerivAt (fun k ↦ angleFromChi ε χ k)
      (-(deriv (frequency ε) K * (∫ η in χ..(Real.pi / 2), invAngularSpeed ε η K) +
        frequency ε K * ∫ η in χ..(Real.pi / 2), deriv (fun k ↦ invAngularSpeed ε η k) K)) K := by
  have hU : IsOpen (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hG : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ invAngularSpeed ε p.2 p.1)
      (Set.Ioi (0 : ℝ) ×ˢ Set.univ) :=
    (contDiffOn_invAngularSpeed hε (n := 1)).comp (f := fun p : ℝ × ℝ ↦ (p.2, p.1))
      (contDiff_snd.prodMk contDiff_fst).contDiffOn fun p hp ↦ ⟨mem_univ _, hp.1⟩
  have hsub : {K} ×ˢ Set.uIcc χ (Real.pi / 2) ⊆ Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ) := by
    rintro ⟨k, η⟩ ⟨hk, _⟩; rw [mem_singleton_iff] at hk; exact ⟨hk ▸ hK, mem_univ _⟩
  have hI_raw := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn hU hG hsub).2
  have hI : HasDerivAt (fun k ↦ ∫ η in χ..(Real.pi / 2), invAngularSpeed ε η k)
      (∫ η in χ..(Real.pi / 2), deriv (fun k ↦ invAngularSpeed ε η k) K) K := by
    refine hI_raw.congr_deriv (intervalIntegral.integral_congr fun η _ ↦ ?_)
    have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ invAngularSpeed ε p.2 p.1) (K, η) :=
      (hG.differentiableOn one_ne_zero (K, η) ⟨hK, mem_univ η⟩).differentiableAt
        (hU.mem_nhds ⟨hK, mem_univ η⟩)
    have harg : HasDerivAt (fun k : ℝ ↦ (k, η)) (1, 0) K :=
      (hasDerivAt_id K).prodMk (hasDerivAt_const K η)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt K harg).deriv.symm
  have hf : HasDerivAt (frequency ε) (deriv (frequency ε) K) K :=
    ((contDiffOn_frequency hε (n := 1)).differentiableOn one_ne_zero K hK |>.differentiableAt
      (isOpen_Ioi.mem_nhds hK)).hasDerivAt
  have heq : (fun k ↦ Real.pi / 2 -
      frequency ε k * ∫ η in χ..(Real.pi / 2), invAngularSpeed ε η k) =
      fun k ↦ angleFromChi ε χ k :=
    funext fun k ↦ (angleFromChi_eq_pi_div_two_sub hε χ k).symm
  rw [← heq]
  exact (hf.mul hI).const_sub (Real.pi / 2)

private lemma abs_fderiv_angleFromChi_snd_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {χ K b : ℝ} (hK : 0 < K) (hKb : K ≤ b) (hχ : χ ∈ Set.Icc 0 (Real.pi / 2)) :
    |fderiv ℝ (fun p : ℝ × ℝ ↦ angleFromChi ε p.1 p.2) (χ, K) (0, 1)| ≤
      (Real.pi / 2) * ((1 + 4 * b) ^ 2 * (3 + 4 * b) + (1 + 4 * b) * (3 + 4 * b)) *
        ε * Real.cos χ := by
  have hb : 0 < b := lt_of_lt_of_le hK hKb
  have hU : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ angleFromChi ε p.1 p.2) (χ, K) :=
    ((contDiffOn_angleFromChi hε0 (n := 1)).differentiableOn one_ne_zero (χ, K)
      ⟨mem_univ _, hK⟩).differentiableAt (hU.mem_nhds ⟨mem_univ _, hK⟩)
  have hpath : HasDerivAt (fun k : ℝ ↦ (χ, k)) (0, 1) K :=
    (hasDerivAt_const K χ).prodMk (hasDerivAt_id K)
  have hf_eq := (hdiff.hasFDerivAt.comp_hasDerivAt K hpath).unique
    (hasDerivAt_H_angleFromChi_eq hε0 χ hK)
  have hfreq_le : frequency ε K ≤ 1 + 4 * b := by
    have hf := frequency_le_of_le hε0 hK.le hKb; nlinarith
  have hfreq_nonneg : 0 ≤ frequency ε K := le_trans zero_le_one (one_le_frequency hε0 K)
  have hdc_bound : |deriv (frequency ε) K| ≤ (1 + 4 * b) ^ 2 * (3 + 4 * b) * ε := by
    rw [(hasDerivAt_frequency hε0 hK).deriv, abs_mul,
      abs_of_nonneg (div_nonneg (sq_nonneg _) Real.two_pi_pos.le)]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ))
      (b := 2 * Real.pi) (C := ε * (3 + 4 * b)) fun η _ ↦ by
        have hbnd := invAngularSpeed_H_deriv_bound hε0 hε1 hK hKb η
        rw [Real.norm_eq_abs, abs_of_nonneg hbnd.1]; exact hbnd.2
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hint
    have hsq_le : frequency ε K ^ 2 / (2 * Real.pi) ≤ (1 + 4 * b) ^ 2 / (2 * Real.pi) :=
      div_le_div_of_nonneg_right (by nlinarith) Real.two_pi_pos.le
    calc (frequency ε K ^ 2 / (2 * Real.pi)) * |∫ η in (0 : ℝ)..(2 * Real.pi), _|
        ≤ ((1 + 4 * b) ^ 2 / (2 * Real.pi)) * (ε * (3 + 4 * b) * (2 * Real.pi)) :=
          mul_le_mul hsq_le hint (abs_nonneg _) (by positivity)
      _ = (1 + 4 * b) ^ 2 * (3 + 4 * b) * ε := by field_simp [Real.two_pi_pos.ne']
  have hI_bound : |∫ η in χ..(Real.pi / 2), invAngularSpeed ε η K| ≤ Real.pi / 2 - χ := by
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := χ) (b := Real.pi / 2)
      (f := fun η ↦ invAngularSpeed ε η K) (C := 1) fun η _ ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (invAngularSpeed_pos hε0 η K)]
        exact invAngularSpeed_le_one hε0 η K
    rwa [Real.norm_eq_abs, one_mul, abs_of_nonneg (sub_nonneg.mpr hχ.2)] at hint
  have hI'_bound : |∫ η in χ..(Real.pi / 2), deriv (fun k ↦ invAngularSpeed ε η k) K| ≤
      ε * (3 + 4 * b) * (Real.pi / 2 - χ) := by
    have hcongr : (∫ η in χ..(Real.pi / 2), deriv (fun k ↦ invAngularSpeed ε η k) K) =
        -∫ η in χ..(Real.pi / 2),
          Real.cos η ^ 2 * (ε * (3 + 2 * ε * xFromChiH ε η K ^ 2)) /
            (Real.sqrt (1 + ε * xFromChiH ε η K ^ 2) *
              (1 + 2 * ε * xFromChiH ε η K ^ 2) ^ 3) := by
      rw [← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_congr fun η _ ↦ (hasDerivAt_H_invAngularSpeed hε0 η hK).deriv
    rw [hcongr, abs_neg]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := χ) (b := Real.pi / 2)
      (C := ε * (3 + 4 * b)) fun η _ ↦ by
        have hbnd := invAngularSpeed_H_deriv_bound hε0 hε1 hK hKb η
        rw [Real.norm_eq_abs, abs_of_nonneg hbnd.1]; exact hbnd.2
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hχ.2)] at hint
  have hjordan : Real.pi / 2 - χ ≤ (Real.pi / 2) * Real.cos χ := by
    have hsin := Real.mul_le_sin (show 0 ≤ Real.pi / 2 - χ by linarith [hχ.2])
      (show Real.pi / 2 - χ ≤ Real.pi / 2 by linarith [hχ.1])
    rw [Real.sin_pi_div_two_sub] at hsin
    have hmul := mul_le_mul_of_nonneg_left hsin (by positivity : (0 : ℝ) ≤ Real.pi / 2)
    have hsimp : Real.pi / 2 * (2 / Real.pi * (Real.pi / 2 - χ)) = Real.pi / 2 - χ := by
      field_simp [Real.pi_ne_zero]
    linarith
  rw [hf_eq, abs_neg]
  have h1 : |deriv (frequency ε) K * ∫ η in χ..(Real.pi / 2), invAngularSpeed ε η K| ≤
      (1 + 4 * b) ^ 2 * (3 + 4 * b) * ε * (Real.pi / 2 - χ) := by
    rw [abs_mul]; exact mul_le_mul hdc_bound hI_bound (abs_nonneg _) (by positivity)
  have h2 : |frequency ε K * ∫ η in χ..(Real.pi / 2), deriv (fun k ↦ invAngularSpeed ε η k) K| ≤
      (1 + 4 * b) * (ε * (3 + 4 * b) * (Real.pi / 2 - χ)) := by
    rw [abs_mul, abs_of_nonneg hfreq_nonneg]
    exact mul_le_mul hfreq_le hI'_bound (abs_nonneg _) (by positivity)
  have hsum := (abs_add_le _ _).trans (add_le_add h1 h2)
  have hcoeff : 0 ≤ ((1 + 4 * b) ^ 2 * (3 + 4 * b) + (1 + 4 * b) * (3 + 4 * b)) * ε := by
    positivity
  calc |(deriv (frequency ε) K * ∫ η in χ..(Real.pi / 2), invAngularSpeed ε η K) +
        (frequency ε K * ∫ η in χ..(Real.pi / 2), deriv (fun k ↦ invAngularSpeed ε η k) K)|
      ≤ ((1 + 4 * b) ^ 2 * (3 + 4 * b) + (1 + 4 * b) * (3 + 4 * b)) * ε * (Real.pi / 2 - χ) := by
        linarith
    _ ≤ ((1 + 4 * b) ^ 2 * (3 + 4 * b) + (1 + 4 * b) * (3 + 4 * b)) * ε *
          ((Real.pi / 2) * Real.cos χ) := mul_le_mul_of_nonneg_left hjordan hcoeff
    _ = (Real.pi / 2) * ((1 + 4 * b) ^ 2 * (3 + 4 * b) + (1 + 4 * b) * (3 + 4 * b)) *
          ε * Real.cos χ := by ring

private lemma abs_deriv_chiFromQK_K_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {q K b : ℝ} (hK : 0 < K) (hKb : K ≤ b) (hq : q ∈ Set.Icc 0 (Real.pi / 2)) :
    |deriv (fun k ↦ chiFromQK ε q k) K| ≤
      (1 + 4 * b) *
        ((Real.pi / 2) * ((1 + 4 * b) ^ 2 * (3 + 4 * b) + (1 + 4 * b) * (3 + 4 * b))) *
        ε * Real.cos (chiFromQK ε q K) := by
  have hb : 0 < b := lt_of_lt_of_le hK hKb
  have hU : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
  set χ₀ := chiFromQK ε q K
  have hχ₀ := chiFromQK_mem_Icc_zero_pi_div_two hε0 hK hq
  have hchi_diff : DifferentiableAt ℝ (fun k ↦ chiFromQK ε q k) K := by
    have hcd := ((contDiffOn_chiFromQK hε0 (n := 1)).differentiableOn one_ne_zero (q, K)
      ⟨mem_univ _, hK⟩).differentiableAt (hU.mem_nhds ⟨mem_univ _, hK⟩)
    exact hcd.comp (f := fun k : ℝ ↦ (q, k)) K
      ((differentiableAt_const q).prodMk differentiableAt_id)
  have hF_diff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ angleFromChi ε p.1 p.2) (χ₀, K) :=
    ((contDiffOn_angleFromChi hε0 (n := 1)).differentiableOn one_ne_zero (χ₀, K)
      ⟨mem_univ _, hK⟩).differentiableAt (hU.mem_nhds ⟨mem_univ _, hK⟩)
  have hpath : HasDerivAt (fun k ↦ (chiFromQK ε q k, k)) (deriv (fun k ↦ chiFromQK ε q k) K, 1) K :=
    hchi_diff.hasDerivAt.prodMk (hasDerivAt_id K)
  have hcomp := hF_diff.hasFDerivAt.comp_hasDerivAt_of_eq K hpath rfl
  have hconst : (fun k ↦ angleFromChi ε (chiFromQK ε q k) k) =ᶠ[𝓝 K] fun _ ↦ q := by
    filter_upwards [isOpen_Ioi.mem_nhds hK] with k hk; exact angleFromChi_chiFromQK hε0 q hk
  have hzero : fderiv ℝ (fun p : ℝ × ℝ ↦ angleFromChi ε p.1 p.2) (χ₀, K)
      (deriv (fun k ↦ chiFromQK ε q k) K, 1) = 0 :=
    hcomp.unique ((hasDerivAt_const K q).congr_of_eventuallyEq hconst)
  have hsplit : (deriv (fun k ↦ chiFromQK ε q k) K, (1 : ℝ)) =
      deriv (fun k ↦ chiFromQK ε q k) K • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hsplit, map_add, map_smul, smul_eq_mul, fderiv_angleFromChi_fst_apply hε0 hK] at hzero
  have hinv_ge : (1 + 4 * b)⁻¹ ≤ invAngularSpeed ε χ₀ K := by
    rw [invAngularSpeed_eq_div]
    have hxsq := xFromChiH_sq_le_two_mul hε0 χ₀ hK.le hKb
    have h1 : 1 ≤ Real.sqrt (1 + ε * xFromChiH ε χ₀ K ^ 2) :=
      Real.one_le_sqrt.mpr (by linarith [show 0 ≤ ε * xFromChiH ε χ₀ K ^ 2 by positivity])
    have h2 : 1 + 2 * ε * xFromChiH ε χ₀ K ^ 2 ≤ 1 + 4 * b := by nlinarith
    have h2pos : 0 < 1 + 2 * ε * xFromChiH ε χ₀ K ^ 2 := by positivity
    exact (inv_anti₀ h2pos h2).trans
      ((one_div _).symm.trans_le (div_le_div_of_nonneg_right h1 h2pos.le))
  have hden_pos : 0 < frequency ε K * invAngularSpeed ε χ₀ K :=
    mul_pos (by linarith [one_le_frequency hε0 K]) (invAngularSpeed_pos hε0 χ₀ K)
  have hderiv_eq : deriv (fun k ↦ chiFromQK ε q k) K =
      -(fderiv ℝ (fun p : ℝ × ℝ ↦ angleFromChi ε p.1 p.2) (χ₀, K) (0, 1)) /
        (frequency ε K * invAngularSpeed ε χ₀ K) := by
    rw [eq_div_iff hden_pos.ne']; linarith
  have hinv_den : (frequency ε K * invAngularSpeed ε χ₀ K)⁻¹ ≤ 1 + 4 * b := by
    rw [← inv_inv (1 + 4 * b)]
    have hm : (1 + 4 * b)⁻¹ ≤ frequency ε K * invAngularSpeed ε χ₀ K :=
      (one_mul _).symm.trans_le (mul_le_mul (one_le_frequency hε0 K) hinv_ge
        (by positivity) (by linarith [one_le_frequency hε0 K]))
    exact inv_anti₀ (by positivity) hm
  rw [hderiv_eq, abs_div, abs_neg, abs_of_pos hden_pos, div_eq_mul_inv, mul_comm]
  calc (frequency ε K * invAngularSpeed ε χ₀ K)⁻¹ *
        |fderiv ℝ (fun p : ℝ × ℝ ↦ angleFromChi ε p.1 p.2) (χ₀, K) (0, 1)|
      ≤ (1 + 4 * b) *
          ((Real.pi / 2) * ((1 + 4 * b) ^ 2 * (3 + 4 * b) + (1 + 4 * b) * (3 + 4 * b)) *
            ε * Real.cos χ₀) :=
        mul_le_mul hinv_den (abs_fderiv_angleFromChi_snd_le hε0 hε1 hK hKb hχ₀)
          (abs_nonneg _) (by positivity)
    _ = _ := by ring

/-- Small-$\varepsilon$ monotonicity of $K \mapsto x_\varepsilon(q, K)$ on $[a, b]$ for all
$0 < a < b$ and $q \in [0, \pi/2)$. -/
theorem strictMonoOn_K_xFromQK_of_small_eps {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioc (0 : ℝ) ε₀, ∀ q ∈ Set.Ico (0 : ℝ) (Real.pi / 2),
      StrictMonoOn (fun K ↦ xFromQK ε q K) (Set.Icc a b) := by
  have hb : 0 < b := lt_trans ha hab
  let C₂ : ℝ := (Real.pi / 2) * ((1 + 4 * b) ^ 2 * (3 + 4 * b) + (1 + 4 * b) * (3 + 4 * b))
  let C₃ : ℝ := (1 + 4 * b) * C₂
  have hC₂_nonneg : 0 ≤ C₂ := by positivity
  have hC₃_nonneg : 0 ≤ C₃ := by positivity
  let ε₀ : ℝ := min 1 (1 / (4 * b * C₃ + 1))
  refine ⟨ε₀, lt_min one_pos (div_pos one_pos (by positivity)), fun ε hε q hq ↦ ?_⟩
  have hε0 : 0 ≤ ε := hε.1.le
  have hε1 : ε ≤ 1 := hε.2.trans (min_le_left _ _)
  have hε_small : ε ≤ 1 / (4 * b * C₃ + 1) := hε.2.trans (min_le_right _ _)
  let u : ℝ → ℝ := fun K ↦ Real.sqrt (2 * K) * Real.cos (chiFromQK ε q K)
  have hu_cont : ContinuousOn u (Set.Icc a b) :=
    ((continuous_const.mul continuous_id).sqrt.continuousOn).mul
      (Real.continuous_cos.comp_continuousOn ((contDiffOn_chiFromQK hε0 (n := 0)).continuousOn.comp
        (f := fun K : ℝ ↦ (q, K)) (continuous_const.prodMk continuous_id).continuousOn
        fun K hK ↦ ⟨mem_univ _, lt_of_lt_of_le ha hK.1⟩))
  have hu_pos : ∀ K ∈ interior (Set.Icc a b), 0 < deriv u K := by
    intro K hK; rw [interior_Icc] at hK
    have hK_pos : 0 < K := lt_trans ha hK.1
    have hU : IsOpen ((Set.univ : Set ℝ) ×ˢ Set.Ioi (0 : ℝ)) := isOpen_univ.prod isOpen_Ioi
    have hchi_diff : DifferentiableAt ℝ (fun k ↦ chiFromQK ε q k) K := by
      have hcd := ((contDiffOn_chiFromQK hε0 (n := 1)).differentiableOn one_ne_zero (q, K)
        ⟨mem_univ _, hK_pos⟩).differentiableAt (hU.mem_nhds ⟨mem_univ _, hK_pos⟩)
      exact hcd.comp (f := fun k : ℝ ↦ (q, k)) K
        ((differentiableAt_const q).prodMk differentiableAt_id)
    have hsqrt_deriv : HasDerivAt (fun k ↦ Real.sqrt (2 * k)) (1 / Real.sqrt (2 * K)) K := by
      have h2 : HasDerivAt (fun k : ℝ ↦ 2 * k) 2 K := by simpa using (hasDerivAt_id K).const_mul 2
      refine (h2.sqrt (by linarith)).congr_deriv ?_
      have hs : Real.sqrt (2 * K) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'; field_simp [hs]
    have hcos_deriv : HasDerivAt (fun k ↦ Real.cos (chiFromQK ε q k))
        (-Real.sin (chiFromQK ε q K) * deriv (fun k ↦ chiFromQK ε q k) K) K :=
      (Real.hasDerivAt_cos (chiFromQK ε q K)).comp K hchi_diff.hasDerivAt
    have hu_deriv : HasDerivAt u
        ((1 / Real.sqrt (2 * K)) * Real.cos (chiFromQK ε q K) +
          Real.sqrt (2 * K) * (-Real.sin (chiFromQK ε q K) * deriv (fun k ↦ chiFromQK ε q k) K))
        K := hsqrt_deriv.mul hcos_deriv
    rw [hu_deriv.deriv]
    have hχ_mem := chiFromQK_mem_Ico_zero_pi_div_two hε0 hK_pos hq
    have hcos_pos : 0 < Real.cos (chiFromQK ε q K) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hχ_mem.1], hχ_mem.2⟩
    have hderiv_chi := abs_deriv_chiFromQK_K_le hε0 hε1 hK_pos hK.2.le ⟨hq.1, hq.2.le⟩
    have hsqrt_le : Real.sqrt (2 * K) ≤ Real.sqrt (2 * b) := Real.sqrt_le_sqrt (by linarith [hK.2])
    have hinv_ge : 1 / Real.sqrt (2 * b) ≤ 1 / Real.sqrt (2 * K) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by linarith)) hsqrt_le
    have hpert : |Real.sqrt (2 * K) * (-Real.sin (chiFromQK ε q K) *
        deriv (fun k ↦ chiFromQK ε q k) K)| ≤
        Real.sqrt (2 * b) * C₃ * ε * Real.cos (chiFromQK ε q K) := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_neg]
      have hprod := mul_le_mul (Real.abs_sin_le_one (chiFromQK ε q K)) hderiv_chi
        (abs_nonneg _) zero_le_one
      calc Real.sqrt (2 * K) * (|Real.sin (chiFromQK ε q K)| * |deriv (fun k ↦ chiFromQK ε q k) K|)
          ≤ Real.sqrt (2 * b) * (1 * (C₃ * ε * Real.cos (chiFromQK ε q K))) :=
            mul_le_mul hsqrt_le hprod (by positivity) (Real.sqrt_nonneg _)
        _ = Real.sqrt (2 * b) * C₃ * ε * Real.cos (chiFromQK ε q K) := by ring
    have hgap : Real.sqrt (2 * b) * C₃ * ε < 1 / Real.sqrt (2 * b) := by
      have hmul_sq : 2 * b * C₃ * ε < 1 := by
        calc 2 * b * C₃ * ε ≤ 2 * b * C₃ * (1 / (4 * b * C₃ + 1)) :=
              mul_le_mul_of_nonneg_left hε_small (by positivity)
          _ < 1 := by rw [← mul_div_assoc, mul_one, div_lt_one (by positivity)]; nlinarith
      rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by linarith))]
      calc Real.sqrt (2 * b) * C₃ * ε * Real.sqrt (2 * b)
          = (Real.sqrt (2 * b) * Real.sqrt (2 * b)) * C₃ * ε := by ring
        _ = 2 * b * C₃ * ε := by rw [Real.mul_self_sqrt (by linarith)]
        _ < 1 := hmul_sq
    have hmain1 := mul_le_mul_of_nonneg_right hinv_ge hcos_pos.le
    have hmain2 := mul_lt_mul_of_pos_right hgap hcos_pos
    linarith [(abs_le.mp hpert).1]
  have hu_mono : StrictMonoOn u (Set.Icc a b) :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) hu_cont hu_pos
  intro K₁ hK₁ K₂ hK₂ hlt
  dsimp only; rw [xFromQK_apply, xFromQK_apply, xFromChiH_apply, xFromChiH_apply]
  exact strictMono_rectifySpaceInv hε0 (hu_mono hK₁ hK₂ hlt)

end SmallEpsMonotonicity

end Papers.arxiv_2109_12402
