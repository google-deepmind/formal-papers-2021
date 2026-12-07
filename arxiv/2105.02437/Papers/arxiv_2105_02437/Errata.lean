/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon Links, "The Yang-Baxter paradox",
   arXiv:2105.02437 (v2), https://arxiv.org/abs/2105.02437, DOI:
   https://doi.org/10.1088/1751-8121/abfe48. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_02437.JordanSchwinger

/-!
# Formalization Notes Counterexamples (`arXiv:2105.02437v2`, Section 3)

This module formalizes genuine counterexamples on canonical carriers witnessing the two
Section 3 formula-parameterization discrepancies identified in Jon Links,
*The Yang-Baxter paradox* (`arXiv:2105.02437v2`):

1. **Opposite-sign spectral parameters $\varepsilon_j + \varepsilon_k = 0$ (`main.tex` L220,
   L315, L554)**: Section 3 assumes only that $\{\varepsilon_1, \dots, \varepsilon_L\}$ are
   pairwise distinct real numbers, omitting $\varepsilon_j^2 \neq \varepsilon_k^2$ ($j \neq k$).
   For $L = 2$ and $\varepsilon = ![1, -1]$, $\varepsilon$ is injective, yet
   $\varepsilon_0^2 - \varepsilon_1^2 = 0$, rendering the Gaudin coupling $\theta_{01}$ singular.
2. **Free-boson $U = 0$ pole in $2\beta = U^{-1}$ and $H = 2U \sum_j \pi(\mathcal{T}_j)$
   (`main.tex` L225, L336–342)**: At $U = 0$, $\beta = (2U)^{-1}$ has a pole and for any
   $\beta \in \mathbb{C}$, $2U \sum_j \pi(\mathcal{T}_j) = 0$, whereas `linksHam ![1] 0 ![1]`
   is nonzero.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2105_02437

section Section3Errata

/-- **Erratum 1a (`main.tex` L220)**: The two-site parameter vector $\varepsilon = ![1, -1]$ has
pairwise distinct real entries. -/
theorem erratum_opposite_sign_injective :
    Function.Injective (![1, -1] : Fin 2 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num at hij

/-- **Erratum 1b (`main.tex` L315, L554)**: For $\varepsilon = ![1, -1]$, the denominator
$\varepsilon_0^2 - \varepsilon_1^2$ of $\theta_{01}$ vanishes. -/
theorem erratum_opposite_sign_denom_zero :
    ((![1, -1] : Fin 2 → ℝ) 0 : ℂ) ^ 2 - ((![1, -1] : Fin 2 → ℝ) 1 : ℂ) ^ 2 = 0 := by
  norm_num

/-- **Erratum 2 (`main.tex` L336–342)**: At $U = 0$, $L = 1$, $m_0 = 1$, $\varepsilon_0 = 1$, the
identity $H = 2U \sum_j \pi(\mathcal{T}_j)$ fails for every $\beta \in \mathbb{C}$, because
the right-hand side vanishes while `linksHam ![1] 0 ![1]` is a nontrivial polynomial. -/
theorem erratum_zero_U_formula_mismatch (β : ℂ) :
    linksHam (![1] : Fin 1 → ℕ) 0 (![1] : Fin 1 → ℝ) ≠
      (2 * (0 : ℝ) : ℂ) • ∑ j : Fin 1,
        jordanSchwingerHom (![1] : Fin 1 → ℕ)
          (GaudinModel.gaudinOp 0 β (fun l ↦ ((![1] : Fin 1 → ℝ) l : ℂ)) j) := by
  intro h
  have ⟨hH, _⟩ := isBosonicHamiltonian_and_dof_linksHam (by decide : 1 ≤ 1)
    (![1] : Fin 1 → ℕ) (fun j ↦ by fin_cases j; simp) 0 (![1] : Fin 1 → ℝ)
    (Or.inr fun j ↦ by fin_cases j; exact one_ne_zero)
  simp only [Complex.ofReal_zero, mul_zero, zero_smul] at h
  exact isNontrivialPoly_iff.mp (isBosonicHamiltonian_iff.mp hH).2 0 (by rw [map_zero, h])

end Section3Errata

end Papers.arxiv_2105_02437
