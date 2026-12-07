# Stability Estimates for the Complex Monge–Ampère and Hessian Equations (`arXiv:2106.03913`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bin Guo, Duong H. Phong, and Freid Tong, *"Stability estimates for the complex Monge-Ampère and Hessian equations"* (`arXiv:2106.03913`, *Calculus of Variations and Partial Differential Equations*, 2022, DOI `10.1007/s00526-022-02344-y`).

## Scope

All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

The formalization proves the main uniform $L^\infty$ stability estimates (`thm_main_caseI`, `thm_main_caseII`, `thm_main_caseIII` corresponding to Theorem 1 `\label{thm:main}` of the paper), Lemma 1 (`kolodziej_sublevel_exp_integral_bound`), the uniform Tian $\alpha$-invariant exponential integrability along degenerating Kähler metrics $\omega_t = \chi + t\omega$ ($t \in (0, 1]$) (`exists_degeneratingForm_alphaInvariant_bound`), the auxiliary complex Monge–Ampère maximum-principle comparison (`gpt_pointwise_aux_ma_bound`), the exponential integrability estimate on sublevel sets (`exists_gpt_exp_integral_bound`), the generalized Young and Hölder energy bounds (`gpt_energy_le_sublevelMass_rpow`), and the geometric level-set iteration (`levelset_iteration_vanishes`).

In accordance with Section 2 of the paper, the cited external solvability of twisted complex $k$-Hessian equations for $1 \le k < n$ (`TwistedKHessianSolvable`, Dinew–Kołodziej / Székelyhidi) and the cited uniform $L^\infty$ oscillation bounds (`HasCaseIOscBound`, `HasCaseIIOscBound`, `HasCaseIIIOscBound`, Guo–Phong–Tong / Dinew–Kołodziej) are passed as explicit `Prop` hypotheses; for the Monge–Ampère case $k = n$, `twistedKHessianSolvable_n` proves `TwistedKHessianSolvable` unconditionally via Yau's theorem (`SmoothTwoForm.IsKahler.smoothYau_exists`). A concrete instantiation on $(\mathbb{CP}^1, \omega_{\mathrm{FS}})$ is given in `fubiniStudy_caseI_stability_witness`.

## Module Mapping

| Source Section (`main.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 | `Papers/arxiv_2106_03913/Defs.lean` | `degeneratingForm`, `kHessianMass`, `kahlerFamilyVol`, `IsKHessianDensitySol`, `IsSupDiffNormalized`, `l1LogLPNorm`, `lpDensityNorm`, `delta1`, `q2`, `q3`, `sigma1`, `sigma2`, `sigma3`, `gamma1`, `gamma2`, `gamma3`, `exists_kHessianMass_rpow_div_vol_bound_caseIII`, `twistedKHessianSolvable_n` |
| Section 3 (lines 458–464, Tian $\alpha$-invariant) | `Papers/arxiv_2106_03913/AlphaInvariant.lean` | `exists_alphaInvariant_exp_integral_bound`, `degeneratingForm_mem_kahlerPotentials_add`, `exists_degeneratingForm_alphaInvariant_bound` |
| Section 3, Lemma 1 | `Papers/arxiv_2106_03913/KolodziejLemma.lean` | `kolodziejSublevel`, `kolodziejBadDensitySet`, `integral_exp_sublevel0_le`, `exists_kolodziej_smoothed_density`, `kolodziej_sublevel_exp_integral_bound` |
| Section 3 | `Papers/arxiv_2106_03913/AuxiliaryMA.lean` | `gptSublevel`, `gptSurplus`, `gptEnergy`, `gpt_pointwise_aux_ma_bound`, `exists_gpt_exp_integral_bound` |
| Section 3 | `Papers/arxiv_2106_03913/LevelSetIteration.lean` | `shiftBySupOne`, `gptSublevelMass`, `young_log_rpow_exp_bound`, `gpt_energy_le_sublevelMass_rpow`, `levelset_iteration_vanishes` |
| Section 2 Theorem 1 & Section 3 (lines 472–665) | `Papers/arxiv_2106_03913/MainTheorem.lean` | `thm_main_caseI`, `thm_main_caseII`, `thm_main_caseIII`, `fubiniStudy_caseI_stability_witness` |
| Root export | `Papers/arxiv_2106_03913.lean` | Re-exports all modules in `namespace Papers.arxiv_2106_03913` |

## Source & Attribution

- **Title**: *Stability estimates for the complex Monge-Ampère and Hessian equations*
- **Authors**: Bin Guo, Duong H. Phong, Freid Tong
- **Source**: [https://arxiv.org/abs/2106.03913](https://arxiv.org/abs/2106.03913) (`arXiv:2106.03913v1`, published in *Calculus of Variations and Partial Differential Equations*, 2022, DOI [https://doi.org/10.1007/s00526-022-02344-y](https://doi.org/10.1007/s00526-022-02344-y))
- **License / Public-Domain Dedication**: Public domain dedication under CC0 1.0 Universal ([https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/), legalcode at [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)), provided without warranties (see Section 4 of CC0 1.0).
- **Modification / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2106_03913/` (`Defs.lean`, `AlphaInvariant.lean`, `KolodziejLemma.lean`, `AuxiliaryMA.lean`, `LevelSetIteration.lean`, `MainTheorem.lean`), `Papers/arxiv_2106_03913.lean`, and this documentation are an AI-generated Lean 4 formalization adapted from the source preprint.
- **Non-Endorsement**: No endorsement by the original authors is implied.
