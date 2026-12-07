# Formalization of *The Golden Angle is not Constructible* (`arXiv:2101.10818v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Overview

This directory contains a complete Lean 4 formalization of Pedro J. Freitas, *The Golden Angle is not Constructible* (`arXiv:2101.10818v1`), verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers:
1. **Golden section and golden angle** (`golden.tex`, eqs. `(1)`–`(2)`, Fig. 1): division of segments and circles in the golden ratio $\varphi = (1 + \sqrt{5})/2$, yielding the larger arc $\alpha = 2\pi / \varphi$ and the golden angle $\beta = (1 - 1/\varphi) 2\pi \approx 137.51^\circ$.
2. **Trigonometric algebraicity and transcendence** (`golden.tex`, Lemma): equivalence of algebraicity (and transcendence) over $\mathbb{Q}$ between $\sin x$ and $\cos x$, and the criterion that $e^{ix}$ is transcendental over $\mathbb{Q}$ if and only if either $\cos x$ or $\sin x$ is transcendental over $\mathbb{Q}$.
3. **Gelfond–Schneider theorem and non-constructibility of the golden angle** (`golden.tex`, Theorem & Proposition): invocation of the complex Gelfond–Schneider theorem (`TauCeti.transcendental_cpow` / `TauCeti.transcendental_exp_mul`) to show $e^{2\pi i / \varphi}$ is transcendental, deducing that $\sin\beta$ and $\cos\beta$ are transcendental over $\mathbb{Q}$, and proving on the canonical planar ruler-and-compass carrier (`PaperLib.Geometry.Euclidean.RulerCompass.Basic`) that neither the golden-angle unit-circle point $(\cos\beta, \sin\beta)$ nor $\cos\beta$ or $\sin\beta$ as a point coordinate or inter-point distance is constructible with straightedge and compass.
4. **Chord functions and Almada Negreiros's pentagram approximation** (`golden.tex`, Figs. 2–3): definition and inverse properties of $\mathrm{chr}(x) = 2\sin(x/2)$ and $\mathrm{arcchr}(x) = 2\arcsin(x/2)$, exact derivation $\mathrm{arc}(BC) = \pi - 2\arcsin(\varphi^{-1}\sin(\pi/5))$, verified degree bounds ($137.51^\circ$ vs. $137.40^\circ$), verified relative error bounds ($\approx 0.08\%$), and algebraicity of the coordinates of the approximate point $C$.

## Formalization Notes

No formalization notes were identified in the compiled LaTeX source (`golden.tex` and included figure files `angulo_ouro.tex`, `ps-C25-42.tex`, `corda1.tex`) of Pedro J. Freitas, *The Golden Angle is not Constructible* (`arXiv:2101.10818v1`). All definitions, intermediate lemmas, propositions, theorems, and numerical approximations in the paper formalize faithfully under standard Lean axioms.

## Source & Attribution

- **Title**: *The Golden Angle is not Constructible*
- **Author(s)**: Pedro J. Freitas
- **Copyright**: Copyright © 2021 Pedro J. Freitas (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.10818 (`arXiv:2101.10818v1`); arXiv math.HO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [`Papers/arxiv_2101_10818.lean`](Papers/arxiv_2101_10818/): root export module.
- [`Papers/arxiv_2101_10818/Basic.lean`](Papers/arxiv_2101_10818/Basic.lean): golden section predicate `IsGoldenSection`, circular arcs `goldenArcAlpha` ($\alpha$) and `goldenAngle` ($\beta$), unit-circle parameterization `unitCirclePoint`, `goldenAnglePoint`, chord functions `chr` and `arcchr`, exact values `cos_pi_div_five` and `sin_pi_div_five`, and Almada Negreiros's pentagram configuration (`almadaSideA`, `almadaChordB`, `almadaArcAC`, `almadaArcBC`, `almadaPointA`, `almadaPointB`, `almadaPointC`).
- [`Papers/arxiv_2101_10818/Transcendence.lean`](Papers/arxiv_2101_10818/Transcendence.lean): closure of `IsAlgebraic ℚ` under square roots (`isAlgebraic_of_sq`), trigonometric algebraicity/transcendence equivalences (`isAlgebraic_sin_iff_isAlgebraic_cos`, `transcendental_exp_I_mul_iff`), Gelfond–Schneider (`gelfond_schneider`), and transcendence of `exp (α * I)`, `cos β`, and `sin β`.
- [`Papers/arxiv_2101_10818/Constructibility.lean`](Papers/arxiv_2101_10818/Constructibility.lean): algebraic coordinate invariance under planar ruler-and-compass steps (`hasAlgebraicCoords_of_isConstructibleState`), non-constructibility of the golden angle (`not_constructibleWithinSteps_goldenAnglePoint`, `not_constructible_goldenAngle_coord_or_dist`), degree bounds (`goldenAngle_deg_bounds`, `almadaArcBC_deg_bounds`), relative error bounds (`almadaArcBC_relError_bounds`), and algebraicity of Almada Negreiros's point $C$ (`hasAlgebraicCoords_almadaPointC`).

## Paper-to-Lean Correspondence

| Paper Item (`golden.tex`) | Lean 4 Declaration(s) (`Papers.arxiv_2101_10818`) |
|:--- |:--- |
| Golden section eq. `(1)` (L28–35) | `IsGoldenSection`, `IsGoldenSection.div_eq_goldenRatio`, `IsGoldenSection.left_eq`, `IsGoldenSection.right_eq`, `isGoldenSection_of_mul` |
| Golden arcs $\alpha, \beta$ eq. `(2)` & Fig. 1 (L36–45) | `goldenArcAlpha`, `goldenAngle`, `goldenArcAlpha_add_goldenAngle`, `isGoldenSection_goldenArcAlpha_goldenAngle`, `goldenAnglePoint`, `goldenAngle_deg_bounds` |
| Lemma on $\sin x, \cos x, e^{ix}$ (L50–57) | `isAlgebraic_sin_iff_isAlgebraic_cos`, `transcendental_sin_iff_transcendental_cos`, `isAlgebraic_exp_I_mul_iff`, `transcendental_exp_I_mul_iff` |
| Theorem (Gelfond–Schneider) (L61–62) | `gelfond_schneider` |
| Proposition: $\sin\beta, \cos\beta$ transcendental & non-constructible (L68–75) | `transcendental_exp_I_mul_goldenArcAlpha`, `transcendental_cos_goldenAngle`, `transcendental_sin_goldenAngle`, `hasAlgebraicCoords_of_isConstructibleState`, `not_constructibleWithinSteps_goldenAnglePoint`, `not_constructible_goldenAngle_coord_or_dist` |
| Chord functions $\mathrm{chr}, \mathrm{arcchr}$ & Fig. 3 (L90–99) | `chr`, `arcchr`, `arcchr_chr`, `chr_arcchr`, `dist_unitCirclePoint_eq_chr` |
| Almada Negreiros construction & Fig. 2 (L77–89, L100–103) | `almadaSideA`, `almadaChordB`, `almadaArcAC`, `almadaArcBC`, `almadaArcBC_eq`, `almadaSideA_div_almadaChordB`, `almadaSideA_eq_chr`, `dist_almadaPointA_almadaPointC`, `almadaArcBC_deg_bounds`, `almadaArcBC_relError_bounds`, `hasAlgebraicCoords_almadaPointC` |
