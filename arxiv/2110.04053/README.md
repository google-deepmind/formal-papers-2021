# The HRT Conjecture for Two Classes of Special Configurations (`arXiv:2110.04053v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Kasso A. Okoudjou** and **Vignon Oussa**, *"The HRT conjecture for two classes of special configurations"* (`arXiv:2110.04053v4`, `hrt.tex`, titled *"The HRT conjecture for a special configuration"* in v4).

## Formalization Notes

1. **Lemma 1 (`hrt.tex`, lines 292–295), fourth and fifth quasi-periodicity identities**:
   - **Compiled claim**: Under the paper's definitions $(T_x f)(t) = f(t - x)$ (`hrt.tex:128`, with $T = T_1$) and $(Zf)(t, \omega) = \sum_{k \in \mathbb{Z}} f(t + k) e^{-2\pi k \omega i}$ (`hrt.tex:273`), the fourth and fifth bullets state that for any integer $j$:
     $${[ZT\varphi]}(t+j,\omega) = e^{2\pi \omega j i} {[Z\varphi]}(t,\omega), \qquad {[ZT\varphi]}(t,\omega+j) = {[Z\varphi]}(t,\omega).$$
     Because ${[ZT\varphi]}(t,\omega) = e^{-2\pi \omega i} {[Z\varphi]}(t,\omega)$ (bullet 1), the left-hand sides actually equal $e^{2\pi \omega (j - 1) i} {[Z\varphi]}(t,\omega)$ and $e^{-2\pi \omega i} {[Z\varphi]}(t,\omega)$, respectively, whereas the quasi-periodicity identities with ${[Z\varphi]}(t,\omega)$ on the right-hand side hold for $Z\varphi$ (and with ${[ZT\varphi]}(t,\omega)$ on the right-hand side for $ZT\varphi$):
     $${[Z\varphi]}(t+j,\omega) = e^{2\pi \omega j i} {[Z\varphi]}(t,\omega), \qquad {[Z\varphi]}(t,\omega+j) = {[Z\varphi]}(t,\omega).$$
   - **Formalization & Counterexample**: In `Papers/arxiv_2110_04053/ZakLemma.lean`, both the true quasi-periodicity identities (`zakFun_add_int_left`, `zakFun_unitTranslateFun_add_int_left`, `zakFun_add_int_right`, `zakFun_unitTranslateFun_add_int_right`) and explicit counterexamples (`not_literal_propZacT_bullet4_memLp`, `not_literal_propZacT_bullet4`, `not_literal_propZacT_bullet5_memLp`, `not_literal_propZacT_bullet5`) disproving the literal `[ZT\varphi](t+j,\omega) = e^{2\pi\omega j i}[Z\varphi](t,\omega)` and `[ZT\varphi](t,\omega+j) = [Z\varphi](t,\omega)` formulas using the unit-interval indicator $\varphi = \mathbf{1}_{[0,1)} \in W(\mathbb{R}) \subset L^2(\mathbb{R})$ at $(t, \omega) = (0, 1/4) \in [0, 1)^2$, $j = 0$ (where the left-hand side evaluates to $-i$ and the right-hand side evaluates to $1$) are formalized. All subsequent proofs in Section 2 of the paper use the true quasi-periodicity of $Z$ and are unaffected.

## Source & Attribution

- **Title**: *The HRT conjecture for two classes of special configurations*
- **Author(s)**: Kasso A. Okoudjou, Vignon Oussa
- **Copyright**: Copyright © 2021 Kasso A. Okoudjou, Vignon Oussa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2110.04053 (`arXiv:2110.04053v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**:
  - Formalizes the full original mathematical content of Sections 1–2 of `arXiv:2110.04053v4`: time-frequency operators $(M_y T_x f)(t) = e^{-2\pi i y t} f(t - x)$, Gabor systems $\mathcal{G}(f, \Lambda)$, the Heil–Ramanathan–Topiwala conjecture (`HRTConjecture`), the Wiener amalgam space $W_0(\mathbb{R})$ and inclusions $\mathcal{S}(\mathbb{R}) \subsetneq W_0(\mathbb{R}) \subsetneq L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, the Zak transform $Z$ and all seven properties of Lemma 1 (`hrt.tex:280–304`, with the minor typographical extra-$T$ operator discrepancy in bullets 4–5 documented in `## Formalization Notes`), the 3-case $\mathbb{Q}$-dimension dichotomy for $\mathbb{Q} + \mathbb{Q}\alpha + \mathbb{Q}\beta$ and toral shift dynamics on $[0,1)^2$, Theorem 2 (`hrt.tex:234–249`, all three parts), and the concrete 4-point Heil Subconjecture corollaries (`hrt.tex:251`, Heil 2006, Subconjecture 9.2).
  - `Proposition 1` (`hrt.tex:191–209`) is an unproved literature survey summarizing five prior external papers (`[Dem10]`, `[DemZah12]`, `[BeBo13]`, `[BowSpee13]`, `[kao19]`); it is not duplicated in this paper's namespace, while the concrete 4-point Heil Subconjecture instances deduced from Theorem 2 (`heil_subconjecture_four_point_triangle`, `heil_subconjecture_one_three`, and `exp_neg_abs_four_point_linearIndependent`) are formalized in `MainTheorem.lean`.

## Module Map

### Supporting `PaperLib` Modules
- `PaperLib/Analysis/Gabor/LinearIndependence.lean`: Gabor subset systems `Gabor.gaborSubsetSystemLp`, the HRT conjecture `Gabor.HRTConjecture`, unconditional linear independence for collinear sets (`Gabor.heil_ramanathan_topiwala_collinear`), 2-point sets (`Gabor.heil_ramanathan_topiwala_pair`), and integer lattices (`Gabor.linnell_int_lattice`, `Gabor.linnell_scaled_int_lattice`, `Gabor.linearIndependent_gaborSystemLp_one_one`).
- `PaperLib/Analysis/Gabor/WienerAmalgam.lean`: Continuous Wiener amalgam space `W_0(\mathbb{R})` (`Gabor.wienerAmalgamNorm`, `Gabor.MemWienerAmalgam`, `Gabor.MemWienerAmalgamCont`), strict inclusions $\mathcal{S}(\mathbb{R}) \subsetneq W_0(\mathbb{R}) \subsetneq L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, and existence of Zak zeros on $[0,1)^2$ for every $f \in W_0(\mathbb{R})$ (`Gabor.MemWienerAmalgamCont.exists_zakTransform_eq_zero_mem_Ico`).

### Paper Modules (`namespace Papers.arxiv_2110_04053`)
- `Papers/arxiv_2110_04053/OrbitDynamics.lean`: Half-open unit square $[0,1)^2$, toral shift $\alpha_{(-\beta,\alpha)}(t,\omega) = (t - \beta \bmod 1,\, \omega + \alpha \bmod 1)$, the three cases $\dim_{\mathbb{Q}}(\mathbb{Q} + \mathbb{Q}\alpha + \mathbb{Q}\beta) \in \{1, 2, 3\}$, infinite orbits when $\dim_{\mathbb{Q}} = 2$, and Kronecker orbit density on $[0,1)^2$ when $\dim_{\mathbb{Q}} = 3$.
- `Papers/arxiv_2110_04053/Defs.lean`: Time-frequency operators (`translateOp`, `modulateOp`, `timeFreqOp`), Gabor systems (`gaborSystem`), `HRTConjecture`, Wiener amalgam predicates (`MemWiener`, `MemWienerCont`, `MemWienerOrSchwartz`), Zak transform (`zakFun`, `zakOp`, `zakZeroSet`), integer-lattice Gabor sums (`latticeTimeFreqSum`), and trigonometric polynomials (`trigPoly`).
- `Papers/arxiv_2110_04053/ZakLemma.lean`: Commutation of integer time-frequency shifts (`timeFreqOp_int_comm`), linear independence of integer-lattice Gabor systems (`int_lattice_gaborSystem_linearIndependent`), and all seven properties of Lemma 1 (`hrt.tex:280–304`, including continuity and existence of Zak zeros in $[0,1)^2$).
- `Papers/arxiv_2110_04053/MainTheorem.lean`: Zak transform identity for integer-lattice Gabor operators (`zakFun_latticeTimeFreqFun`), norm invariance along $\alpha_{(-\beta,\alpha)}$-orbits (`norm_zakFun_unitSquareShift`), invariance of the Zak zero set, Theorem 2 (`thm_amalgampertub_part1`, `thm_amalgampertub_part2`, `thm_amalgampertub_part3`, `thm_amalgampertub`), integer-lattice insertion (`linearIndependent_gaborSystem_insert_int_lattice`), and the 4-point Heil Subconjecture corollaries (`heil_subconjecture_four_point_triangle`, `heil_subconjecture_one_three`, `exp_neg_abs_four_point_linearIndependent`).
