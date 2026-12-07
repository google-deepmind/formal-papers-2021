# Formalization of *A Secure Key Sharing Algorithm Exploiting Phase Reciprocity in Wireless Channels* (`arXiv:2111.15046v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *A Secure Key Sharing Algorithm Exploiting Phase Reciprocity in Wireless Channels*
- **Author(s)**: Shayan Mohajer Hamidi, Amir Keyvan Khandani, Ehsan Bateni
- **Copyright**: Copyright © 2021 Shayan Mohajer Hamidi, Amir Keyvan Khandani, Ehsan Bateni (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.15046 (`arXiv:2111.15046v1`); arXiv cs.IT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, protocol properties, claims, lemmas, and theorems of `arXiv:2111.15046v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live in `namespace Papers.arxiv_2111_15046` and are exported through `Papers/arxiv_2111_15046.lean`.

## Section-to-Module Mapping

| Paper Section | Lean Module | Mathematical Content Formalized |
|:--- |:--- |:--- |
| Section I & Section II | `Papers/arxiv_2111_15046/ModuloTwoPi.lean` | Modulo-$2\pi$ phase domain $[0, 2\pi)$ (`phaseIco`) and operations (`modTwoPi`, `addModTwoPi`, `subModTwoPi`, `negModTwoPi`), group cancellation laws via `AddCircle (2 * Real.pi)`, uniform phase law `uniformPhaseMeasure`, additive convolution and wrapped density formulas (`phaseSumConvPDF`, `phaseCDF`, Equations (1)–(5)), Theorem 1 proving uniform invariance and statistical independence of modulo-$2\pi$ masked phases, and a dependent-summand sharpness counterexample. |
| Section III & Section IV-A () | `Papers/arxiv_2111_15046/TwoAntenna.lean` | Configuration space `MirrorState K` of $K$ switchable parasitic RF mirrors ($2^K$ states), two-antenna 4-transmission OFDM key-sharing cycle (`TwoAntennaCycle`), Claim 1 proving shared-phase agreement under channel reciprocity and explicit cancellation of asymmetric transmit/receive hardware chain phase offsets (`TwoAntennaCycle.ofHardwareChains`), coherent $\pm 1$ pilot averaging over $S$ sub-bands (`coherentPilotAverage`) and Remark 2 OFDM cyclic-prefix efficiency and coherence-time bounds (`ofdmEfficiency`), measure-theoretic conditional mutual information (`condMutualInfo`, `condMutualInfoRV`) via standard-Borel disintegration kernels, Lemma 1, multi-antenna conditional mutual information vanishing Equations (6)–(18) on `TwoAntennaSecrecyModel`, and an explicit multi-antenna product-measure non-vacuity witness. |
| Section II, Section IV-B, Section V, & Section VI | `Papers/arxiv_2111_15046/FourAntennaAndModulation.lean` | Four-antenna two-traversing-loop key-sharing protocol (`FourAntennaLoop`), pilot cancellation and shared-phase agreement under calibrated internal front-end phase $\alpha\mathsf{a} = \mathsf{b}\beta$ and reciprocity, Eve's four loop observations and uniform pilot-masked channel phases $\mathsf{m}_1^i,\dots,\mathsf{m}_4^i$, algebraic under-determinacy and zero mutual information $I(\alpha\mathsf{b}^i; (y_1^i, y_2^i)) = 0$ for the reduced two-equation system (19), $2^m$-PSK phase-rotation modulation and de-rotation recovery (`pskAngle`, `pskMask`, `pskUnmask`) with $I(X; Y) = 0$ and differential-entropy invariance $H(Y) - H(\Phi) = 0$, Forward Error Correction (FEC) key-entropy preservation and mutual independence of rotated multi-symbol streams (`pskMaskStream`), rate-$1/2$ QPSK ($m = 2$) key-exchange specialization (`qpskAngle`, `fecKeyRate_qpsk_half`), and empirical complex mean subtraction for Line-of-Sight (LOS) bias removal (`empiricalComplexMean`, `removeLOSBias`). |
