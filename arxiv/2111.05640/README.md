# A Quaternionic Map Causing Bipartite Entanglement (`arXiv:2111.05640v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Lidia Obojska, *"A Quaternionic Map Causing Bipartite Entanglement"*
(`arXiv:2111.05640v1`). Every theorem in this directory is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero additional megatheorem or open-conjecture
hypotheses.

## Source & Attribution

- **Title**: *A Quaternionic Map Causing Bipartite Entanglement*
- **Author(s)**: Lidia Obojska
- **Copyright**: Copyright © 2021 Lidia Obojska (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2111.05640 (`arXiv:2111.05640v1`); arXiv quant-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Canonical Carriers

All definitions, intermediate lemmas, examples, and the main theorem of `arXiv:2111.05640v1`
(Sections 2–4) are formalized inside `namespace Papers.arxiv_2111_05640` on canonical shared
types:

- **Quaternions & biquaternions**: Hamilton's real division algebra `ℍ[ℝ]` (`Quaternion ℝ`) and
  complexified quaternion algebra `ℍ[ℂ]` (`Quaternion ℂ`), bridged to `(Fin 4 → ℝ)` via
  `Quaternion.finFourLinearEquiv`, to `EuclideanSpace ℝ (Fin 3)` spatial rotations via
  `Quaternion.mkVec`, `Quaternion.vecPart`, `Quaternion.ofVec`, `Quaternion.rotateVec`, and
  `Quaternion.axisAngleQuat`, and to the tensor product `ℂ ⊗[ℝ] ℍ[ℝ]` via
  `Quaternion.baseChangeRealComplex`.
- **Pauli matrices**: the `ℂ`-algebra isomorphism
  `biquatToPauliMatrix : ℍ[ℂ] ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ` mapping $i\mathbf{i}, i\mathbf{j},
  i\mathbf{k}$ directly to `QuantumInformation.pauliXMat.map Complex.ofReal`,
  `QuantumInformation.pauliYMat`, and `QuantumInformation.pauliZMat.map Complex.ofReal`, with
  explicit bridge to `TauCeti.pauli`.
- **Qubit states, tensor-product separability & concurrence**: single-qubit states bridged to
  `QuantumInformation.QubitSpace 1` and `QuantumInformation.IsNormalizedState`, two-qubit states
  bridged both to `QuantumInformation.QubitSpace 2` and to the tensor product
  `EuclideanSpace ℂ (Fin 2) ⊗[ℂ] EuclideanSpace ℂ (Fin 2)` via `biquatToTensorQubit`, establishing
  that Wootters' concurrence $C(q) = 2\lvert q_1 q_4 - q_2 q_3\rvert$ vanishes if and only if
  `biquatToTensorQubit q = u ⊗ₜ[ℂ] v` for local vectors $u, v \in \mathbb{C}^2$.

Note that Section 1 (narrative motivation and historical references, lines 50–61) contains no
standalone mathematical theorems beyond the tensor-product separability definition formalized in
`QubitEmbeddings.lean`.

## Module Structure

- `Papers/arxiv_2111_05640.lean`: top-level import entry point.
- `Papers/arxiv_2111_05640/RealQuaternions.lean`: Section 2.1, Eqs. (1)–(9) and Footnote 1 — `ℝ⁴`
  isomorphism, non-commutativity, division algebra property, Hamilton basis relations,
  scalar–vector product law, pure anticommutator formula, conjugation, reduced norm, and inverse.
- `Papers/arxiv_2111_05640/RealQuaternionsPolar.lean`: Section 2.1, Eqs. (10)–(14) — rotation angle
  cosine/sine, real polar decomposition, slice subalgebra isomorphism `ℂ ≃ₐ[ℝ] sliceSubalgebra u hu`,
  angle between quaternions, orthogonality, and parallelism.
- `Papers/arxiv_2111_05640/ComplexQuaternions.lean`: Section 2.2, Eqs. (15)–(16) — `ℂ ⊗[ℝ] ℍ[ℝ]`
  model, Pauli biquaternion basis, `M₂(ℂ)` Pauli matrix isomorphism, dimensions over `ℂ` and `ℝ`,
  non-commutativity, and non-division property.
- `Papers/arxiv_2111_05640/BiquatConjugationNorm.lean`: Section 2.2, Eqs. (17)–(20) — complex,
  quaternionic, and Hermitian conjugations, center of `ℍ[ℂ]`, Hermitian and quaternionic inner
  products, Hermitian norm squared, Ward's product identity, and `q = ±q*` / `p = ±p*` cases.
- `Papers/arxiv_2111_05640/BiquatPolarBoost.lean`: Section 2.2, Eqs. (21)–(23) — complex polar
  decomposition on the non-isotropic locus, null-cone obstruction, and hyperbolic boost relations
  for $\overline{q} = q^*$.
- `Papers/arxiv_2111_05640/RealRotations.lean`: Section 2.3, Eqs. (24)–(27) — left and right
  multiplication maps $\phi_L, \phi_R$, rotation angle $\omega = \theta$, and $(x, \hat{q}x)$
  plane invariance.
- `Papers/arxiv_2111_05640/RightHandedFrames.lean`: Section 2.3, Eqs. (28)–(30) — right-handed
  orthogonal pure frames $(\hat{v}, \hat{w}, \hat{q})$, 4D orthogonal two-plane decomposition, and
  3D spatial rotation $\phi(x) = q x q^{-1}$.
- `Papers/arxiv_2111_05640/BiquatRotations.lean`: Section 2.3, Eqs. (31)–(33) — biquaternion
  spatial rotation $\psi(w) = q w \overline{q}$, Lorentz transformation $\phi(x) = q^\dagger x q$,
  and complex-angle rotation $\mu(x) = \overline{q} x q$.
- `Papers/arxiv_2111_05640/QubitEmbeddings.lean`: Section 3, Eqs. (34)–(38) & Footnote 2 — single-qubit
  states, four separable embeddings `(q1)`–`(q4)`, excluded states, Wootters concurrence, tensor
  separability equivalence, and pure-to-superposition products.
- `Papers/arxiv_2111_05640/EntanglementMap.lean`: Section 3, Eq. (39) — entanglement operator
  $\Lambda_p(q) = p q p$, norm preservation, coordinate supports, Restrictions `(R1)`–`(R3)`,
  single-axis boundary cases, support eliminations, and 8-case characterization.
- `Papers/arxiv_2111_05640/EntanglementTheorem.lean`: Section 3 (Examples 1–3, Theorem 1, Kocher
  $\pi/4$ parameters) and Section 4 (`Matrix.rank` amplitude-matrix comparison).

## Formalization Notes

All items below refer to the compiled LaTeX source
`OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex` of
`arXiv:2111.05640v1`. Each note records a statement discrepancy verified in Lean 4 alongside its
sharp repair and a concrete counterexample on the paper's canonical carriers:

1. **Section 2.1, Footnote 1 (`OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex:85`, `arXiv:2111.05640v1`) — Sign in pure anticommutator formula**:
   Footnote 1 writes $\langle V(p) \mid V(q) \rangle = \frac{1}{2}[V(p)V(q) + V(q)V(p)]$. Because
   $\mathbf{i}^2 = \mathbf{j}^2 = \mathbf{k}^2 = -1$ in $\mathbb{H}[\mathbb{R}]$ while
   $\langle V(p) \mid V(q) \rangle$ denotes the positive-definite Euclidean inner product on
   $\mathbb{R}^3$, the anticommutator of pure quaternions carries a minus sign:
   `Papers.arxiv_2111_05640.coe_inner_im_eq_neg_inv_two_smul_mul_add_mul` and
   `Papers.arxiv_2111_05640.coe_inner_eq_neg_inv_two_smul_mul_add_mul_of_isPure`, with
   counterexamples `Papers.arxiv_2111_05640.coe_inner_im_basisI_ne_inv_two_smul_mul_add_mul`
   and `Papers.arxiv_2111_05640.coe_inner_basisI_ne_inv_two_smul_mul_add_mul`.

2. **Section 2.2, Eq. (20) (`OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex:215`, `arXiv:2111.05640v1`) — Polarized inner product vs. product norm**:
   Eq. (20) writes $N_{pq} = \frac{1}{2}[pq^\dagger + q^*\overline{p}] = 2N_q N_p - N_{pq^*}$.
   Ward's outer identity $N_{pq} = 2N_q N_p - N_{pq^*}$ holds identically
   (`Papers.arxiv_2111_05640.hermitianNormSq_mul`), whereas the middle expression
   $\frac{1}{2}[pq^\dagger + q^*\overline{p}]$ is $\mathbb{R}$-bilinear and equals the polarized
   pairing $S(pq^\dagger)\mathbf{1}$
   (`Papers.arxiv_2111_05640.half_smul_mul_hermitianConj_add_complexConj_mul_star_general`),
   refuted as $N_{pq}$ at $p = 1, q = 2$ by
   `Papers.arxiv_2111_05640.exists_half_smul_mul_hermitianConj_ne_hermitianNormSq_mul`.

3. **Section 2.2, line 220 (`OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex:220`, `arXiv:2111.05640v1`) — Subject of $p = \pm p^*$ in $p^{-1} = p^\dagger / N_p$**:
   Line 220 states *"If $q = \pm q^*$ then $N_{pq} = N_p N_q$ and $p^{-1} = p^\dagger / N_p$"*.
   While multiplicativity holds whenever $q = \pm q^*$
   (`Papers.arxiv_2111_05640.hermitianNormSq_mul_of_eq_or_eq_neg_complexConj`), the Hermitian
   inverse formula requires $p = \pm p^*$ and $p \ne 0$ on $p$ itself
   (`Papers.arxiv_2111_05640.mul_inv_hermitianNormSq_smul_hermitianConj` and
   `Papers.arxiv_2111_05640.inv_hermitianNormSq_smul_hermitianConj_mul`), refuted for
   $p = 2 + i\mathbf{i}$ by
   `Papers.arxiv_2111_05640.exists_mul_inv_hermitianNormSq_smul_hermitianConj_ne_one`.

4. **Section 2.2, Eqs. (21) & (23) (`OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex:227-238`, `arXiv:2111.05640v1`) — Null-cone obstruction in complex polar form and imaginary factor in boost sine**:
   On the nonzero isotropic pure cone $V(q) \ne 0$ with $V(q)\overline{V(q)} = 0$ (e.g.
   $q = 1 + \mathbf{i} + i\mathbf{j}$, a unit in $\mathbb{H}[\mathbb{C}]$), no complex polar form
   $s(\cos z + \hat{q}\sin z)$ exists
   (`Papers.arxiv_2111_05640.not_exists_polarForm_of_normSq_im_eq_zero`,
   `Papers.arxiv_2111_05640.exists_isUnit_not_polarForm_biquat`); polar existence holds on the
   complement (`Papers.arxiv_2111_05640.exists_polarForm_of_normSq_ne_zero`,
   `Papers.arxiv_2111_05640.exists_polarForm_iff_of_normSq_ne_zero`). In Eq. (23), matching
   $\sin(i\theta/2) = i\sinh(\theta/2)$ requires the imaginary factor $i$
   (`Papers.arxiv_2111_05640.I_mul_sqrt_inner_imagPart_div_boostPolar_of_isUnitPure`,
   `Papers.arxiv_2111_05640.I_mul_sqrt_inner_imagPart_div_boostPolar_neg_of_isUnitPure`), with
   counterexamples `Papers.arxiv_2111_05640.exists_sqrt_inner_imagPart_div_ne_I_mul_sinh` and
   `Papers.arxiv_2111_05640.exists_I_mul_sqrt_inner_imagPart_div_ne_sin_of_neg`.

5. **Section 2.3, Eq. (24) (`OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex:247`, `arXiv:2111.05640v1`) — Non-multiplicativity of scalar part $S$**:
   Eq. (24) writes $S(x\overline{(qx)}) / N_x = S(x)S(\overline{x}\,\overline{q}) / N_x = S(q)$.
   Because $x\overline{x} = N_x \in \mathbb{R}$ is already scalar, $S((x\overline{x})\overline{q}) /
   N_x = S(\overline{q})$ holds unconditionally
   (`Papers.arxiv_2111_05640.re_mul_star_mul_star_div_normSq`,
   `Papers.arxiv_2111_05640.quatCosAngle_mul_left_chain_of_isUnitPure`), whereas $S(x) = 0$
   for nonzero pure $x$ (`Papers.arxiv_2111_05640.quatCosAngle_basisI_one_mul_ne_re_mul_re_star_div_normSq`).

6. **Section 2.3, Eqs. (32)–(33) (`OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex:314-330`, `arXiv:2111.05640v1`) — Reduced norm $q\overline{q} = 1$ vs. Hermitian norm, and complex rotation angle $-2z$**:
   Preserving the Minkowski interval $x\overline{x}$ under $\phi(x) = q^\dagger x q$ requires
   $|q\overline{q}| = 1$ (e.g. $q\overline{q} = 1$,
   `Papers.arxiv_2111_05640.re_normSq_eq_minkowski_of_star_eq_complexConj`,
   `Papers.arxiv_2111_05640.normSq_biquatLorentzMap_of_normSq_eq_one`), rather than unit
   Hermitian norm $S(qq^\dagger) = 1$
   (`Papers.arxiv_2111_05640.exists_hermitianNormSq_eq_one_biquatLorentzMap_normSq_ne`,
   `Papers.arxiv_2111_05640.exists_normSq_eq_one_hermitianNormSq_ne_one`). Moreover,
   $\mu(x) = \overline{q} x q$ rotates $(\hat{v}, \hat{w})$ by $-2z$
   (`Papers.arxiv_2111_05640.IsRightHandedPureFrame.biquatComplexRot_vw_comb`), whereas
   $\psi(x) = q x \overline{q}$ rotates by $+2z$
   (`Papers.arxiv_2111_05640.IsRightHandedPureFrame.biquatSpatialRot_vw_comb`).

7. **Section 3, Eq. (34), line 439, Example 2, and Theorem 1 Cases 2 & 6 (`OBOJSKA-QUATERNIONIC-MAP-QUANTUM-09112021.tex:342,423,439,472-474,494`, `arXiv:2111.05640v1`) — Minor typographical and sign discrepancies**:
   - Eq. (34) (line 342) prints $\alpha\lvert 0\rangle + \lvert\beta\rangle$ for
     $\alpha\lvert 0\rangle + \beta\lvert 1\rangle$, formalized via
     `Papers.arxiv_2111_05640.qubitVec1` and
     `Papers.arxiv_2111_05640.isNormalizedState_qubitVec1_iff`.
   - Line 439 states that two common active coordinates violate `(R1)`, whereas two common active
     coordinates satisfy `(R1)` while violating `(R3)`
     (`Papers.arxiv_2111_05640.exists_embedded_two_common_coords_satisfiesR1_not_satisfiesR3`).
   - Theorem 1 Case 2 (lines 472–474) prints five-entry tuples with an extraneous trailing zero
     and $-2\beta a_2 a_2$ instead of $(-\alpha, -\beta(a_2^2 - a_4^2), 0, -2\beta a_2 a_4)$
     (`Papers.arxiv_2111_05640.realEntanglementMap_embedState1_imI_imK`).
   - Theorem 1 Case 6 (line 494) writes $+2\beta a_3 a_4$ for the fourth coordinate instead of
     $-2\beta a_3 a_4$ (`Papers.arxiv_2111_05640.realEntanglementMap_embedState3_imJ_imK`,
     counterexample `Papers.arxiv_2111_05640.imK_realEntanglementMap_embedState3_imJ_imK_ne`),
     and Example 2 (line 423) writes $-i/\sqrt{2}$ for the fourth coordinate instead of
     $+i/\sqrt{2}$ (`Papers.arxiv_2111_05640.realEntanglementMap_example2`, counterexample
     `Papers.arxiv_2111_05640.realEntanglementMap_example2_ne`); concurrence
     $C(\Lambda(q)) = 4\lvert\alpha\beta a_3 a_4\rvert$ is unaffected in both.

## Verification

Build and verify under standard Lean axioms via:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2111_05640'
```
