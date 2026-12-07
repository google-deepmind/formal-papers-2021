# On Strong Arens Irregularity of Projective Tensor Product of Hilbert–Schmidt Space

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ved Prakash Gupta and Lav Kumar Singh, *"On strong Arens irregularity of
projective tensor product of Hilbert-Schmidt space"*, `arXiv:2108.13946v2` (Houston J. Mathematics
48 (2) (2022), 337–351), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

Reference: Ved Prakash Gupta and Lav Kumar Singh, *"On strong Arens irregularity of projective tensor
product of Hilbert-Schmidt space"*, `arXiv:2108.13946v2` (Houston J. Mathematics 48 (2) (2022),
337–351).

### Proof of Theorem 3.6: Unsquared Scalars and Off-Diagonal Cross-Blocks in $Q_N$

- **Location**: Section 3.3, proof of Theorem 3.6 (`main.tex`, lines 695–702).
- **Note**: In the proof of Theorem 3.6, the paper defines the diagonal operator
  $Q_N \colon \mathcal{K} \to \mathcal{K}$ by $Q_N(e_{n_t j}) = c_t e_{n_t j}$ for
  $t = 1, \dots, N$, $j \in \mathbb{N}$ (and $0$ otherwise), where
  $c_t = \overline{\psi(f_{e_{n_t n_t} \otimes e_{n_t n_t}})} / |\psi(f_{e_{n_t n_t} \otimes e_{n_t n_t}})|$
  has $|c_t| = 1$, and states that
  $$\theta\left(\sum_{t=1}^N c_t u_{n_t}\right) = Q_N^* \theta(u) Q_N.$$
  This identity fails for two distinct reasons:
  1. Because $\theta \colon \mathcal{K} \otimes^\gamma \mathcal{K} \to S_1(\mathcal{K}, \mathcal{K}^*)$
     is conjugate-linear ($\theta(c_t u_{n_t}) = \overline{c_t}\,\theta(u_{n_t})$) whereas the action
     $(Q_N^* \theta(u) Q_N)(z)(w) = \theta(u)(Q_N z)(Q_N w)$ is $\mathbb{C}$-bilinear in $Q_N$,
     applying $Q_N$ twice scales the diagonal $(n_t j, n_t l)$-block by $c_t^2$ rather than
     $\overline{c_t}$. In particular, for $N = 1$, $n_1 = 0$, $c_1 = i$, and
     $u = e_{00} \otimes e_{00}$, the left-hand side evaluates at $(e_{00}, e_{00})$ to
     $\overline{i} = -i$, while $(Q_1^* \theta(u) Q_1)(e_{00})(e_{00}) = i^2 = -1$.
  2. For $N \ge 2$, the single-operator conjugation $Q_N^* \theta(u) Q_N$ also retains nonzero
     off-diagonal $s \ne t$ cross-blocks (scaling the $(n_t j, n_s l)$-block by $c_t c_s$), whereas
     $\theta\left(\sum_{t=1}^N c_t u_{n_t}\right)$ is supported solely on the diagonal $s = t$
     blocks.
- **Resolution**: Theorem 3.6 holds unconditionally. Simply replacing $c_t$ in a single operator
  $Q_N$ by a unit-modulus square root $\alpha_t \in \mathbb{C}$ satisfying $\alpha_t^2 = \overline{c_t}$
  only fixes the diagonal $s = t$ blocks (and therefore suffices only for $N = 1$); for $N \ge 2$,
  $Q_N^* \theta(u) Q_N$ still fails to match $\theta\left(\sum_{t=1}^N c_t u_{n_t}\right)$ because
  the off-diagonal $s \ne t$ cross-blocks $\alpha_t \alpha_s u_{n_t j, n_s l}$ survive (for
  instance, at $N = 2$ with $c_1 = c_2 = 1$). Consequently, discrete Fourier pinching—averaging
  over $N$-th roots of unity $\omega_m = e^{2\pi i m / N}$ with paired diagonal operators
  $Q_{N,m}^+$ (weights $\alpha_t \omega_m^t$) and $Q_{N,m}^-$ (weights $\alpha_t \omega_m^{-t}$),
  as formalized in `norm_le_of_axis_pinch` in `Papers/arxiv_2108_13946/MainTheorem.lean`—is
  genuinely required rather than equivalent to a single-operator conjugation: the average
  $\frac{1}{N} \sum_{m=0}^{N-1} (Q_{N,m}^-)^* \theta(u) Q_{N,m}^+$ cancels all $s \ne t$
  cross-blocks while scaling each $s = t$ block by $\alpha_t^2 = \overline{c_t}$, yielding
  $\left\|\sum_{t=1}^N c_t u_{n_t}\right\|_\gamma \le \|u\|_\gamma$ and preserving the proof of
  Theorem 3.6.
- **Counterexample (Lean 4 verification)**:

```lean
import Papers.arxiv_2108_13946.MainTheorem

open InnerProductSpace
open Papers.arxiv_2108_13946

theorem unsquared_diagRowOperator_counterexample
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (e : HilbertBasis ℕ ℂ H) :
    let u := diagTensor e 0
    let c : ℕ → ℂ := fun _ ↦ Complex.I
    let Q := diagRowOperator e (fun t ↦ t) (α := c) (fun _ ↦ by simp [c]) 1
    let lhs := (theta H (Complex.I • (diagTensor e 0 * u))).toContinuousLinearMap
    let rhs := (hilbertDualTranspose Q) ∘L (theta H u).toContinuousLinearMap ∘L Q
    (lhs (matrixUnit e 0 0)).toStrongDual (matrixUnit e 0 0) ≠
      (rhs (matrixUnit e 0 0)).toStrongDual (matrixUnit e 0 0) := by
  intro u c Q lhs rhs h_eq
  have horth : ⟪matrixUnit e 0 0, matrixUnit e 0 0⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, norm_matrixUnit]
    norm_num
  have h1 : (lhs (matrixUnit e 0 0)).toStrongDual (matrixUnit e 0 0) = -Complex.I := by
    dsimp only [lhs, u]
    rw [map_smulₛₗ, TauCeti.OperatorGauge.Carrier.toContinuousLinearMap_smul,
      smul_apply, ContinuousLinearMap.HilbertDual.toStrongDual_smul,
      smul_apply, smul_eq_mul, ← matrixEntry_def,
      matrixEntry_left_mul_matrixUnit_diag, diagTensor, matrixEntry_pureTensor,
      horth, mul_one]
    simp
  have hQ0 : Q (matrixUnit e 0 0) = Complex.I • matrixUnit e 0 0 :=
    diagRowOperator_apply_matrixUnit_of_strictMono e strictMono_id (fun _ ↦ by simp [c])
      zero_lt_one 0
  have h2 : (rhs (matrixUnit e 0 0)).toStrongDual (matrixUnit e 0 0) = -1 := by
    dsimp only [rhs]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hilbertDualTranspose_apply_toStrongDual, hQ0, map_smul, map_smul,
      ContinuousLinearMap.HilbertDual.toStrongDual_smul, smul_apply,
      smul_eq_mul, smul_eq_mul, ← matrixEntry_def]
    dsimp only [u, diagTensor]
    rw [matrixEntry_pureTensor, horth, mul_one]
    calc
      Complex.I * (Complex.I * 1) = Complex.I ^ 2 := by ring
      _ = -1 := Complex.I_sq
  rw [h1, h2] at h_eq
  have him := congrArg Complex.im h_eq
  simp at him
```

### Proposition 2.1: Codomain of $R$

- **Location**: Section 2.2, Proposition 2.1 (`main.tex`, lines 249–257).
- **Note**: Proposition 2.1 introduces three Hilbert spaces $\mathcal{H}_1, \mathcal{H}_2, \mathcal{H}_3$
  and writes $R \in B(\mathcal{H}_2)$, $S \in S_p(\mathcal{H}_1, \mathcal{H}_2)$, $T \in
  B(\mathcal{H}_1)$, leaving $\mathcal{H}_3$ unused if $R$'s codomain is literally $\mathcal{H}_2$.
- **Resolution**: `schatten_norm_comp_comp_le` (`Papers/arxiv_2108_13946/UltrafilterFunctionals.lean`)
  formalizes the intended general statement with $R \in B(\mathcal{H}_2, \mathcal{H}_3)$, proving
  both $R S T \in S_p(\mathcal{H}_1, \mathcal{H}_3)$ (`gauge ... ≠ ∞`) and
  $\|R S T\|_p \le \|R\|\|S\|_p\|T\|$ (which specializes to $\mathcal{H}_3 = \mathcal{H}_2$).

## Source & Attribution

- **Title**: *On strong Arens irregularity of projective tensor product of Hilbert-Schmidt space*
- **Author(s)**: Ved Prakash Gupta, Lav Kumar Singh
- **Copyright**: Copyright © 2022 Ved Prakash Gupta, Lav Kumar Singh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.13946v2 (`arXiv:2108.13946v2`); Houston J. Mathematics 48 (2) (2022), 337-351
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All definitions, intermediate lemmas, propositions, theorems, corollaries, and remarks of
`arXiv:2108.13946v2` are formalized inside `namespace Papers.arxiv_2108_13946` over any separable
infinite-dimensional complex Hilbert space `H` equipped with an orthonormal basis
`e : HilbertBasis ℕ ℂ H` (equivalently $\mathcal{H} \cong \ell^2$), using canonical Hilbert–Schmidt,
trace-class, completed projective tensor product, and Arens bidual carriers under standard Lean
axioms:

- **Core Banach Algebras & Identifications (`Papers/arxiv_2108_13946/Defs.lean`)**:
  - `HSAlgebra H`: the Hilbert–Schmidt Banach $*$-algebra $\mathcal{K} = S_2(\mathcal{H})$ under
    operator composition and adjoint.
  - `ProjectiveHSSquare H`: the completed projective tensor square Banach algebra
    $A = \mathcal{K} \otimes^\gamma \mathcal{K}$.
  - `matrixUnit`, `matrixUnit_mul`, `matrixUnit_star`: orthonormal matrix-unit basis $\{e_{ij}\}$
    of $\mathcal{K}$ satisfying $e_{ij} e_{kl} = \delta_{j,k} e_{il}$ (Eq. (3.1)).
  - `theta`, `vartheta`, `matrixEntry`: conjugate-linear isometric isomorphism
    $\theta \colon A \to S_1(\mathcal{K}, \mathcal{K}^*)$ (Lemma 3.1), linear isometric
    isomorphism $\vartheta \colon B(\mathcal{K}, \mathcal{K}^*) \to A^*$ (Remark 3.2(2)), and
    four-index matrix coordinates $u_{ij,kl}$ (Remark 3.2(1)).
  - `matrixEntry_left_mul_matrixUnit`, `matrixEntry_right_mul_matrixUnit`: exact matrix-entry
    formulas for $(e_{mn} \otimes e_{mn}) \cdot u$ (Lemma 3.3) and $u \cdot (e_{mn} \otimes e_{mn})$
    (Remark 3.10).
- **Schatten & Ultrafilter Functionals (`Papers/arxiv_2108_13946/UltrafilterFunctionals.lean`)**:
  - `schatten_norm_comp_comp_le`, `schatten_gauge_eq_tsum_singularValue`: two-sided Schatten ideal
    membership ($R S T \in S_p(H_1, H_3)$) and bound $\|R S T\|_p \le \|R\| \|S\|_p \|T\|$
    (Proposition 2.1) and singular-value norm formula (Remark 2.2).
  - `nonprincipal_ultrafilter_le_cofinite`, `ultrafilter_tendsto_unique`,
    `ultrafilter_exists_unique_tendsto_of_compact`: filter and compact Hausdorff ultrafilter limit
    lemmas (Lemma 2.3).
  - `phiU`, `phiU_notMem_range_inclusion`, `limDualRightAction`, `phiU_arensMulRev_apply`,
    `tendsto_eval_phiU_arensMul`, `limDualLeftAction`, `arensMul_phiU_apply`,
    `tendsto_eval_arensMulRev_phiU`: construction of $\phi_{\mathcal{U}} \in A^{**} \setminus J(A)$
    for any non-principal ultrafilter $\mathcal{U}$ on $\mathbb{N}$, weak*-limits of
    $f_{e_{nn} \otimes e_{nn}}$ and ${}_{e_{nn} \otimes e_{nn}} f$, and Equation (3.2)
    (Proposition 3.4 and Remark 3.10).
- **Non-Arens Regularity (`Papers/arxiv_2108_13946/NonArensRegular.lean`)**:
  - `not_isArensRegular_projectiveHSSquare`: self-contained double-limit proof of Singh's theorem
    (2021) showing $\neg\,\mathrm{IsArensRegular}\;\mathbb{C}\;A$.
- **Annihilators, Topological Centers & Main Theorem (`Papers/arxiv_2108_13946/MainTheorem.lean`)**:
  - `rightAnnihilator_phiU_arensRightBidual` (Theorem 3.5):
    $\mathcal{A}^r_{(A^{**}, \diamond)}(\{\phi_{\mathcal{U}}\}) = A^{**}$.
  - `rightAnnihilator_phiU_arensLeftBidual` (Theorem 3.6):
    $\mathcal{A}^r_{(A^{**}, \Box)}(\{\phi_{\mathcal{U}}\}) = A^{**}$.
  - `not_isAnnihilatorBanachAlgebra_arensLeftBidual`,
    `not_isAnnihilatorBanachAlgebra_arensRightBidual` (Corollary 3.7 and Remark 3.8): neither
    $(A^{**}, \Box)$ nor $(A^{**}, \diamond)$ is an annihilator Banach algebra.
  - `add_phiU_mem_leftTopologicalCenter`, `add_phiU_mem_rightTopologicalCenter`,
    `not_isArensRegular_and_not_isStronglyArensIrregular_projectiveHSSquare` (Theorem 3.9 and
    Remark 3.10): $J(A) + \{\phi_{\mathcal{U}}\} \subseteq Z_t^{(l)}(A^{**}) \cap Z_t^{(r)}(A^{**})$,
    so $A$ is neither Arens regular nor left, right, or two-sided strongly Arens irregular.
- **Predual of $B(\mathcal{H})$ & Direct-Sum Construction (`Papers/arxiv_2108_13946/PredualTraceClass.lean`)**:
  - `DualHSAlgebra`, `hsEquivDualHS`, `PredualTraceClassAlgebra`,
    `projectiveHSSquareEquivPredualTraceClass`,
    `not_isArensRegular_and_not_isStronglyArensIrregular_predualTraceClass` (subsubsection
    "The predual of B(ℓ²)" and Remark 3.11(1)):
    Banach algebra structure on $S_1(\mathcal{H})$ induced via
    $\mathcal{H}^* \otimes^\gamma \mathcal{H} \cong \mathcal{K}^* \otimes^\gamma \mathcal{K} \cong A$,
    proving it is neither Arens regular nor strongly Arens irregular.
  - `ZeroRightDirectSum`, `ZeroRightDirectSum.not_isArensRegular_of_not_isArensRegular_left`,
    `ZeroRightDirectSum.not_isStronglyArensIrregular_of_not_reflexive_right` (Remark 3.11(2)):
    $\ell^1$-direct sum $E_1 \oplus_1 E_2$ with multiplication $(a, y) \cdot (b, z) = (a \cdot b, 0)$.
- **Concrete Tensor-Diagonal Instantiation (`Papers/arxiv_2108_13946/TensorDiagonalRemark.lean`)**:
  - `tensorDiagonalProj`, `tensorDiagonalIncl`, `TensorDiagonalComplement`,
    `TensorDiagonalMulAlgebra`, `tensorDiagonalEquiv`,
    `not_isArensRegular_and_not_isStronglyArensIrregular_tensorDiagonalMulAlgebra`,
    `not_isArensRegular_and_not_isStronglyArensIrregular_l2TensorDiagonal`,
    `tensorDiagonalMulAlgebraEquivTraceClass` (Remark 3.11(2)):
    concrete decomposition $\mathcal{H} \otimes^\gamma \mathcal{H} = \ell^1(\mathbb{N}) \oplus Y$
    (including $\ell^2(\mathbb{N}) \otimes^\gamma \ell^2(\mathbb{N}) \cong S_1(\ell^2)$) with
    commutative product $(a + y) \bullet (b + z) = a \star b$, proving it is neither Arens
    regular nor strongly Arens irregular.

## Reusable Library Extensions

- `PaperLib/Analysis/BanachAlgebra/ArensRegularity.lean`: left and right dual/bidual Arens
  module actions, left and right topological centers $Z_t^{(l)}(A^{**})$ and $Z_t^{(r)}(A^{**})$,
  Arens regularity and strong Arens irregularity predicates, filter limit formulas for $\Box$ and
  $\diamond$, bidual Banach algebras `ArensLeftBidual` and `ArensRightBidual`, annihilator ideals,
  Rickart annihilator Banach algebras, and invariance under multiplicative continuous linear
  equivalences.
- `PaperLib/Analysis/BanachAlgebra/ProjectiveTensorAlgebra.lean`: cross-norm equality over
  `RCLike` fields, isometric dual identification $(E \to_L F^*) \simeq_{\mathrm{li}} (E \otimes^\gamma F)^*$,
  Banach algebra structure on completed projective tensor products of normed algebras, and
  functorial multiplicative equivalences.
- `PaperLib/Analysis/OperatorIdeal/HilbertSchmidtAlgebra.lean`: Hilbert space and Banach
  $*$-algebra structures on Hilbert–Schmidt operators, orthonormal matrix-unit bases, metric
  approximation property for Hilbert spaces, and isometric identifications
  $H_1^* \otimes^\gamma H_2 \simeq_{\mathrm{li}} S_1(H_1, H_2)$ and
  $H_1 \otimes^\gamma H_2 \simeq_{\mathrm{li}}^\star S_1(H_1, H_2^*)$.
