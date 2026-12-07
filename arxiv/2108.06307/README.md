# Skateboard Tricks and Topological Flips (`arXiv:2108.06307v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Skateboard Tricks and Topological Flips*, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All numbered theorem, proposition, lemma, and corollary statements in *Skateboard Tricks and Topological Flips* (`arXiv:2108.06307v1`) hold as stated. One minor algebraic discrepancy occurs in the concluding line of the proof of the stabilization proposition in Section 9.

### 1. Factor-of-2 Parameter Formula in the Proof of the Section 9 Stabilization Proposition

- **Source location**: `arXiv:2108.06307v1`, `topologicalflips.tex`, Section 9 (``), proof of the stabilization proposition (Proposition 4, lines 750–766).
- **Note**: In the proof, after lifting the retracted curve to $\alpha_1(t) = \cos(\theta(t)) + \sin(\theta(t))\mathbf{u}$ and linearly reparametrizing the quaternion angle to $\gamma(1, t) = a_0 t + \varphi_0$ (with $a_0 = \theta(1) - \theta(0)$ and $\varphi_0 = \theta(0)$), the final sentence (line 766) states that by Rodrigues' formula the resulting $\mathrm{SO}(3)$ curve $S_{a, \varphi}$ has parameters $a = a_0 / 2$ and $\varphi = \varphi_0 / 2$. However, Rodrigues' formula (Section 4, line 280) maps $\cos\psi + \sin\psi\,\mathbf{u} \in S^3$ to a right-handed rotation of angle $2\psi$ about $\mathbf{u}$, doubling rather than halving the angle. In an orthonormal basis $\beta_{\mathbf{u}} = (\mathbf{a}, \mathbf{b}, \mathbf{u})$ with orientation sign $\varepsilon = (\mathbf{u} \times \mathbf{a}) \cdot \mathbf{b} \in \{\pm 1\}$, the induced rotation curve is $S_{a, \varphi}$ with
  $$a = 2 \varepsilon a_0, \qquad \varphi = (2 \varepsilon \varphi_0) \bmod 2\pi \in [0, 2\pi)$$
  (where reduction modulo $2\pi$ is also required to place $\varphi$ in $[0, 2\pi)$ for arbitrary lift angle $\varphi_0 = \theta(0)$).
- **Lean witness**: `Papers.arxiv_2108_06307.prop4_proof_step_factor_two_witness` in `Papers/arxiv_2108_06307/Stabilization.lean`. Taking the standard 360 shove-it $A = S^2$ (`shoveIt360`), the adapted orthonormal basis $\beta_{-\mathbf{k}} = (\mathbf{i}, \mathbf{j}, -\mathbf{k})$ (`OrthoBasis3.wobble`), and the lifted angle parameters $a_0 = \pi$, $\varphi_0 = 0$:
  1. $\rho(\cos(a_0 t + \varphi_0) + \sin(a_0 t + \varphi_0)(-\mathbf{k})) = S^2(t)$ for all $t \in [0, 1]$;
  2. $S_{a_0 / 2, \varphi_0 / 2}(1) \neq S^2(1)$, so $S^2$ is not homotopic relative to $\{0, 1\}$ to $S_{a_0 / 2, \varphi_0 / 2}$;
  3. $S_{-2 a_0, 0} = S^2$ identically on $[0, 1]$ (matching $a = 2 \varepsilon a_0$ with $\varepsilon = -1$).
- **Amended proof**: The statement of Proposition 4 itself (`Papers.arxiv_2108_06307.stabilize_rotation_curve` in `Papers/arxiv_2108_06307/Stabilization.lean`) holds without modification and is proved using $a = 2 \varepsilon a_0$ and $\varphi = \mathrm{toIcoMod}_{2\pi}(0, 2 \varepsilon \varphi_0) \in [0, 2\pi)$.

## Source & Attribution

- **Title**: *Skateboard Tricks and Topological Flips*
- **Author(s)**: Justus Carlisle, Kyle Hammer, Robert Hingtgen, Gabriel Martins
- **Copyright**: Copyright © 2021 Justus Carlisle, Kyle Hammer, Robert Hingtgen, Gabriel Martins (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.06307 (`arXiv:2108.06307v1`); arXiv math-ph (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, lemmas, propositions, theorems, corollaries, explicit trick curves, homotopies, and stabilization constructions in `arXiv:2108.06307v1` under standard Lean axioms. All declarations are isolated inside `namespace Papers.arxiv_2108_06307` and stated on canonical shared carriers (`Matrix.specialOrthogonalGroup (Fin 3) ℝ`, `Quaternion ℝ`, `Metric.sphere (0 : Quaternion ℝ) 1`, `IsCoveringMap`, `IsDoubleCover`, `Path.Homotopic`, `Real.Angle`, and `Multiplicative (ZMod 4)`).

In addition to every numbered result, the formalization completes the verification of well-definedness and the group axioms for the multiplication $[f] \ast [g]$ on homotopy classes of topological flips (omitted in Section 7 of the paper by analogy with $\pi_1$), proves the non-normality remark for $\langle \mathcal{O} \rangle \le \mathrm{SO}(3)$, and verifies the residue classes of both representative tables from Section 2. See `## Formalization Notes` for a minor factor-of-2 discrepancy in the concluding proof sentence of the Section 9 stabilization proposition (whose statement holds verbatim).

## Module Map

| Module | Paper Section(s) | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2108_06307.lean` | All | Umbrella re-export module |
| `Papers/arxiv_2108_06307/Framework.lean` | Sections 2–3 (``, ``) | `SO3`, `flipO`, `TopologicalFlip`, `TopologicalFlip.Homotopy`, `TopologicalFlip.Homotopy.target_eq`, `TopologicalFlipClass`, coordinate rotations `rotX`/`rotY`/`rotZ`, and explicit Section 3 tricks (`ollie`, `shoveIt`, `shoveIt360`, `frontsideShoveIt`, `shoveItPow`, `kickflip`, `doubleKickflip`, `heelflip`, `varialKickflip`, `shoveIt_kickflip_noncomm`, `flip360`, `varialHeelflip`, `xRotationCurve`, `hardflip`) |
| `Papers/arxiv_2108_06307/Quaternions.lean` | Sections 4–5 (``) | `Sphere3`, `simplyConnectedSpace_sphere3`, `PureQuat`, `quatConjNonzero`, `quatRotationMatrix`, `rho : Sphere3 →* SO3`, `rodrigues_formula`, `rho_surjective`, `rho_preimage_eq_pair`, `isDoubleCover_rho`, `isCoveringMap_rho`, `existsUnique_path_lift_Icc`, `existsUnique_homotopy_lift_Icc` |
| `Papers/arxiv_2108_06307/Lifting.lean` | Sections 5–6 (``, ``) | `kSubgroup`, `QuaternionicFlip`, `QuaternionicFlipClass`, `liftEquiv`, `liftingEquiv`, explicit lifts (`sigma`, `sigma360`, `sigmaPow`, `kappa`, `doubleKappa`, `kappaInv`, `quaternionicVarialKickflip`, `upsilon`, `quaternionicHardflip`), `curveConcat`, `curveRev`, `path_homotopic_iff_concat_rev_nullhomotopic`, `ev1Equiv`, `card_quaternionicFlipClass`, `card_topologicalFlipClass` |
| `Papers/arxiv_2108_06307/GroupStructure.lean` | Sections 2, 7 (``) | `TopologicalFlip.shiftO`, `TopologicalFlip.mul`, `TopologicalFlip.inv`, `instGroupTopologicalFlipClass`, `not_normal_zpowers_flipO`, `shoveIt_mul_shoveIt_eq_shoveIt360`, `homotopyShoveIt360MulShoveItTo540`, `Lambda`, `topologicalFlipClassMulEquivZMod4`, `four_tricks_theorem`, residue evaluations for all explicit tricks, and `mkClass_kickflip_sq`/`mkClass_kickflip_eq_inv` |
| `Papers/arxiv_2108_06307/Homotopies.lean` | Section 8 (``) | `homotopyOllieToDoubleKickflip`, `kickflip_rev_eq_heelflip`, `homotopyKickflipToHeelflip`, `homotopyKickflipToShoveIt360`, `homotopyVarialKickflipToShoveIt540`, and induced homotopy theorems |
| `Papers/arxiv_2108_06307/Stabilization.lean` | Section 9 (``) | `OrthoBasis3`, `quatAxisCoord`, `perpCircleS3`, `parallelCircleS3`, `perpCircleSO3`, `parallelCircleSO3`, `retractDomainS3`, `retractScale`, `deformRetract`, `parallelCircleHomeomorphAngle`, `exists_continuous_angle_of_mem_parallelCircleS3`, `constAngVelRot`, `stabilize_rotation_curve`, and `prop4_proof_step_factor_two_witness` |
| `Papers/arxiv_2108_06307/Wobble.lean` | Section 9 (``) | `wobbleAxis`, `wobbleQuat`, `wobbleShoveIt360`, `wobbleShoveIt360_notMem_perpCircle`, `wobbleShoveIt360_one_half_mem_perpCircle`, `wobble_n_eq`, `retractScale_wobbleQuat`, `wobbleHomotopy`, `wobbleHomotopy_eq_deformRetract`, `wobbleReparamHomotopy`, `wobble_homotopic_shoveIt360` |

## Verification

Build and check under standard Lean axioms with:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2108_06307'
lake exe axioms --module 'Papers.arxiv_2108_06307'
```
