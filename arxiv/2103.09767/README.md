# On the Bundle of Clifford Algebras over the Space of Quadratic Forms (`arXiv:2103.09767v4`)

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Arkadiusz Jadczyk**, *"On the bundle of Clifford algebras over the space of quadratic forms"*, `arXiv:2103.09767v4` (*Advances in Applied Clifford Algebras*, vol. 33, pp. 15–33, 2023).

## Formalization Notes

The notes below record statement discrepancies encountered while formalizing Arkadiusz Jadczyk, *On the bundle of Clifford algebras over the space of quadratic forms* (`arXiv:2103.09767v4`, `main.tex`).

### 1. Inner right-hand operator subscript in Equation (60) (Section 3.2.1, `main.tex` lines 703–705)

- **Compiled source statement (`arXiv:2103.09767v4`, `main.tex` lines 703–705)**:
  In Section 3.2.1, Equation (60) is printed as
  $$\bar{\Lambda}_F\left(\bar{\Lambda}_G(u)(v)\right)(w) = \bar{\Lambda}_{F+G}(u)\left(\bar{\Lambda}_G(v)(w)\right)$$
  for all $F, G \in \mathrm{Bil}(V)$, $Q \in \mathrm{Quad}(V)$, $u \in \mathrm{Cl}(Q + Q_{F+G})$, $v \in \mathrm{Cl}(Q + Q_F)$, and $w \in \pi_Q(\mathrm{T}(\mathrm{Rad}_R(G)))$.
- **Note**:
  The inner operator on the right-hand side carries subscript $G$ ($\bar{\Lambda}_G(v)(w)$) rather than $F$ ($\bar{\Lambda}_F(v)(w)$).
  1. When $Q_F \neq Q_G$, $\bar{\Lambda}_G : \mathrm{Cl}(Q + Q_G) \to \mathrm{End}(\mathrm{Cl}(Q))$ does not have $v \in \mathrm{Cl}(Q + Q_F)$ in its domain.
  2. Even when $F$ and $G$ are alternating bilinear forms on a finite-dimensional real vector space $V = \mathbb{R}^3$ equipped with the Euclidean quadratic form $Q(x) = x_0^2 + x_1^2 + x_2^2$—so that $Q + Q_F = Q + Q_G = Q + Q_{F+G} = Q$ and every term is well-typed on $\mathrm{Cl}(Q)$ under all standing assumptions of the paper—the printed equality with inner subscript $G$ does not hold. Taking $F(x, y) = x_0 y_1 - x_1 y_0$, $G(x, y) = x_1 y_2 - x_2 y_1$, and $u = 1$:
     - For $v = e_0 e_1$ and $w = 1 \in \pi_Q(\mathrm{T}(\mathrm{Rad}_R(G)))$, the left-hand side evaluates to $\bar{\lambda}_F(e_0 e_1) = 1 + e_0 e_1$, whereas the printed right-hand side evaluates to $\bar{\lambda}_G(e_0 e_1) = e_0 e_1$ (`Papers.arxiv_2103_09767.CliffordAlgebra.chevalleyHom_printed_eq_bLFG_counterexample` in `Papers/arxiv_2103_09767/ChevalleyHom.lean`).
     - For $v = e_1$ and the non-scalar radical element $w = e_0 \in \pi_Q(\mathrm{T}(\mathrm{Rad}_R(G)))$ (since $G(\cdot, e_0) = 0$), the left-hand side evaluates to $e_1 e_0 - 1$, whereas the printed right-hand side evaluates to $e_1 e_0$ (`Papers.arxiv_2103_09767.CliffordAlgebra.chevalleyHom_printed_eq_bLFG_counterexample_iota` in `Papers/arxiv_2103_09767/ChevalleyHom.lean`).
- **Formalized statement**:
  Replacing the inner right-hand operator $\bar{\Lambda}_G(v)(w)$ with $\bar{\Lambda}_F(v)(w)$—matching the upstream tensor-algebra Lemma 1.6 (Equation (15), `main.tex` lines 254–258: $\Lambda_F(\Lambda_G(u)(v))(w) = \Lambda_{F+G}(u)(\Lambda_F(v)(w))$) as well as the author's own specialization in Section 3.2.2 (`main.tex` line 740, where substituting $F \mapsto A$, $G \mapsto F$, $w = 1$ produces $\bar{\lambda}_A(\bar{\Lambda}_F(u)(v)) = \bar{\Lambda}_{A+F}(u)(\bar{\lambda}_A(v))$)—yields the identity
  $$\bar{\Lambda}_F\left(\bar{\Lambda}_G(u)(v)\right)(w) = \bar{\Lambda}_{F+G}(u)\left(\bar{\Lambda}_F(v)(w)\right)$$
  for all $u \in \mathrm{Cl}(Q + Q_{F+G})$, $v \in \mathrm{Cl}(Q + Q_F)$, and $w \in \pi_Q(\mathrm{T}(\mathrm{Rad}_R(G)))$, proved in full generality as `Papers.arxiv_2103_09767.CliffordAlgebra.chevalleyHom_apply_chevalleyHom_of_mem_rightRadical` in `Papers/arxiv_2103_09767/ChevalleyHom.lean`.

## Source & Attribution

- **Title**: *On the bundle of Clifford algebras over the space of quadratic forms*
- **Author(s)**: Arkadiusz Jadczyk
- **Copyright**: Copyright © 2021 Arkadiusz Jadczyk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.09767 (`arXiv:2103.09767v4`); DOI: https://doi.org/10.1007/s00006-022-01251-x; *Advances in Applied Clifford Algebras*, vol. 33, pp. 15–33, 2023.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2103_09767.lean` and `Papers/arxiv_2103_09767/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2103.09767v4`. Mathematical statements and proofs have been translated and formalized in Lean 4. No endorsement by or affiliation with the original author or copyright holders is implied.

## Scope

Every compiled mathematical definition, construction, lemma, proposition, corollary, commutative diagram, bundle diagram (Figure 1), and algebraic remark in `arXiv:2103.09767v4` (Sections 1–3, together with Equations (1)–(2) and the signature-`(2, 2)` representation reducibility result from the Introduction) is formalized inside `namespace Papers.arxiv_2103_09767` and verified **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no external `megatheorem` axioms and no unproved conjecture hypotheses. Introductory motivational remarks on curved-spacetime Ivanenko–Landau–Kähler field equations and teleparallel gravity (Section 1, lines 133–142) are narrative physical motivation without mathematical theorem statements in the source paper.

Most algebraic constructions are developed over arbitrary commutative rings `R` and `R`-modules `M` (in arbitrary characteristic, including characteristic `2`), accompanied by specializations to vector spaces over arbitrary fields `K`, fields with `ringChar K ≠ 2`, and characteristic-zero fields where the source paper states field-specific hypotheses.

## Module Map

All declarations reside in `namespace Papers.arxiv_2103_09767` and are exported through `Papers/arxiv_2103_09767.lean`:

| Module | Paper sections | Main mathematical content |
|:--- |:--- |:--- |
| `Papers/arxiv_2103_09767/TensorBourbaki.lean` | Sec. 1.1–1.3 (through Lemma 1.10) | `ℤ/2ℤ`-parity grading `TensorAlgebra.evenOdd`, grade involution and word reversal, left multiplication `lmulGen`, unique `ℤ/2ℤ`-antiderivations `contractLeft` and `contractBilin`, Bourbaki's algebra lift `bourbakiLift` (`Λ_F`), right-radical cocycle identity (Lemma 1.6, Eq. (15)), and Bourbaki's linear equivalence `bourbakiEquiv` (`λ_F`). |
| `Papers/arxiv_2103_09767/BourbakiDividedPowers.lean` | Sec. 1.3 (Proposition 1.13) – Sec. 1.3.2 | Pairing-permutation expansion of `λ_F(x₁ ⊗ ⋯ ⊗ x_p)`, divided-power sequence `pairAnnihilate` (`a_k^F`) with `a_k^F ∘ a_l^F = C(k + l, k) • a_{k+l}^F`, characteristic-zero exponential `locallyNilpotentExp (a_1^F) = λ_F`, and Pfaffian / Gram determinant identity `det(F(x_i, x_j)) = ω²` for alternating `F`. |
| `Papers/arxiv_2103_09767/QuadraticClifford.lean` | Sec. 2.1–2.2 | Polar bilinear forms, characteristic-`2` alternating polar properties, well-ordered basis construction of `F` with `Q(x) = F(x, x)` in arbitrary characteristic, transitive shift action `shiftQuad` of `BilinForm` on `QuadraticForm` with stabilizer `IsAlt`, `(ZMod 2)²` non-symmetric counterexample, quotient isomorphism `T(M) / relIdeal Q ≃ₐ Cl(M, Q)`, properness `1 ∉ relIdeal Q`, graded universal property, and `ℤ/2ℤ`-grading. |
| `Papers/arxiv_2103_09767/CliffordDescent.lean` | Sec. 3.1–3.2 | Stability of `relIdeal Q` under `i_f`, quotient antiderivations `ī_f`, dual-functional proof of generator injectivity `ι_injective_of_field`, exterior contraction lift `⋀ M →ₐ End(Cl(Q))`, ideal transport `λ_F(I(Q')) = I(Q)`, Bourbaki's equivalence `bourbakiEquiv` (`λ̄_F : Cl(Q') ≃ₗ Cl(Q)`), `k`-pairing expansion, cocycle law `λ̄_{F+G} = λ̄_F ∘ λ̄_G`, and preservation of ordered products when `F(x_i, x_j) = 0` for `i < j`. |
| `Papers/arxiv_2103_09767/ChevalleyHom.lean` | Sec. 3.2.1 | Generalized Chevalley `ℤ/2ℤ`-graded algebra homomorphism `chevalleyHom` (`Λ̄_F : Cl(Q') →ₐ End(Cl(Q))`), quotient intertwining with `Λ_F`, right-radical cocycle identity (Eq. (60)), evaluation at `1` (`Λ̄_F(u)(1) = λ̄_F(u)`), injectivity, and Euclidean `ℝ³` counterexamples for the printed inner subscript in Eq. (60). |
| `Papers/arxiv_2103_09767/ExteriorRepresentation.lean` | Sec. 3.2.2 & Intro | Faithful exterior representations `exteriorRep` / `exteriorRepOfEq` (`ρ_F`), equivalence `ρ_{F'}(a) = λ̄_A ∘ ρ_F(a) ∘ λ̄_A⁻¹` when `Q_{F'} = Q_F`, invariant-subspace transport, and explicit reducibility of an `8`-dimensional twisted exterior representation of `Cl(2, 2)` on `Fin 4 → ℝ`. |
| `Papers/arxiv_2103_09767/BundleDeformation.lean` | Sec. 3.3 (Fig. 1) & Intro Eqs. (1)–(2) | Total space `CliffordBundle R M`, lifted action `liftMap` / `liftEquiv` (`λ̃`), vertical gauge automorphisms by alternating forms, canonical symmetric-shift parallelization in characteristic `≠ 2`, ordered-basis parallelization (and basis dependence in characteristic `2`), and deformed Clifford algebra `DeformedClifford h ≃ₐ Cl(Q')`. |
| `Papers/arxiv_2103_09767/AlternatingAction.lean` | Sec. 3.3.1 | Canonical duality `⋀²(M*) ≃ₗ Alt(M)` with `⟨f ∧ g, x ∧ y⟩ = g(x)f(y) - f(x)g(y)`, interior-product action `exteriorDualContract` and `exteriorTwoContract` (`ī_{A^*}`), commutator `⁅ī_{A^*}, ē_x⁆ = ī_x^A`, central triviality of even exterior unit conjugation and `+1` vs. `-1` degree mismatch (Note 3.8), and characteristic-zero exponential gauge identity `exp(ī_{A^*}) = λ̄_A`. |
| `Papers/arxiv_2103_09767/SymbolMap.lean` | Sec. 3.4 (part 1) | Symbol map `symbolMap` (`σ_Q`) and quantization map `quantizationMap` (`q_Q = σ_Q⁻¹`) over commutative rings with `Invertible (2 : R)` and fields with `ringChar K ≠ 2`, equivalence with `CliffordAlgebra.equivExterior`, and preservation of pairwise orthogonal products (Corollary 3.10, Eq. (77)). |
| `Papers/arxiv_2103_09767/QuantizationMap.lean` | Sec. 3.4 (part 2) | Factorial antisymmetrization formula `n! • q_Q(y₁ ∧ ⋯ ∧ yₙ) = ∑ σ, sign(σ) • y_{σ(1)} ⋯ y_{σ(n)}` (Proposition 3.11, Eq. (78)) in all characteristics `≠ 2`, together with Minkowski `ℝ^{1,3}` and `ZMod 3` benchmarks. |

## Source Statement Notes

See `## Formalization Notes` for the typographical inner-subscript discrepancy in Equation (60) (`main.tex` line 704), its counterexamples on Euclidean `ℝ³`, and the repaired right-radical cocycle identity `chevalleyHom_apply_chevalleyHom_of_mem_rightRadical`.
