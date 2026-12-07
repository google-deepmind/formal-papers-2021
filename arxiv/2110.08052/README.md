# Dynamical IP*-sets in weak rings (`arXiv:2110.08052v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Pintu Debnath and Sayan Goswami, *Dynamical $\mathrm{IP}^{\star}$-sets in weak rings*.

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` (`arXiv:2110.08052v1`, `2021-10-14` LaTeX source). Compiling counterexamples and amended statements reside in [`Errata.lean`](Papers/arxiv_2110_08052/Errata.lean) and [`DynamicalLemmas.lean`](Papers/arxiv_2110_08052/DynamicalLemmas.lean).

### 1. Statement Discrepancy in Theorem 2.5 (`main.tex:345-350`)

- **Source statement (`main.tex:345-350`)**: The background citation of Hindman–Strauss (Theorem 16.38) states:
  > Let be $(S, +, \cdot)$ be a weak ring, let $A$ be an $\mathrm{IP}^\star$ set in $(S, +)$, and let $\langle x_n \rangle_{n=1}^\infty$ be any sequence in $S$. Then there exists a sum subsystem $\langle y_n \rangle_{n=1}^\infty$ of $\langle x_n \rangle_{n=1}^\infty$ in $S$ such that $FS(\langle x_n \rangle_{n=1}^\infty) \cup AP(\langle x_n \rangle_{n=1}^\infty) \subseteq A$.
- **Note**: Literally as printed, the inclusion uses the original sequence $\langle x_n \rangle_{n=1}^\infty$ instead of the extracted sum subsystem $\langle y_n \rangle_{n=1}^\infty$. Even on $(\mathbb{Z}, +, \cdot)$, taking the additive $\mathrm{IP}^\star$-set $A = 2\mathbb{Z}$ and the constant sequence $x_n = 1$ gives $x_1 = 1 \in FS(\langle x_n \rangle_{n=1}^\infty) \setminus A$, falsifying the literal inclusion.
- **Lean counterexample & amended theorem**:
  - `Papers.arxiv_2110_08052.erratum_theorem_2_5_counterexample` (`Errata.lean`) proves `IsWeakRing ℤ`, `IsAddIPStarSet {n : ℤ | Even n}`, and `¬ (fsSet x ∪ apSet x ⊆ {n : ℤ | Even n})` for `x := fun _ ↦ 1`.
  - `Papers.arxiv_2110_08052.theorem_2_5_repaired` (`Errata.lean`, via `Papers.arxiv_2110_08052.weakRing_ipStarSet_fs_ap` in [`SemigroupIP.lean`](Papers/arxiv_2110_08052/SemigroupIP.lean)) proves the intended statement with `fsSet y ∪ apSet y ⊆ A` for a sum subsystem `y` of `x`.

### 2. Additive-Identity Edge Case in Proof of Lemma 2.8 (`main.tex:387-393`)

- **Source proof step (`main.tex:391-392`)**: Definition 1.5(3) (`main.tex:204-206`) stipulates that if $(S, +)$ has an identity $e$, then $T_e = \mathrm{id}_X$. In proving Lemma 2.8 for a weak ring $(S, +, \cdot)$, the source fixes a measure-preserving action $\langle T_v \rangle_{v \in S}$ on $(X, \mathcal{B}, \mu)$, defines $R_u := T_{sut}$ for fixed $s, t \in S$, and concludes that $(X, \mathcal{B}, \mu, \langle R_u \rangle_{u \in S})$ is a measure-preserving system.
- **Note**: Without additive cancellation in $(S, +)$, a two-sided additive identity $e$ need not satisfy $s \cdot e \cdot t = e$, so $R_e = T_{s e t}$ need not equal $\mathrm{id}_X$ on all of $X$ (even though $s \cdot e \cdot t$ is additively idempotent).
- **Lean counterexample & repaired proof**:
  - `Papers.arxiv_2110_08052.erratum_lemma_2_8_proof_counterexample` (`Errata.lean`) constructs the two-element weak ring `Papers.arxiv_2110_08052.BoolJoin` ($a + b = a \lor b$ with additive identity `zeroJoin = ⟨false⟩`, and $a \cdot b = \langle\mathrm{true}\rangle$) acting on $(\mathrm{Bool}, \delta_{\mathrm{false}})$ via `boolJoinAction` ($T_{\mathrm{false}} = \mathrm{id}$, $T_{\mathrm{true}} \equiv \mathrm{false}$). This satisfies `IsAddMeasurePreservingAction`, while $R_u := T_{\langle\mathrm{true}\rangle \cdot u \cdot \langle\mathrm{true}\rangle}$ satisfies $R_{\mathrm{zeroJoin}} \neq \mathrm{id}$.
  - Lemma 2.8 itself remains unconditionally true: `Papers.arxiv_2110_08052.IsAddDynamicalIPStarSet.preimage_of_add_hom` (`DynamicalLemmas.lean`) repairs the proof when $(S, +)$ has an identity $e$ by retracting onto the fixed-point subspace $X' = \{x \in X \mid T_{\varphi(e)}(x) = x\}$ equipped with the pushforward measure under $x \mapsto T_{\varphi(e)}(x)$.

### Additional Formalization Notes

- **Question 1.4 (`main.tex:175-184`)**: The open question literally prints $ZFP(\langle\langle y_{i,n}\rangle_{n=1}^\infty\rangle_{i=1}^l) \cup ZFP(\langle\langle y_{i,n}\rangle_{n=1}^\infty\rangle_{i=1}^l) \subset A$ at `main.tex:182` where $ZFS(\dots) \cup ZFP(\dots) \subseteq A$ is intended (as noted at `main.tex:186-188` and in Theorem 2.10). `Papers.arxiv_2110_08052.ZigzagSumProdQuestion` (`Zigzag.lean`) formalizes the intended `zfsSet y ∪ zfpSet y ⊆ A` inclusion with independent per-sequence sum subsystems `∀ i, IsSumSubsystem (y i) (x i)`.
- **Theorem 2.10 (`main.tex:435-513`)**: The statement at `main.tex:443` writes $ZFS(\dots) \cup ZFP(\dots) \subseteq A$, whereas the surrounding exposition (`main.tex:352-355`, Definition 2.6) and the inductive proof (`main.tex:490-512`) establish the strictly stronger inclusion $ZFS(\dots) \cup ZAP(\dots) \subseteq A$. Since $ZFP \subseteq ZAP$, the stated $ZFS \cup ZFP$ conclusion is valid; `MainTheorem.lean` formalizes both `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zap` (strong form) and `Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zfp` (literal statement).
- **Bounded $ZFP$ in Definition 1.3(2) (`main.tex:165`)**: The condition $H \subseteq \{1, \dots, m\}$ is formalized with `H.Nonempty`, matching Definition 1.3(1) and Definition 2.6(4), since an empty product is undefined in a general semigroup.

## Source & Attribution

- **Title**: Dynamical $\mathrm{IP}^{\star}$-sets in weak rings
- **Authors / Creators**: Pintu Debnath, Sayan Goswami
- **Source**: [arXiv:2110.08052v1](https://arxiv.org/abs/2110.08052v1) (`v1`, `2021-10-14` LaTeX source, `main.tex`)
- **Copyright**: Copyright © 2021 Pintu Debnath and Sayan Goswami (retained under CC BY 4.0; no separate copyright line appears in `main.tex`).
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([Legal code](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Warranty Disclaimer**: Provided without warranties (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: The Lean 4 formalization (`Papers/arxiv_2110_08052/*.lean`) together with `README.md` is an AI-generated adaptation derived from the source preprint.
- **Non-Endorsement**: Neither the original authors nor arXiv endorse this formalization.

## Scope

- **Coverage**: Every formalizable definition, lemma, theorem, and concrete expansion example in Sections 1 and 2 of `main.tex` is formalized over general non-commutative semigroups, additive semigroups, and two-sided weak rings (`[AddSemigroup S] [Semigroup S] [LeftDistribClass S] [RightDistribClass S]`, avoiding any commutativity or identity assumptions on `+` or `*`).
  - Open **Question 1.4** (`Papers.arxiv_2110_08052.ZigzagSumProdQuestion`) is formalized with independent per-sequence sum subsystems `∀ i, IsSumSubsystem (y i) (x i)` and the intended `ZFS ∪ ZFP ⊆ A` inclusion (see `## Formalization Notes` for the `ZFP ∪ ZFP` print typo at `main.tex:182`).
  - **Theorem 2.10** is formalized both in the stronger `ZFS ∪ ZAP ⊆ A` form established by the paper's inductive proof (`Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zap`) and in the literal `ZFS ∪ ZFP ⊆ A` form stated in the theorem text (`Papers.arxiv_2110_08052.dynamicalIPStar_zigzag_zfs_zfp`).
  - Two source discrepancies (a literal index typo in Theorem 2.5 and an additive-identity edge case in the proof step of Lemma 2.8) are documented with compiling counterexamples and amended statements in `## Formalization Notes`.

## Module Map & Source Correspondence

| Module | Contents | Source (`main.tex`) |
|:--- |:--- |:--- |
| [`SemigroupIP.lean`](Papers/arxiv_2110_08052/SemigroupIP.lean) | Ordered non-commutative finite products/sums (`orderedProd`, `orderedSum`), `fpSet`/`fsSet`, `IsIPSet`/`IsIPStarSet`, `IsProdSubsystem`/`IsSumSubsystem`, Hindman's partition theorem (`hindman_pnat_partition`), all-products `apFinSet`/`apSet`, Bergelson–Hindman (`bergelson_hindman_sum_prod`), Hindman–Strauss weak-ring theorem (`weakRing_ipStarSet_fs_ap`) | Sec. 1 (Thms. 1.1, 1.2) & Sec. 2 (Def. 2.4, Thm. 2.5 repaired) |
| [`DynamicalIP.lean`](Papers/arxiv_2110_08052/DynamicalIP.lean) | Measure-preserving semigroup actions (`IsMeasurePreservingAction`, `IsAddMeasurePreservingAction`), dynamical IP*-recurrence (`isIPStarSet_recurrence`), `IsDynamicalIPStarSet`, parity/positivity witnesses | Sec. 1 (Def. 1.5, Thm. 1.6, Def. 1.7) |
| [`Zigzag.lean`](Papers/arxiv_2110_08052/Zigzag.lean) | Weak-ring predicates (`IsLeftWeakRing`, `IsRightWeakRing`, `IsWeakRing`), `zfpSet`/`zfpFinSet`, `zfsSet`/`zfsFinSet`, `zapSet`/`zapFinSet`, `ZigzagSumProdQuestion`, explicit small expansions (`apFinSet_three_eq`, `zapFinSet_two_two_eq`), finiteness and step-decomposition APIs | Sec. 1 (Def. 1.3, Qn. 1.4) & Sec. 2 (Def. 2.3, unnumbered $k=3$ `AP` example, Def. 2.6, Ex. 2.7) |
| [`DynamicalLemmas.lean`](Papers/arxiv_2110_08052/DynamicalLemmas.lean) | Left-quotient subset extraction (`exists_subset_leftQuotient`), finite intersection closure (`inter`, `biInter_finset`), weak-ring quotient closure via fixed-point retraction (`preimage_of_add_hom`, `leftQuotient`, `rightQuotient`, `twoSidedQuotient`), simultaneous `l`-sequence sum subsystems (`exists_sumSubsystem_forall_fsSet_subset`) | Sec. 2 (Lem. 2.1, Lem. 2.2, Lem. 2.8, Lem. 2.9) |
| [`MainTheorem.lean`](Papers/arxiv_2110_08052/MainTheorem.lean) | Main zigzag dynamical IP*-theorem in `ZFS ∪ ZAP` (`dynamicalIPStar_zigzag_zfs_zap`) and `ZFS ∪ ZFP` (`dynamicalIPStar_zigzag_zfs_zfp`) forms, plus non-commutative `Matrix (Fin 2) (Fin 2) ℤ` and non-ring `ℕ+` intended-domain witnesses | Sec. 2 (Thm. 2.10 and non-vacuity witnesses) |
| [`Errata.lean`](Papers/arxiv_2110_08052/Errata.lean) | Compiling counterexamples and amended statements for the literal Theorem 2.5 typo and the Lemma 2.8 proof-step additive-identity case | Sec. 2 (Thm. 2.5 & Lem. 2.8 proof) |
