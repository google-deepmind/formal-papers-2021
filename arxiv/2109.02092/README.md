# Long Colimits of Topological Groups IV: Spaces with Socks

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Rafael Dahmen and Gábor Lukács, *"Long colimits of topological groups IV:
Spaces with socks"* (`arXiv:2109.02092v1`).

## Formalization Notes

All references below are to `socks.tex` (`arXiv:2109.02092v1`,
2021-09-05).

### 1. Empty Index Set in Proposition 2.4(a) (`socks.tex:437`)

- **Source statement**: For a family $\{X_j\}_{j \in J}$ of topological spaces and
  $X \coloneqq \coprod_{j \in J} X_j$, $kw(X) = \sup_{j \in J} kw(X_j)$.
- **Formalization note**: Following the paper's weight convention (`socks.tex:333-334`), finite
  compact subsets (including $\emptyset$) carry infinite-normalized compact weight $\aleph_0$
  (`TopologicalSpace.engelkingWeight`), so any topological space satisfies
  $\aleph_0 \le kw(X)$ (`TopologicalSpace.aleph0_le_compactWeight`). When $J = \emptyset$,
  $X = \coprod_{j \in \emptyset} X_j$ is the empty space, so $kw(X) = \aleph_0$, whereas the
  empty supremum over $j \in \emptyset$ equals $0$.
- **Resolution & Lean counterexample**:
  - `basic_prop_sock_coprod_a` states the equality under `[Nonempty J]`.
  - `basic_prop_sock_coprod_a_unconditional` gives the unconditional identity
    `compactWeight (Σ j, X j) = max Cardinal.aleph0 (⨆ j, Cardinal.lift (compactWeight (X j)))`.
  - `basic_prop_sock_coprod_a_counterexample_empty` exhibits the `J = Empty` counterexample
    (`compactWeight (Σ j : Empty, PUnit) ≠ ⨆ _ : Empty, ...`).

### 2. Empty Index Set in Proposition 2.8(a) (`socks.tex:632`)

- **Source statement**: For a family $\{X_j\}_{j \in J}$ of non-empty topological spaces and
  $X \coloneqq \prod_{j \in J} X_j$, $\sup_{j \in J} kw(X_j) \le kw(X) \le |J| \sup_{j \in J} kw(X_j)$.
- **Formalization note**: When $J = \emptyset$, the non-emptiness assumption on the factors $X_j$ is
  vacuously satisfied, and the empty product $X = \prod_{j \in \emptyset} X_j$ is a one-point
  space with compact weight $kw(X) = \aleph_0$, while $|\emptyset| \sup_{j \in \emptyset} kw(X_j) = 0 \cdot 0 = 0 < \aleph_0$.
- **Resolution & Lean counterexample**:
  - `basic_prop_sock_prod_a` states both bounds under `[Nonempty J]`.
  - `basic_prop_sock_prod_a_counterexample_empty` disproves the upper bound for `J = Empty`.

### 3. Weight Normalization on Finite Compacta in Lemma 3.1 (`socks.tex:334, 848-850`)

- **Source statement**: If $C$ and $K$ are compact spaces, then $t(\mathscr{C}(C, K)) \le w(K)$,
  under the convention declared at `socks.tex:333-334` that $w(K) = \aleph_0$ for finite spaces
  (citing Engelking 1.7.12).
- **Formalization note**: Without the $\max(\aleph_0, -)$ normalization (`engelkingWeight`), taking
  $C = K = \emptyset$ gives $\mathscr{C}(\emptyset, \emptyset)$ a singleton space with
  tightness $1$ while raw topological weight is $w(\emptyset) = 0 < 1$. Formalized directly with
  `TopologicalSpace.engelkingWeight K` (`max Cardinal.aleph0 (topologicalWeight K)`), matching the
  intended convention at `socks.tex:334`.

## Source & Attribution

- **Title**: *Long colimits of topological groups IV: Spaces with socks*
- **Author(s)**: Rafael Dahmen, Gábor Lukács
- **Copyright**: Copyright © 2021 Rafael Dahmen, Gábor Lukács (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.02092 (`arXiv:2109.02092v1`); arXiv math.GN (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All 16 formalizable items in `socks.tex` (1 definition, 2 lemmas,
5 propositions, 4 corollaries, and 4 theorems/re-statements) are formalized and proved in Lean 4
strictly inside `namespace Papers.arxiv_2109_02092` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

Formalization notes:
- **Standing Tychonoff assumption** (`socks.tex:285`): results relying on Stone–Čech
  compactification (Theorem B, Theorem A) or Hausdorff/regular separation in quotients,
  products, and compact-weight monotonicity carry the corresponding `T35Space`, `T2Space`, or
  `RegularSpace` typeclass hypothesis.
- **Unused local-compactness hypothesis**: Theorem 2.10 and Theorem B state local
  compactness in the source text (`socks.tex:339, 713, 878`), which is unnecessary in the proofs
  and is omitted as a strict generalization.
- **Empty-index boundary cases**: Proposition 2.4(a) and Proposition 2.8(a)
  omit `Nonempty J` in the source statement; see `## Formalization Notes` for the `J = Empty` boundary
  counterexamples and unconditional `max ℵ₀` formulation.

## Modules

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2109_02092/Defs.lean` | `KappaSock`, `HasKappaSock`, `HasSock`, order/compactness properties, `(S4)` compact-open subspace embedding equivalence |
| `Papers/arxiv_2109_02092/OrderAndExamples.lean` | `basic_prop_totallyOrdered`, `basic_cor_delta`, `basic_cor_omega_one`, `compactWeight_omega_one`, `basic_cor_longRay`, `basic_lemma_evconst`, `basic_thm_evalpha` |
| `Papers/arxiv_2109_02092/Constructions.lean` | `basic_prop_sock_coprod_a`, `basic_prop_sock_coprod_b`, `KappaSock.sigma`, `KappaSock.sum`, `basic_prop_kw`, `quotientSock`, `basic_prop_sock_quotient`, `basic_prop_sock_prod_a`, `basic_prop_sock_prod_b`, `KappaSock.pi`, `KappaSock.prod`, `HasSock.piFin` |
| `Papers/arxiv_2109_02092/SockMain.lean` | `socks_lemma_tightness`, `tightness_withCompactSupportStoneCech_of_kappaSock`, `main_thm_sock_of_kappaSock`, `main_thm_sock` |
| `Papers/arxiv_2109_02092/MainTheorems.lean` | `longLineSock`, `basic_cor_longLine`, `basic_cor_long_hasSock`, `basic_cor_long_compactWeight`, `basic_cor_long`, `main_thm_product_tight`, `main_thm_product`, `witness_intended_domain_nonvacuous` |

## Source-to-Lean Correspondence

| Source Item (`socks.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Definition 1.1 (`socks.tex:289-326`) | `KappaSock`, `HasKappaSock`, `HasSock`, `KappaSock.mono`, `KappaSock.isKappaLong_compacts`, `HasSock.exists_isCompact_superset_countable`, `HasSock.isPseudocompact` |
| Proposition 2.1 (`socks.tex:364-396`) | `kappaSockOfLinearOrder`, `basic_prop_totallyOrdered` |
| Corollary 2.2 (`socks.tex:400-404`) | `kappaSockOfOrdinal`, `basic_cor_delta`, `basic_cor_omega_one`, `compactWeight_omega_one` |
| Corollary 2.3 (`socks.tex:411-423`) | `closedLongRaySock`, `basic_cor_longRay` |
| Proposition 2.4 (`socks.tex:427-493`) | `basic_prop_sock_coprod_a`, `basic_prop_sock_coprod_a_unconditional`, `KappaSock.sigma`, `basic_prop_sock_coprod_b` |
| Proposition 2.5 (`socks.tex:501-510`) | `basic_prop_kw`, `basic_prop_kw'` |
| Proposition 2.6 (`socks.tex:512-593`) | `quotientSock`, `quotientSock_comp_quot`, `basic_prop_sock_quotient` |
| Corollary 2.7 (`socks.tex:600-618`) | `longLineSock`, `longLineSock_comp_quot`, `basic_cor_longLine` |
| Proposition 2.8 (`socks.tex:621-687`) | `basic_prop_sock_prod_a`, `KappaSock.pi`, `basic_prop_sock_prod_b`, `KappaSock.prod`, `HasSock.prod`, `HasSock.piFin` |
| Corollary 2.9 (`socks.tex:692-701`) | `basic_cor_long_hasSock`, `basic_cor_long_compactWeight`, `basic_cor_long` |
| Theorem 2.10 (`socks.tex:713-818`) | `basic_thm_evalpha` |
| Lemma 2.11 (`socks.tex:722-787`) | `basic_lemma_evconst` |
| Lemma 3.1 (`socks.tex:848-870`) | `socks_lemma_tightness`, `socks_lemma_tightness'` |
| Theorem B (`socks.tex:339-343, 878-1009`) | `tightness_withCompactSupportStoneCech_of_kappaSock`, `main_thm_sock_of_kappaSock`, `main_thm_sock` |
| Theorem A (`socks.tex:267-273`) | `main_thm_product_tight`, `main_thm_product` |
