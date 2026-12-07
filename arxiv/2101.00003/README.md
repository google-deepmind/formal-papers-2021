# Lean 4 Formalization of `arXiv:2101.00003`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Edward Hermann Haeusler, *Yet another argument in favour of NP=CoNP*
(`arXiv:2101.00003v1`, `Dez14-MainNPcoNP.tex`) in Lean 4 (`v4.36.0`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Yet another argument in favour of NP=CoNP*
- **Author(s)**: Edward Hermann Haeusler
- **Copyright**: Copyright © 2020 Edward Hermann Haeusler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.00003 (`arXiv:2101.00003v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope Summary

This paper argues for $\mathbf{NP} = \mathbf{CoNP}$ (Section 4, `Dez14-MainNPcoNP.tex:451-453`) by
formulating $\mathbf{NP} \neq \mathbf{CoNP}$ in terms of minimal proof-size functions over
propositional proof systems (`For:First`, `For:NPneqCoNP`, `Prop:NPneqCoNP`) and connecting them
to sets of super-polynomially sized natural deduction proof-trees in purely implicational minimal
logic $\mathbf{M}_{\supset}$ (`def:unlimited`, `def:FuncaoF`, `def:Superpoly`,
`prop:EquivSuperSuper`).

This formalization establishes all sound definitions, upstream complexity-theoretic results
(`Fact:InvFinito`, `Fact:CoNPsubNP`, `Obs:WLOG`, `Lemma:HardCertificates`, and the true
Cook–Reckhow characterization of `NP = coNP` for `TAUTOLOGY`), and proves public disproof
theorems under standard Lean axioms for the key claims in Section 3 whose literal statements do
not hold. Strictly dependent downstream claims (`Prop:NPneqCoNP` and the main Theorem 1,
$\mathbf{NP} = \mathbf{CoNP}$) are omitted rather than proved conditionally.

## Formalization Notes

1. **Proposition 2 (`prop:EquivSuperSuper`, `Dez14-MainNPcoNP.tex:437-440`, `arXiv:2101.00003v1`) and
   Definition 3 (`def:Superpoly`, `Dez14-MainNPcoNP.tex:430-433`)**:
   In `Dez14-MainNPcoNP.tex:431`, Definition 3 defines a set $\mathcal{S}$ of natural deduction
   proof-trees to be super-polynomially sized by the membership equivalence
   $\Pi \in \mathcal{S} \iff (\forall p > 0,\; \exists n_0,\; \forall n > n_0,\; |c(\Pi)| = n \land |\Pi| > n^p)$.
   For any fixed proof-tree $\Pi$, $|c(\Pi)|$ is a single natural number and cannot equal both
   $n_0 + 1$ and $n_0 + 2$, so the right-hand side is identically false and only $\mathcal{S} = \emptyset$
   satisfies the literal definition (`isSuperpolyNDSetLiteral_iff_empty`). Because every unlimited
   set (Definition 1, `Dez14-MainNPcoNP.tex:414-416`) is nonempty, no unlimited set satisfies
   literal Definition 3, whereas our closed, normal, linearly height-bounded balanced binary-tree
   family `exponentialPsiSet` has $F_{\mathcal{S}}(m) \ge 2^m$ for all $m \ge 21$
   (`Papers.arxiv_2101_00003.refute_prop_equivSuperSuper_literal`,
   `Papers.arxiv_2101_00003.refute_prop_equivSuperSuper_literal_notPolyBounded`).

   Even when Definition 3 is given the charitable quantifier reordering
   `IsSuperpolyNDSet` ($\forall p > 0,\; \exists n_0,\; \forall n > n_0,\; \forall \Pi \in \mathcal{S},\; |c(\Pi)| = n \implies |\Pi| > n^p$),
   Proposition 2 still does not hold for arbitrary unlimited sets
   (`Papers.arxiv_2101_00003.refute_prop_equivSuperSuper_charitable`):
   the Church-numeral proofs `{churchTree j | j : ℕ}` of the single fixed formula
   $(p_0 \supset p_0) \supset (p_0 \supset p_0)$ form an unlimited set of closed, normal
   $\mathbf{M}_{\supset}$ derivations satisfying `IsSuperpolyNDSet` vacuously, yet every fiber
   above size $13$ is empty so $F_{\mathcal{S}}(m) = 0$ for all $m > 13$. Furthermore, under
   non-polynomial boundedness (`IsNotPolyBounded`), even requiring every fiber `ndFiber S m`
   ($m \ge 21$) to be nonempty still permits counterexamples
   (`Papers.arxiv_2101_00003.refute_prop_equivSuperSuper_notPolyBounded`). Standing-hypothesis
   non-vacuity is witnessed by
   `Papers.arxiv_2101_00003.exists_unlimited_closed_normal_linearHeight`, and the sharp
   equivalence holds precisely when charitable Definition 3, eventual fiber nonemptiness, and
   eventual super-polynomiality are assumed together
   (`Papers.arxiv_2101_00003.prop_equivSuperSuper_repaired`).

2. **Formulation 1 (`For:First`, `Dez14-MainNPcoNP.tex:384-386`, `arXiv:2101.00003v1`) and Formulation 2
   (`For:NPneqCoNP`, `Dez14-MainNPcoNP.tex:395-396`, `arXiv:2101.00003v1`)**:
   By the Cook–Reckhow theorem (Krajíček, Theorem 4.1.2; formalized as
   `NP_eq_coNP_iff_exists_polynomiallyBounded_TAUTOLOGY`), $\mathbf{NP} \neq \mathbf{CoNP}$ is
   equivalent to saying that in every propositional proof system $\mathcal{P}$ and for every
   polynomial $p$, *infinitely many* tautologies lack a proof of size $\le p(|\alpha|)$
   (`NP_neq_coNP_iff_forall_infinite_hard_TAUTOLOGY`, using Fact 1). Formulations 1 and 2
   instead invert the quantifiers: Formulation 1 requires that for every proof system, *all but
   finitely many* proofs are super-polynomial in their conclusion size, and Formulation 2 takes
   the *minimum* proof size $F_{\mathcal{P}}(n) = \min\{|\pi| : |\mathrm{conc}(\pi)| = n\}$ over
   all tautologies of length $n$ (rather than the worst-case maximum over tautologies of length
   $n$ of the shortest proof).

   Augmenting any sound and complete polynomial-time proof system for `TAUTOLOGY` with linear-size
   proofs of the easy tautology families $\top \lor x_{2^j}$ (every odd length $\ge 35$) and
   $(\neg\bot) \lor x_{2^j}$ (every even length $\ge 54$) yields a valid Cook–Reckhow proof
   system `easyTautProofSystem` whose minimal proof-size function satisfies
   $F_{\mathcal{P}}(n) \le n + C$ for all $n \in \mathbb{N}$ (and analogously
   `easyUnsatProofSystem` satisfies $F_{\mathcal{P}}(n) \le n + 1$ for all $n \in \mathbb{N}$
   on `UNSAT` using `List.replicate n []`). Thus the right-hand sides of Formulations 1 and 2 are
   unconditionally disproved under both `IsEventuallySuperpoly` and `IsNotPolyBounded` by
   `Papers.arxiv_2101_00003.not_formulation1_rhs_TAUTOLOGY`,
   `Papers.arxiv_2101_00003.not_formulation1_rhs_UNSAT`,
   `Papers.arxiv_2101_00003.not_formulation2_rhs_eventually_TAUTOLOGY`,
   `Papers.arxiv_2101_00003.not_formulation2_rhs_notPolyBounded_TAUTOLOGY`, and
   `Papers.arxiv_2101_00003.not_formulation2_rhs_notPolyBounded_UNSAT` (with non-vacuity
   witness `Papers.arxiv_2101_00003.proofSystem_TAUTOLOGY_nonvacuous`), and the literal
   equivalences of Formulations 1 and 2 are each logically equivalent to $\mathbf{NP} = \mathbf{CoNP}$
   (`Papers.arxiv_2101_00003.formulation1_iff_NP_eq_coNP`,
   `Papers.arxiv_2101_00003.formulation2_iff_NP_eq_coNP`).

3. **Lemma 1 (`Lemma:HardCertificates`, `Dez14-MainNPcoNP.tex:354-361`)**:
   In `Dez14-MainNPcoNP.tex:355`, Lemma 1 opens with "Let $L \in \mathbf{NP}$ ... Moreover, the
   best algorithm $\mathcal{O}$ to verify the validity of the certificates is not polynomially
   upper-bounded". Because membership $L \in \mathbf{NP}$ already guarantees the existence of
   some polynomial-time verifier, our formalization follows the proof's actual construction
   (`Dez14-MainNPcoNP.tex:358-361`) for an arbitrary deterministic multi-tape Turing machine
   `tm` checking polynomial-sized certificates for $L$ outside a finite exceptional set $F$,
   using `Turing.MultiTapeTM.Universal.universal` to check unary-clocked execution traces in
   polynomial time (`lemma_hardCertificates_positive`, `lemma_hardCertificates_negative`). We
   explicitly separate the transfer of non-polynomial boundedness (which follows from "not
   polynomially upper-bounded") from the transfer of eventual super-polynomiality (which holds
   when the runtime of `tm` is itself eventually super-polynomial).

4. **Downstream results omitted (`Prop:NPneqCoNP` and Section 4 Theorem 1)**:
   Proposition 1 (`Prop:NPneqCoNP`, `Dez14-MainNPcoNP.tex:401-408`) is stated as a
   consequence of Formulation 2 (`Dez14-MainNPcoNP.tex:399`) without giving the explicit formula
   construction $\beta_G$ in this paper; the main Theorem 1 ($\mathbf{NP} = \mathbf{CoNP}$,
   `Dez14-MainNPcoNP.tex:451-453`) combines Formulation 2, Proposition 1, and Proposition 2 with
   compression/redundancy claims from two cited unrefereed preprints (cited in the source as
   `SuperPoly` and `HaeuslerHugeSmall`, `arXiv:2012.07833`). Both downstream claims are omitted.

## Modules and Results

| Source label (`Dez14-MainNPcoNP.tex`) | Module | Lean declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| Complexity classes & `NonHamCycle` (L322–337, L398) | `FiniteInvariance.lean` | `Cslib.Complexity.{P,NP,coNP,PSPACE}`, `NonHamCycle`, `nonHamCycle_coNPComplete` | Formalized |
| Fact 1 (`Fact:InvFinito`, L348–349) | `FiniteInvariance.lean` | `mem_iff_of_finite_symmDiff`, `fact_invFinito_{P,NP,coNP,PSPACE}` | Formalized |
| Observation 1 (`Obs:WLOG`, L351–352) | `HardCertificates.lean` | `lemma_hardCertificates_{positive,negative}` | Formalized (as consequence of Lemma 1) |
| Lemma 1 (`Lemma:HardCertificates`, L354–361) | `HardCertificates.lean` | `traceVerifier`, `computableInPolyTime_traceVerifier`, `lemma_hardCertificates_{positive,negative,nonvacuous}` | Formalized (quantifier clarification in Notes) |
| Fact 2 (`Fact:CoNPsubNP`, L363–377) | `FiniteInvariance.lean` | `fact_coNP_subset_NP`, `fact_coNP_subset_NP_all` | Formalized |
| Formulation 1 (`For:First`, L384–386) | `ProofSystemFormulations.lean` | `Formulation1RHS`, `not_formulation1_rhs_{TAUTOLOGY,UNSAT}`, `formulation1_iff_NP_eq_coNP`, `NP_neq_coNP_iff_forall_infinite_hard_TAUTOLOGY` | RHS refuted; literal equivalence shown `↔ (NP = coNP)` |
| Formulation 2 (`For:NPneqCoNP`, L395–396) | `ProofSystemFormulations.lean` | `minProofSize`, `Formulation2RHS_{eventually,notPolyBounded}`, `not_formulation2_rhs_*`, `formulation2_iff_NP_eq_coNP` | RHS refuted; literal equivalence shown `↔ (NP = coNP)` |
| Proposition 1 (`Prop:NPneqCoNP`, L401–408) | — | — | Omitted (depends on refuted `For:NPneqCoNP`) |
| Definitions 1–3 (`def:unlimited`, `def:FuncaoF`, `def:Superpoly`, L414–433) | `MinimalND.lean` | `MImpFormula`, `MImpND`, `MImpProofTree`, `IsUnlimitedNDSet`, `ndFiber`, `minNDProofSize`, `IsSuperpolyNDSetLiteral`, `IsSuperpolyNDSet` | Formalized |
| Proposition 2 (`prop:EquivSuperSuper`, L437–440) | `MinimalND.lean` | `refute_prop_equivSuperSuper_{literal,literal_notPolyBounded,charitable,notPolyBounded}`, `prop_equivSuperSuper_repaired` | Refuted (with sharp repair) |
| Theorem 1 ($\mathbf{NP} = \mathbf{CoNP}$, L451–453) | — | — | Omitted (depends on refuted `For:NPneqCoNP`, `Prop:NPneqCoNP`, `prop:EquivSuperSuper`) |
