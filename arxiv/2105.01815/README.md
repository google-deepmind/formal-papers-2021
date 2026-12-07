# Vulnerability of Blockchain Technologies to Quantum Attacks (`arXiv:2105.01815`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Vulnerability of Blockchain Technologies to Quantum Attacks*
- **Author(s)**: Joseph J. Kearney, Carlos A. Perez-Delgado
- **Copyright**: Copyright © 2021 Joseph J. Kearney, Carlos A. Perez-Delgado (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2105.01815v1 (`arXiv:2105.01815v1`); DOI: https://doi.org/10.1016/j.array.2021.100065
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

The source paper (`arXiv:2105.01815`, `main.tex`, 324 lines) is a
comparative cryptographic vulnerability analysis of five deployed blockchain families (Bitcoin,
Ethereum, Litecoin, Monero/Beam/Grin, and ZCash) against subgroup-finding (Shor) and amplitude-amplification
(Grover) quantum attacks. It contains no formal `\begin{theorem}` environments; instead, its
quantitative and cryptographic arguments are presented in prose and inline equations across
Sections 2, 5, and 6.

This package formalizes all well-posed mathematical equations, cryptographic primitives, security
reductions, quantum-search bounds, and asymptotic complexity comparisons stated in `main.tex` on
canonical `Mathlib` and `CslibFrontier` carriers (`Cslib.Crypto.PrimeOrderGroupFamily`,
`Cslib.Crypto.PrimeOrderGroupFamily.pedersenCommit`, `Cslib.Crypto.RSADesc`,
`Cslib.Quantum.grover`, `Cslib.Complexity.NP`), strictly under standard Lean axioms. Qualitative
risk ratings (Tables 1–2) and empirical technology timelines (e.g., 2028/2035 hardware forecasts)
are non-mathematical commentary outside the scope of formal proof.

## Module Structure

| Module | Source sections (`main.tex`) | Formalized content |
| :--- | :--- | :--- |
| `Papers.arxiv_2105_01815.PowQuantumAttack` | §§2.1, 5.1–5.3, 6 (`L88, 151, 164, 188, 204, 308–310`) | PoW difficulty $D = H_r B / 2^{32}$, quantum hash rate $h_q = 0.04 s \sqrt{D}$, exact 51% clock threshold $25 \cdot 2^{16}\sqrt{H_r/B}$, Ethereum & Litecoin bounds, multi-solution Grover search (`grover_multiSolution_success`), `NP`-verifier witness search (`np_pow_grover_witness_search`), and BBBV quadratic lower bound (`pow_quantum_quadratic_lower_bound`). |
| `Papers.arxiv_2105_01815.SignatureAttacks` | §§2.1–2.2, 5.1–5.5 (`L61, 84–86, 162, 168–174, 186, 190, 202, 220, 247–255, 287`) | ECDSA signing & verification, Ethereum public-key recovery & uniqueness, universal ECDSA forgery and single-transaction Ethereum account takeover under a discrete-log oracle, nonce-reuse recovery, EdDSA signing/verification/forgery, Monero `main.tex:220` formula analysis, and RSA factoring key recovery on `Cslib.Crypto.RSADesc`. |
| `Papers.arxiv_2105_01815.PrivacyAndTrustedSetup` | §§5.4–5.5 (`L216, 226, 232, 238, 257, 289, 306`) | Confidential-transaction Pedersen homomorphic balance, discrete-log break of Pedersen binding and arbitrary inflation forgery, classical binding-to-DL recall, unconditional perfect hiding note, and additive/multiplicative $m$-party ZCash trusted-setup ceremony 1-of-$m$ security vs. quantum DL bypass. |
| `Papers.arxiv_2105_01815.EquihashAndComplexity` | §§2.1, 5.1–5.5 (`L84, 88, 168, 190, 206, 230, 245, 285`) | Equihash $k$-XOR problem on `Fin n → ZMod 2`, $k = 1$ collision equivalence, pigeonhole existence theorem for $N \ge (2^n + 1) \cdot 2^{k-1}$, Grassi et al. vs. Wagner complexity dominance (`IsLittleO`) and exponent ratio vs. Grover, and Shor/Grover `IsLittleO` separations. |
| `Papers.arxiv_2105_01815.Witnesses` | Cross-cutting | Unconditional non-degenerate intended-domain witnesses on the order-11 Schnorr group `(23, 11, 2)` (`Cslib.Crypto.schnorrGroups`), `rsaDesc143` (`p = 11, q = 13, e = 7, d = 103`), multi-solution Grover (`N = 8, t = 2`), Equihash (`n = 2, k = 2`), and concrete counterexample for `main.tex:220`. |

## Upstream Declarations Reused

- `CslibFrontier.Computability.QueryComplexity.Quantum.Grover`: `Cslib.Quantum.grover`, `uniform`, `searchAngle`, `groverAngle`, `run_grover_of_weight`, `grover_success`
- `CslibFrontier.Computability.QueryComplexity.Quantum.Search`: `Cslib.Quantum.run`, `regProb`, `marked`, `card_sub_two_le`
- `CslibFrontier.Computability.Complexity.Classes.NP`: `Cslib.Complexity.NP`, `IsVerifier`, `mem_NP`
- `CslibFrontier.Crypto.Computational.DiscreteLog`: `Cslib.Crypto.PrimeOrderGroupFamily`, `smul_generator_injective`, `smul_generator_surjective`, `uniform_smul_generator_add`
- `CslibFrontier.Crypto.Computational.DiscreteLog.SchnorrGroup`: `Cslib.Crypto.schnorrGroups`, `SchnorrGroup.Desc`
- `CslibFrontier.Crypto.Computational.PedersenCommitment`: `PrimeOrderGroupFamily.pedersenCommit`, `pedersenCommit_add`, `pedersenCommit_sub`, `pedersenCommit_smul_generator`, `pedersenCommit_smul_generator_eq_iff`, `advantage_pedersenHidingForKey_eq_zero`, `succProbability_pedersenBindingGame_le_discreteLogGame`
- `CslibFrontier.Crypto.Computational.RSATrapdoor`: `Cslib.Crypto.RSADesc`, `rsaEval`, `rsaInvert`, `rsaInvert_rsaEval`

## Formalization Notes

1. **Monero EdDSA parenthesization (`main.tex:220`, `arXiv:2105.01815`)**: Section 5.4 writes the
   second EdDSA signature component literally as $s = (r + \mathbb{H}(R, K, m)) \cdot k$ (omitting
   the modular reduction and placing `r` inside the multiplication by the private key `k`), whereas
   Section 5.5 (`main.tex:255`) writes the standard ZCash EdDSA formula
   $S = (r + H(R, A, M) \cdot a) \bmod \mathcal{L}$. In `Papers.arxiv_2105_01815.monero_eddsa_literal_verify_iff`,
   we show that under $R = rG$ and $K = kG$ the literal parenthesization satisfies the EdDSA
   verification equation $sG = R + cK$ if and only if $r = 0$ or $k = 1 \pmod q$, and exhibit a
   concrete counterexample in the order-11 Schnorr group (`counterexample_monero_literal_eddsa`).
   Standard EdDSA signing and verification are formalized in `eddsaSign` and `EddsaVerify` following
   `main.tex:255`.

2. **Pedersen commitment hiding vs. binding under discrete-logarithm attacks (`main.tex:232`, `arXiv:2105.01815`)**:
   Section 5.4 observes that Bulletproofs/Pedersen commitments rely on no party knowing $xG = H$
   or $yH = G$, and writes that breaking this assumption reveals the committed values inside past
   commitments. Mathematically, knowing $xG = H$ breaks **computational binding** — enabling
   arbitrary opening equivocation (`pedersen_dlog_forges_opening`) and undetectable coin inflation
   (`pedersen_dlog_forges_inflation_balance`) — whereas Pedersen commitments are **perfectly
   (information-theoretically) hiding** at every key $H \neq 0$: every candidate value `m` admits a
   unique matching blinding factor `r` for any commitment `C`
   (`pedersen_commit_every_message_compatible`), and even a computationally unbounded adversary
   has hiding advantage `0` (`pedersen_perfect_hiding_against_unbounded_adversary`). In deployed
   Monero transactions, historical amounts are instead exposed by breaking the separate ECDH
   amount-encryption mask via Shor's algorithm.

3. **Ethereum PoW threshold rounding (`main.tex:188`, `arXiv:2105.01815`)**: Evaluating
   $D = (18 \times 10^{13} \times 16) / 2^{32}$ gives $D = 670{,}552.2537\ldots$ (matching
   $\lfloor D \rfloor = 670{,}552$), and solving $0.04 \cdot s \sqrt{D} = 18 \times 10^{13}$ yields
   $s^* \approx 5.495\text{ THz}$ (proved in `ethereum_difficulty_and_clock_bounds` to lie in
   $(5.49, 5.50)\text{ THz}$), which `main.tex:188` summarizes qualitatively as "about 5THz". For
   Litecoin (`main.tex:204`), the same formula yields $D = 11{,}175{,}870.895\ldots$ and
   $s^* \approx 2.393\text{ THz} \in (2.39, 2.40)\text{ THz}$ (`litecoin_difficulty_and_clock_bounds`),
   matching "2.4 Thz".

4. **Equihash vs. Wagner/Grassi parameter convention (`main.tex:245, 285`, `arXiv:2105.01815`)**:
   In `main.tex:245`, the Equihash generalized birthday problem uses $k$ for the $\log_2$ of the
   XOR summand count, requiring $2^k$ distinct indices with zero XOR sum (`IsEquihashSolution`).
   In `main.tex:285`, when comparing Wagner's classical algorithm against Grassi et al.'s quantum
   algorithm for the $k$-XOR problem, $k$ shifts to denote the summand count itself (so
   $\lfloor \log_2 k \rfloor$ plays the role of the Equihash parameter in
   `wagnerExponent` $n / (1 + \lfloor \log_2 k \rfloor)$ and `grassiExponent`
   $n / (2 + \lfloor \log_2 k \rfloor)$). Both conventions are preserved verbatim in
   `Papers.arxiv_2105_01815.EquihashAndComplexity`.
