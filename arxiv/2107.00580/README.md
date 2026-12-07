# Mission Impossible: Securing Master Keys (`arXiv:2107.00580v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, cryptographic schemes, and claims
in Hannes Salin and Dennis Fokin, *"Mission Impossible: Securing Master Keys"* (`arXiv:2107.00580v1`),
proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2107_00580`.

## Source & Attribution

- **Title**: *Mission Impossible: Securing Master Keys*
- **Author(s)**: Hannes Salin, Dennis Fokin
- **Copyright**: Copyright © 2021 Hannes Salin, Dennis Fokin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.00580 (`arXiv:2107.00580v1`, version `v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

`arXiv:2107.00580v1` is an expository overview of threshold secret sharing, secure multi-party
computation, homomorphic encryption, commercial key-management products, and high-level
architectural guidelines; it contains no numbered theorem environments (`main.tex` has zero invoked
`\newtheorem` blocks). This formalization captures all formalizable mathematical definitions,
constructions, and claims appearing in the manuscript:

- **Section 3 (`main.tex:355-360`)**: Three-party `(2, 3)`-threshold replicated additive secret
  sharing over `ℤ_p` (`p` prime, generalized to any finite `AddCommGroup`).
- **Section 3.1 (`main.tex:362-380`)**: `(k, n)`-threshold secret sharing, robust `(k, 2k - 1)`
  key recovery under `≤ k - 1` destroyed shares, polynomial interpolation uniqueness, and Shamir's
  scheme over `ℤ_p` evaluated at `1, ..., n`.
- **Section 4 (`main.tex:385-401`)**: `n`-party SMPC correctness and privacy, realized by the
  trusted third party `𝒯` protocol and instantiated on Yao's two-party millionaires' problem.
- **Section 4.1 (`main.tex:403-412`)**: Homomorphic encryption (`E(m₁ ⊙_ℳ m₂) = E(m₁) ⊙_𝒞 E(m₂)`),
  encrypted computation followed by decryption, cryptographic FHE (correctness on arbitrary Boolean
  circuits, polynomial-width compactness, uniform polynomial-time efficiency, and `INDCPA` semantic
  security) with fixed-key bootstrapping and deterministic-encryption separation, plus concrete
  multiplicative witnesses on `ℤ_7` and the composite RSA semiprime `ℤ_33`.
- **Section 6.2 (`main.tex:479`)**: Threshold secret sharing of an HSM access key `k_n` across
  `n - 1` segmented subnetworks.

Sections 1–2 (HSM and vault background), Section 3.2 (prose overview of Feldman VSS), Section 5
(commercial products and software libraries: Docker secrets, Vault12, HashiCorp Vault, Java/Python/C++
toolkits), Sections 6.1 and 6.3 (operational keystore/database advice and qualitative prose
threat-surface ordering), and Sections 7–8 (conclusion and future work) are non-mathematical prose
surveys and engineering guidelines outside formalization scope.

## Modules & Source Correspondence

| Source location (`main.tex`) | Lean module | Main declarations (`Papers.arxiv_2107_00580.*`) | Upstream carriers used |
| :--- | :--- | :--- | :--- |
| §3 (`L355-360`): 3-party replicated additive sharing over `ℤ_p` | `ThreePartyAdditive.lean` | `threePartyAdditiveScheme`, `threePartyAdditiveModPScheme`, `threePartyAdditive_sum_eq`, `threePartyAdditiveScheme_correct`, `threePartyAdditiveScheme_viewDist_singleton_eq_uniform`, `threePartyAdditiveScheme_perfectlyPrivate`, `threePartyAdditiveAccessScheme_access_eq`, `threePartyAdditiveModP_witness_seven` | `ZMod`, `Cslib.Crypto.Protocols.SecretSharing.Scheme`, `AccessScheme` |
| §3.1 (`L362-370`): `(k, n)`-threshold schemes & `(k, 2k - 1)` robustness | `ShamirThreshold.lean` | `IsThresholdScheme`, `IsThresholdScheme.reconstruct_of_card_ge`, `IsThresholdScheme.viewDist_eq_of_card_lt`, `IsThresholdScheme.posteriorSecretDist_eq_prior_of_card_lt`, `robust_half_destroyed`, `IsThresholdScheme.reconstruct_surviving_of_destroyed_le`, `IsThresholdScheme.surviving_not_authorized_of_destroyed_ge` | `Cslib.Crypto.Protocols.SecretSharing.{Scheme, Defs}` |
| §3.1 (`L372`): polynomial interpolation uniqueness | `ShamirThreshold.lean` | `existsUnique_polynomial_degree_lt_of_eval`, `not_exists_exact_degree_pred_on_collinear` | `Mathlib.LinearAlgebra.Lagrange` |
| §3.1 (`L374-380`) & §6.2 (`L479`): Shamir sharing over `ℤ_p` at `1, ..., n` & `(n - 1)`-subnet access key | `ShamirThreshold.lean` | `shamirEvalParams`, `shamirPoly`, `shamirPrimeScheme`, `shamirPrimeScheme_isThreshold`, `shamirPrimeScheme_interpolate_eq_poly`, `shamirPrimeScheme_reconstruct_eq_eval_zero`, `shamirPrimeScheme_perfectlyPrivate`, `shamirPrimeScheme_viewDist_eq_uniform`, `shamirRobustPrimeScheme_faultTolerant`, `subnetAccessKeyScheme_threshold_security`, `shamirRobustPrime_witness_eleven` | `Cslib.Crypto.Protocols.SecretSharing.Shamir`, `CslibFrontier` `Shamir.Linear` |
| §4 (`L386-401`): SMPC correctness, privacy, trusted third party `𝒯`, Yao's millionaires | `SmpcAndHomomorphic.lean` | `ttpOracleSpec`, `ttpSchedule`, `ttpWorld`, `ttpProtocol`, `ttpSimulator`, `ttpProtocol_correct`, `ttpProtocol_perfectSemiHonestPrivate`, `millionaires_ttp_secure` | `CslibFrontier.Crypto.Protocols.MPC.Basic` |
| §4.1 (`L403-412`): homomorphic encryption & FHE | `SmpcAndHomomorphic.lean` | `IsHomomorphicEncryption`, `IsHomomorphicEncryption.toMulHom`, `IsHomomorphicEncryption.toAddHom`, `IsHomomorphicEncryption.decrypt_opC`, `IsHomomorphicEncryption.decrypt_finset_prod`, `IsFunctionallyFullyHomomorphic`, `IsFullyHomomorphic`, `IsFullyHomomorphic.decrypt_evaluate_any_circuit`, `fixedKey_isFullyHomomorphic`, `bitFlipHomomorphicScheme_isFullyHomomorphic`, `bitFlipHomomorphicScheme_functional_and_compact`, `bitFlipHomomorphicScheme_not_indCPA`, `bitFlipHomomorphicScheme_not_isFullyHomomorphic`, `rsaModSeven_homomorphic_witness`, `rsaModThirtyThree_homomorphic_witness` | `MulHom`, `AddHom`, `Cslib.Crypto.Homomorphic.Scheme`, `FixedKey.Bootstrapping`, `Encryption.INDCPA` |

## Formalization Notes

1. **Polynomial interpolation degree convention (`main.tex:372, 374`, `arXiv:2107.00580v1`)**:
   Section 3.1 states that through `k` points with distinct abscissas there is a unique polynomial
   "of degree `k - 1`", and describes Shamir's sharing polynomial `q(x) = a₀ + a₁ x + ... +
   a_{k-1} x^{k-1}` as a "`k - 1` degree polynomial". When the leading coefficient vanishes (for
   example, `k = 2` with collinear points `(0, 0)` and `(1, 0)`), no polynomial of exact degree
   `k - 1` passes through the points (`Papers.arxiv_2107_00580.not_exists_exact_degree_pred_on_collinear`).
   The formalization states the standard mathematical bound `q.degree < k` (degree at most `k - 1`
   for `k ≥ 1`) in `Papers.arxiv_2107_00580.existsUnique_polynomial_degree_lt_of_eval` and
   `Papers.arxiv_2107_00580.shamirPoly_degree_lt`.
2. **Prime field size and integer floor division (`main.tex:370, 377`, `arXiv:2107.00580v1`)**:
   Evaluating Shamir shares at `1, 2, ..., n ∈ ℤ_p` requires `1 ≤ k ≤ n < p` so that the
   evaluation points are distinct and nonzero modulo `p`; these explicit parameter constraints are
   recorded in `Papers.arxiv_2107_00580.shamirEvalParams`. In the `(k, 2k - 1)` fault-tolerance
   remark (`main.tex:370`), the expression `n / 2 = k - 1` is formalized as natural-number floor
   division `(2 * k - 1) / 2 = k - 1` for `1 ≤ k` (`Papers.arxiv_2107_00580.robust_half_destroyed`).
3. **Cryptographic FHE vs. functional-only circuit evaluation (`main.tex:412`, `arXiv:2107.00580v1`)**:
   Although Section 4.1 informally describes FHE in one sentence as allowing arbitrary computations
   on ciphertexts (`Papers.arxiv_2107_00580.IsFunctionallyFullyHomomorphic`), cryptographic FHE
   additionally requires ciphertext compactness, polynomial-time algorithms, and semantic security.
   `Papers.arxiv_2107_00580.IsFullyHomomorphic` captures all of these (`E.Correct`, `∀ n C,
   E.permitted n C`, `FixedWidth` with `PolynomiallyBounded` secret and ciphertext widths, uniform
   PPT/polynomial-time algorithms, and `Cslib.Crypto.Encryption.INDCPA`).
   `Papers.arxiv_2107_00580.fixedKey_isFullyHomomorphic` instantiates `IsFullyHomomorphic` via
   Gentry's fixed-key bootstrapping under explicit base-scheme `INDCPA` and `CircularSecure`
   hypotheses, while `Papers.arxiv_2107_00580.bitFlipHomomorphicScheme_isFullyHomomorphic` (on the
   functional-only predicate `IsFunctionallyFullyHomomorphic`),
   `Papers.arxiv_2107_00580.bitFlipHomomorphicScheme_not_indCPA`, and
   `Papers.arxiv_2107_00580.bitFlipHomomorphicScheme_not_isFullyHomomorphic` show that functional
   arbitrary-circuit correctness and constant ciphertext width alone do not yield FHE.
4. **Multiplicative homomorphic witnesses (`main.tex:409`, `arXiv:2107.00580v1`)**:
   `Papers.arxiv_2107_00580.rsaModSeven_homomorphic_witness` gives a small nontrivial multiplicative
   witness on prime modulus `ℤ_7` (`E(m) = m⁵`), and
   `Papers.arxiv_2107_00580.rsaModThirtyThree_homomorphic_witness` gives an RSA witness on the
   composite semiprime modulus `33 = 3 · 11` (`E(m) = m³`, `D(c) = c⁷`).
