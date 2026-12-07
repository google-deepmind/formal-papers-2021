# Formalization of *How UAVs' Highly Dynamic 3D Movement Improves Network Security?*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, analytical claims, Lemma 3.1,
and key-management models in `arXiv:2105.02608`, proved entirely under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *How UAVs' Highly Dynamic 3D Movement Improves Network Security?*
- **Author(s)**: Mohammed Gharib, Fatemeh Afghah
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2105.02608 (`arXiv:2105.02608v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes every formal mathematical definition, lemma, and analytical statement in
`main.tex` (`arXiv:2105.02608`):

- **Section 3.1 (`main.tex:148-157`)**: Elliptic curve cryptography (ECC) domain parameters
  `(p, a, b, G, n, h)` over `𝔽_p`, private/public key-pair generation `y = x • G` for
  `x ∈ [1, n - 1]`, key-connectivity graphs, key-paths, and intermediate decryption-encryption
  (DE) steps.
- **Section 3.2 (`main.tex:159-180`)**: 2D and 3D communication-ball volumes, 2D and 3D
  communication density parameters, uniform-placement expected node-count identities, and
  Lemma 3.1 (`lem::nodeDistribution`) including compiling counterexamples to its literal finite-`n`
  and variance statements alongside sharp asymptotic Central Limit Theorem repairs.
- **Section 3.3 & Section 4.3 (`main.tex:184-190, 274-277, 298`)**: All three limited-capacity
  key storage and eviction strategies (Strategy 1: evict closest-expiration key; Strategy 2:
  replace only expired keys; Strategy 3: hybrid `k = k₁ + k₂` split) and the analytical routing
  inequality showing that the overall routed physical path length is always at least the key-path
  length.

Section 4 (`main.tex:191-306`, Figures 1–9) otherwise reports empirical `ns-3` network simulator
experiments (RWP and Gauss–Markov mobility traces), which do not state formal mathematical
theorems and are outside the scope of deductive formalization; the analytical path-length
inequality argued in Section 4.3 (`main.tex:298`) is formally proved.

## Modules

| Module | Source section (`main.tex`) | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2105_02608` | Umbrella | Re-exports all five modules below |
| `Papers.arxiv_2105_02608.ECCKeyGen` | §3.1 (`L148-154`) | Short Weierstrass ECC parameters `(p, a, b, G, n, h)`, cofactor divisibility, key-generation bijection, `𝔽_5` witness |
| `Papers.arxiv_2105_02608.KeyPaths` | §3.1, §4.3 (`L139, L155-157, L240, L298`) | Euclidean physical & key-connectivity graphs, DE steps, routed path-length bounds, 4-node 3D witness |
| `Papers.arxiv_2105_02608.CommunicationDensity` | §3.2 (`L159-162`) | 2D/3D ball volumes, `commDensity2D`/`commDensity3D`, uniform expectation identities, `(3/4)πr³` note |
| `Papers.arxiv_2105_02608.NodeDistribution` | §3.2 Lemma 3.1 (`L173-180`) | Exact finite-`n` moments, finite-`n` normality & `σ² = σ_δ²` disproofs, 3D density & projection CLT repairs, concrete 3D witness |
| `Papers.arxiv_2105_02608.KeyStorage` | §3.3, §4.3 (`L184-190, L274-277`) | Strategies 1, 2, and hybrid 3; capacity, expiration, freshness optimality, retention, specialization, `k = 10` witness |

## Main Results

- **ECC key generation (`ECCKeyGen.lean`)**:
  - `Papers.arxiv_2105_02608.ECCSystemParams.order_dvd_card`, `cofactor_eq_div`, `cofactor_pos`
  - `Papers.arxiv_2105_02608.ECCSystemParams.publicKey_ne_zero`, `publicKey_injOn`,
    `publicKey_bijOn_zmultiples`
  - `Papers.arxiv_2105_02608.eccSystemParams_witness_mod5` (concrete `y² = x³ + x + 1` over `𝔽_5`, `|E(𝔽_5)| = 9`, `G = (0, 1)`, `n = 9`, `h = 1`)
- **Key-paths & physical routing (`KeyPaths.lean`)**:
  - `Papers.arxiv_2105_02608.length_le_expandKeyWalk_length`, `length_le_routedMinEdist`,
    `length_le_routedMinLength` (overall path length `≥` key-path length, `main.tex:298`)
  - `Papers.arxiv_2105_02608.routedMinLength_eq_length_iff`, `dist_le_routedMinLength`
  - `Papers.arxiv_2105_02608.connected_of_le`, `keyDist_le_of_le`
  - `Papers.arxiv_2105_02608.keyPaths_witness_3d`
- **Communication density (`CommunicationDensity.lean`)**:
  - `Papers.arxiv_2105_02608.volume_commBall2D`, `volume_commBall3D`,
    `volume_commBall3D_ne_three_fourths`
  - `Papers.arxiv_2105_02608.integral_nodeCountInRegion_uniform_2D`,
    `integral_nodeCountInRegion_uniform_3D`
  - `Papers.arxiv_2105_02608.communicationDensity_witness_table1`
- **Lemma 3.1 analysis (`NodeDistribution.lean`)**:
  - `Papers.arxiv_2105_02608.integral_sampleMean`, `variance_sampleMean`,
    `variance_sampleMean_ne_single`
  - `Papers.arxiv_2105_02608.not_hasLaw_gaussianReal_nodeCountInRegion`,
    `not_hasLaw_gaussianReal_spatialRegionDensity`,
    `not_hasLaw_gaussianReal_sampleMean_of_ae_le`
  - `Papers.arxiv_2105_02608.lem_nodeDistribution_density_clt`,
    `lem_nodeDistribution_proj_clt`, `lem_nodeDistribution_coord_clt`
  - `Papers.arxiv_2105_02608.counterexample_and_witness_lem_nodeDistribution`
- **Key storage strategies (`KeyStorage.lean`)**:
  - `Papers.arxiv_2105_02608.strategy1Update_card_le`, `strategy1Update_noExpired`,
    `strategy1_eviction_maximizes_totalExpiry`,
    `strategy1_eviction_strictly_increases_totalExpiry`
  - `Papers.arxiv_2105_02608.strategy2Update_card_le`, `strategy2Update_retains_unexpired`
  - `Papers.arxiv_2105_02608.strategy3Update_totalCard_le`,
    `strategy3Update_retains_static_unexpired`,
    `strategy3Update_eq_strategy1_of_k2_zero`,
    `strategy3Update_eq_strategy2_of_k1_zero`
  - `Papers.arxiv_2105_02608.keyStorage_witness_k10`

## Formalization Notes

Three mathematical discrepancies in `main.tex` (`arXiv:2105.02608`)
were clarified and documented with compiling counterexamples and sharp repairs under standard Lean
axioms:

1. **3D communication sphere volume (`main.tex:161`, `arXiv:2105.02608`)**:
   The text states that a UAV with communication range `r` has a communication sphere of volume
   `(3 / 4) π r³`. The true Euclidean volume of a 3D ball of radius `r ≥ 0` is `(4 / 3) π r³`,
   which equals `(16 / 9) * ((3 / 4) π r³)` and strictly differs from `(3 / 4) π r³` for every
   `r > 0` (proved in `Papers.arxiv_2105_02608.volume_commBall3D`,
   `volume_commBall3D_ratio_three_fourths`, and `volume_commBall3D_ne_three_fourths`). The
   formalized 3D communication density `commDensity3D` uses the corrected ball volume
   `(4 / 3) π r³` and is shown in `integral_nodeCountInRegion_uniform_3D` to equal the expected
   number of uniformly placed nodes in a communication ball.

2. **Asymptotic vs. finite-`n` normality in Lemma 3.1 (`lem::nodeDistribution`, `main.tex:173-176`, `arXiv:2105.02608`)**:
   Taken literally at a finite number of nodes `n`, Lemma 3.1 asserts that for independent
   identically distributed node movement, the snapshot node density follows an exact Normal
   distribution `N(μ, σ²)`. However, for any finite `n ≥ 1`, any bounded non-degenerate i.i.d.
   random variable (such as node positions in a bounded deployment box) has bounded sample mean
   with positive variance, and any local region node count or density with `0 < P(X₀ ∈ B) < 1` is
   bounded in `[0, n / V]` with positive variance, so neither can have exact law `gaussianReal μ v`
   for any `μ ∈ ℝ`, `v ∈ ℝ≥0` (`Papers.arxiv_2105_02608.not_hasLaw_gaussianReal_nodeCountInRegion`,
   `not_hasLaw_gaussianReal_spatialRegionDensity`, `not_hasLaw_gaussianReal_sampleMean_of_ae_le`,
   and the unconditional concrete 3D witness
   `Papers.arxiv_2105_02608.counterexample_and_witness_lem_nodeDistribution`). The intended
   Central Limit Theorem conclusion holds **asymptotically as `n → ∞` after centering and
   `√n`-scaling**, proved in full generality both for empirical 3D region density
   (`Papers.arxiv_2105_02608.lem_nodeDistribution_density_clt`, requiring no moment assumptions
   on node positions) and for `L²` 3D linear projections and coordinates
   (`Papers.arxiv_2105_02608.lem_nodeDistribution_proj_clt`,
   `Papers.arxiv_2105_02608.lem_nodeDistribution_coord_clt`).

3. **Sample-mean variance formula and centroid vs. density in the proof of Lemma 3.1 (`main.tex:179`, `arXiv:2105.02608`)**:
   In the proof of Lemma 3.1, the penultimate sentence states that the sample mean of `n` i.i.d.
   variables has variance `σ² = (1 / n) σ_δ²`, while the concluding sentence omits the `1 / n`
   factor and writes `σ² = σ_δ²`. For every `n ≥ 2` and every i.i.d. `L²` sequence with
   `Var[X₀] ≠ 0`, `Var[sampleMean X n] = Var[X₀] / n ≠ Var[X₀]`
   (`Papers.arxiv_2105_02608.variance_sampleMean` and
   `Papers.arxiv_2105_02608.variance_sampleMean_ne_single`, witnessed unconditionally in
   `counterexample_and_witness_lem_nodeDistribution`). In addition, the proof treats the spatial
   sample mean `(1 / n) ∑ Xᵢ ∈ ℝ³` (the centroid of node positions) as node density; our
   formalization separately establishes the exact CLT for both the true empirical local density
   `spatialRegionDensity` (`lem_nodeDistribution_density_clt`) and the 3D coordinate/projection
   sample means (`lem_nodeDistribution_proj_clt`, `lem_nodeDistribution_coord_clt`).
