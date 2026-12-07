# Privacy-preserving Credit Scoring via Functional Encryption (`arXiv:2109.10606`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, algebraic reductions, functional encryption
protocol, and softmax normalization in *Privacy-preserving Credit Scoring via Functional
Encryption* (`arXiv:2109.10606`). All declarations live in `namespace Papers.arxiv_2109_10606`
and are proved under standard Lean axioms.

## Source & Attribution

- **Title**: *Privacy-preserving Credit Scoring via Functional Encryption*
- **Author(s)**: Lorenzo Andolfo, Luigi Coppolino, Salvatore D'Antonio, Giovanni Mazzeo, Luigi Romano, Matthew Ficke, Arne Hollum, Darshan Vaydia
- **Copyright**: Copyright © 2021 Lorenzo Andolfo, Luigi Coppolino, Salvatore D'Antonio, Giovanni Mazzeo, Luigi Romano, Matthew Ficke, Arne Hollum, Darshan Vaydia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.10606 (`arXiv:2109.10606v1`); DOI: https://doi.org/10.1007/978-3-030-87010-2_3
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Main Results

The formalization covers all compiled mathematical definitions, equations, and protocol steps in
Sections 2.2, 4.1, and 4.2 of `main.tex` (Equations (1)–(7) and
Steps 1(f) and 2–8), built on canonical upstream carriers from `Mathlib`, `TauCeti`, and
`CslibFrontier` (`Cslib.Crypto.FE.Functionality`, `Cslib.Crypto.PairingGroupFamily`,
`Cslib.GameTheory.PredictionMarket.lmsrPrice`, `Cslib.ProbComp`, `Cslib.ProbOracleComp`,
`Matrix.toQuadraticForm'`, `ZMod.valMinAbs`, and `Matrix.GeneralLinearGroup`), together with the
symmetric private-key FE interface `SymmetricFE`.

### Module Map

- **`Papers/arxiv_2109_10606/NeuralNetwork.lean`** (Sections 2.2, 4.1 Step 2, 4.2; Equations (1),
  (2), (4), (5), (6), (7)):
  - `eq1_bilinear_matrix_eq_sum`, `eq1_bilinear_dotProduct_eq_sum`: Equation (1) (`main.tex:95-97`),
    equivalence of the double sum `∑ i, ∑ j, F i j * x i * y j` and the matrix product `Xᵀ * F * Y`.
  - `singleVarQuadMatrixEval_eq_bilinear`, `singleVarQuadMatrixEval_eq_toQuadraticForm'`: Equation
    (5) (`main.tex:209-211`) and its bridge to Mathlib's `Matrix.toQuadraticForm'`.
  - `nnPrediction_apply_eq_defaultScore`: equivalence between the neural network prediction
    `squareElemWise (X * Pr) * D` (Equation (2), `main.tex:155-159`) and per-label scores
    `defaultScore` (Equation (6), `main.tex:213-215`).
  - `defaultScore_eq_quadratic_form`, `defaultScore_eq_singleVarQuad`,
    `nnPrediction_eq_singleVarQuad_entry`, `nnPrediction_eq_toQuadraticForm'`: Equation (7)
    (`main.tex:219-227`), reducing each label's square-activation neural network output to the
    diagonal quadratic form `Kᵀ * Diag_i * K` on the shared projected vector `K = Prᵀ * Xᵀ`.
  - `softMax` (`lmsrPrice 1`), `softMax_pos`, `sum_softMax`, `softMax_mem_openProbSimplex`,
    `softMax_lt_one`, `softMax_add_const`, `softMax_lt_iff`, `softMax_le_iff`, `softMax_fin2_add`,
    `softMax_fin2_eq_logistic`, `softMax_fin2_gt_half_iff`, and
    `defaultProbabilities_eq_fe_softMax`: Equation (4) (`main.tex:12, 160, 199-201`), normalization
    properties, `argmax` preservation, binary classification threshold at `1 / 2`, and exact
    equivalence between plaintext neural network probabilities and FE-evaluated probabilities.
  - `row_diagonal_ne_defaultScore`: concrete counterexample clarifying the `D_i` column convention
    (`main.tex:187` vs. `main.tex:157, 214`).

- **`Papers/arxiv_2109_10606/SGPScheme.lean`** (Section 2.2 primitives 1–4, `main.tex:102-107`;
  Section 4.1 Steps 3–6, `main.tex:163-182`; Step 1(f), `main.tex:149`):
  - `SymmetricFE`, `SymmetricFE.Correct`, `SymmetricFE.ssExperiment`, `SymmetricFE.indCpaExperiment`:
    symmetric private-key functional encryption scheme record (where `setup` outputs only `msk`,
    `encrypt` takes `msk`, and adversaries never receive `msk`) with single-challenge
    semantic-security and adaptive multi-challenge IND-CPA games.
  - `sgpGenerateMasterKey`, `sgpEncryptDet`, `sgpEncrypt`, `sgpDeriveKey`, `sgpDecryptGroup`,
    `sgpDecryptScalar`: bilinear-pairing realization of the symmetric private-key SGP quadratic
    functional encryption scheme.
  - `sgpDecryptGroup_encryptDet`, `sgpDecryptScalar_encryptDet`, `sgpFE_correct`,
    `sgpFEOfPairingFamily_correct`: algebraic correctness in the target group `GT`, scalar recovery
    in `ZMod q`, and `SymmetricFE.Correct` both for arbitrary bilinear pairings and for
    `Cslib.Crypto.PairingGroupFamily`.
  - `projectEncryption`, `projectSecKey`, `projectEncryption_sgpEncryptDet`,
    `eval_projectEncryption_sgpEncrypt`: exact deterministic and distributional homomorphism for
    ciphertext and secret-key projection (Steps 5 and 6).
  - `boundedDlog`, `boundedDlog_smul_eq`, `valMinAbs_intCast_eq`: computable bounded discrete-log
    recovery and centered lift for integer-quantized data when `2 * B < q`.

- **`Papers/arxiv_2109_10606/CreditScoringProtocol.lean`** (Section 4, Steps 1(f) and 2–8,
  Equations (2)–(7), `main.tex:139-228`):
  - `creditScoringFunctionality`, `creditScoringFE`, `creditScoringFEOfPairingFamily`,
    `creditScoringFE_correct`, `creditScoringFEOfPairingFamily_correct`: end-to-end credit-scoring
    protocol as a `SymmetricFE` scheme satisfying `SymmetricFE.Correct`.
  - `protocolEvalGroup`, `protocolEvalScalar`, `protocol_group_decrypt_eq_nnPrediction`,
    `protocol_scalar_decrypt_eq_nnPrediction`, `protocol_int_boundedDlog_eq_nnPrediction`,
    `protocol_int_valMinAbs_eq_nnPrediction`, `protocol_int_softMax_eq_defaultProbabilities`:
    end-to-end equivalence proving that Steps 3–8 on integer-quantized borrower data recover the
    exact integer credit scores and exact real `defaultProbabilities` of the plaintext neural
    network.
  - `creditScoringFE_encrypt_eq_of_proj_eq`, `creditScoringFunctionality_admissible_of_proj_eq`,
    `creditScoringFunctionality_admissible_neg`, `exists_distinct_borrower_same_projection`,
    `creditScoringFE_eval_ssExperiment_eq_of_proj_eq`,
    `creditScoringFE_advantage_ssExperiment_eq_zero_of_proj_eq`,
    `creditScoringFE_eval_indCpaExperiment_eq_of_proj_eq`,
    `creditScoringFE_advantage_indCpaExperiment_eq_zero_of_proj_eq`: whenever `d < n` (such as
    `d = 20 < 130 = n` in the X-Margin configuration), every borrower record shares its projected
    ciphertext distribution with a distinct borrower record, yielding unconditional advantage `0`
    in both `SymmetricFE.ssExperiment` and `SymmetricFE.indCpaExperiment` on `ker Prᵀ` cosets.

- **`Papers/arxiv_2109_10606/Witnesses.lean`**:
  - `witness_credit_scoring_end_to_end`: unconditional non-degenerate joint witness on
    `(n = 3, d = 2, l = 2)` over `ZMod 101` with asymmetric generators `(2, 3, 6)` and non-identity
    blinding matrix in `GL₂(ZMod 101)`.
  - `witness_xMargin_dimensions`: non-degenerate witness at the exact X-Margin dimensions
    `n = 130`, `d = 20`, `l = 2` (`main.tex:153`).
  - `witness_symmetricFE_privacy_and_separation`: non-vacuity and separation witness for
    `SymmetricFE.ssExperiment` and `SymmetricFE.indCpaExperiment` (advantage `1` for a leaky
    scheme on an admissible non-colliding pair vs. advantage `0` for `creditScoringFE` against
    active querying adversaries on a distinct colliding pair).

## Formalization Notes

1. **Scope of security and empirical sections**: Adaptive IND-CPA security of the underlying SGP
   pairing scheme on general non-colliding pairs is cited from the external SGP literature
   (`main.tex:72, 100`) rather than proved in `arXiv:2109.10606`, and Section 5 (`main.tex:230-251`)
   reports empirical execution-time measurements on Windows 10 hardware. Neither is an unproven
   mathematical theorem of the paper. The formalization models SGP and the credit-scoring protocol
   via the symmetric private-key interface `SymmetricFE` (keeping `msk` secret from the adversary
   in `SymmetricFE.ssExperiment` and `SymmetricFE.indCpaExperiment`, rather than packaging a
   private-key scheme into the public-key `Cslib.Crypto.FE` record), and
   `CreditScoringProtocol.lean` proves unconditional zero advantage on `ker Prᵀ` cosets in both
   games.
2. **Transpose shorthand for the projected vector `K` (`main.tex:177, 182, 190-195, 227`)**:
   In Steps 5, 6, and 8 of Section 4.1, the paper writes `(Pr · X)` for the projected hidden vector,
   and explicitly clarifies in Section 4.2 (`main.tex:227`) that this is shorthand for the `d × 1`
   column vector `K = (Pr)ᵀ · (X)ᵀ` (with `X` of shape `1 × n` and `Pr` of shape `n × d`). The
   formalization maintains exact matrix dimensions throughout via `projectedVector X Pr = Prᵀ * Xᵀ`.
3. **Clarification on `D_i` indexing (`main.tex:187` vs. `main.tex:157, 214`)**:
   Step 7 (`main.tex:187`, `arXiv:2109.10606`) describes `D_i` in prose as "the `i`-th row of the
   matrix `D`", while immediately specifying that `D_i` "is the vector containing the weights
   connected to a single label"; Equation (2) (`main.tex:157`) gives `D` dimensions `d × l`, and
   Equation (6) (`main.tex:214`) writes `(D_i)_{d × 1}`, which is the `i`-th **column** of `D`.
   `Papers.arxiv_2109_10606.row_diagonal_ne_defaultScore` provides a concrete `2 × 2` witness
   confirming that diagonalizing the `i`-th row disagrees with Equation (2) on non-symmetric `D`,
   while diagonalizing the `i`-th column (`labelDiag D i`) satisfies Equations (2), (6), and (7).
