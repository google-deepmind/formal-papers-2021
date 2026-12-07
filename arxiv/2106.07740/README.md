# Improved upper bounds on the stabilizer rank of magic states (`arXiv:2106.07740`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Hammam Qassim, Hakop Pashayan, and
David Gosset's paper *Improved upper bounds on the stabilizer rank of magic states*
(`arXiv:2106.07740v2`, published in *Quantum* 5, 606 (2021)), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Improved upper bounds on the stabilizer rank of magic states*
- **Author(s)**: Hammam Qassim, Hakop Pashayan, David Gosset
- **Copyright**: Copyright © 2021 Hammam Qassim, Hakop Pashayan, David Gosset (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.07740 (`arXiv:2106.07740v2`); DOI: https://doi.org/10.22331/q-2021-12-20-606
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

All declarations live in `namespace Papers.arxiv_2106_07740` and are exported through the root
module `Papers/arxiv_2106_07740.lean`. The formalization directly reuses canonical upstream
carriers and theorems from the monorepo:

- **`PaperLib.InformationTheory.Coding.StabilizerCode.Defs`**: `QubitHilbert`, `PauliOp`,
  `StabilizerCode`, `codeSubspace`, and `numLogicalQubits` for defining `IsStabilizerState`
  (unit vectors in `k = 0` stabilizer code subspaces) and `stabilizerRank`.
- **`TauCeti.InformationTheory.Coding.{Basic,EuclideanDual,InformationSet}`**: `TauCeti.LinearCode`,
  `Submodule.euclideanDual`, `Submodule.IsSelfDual`, and `TauCeti.exists_isInformationSet` for
  magic code states `|L̂⟩`, Theorem 4's information-set contraction, and Reed–Muller duality.
- **`TauCeti.LinearAlgebra.PolynomialFamily`**: `TauCeti.det_vandermonde_smul_eq_sum_adjugate_smul`
  for proving Watrous's Lemma and Theorem 3.
- **`CslibFrontier.Foundations.Data.Code.ReedMuller`**: `Cslib.Code.reedMuller (ZMod 2) b a` for
  binary Reed–Muller codes `R_{a,b}`, their Euclidean duality, Ax's weight divisibility theorem,
  the stabilizer-state criterion, and `χ(R̂_{1,3}) = 2`.

## Formalized Results (1:1 Source Mapping)

All equation, theorem, lemma, and line references refer to `main.tex` (`arXiv:2106.07740v2`,
*Quantum* 5, 606 (2021)).

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2106_07740.*`) | Module |
| :--- | :--- | :--- |
| Stabilizer states & rank `χ(ψ)` (Eq. (1), lines 68–71) | `IsStabilizerState`, `stabilizerRank` | `Defs.lean` |
| Magic states `T`, `F`, `R_θ`, cat states, `L̂` (Eqs. (3), (13), lines 71, 89, 140, 181, 240) | `magicT`, `magicF`, `equatorialState`, `magicCat`, `magicCatF`, `equatorialCat`, `magicCodeState` | `Defs.lean` |
| `T^{⊗ 2}` decomposition & `χ(T^{⊗ 2}) = 2` (Eq. (2), line 75) | `magicT_tensorPow_two_decomp`, `stabilizerRank_magicT_two` | `MagicStates.lean` |
| Monotonicity `χ(cat_m) ≤ χ(cat_{m+1})` & `χ(T^{⊗ m})/2 ≤ χ(cat_m) ≤ χ(T^{⊗ m})` (Eq. (4), lines 92–97) | `stabilizerRank_magicCat_le_succ`, `stabilizerRank_magicCat_le_magicT`, `stabilizerRank_magicT_le_two_mul_magicCat` | `MagicStates.lean` |
| `cat_2` & `cat_6` decompositions, `χ(cat_2) = 1`, `χ(cat_6) ≤ 3`, `χ(T^{⊗ 6}) ≤ 6` (Eqs. (5)–(7), lines 100–116) | `isStabilizerState_magicCat_two`, `magicCat_six_decomp`, `stabilizerRank_magicCat_two`, `stabilizerRank_magicCat_six_le`, `stabilizerRank_magicT_six_le` | `MagicStates.lean` |
| Chain contractions `χ(cat_{10}) ≤ 9`, `χ(T^{⊗ 10}) ≤ 18`, `χ(cat_{4ℓ+2}) ≤ 3^ℓ` (lines 127–138) | `stabilizerRank_magicCat_ten_le`, `stabilizerRank_magicT_ten_le`, `stabilizerRank_magicCat_chain` | `MagicStates.lean` |
| `cat_2(F)` & `cat_6(F)` decompositions, `χ(cat_{4ℓ+2}(F)) ≤ 3^ℓ` (Eqs. (8)–(9), lines 140–153) | `magicCatF_two_eq_magicCat_two`, `magicCatF_six_decomp`, `stabilizerRank_magicCatF_two`, `stabilizerRank_magicCatF_six_le`, `stabilizerRank_magicCatF_chain` | `MagicStates.lean` |
| **Theorem 1** (lines 155–161): `χ(ψ^{⊗ m}) = O(2^{α m})` for `ψ ∈ {T, F}`, `α = log₂(3)/4 ≤ 0.3963` | `magicRankExponent`, `magicRankExponent_le`, `theorem_magic_states_bound` | `MagicStates.lean` |
| `cat_2(R_θ)` & `cat_6(R_θ)` decompositions, `χ(cat_2(R_θ)) = 2` for `θ ∉ (π/4)ℤ`, `χ(cat_6(R_θ)) ≤ 4` (Eq. (10), lines 183–192) | `equatorialCat_two_decomp`, `equatorialCat_six_decomp`, `stabilizerRank_equatorialCat_two_eq`, `stabilizerRank_equatorialCat_six_le` | `EquatorialAndGeneral.lean` |
| **Theorem 2** (lines 200–208): `χ(R_θ^{⊗ m}) = O(2^{m/2})` | `stabilizerRank_equatorialCat_chain`, `stabilizerRank_equatorial_chain_exact`, `stabilizerRank_equatorial_pow_le`, `theorem_equatorial_bound` | `EquatorialAndGeneral.lean` |
| **Lemma 1** (Watrous's Lemma, lines 218–221) | `symmetricSubspace`, `lemma_watrous_symmetric_span` | `EquatorialAndGeneral.lean` |
| **Theorem 3** (Eq. (12), lines 223–235): `χ(ψ^{⊗ m}) = O((m+1) 2^{m/2})` | `tensorPow_eq_sum_equatorial`, `theorem_general_bound` | `EquatorialAndGeneral.lean` |
| Magic code bounds `χ(L̂) ≤ χ(T^{⊗ m})`, `χ(L̂) ≤ 2^{m-k}`, code contraction (unnumbered display at line 244, Eqs. (16), (18), lines 244–284) | `stabilizerRank_magicCodeState_le_magicT`, `stabilizerRank_magicCodeState_le_two_pow_codim`, `stabilizerRank_magicT_sub_le_mul_magicCodeState`, `stabilizerRank_magicT_mul_sub_le` | `MagicCodes.lean` |
| **Theorem 4** (Eqs. (14)–(15), lines 247–256): `γ ≤ log₂(χ(L̂))/(m - 2k)` | `theorem_code_bound` | `MagicCodes.lean` |
| Computational-basis formula `L̂`, Reed–Muller duality `R_{a,b}^⊥ = R_{b-a-1,b}`, Ax's divisibility, stabilizer-state criterion (lines 286–288) | `magicCodeState_apply`, `isStabilizerState_magicCodeState_of_eight_dvd`, `reedMuller_euclideanDual`, `reedMuller_hammingNorm_dvd`, `isStabilizerState_magicCodeState_reedMuller` | `ReedMullerCodes.lean` |
| Self-duality of `R_{1,3}`, decomposition, and `χ(R̂_{1,3}) = 2` (Eq. (19), lines 288–292) | `reedMuller_one_three_selfDual`, `magicCodeState_reedMuller_one_three_decomp`, `stabilizerRank_magicCodeState_reedMuller_one_three` | `ReedMullerCodes.lean` |
| **Lemma 2** (Appendix A, Eq. (20), lines 332–358): canonical form `C φ₁ = 0^n`, `C φ₂ ∝ 1^a 0^b +^{n-a-b}` | `lemma_two_stabilizer_canonical_form` | `StabilizerCanonical.lean` |
| Small magic cats `m = 3, 4, 7, 8`, `χ(T^{⊗ 3}) ≤ 3`, and exact Pauli spectrum of `cat_5` (Eq. (22), lines 305–327, 366, 397) | `magicCat_four_decomp`, `stabilizerRank_magicCat_three_eq`, `stabilizerRank_magicCat_four_eq`, `stabilizerRank_magicCat_seven_le`, `stabilizerRank_magicCat_eight_le`, `stabilizerRank_magicT_three_le`, `norm_pauliExpectation_magicCat5`, `norm_pauliExpectation_magicCat5_mem`, `count_one_absPauliSpectrum_magicCat5`, `count_zero_absPauliSpectrum_magicCat5` | `Cat5Spectrum.lean` |
| **Lemma 3** (Appendix A, Eqs. (23)–(24), lines 360–419): `χ(cat_5) > 2`, exact `χ(cat_5) = χ(cat_6) = 3`, and **Table 1** (lines 163–173) | `cat5_rule_out_b_zero`, `cat5_rule_out_orthogonal`, `lemma_cat5_rank_gt_two`, `stabilizerRank_magicCat_five_eq`, `stabilizerRank_magicCat_six_eq`, `table1_small_stabilizer_ranks` | `Cat5Cases.lean`, `SmallMagicCats.lean` |
| Non-vacuity witnesses (`L_6` repetition code & `R_{2,4}` Reed–Muller code) | `repetitionCode_six_witness`, `reedMuller_two_four_witness` | `SmallMagicCats.lean` |

## Formalization Notes

- **Theorem 4 (`theorem_code_bound`)**: The Lean statement makes explicit the eventual positivity
  assumption `∀ᶠ n, 0 < p.eval n` implicitly used when forming `2^{γ n} / p(n)` in Eq. (14), and
  holds for arbitrary `γ : ℝ` (including the `k = 0` case).
- **Lemma 2 (`lemma_two_stabilizer_canonical_form`)**: The Lean statement makes explicit the
  index bound `a + b ≤ n` implicit in `|1^a 0^b +^{n-a-b}⟩` and expresses proportionality `∝` via
  a unit-modulus global phase `‖ω‖ = 1`. The proof is carried out from first principles without
  assuming external CH-form axioms.
- **Lemma 3 (`lemma_cat5_rank_gt_two`)**: The Pauli-spectrum zero-count comparisons that are
  verified numerically in Appendix A of the paper (`782` zeros for `|cat_5⟩` versus `710` for the
  orthogonal candidates and `722` for the non-orthogonal `γ = ±i` candidates) are proved formally
  inside Lean.

## Module Architecture

1. `Papers/arxiv_2106_07740/Defs.lean` — Core state definitions, stabilizer states, `stabilizerRank`, `pauliExpectation`, `absPauliSpectrum`, and norms.
2. `Papers/arxiv_2106_07740/CliffordGates.lean` — Clifford group closure and concrete Clifford gates (`S`, `H`, `CZ`, diagonal quadratic phase gates, `cliffordA`).
3. `Papers/arxiv_2106_07740/StabilizerStates.lean` — Closure under Cliffords, reindexing, tensor products, Pauli projectors, single-qubit contractions, `subspaceState`, `|E_m⟩`, `|K_m⟩`, and GHZ phase states.
4. `Papers/arxiv_2106_07740/StabilizerCanonical.lean` — Clifford transitivity, **Lemma 2** (Appendix A, `lemma_two_stabilizer_canonical_form`), and general multi-qubit contraction closure.
5. `Papers/arxiv_2106_07740/StabilizerRankAPI.lean` — Structural inequalities for `stabilizerRank`, 4-Pauli local-operator bound, Pauli `{0, 1}` dichotomy, and Clifford invariance of `absPauliSpectrum`.
6. `Papers/arxiv_2106_07740/MagicStates.lean` — Magic cat decompositions, chain contractions for `|T⟩` and `|F⟩`, `χ(T^{⊗ 6}) ≤ 6`, `α = log₂(3)/4 ≤ 0.3963`, and **Theorem 1**.
7. `Papers/arxiv_2106_07740/EquatorialAndGeneral.lean` — Equatorial cat decompositions, Bell-contraction chains, **Theorem 2**, **Lemma 1** (Watrous's Lemma), and **Theorem 3**.
8. `Papers/arxiv_2106_07740/MagicCodes.lean` — Magic-basis orthonormality, code bounds `χ(L̂) ≤ χ(T^{⊗ m})` and `χ(L̂) ≤ 2^{m-k}`, information-set contractions, and **Theorem 4**.
9. `Papers/arxiv_2106_07740/ReedMullerCodes.lean` — Computational-basis Fourier expansion of `|L̂⟩`, binary Reed–Muller Euclidean duality, Ax's weight divisibility, stabilizer-state criterion, and `χ(R̂_{1,3}) = 2`.
10. `Papers/arxiv_2106_07740/Cat5Spectrum.lean` — Product-state Pauli factorization, small magic-cat bounds (`m = 3, 4, 7, 8`), `χ(T^{⊗ 3}) ≤ 3`, and the exact Pauli spectrum of `|cat_5⟩`.
11. `Papers/arxiv_2106_07740/Cat5Cases.lean` — Case elimination for `b = 0` (`count 1 = 1 ≠ 2`) and orthogonal `a = 1, b = 1` (`count 0 = 710 ≠ 782`).
12. `Papers/arxiv_2106_07740/SmallMagicCats.lean` — Non-orthogonal `a = 0, b = 1` case elimination, **Lemma 3** (Appendix A), `χ(cat_5) = χ(cat_6) = 3`, **Table 1**, and non-vacuity witnesses.
13. `Papers/arxiv_2106_07740.lean` — Thin root export module.
