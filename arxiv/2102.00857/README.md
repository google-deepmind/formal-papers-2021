# Quantifying properties $(K)$ and $(\mu^{s})$ (`arXiv:2102.00857`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Dongyang Chen, Tomasz Kania, and Yingbin Ruan, *Quantifying properties $(K)$ and $(\mu^{s})$* (`arXiv:2102.00857`). Every compiled definition, lemma, proposition, theorem, corollary, and concrete example in `main.tex` is formalized in `namespace Papers.arxiv_2102_00857` without `sorry`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *Quantifying properties ($K$) and ($\mu^{s}$)*
- **Author(s)**: Dongyang Chen, Tomasz Kania, Yingbin Ruan
- **Copyright**: Copyright © 2021 Dongyang Chen, Tomasz Kania, Yingbin Ruan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.00857 (`arXiv:2102.00857v1`); arXiv math.FA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Canonical Carriers

The formalization is stated over arbitrary real or complex Banach/normed spaces (`[RCLike 𝕜]`) on canonical shared carriers from `Mathlib`, `TauCeti`, and `PaperLib`:

- Duals, weak spaces, and Mackey topologies: `StrongDual 𝕜 X`, `WeakSpace 𝕜 X`, `WeakDual 𝕜 X`, `MackeySpace (topDualPairing 𝕜 X)`.
- Sequence and function spaces: `C₀(ℕ, 𝕜)` (`c₀`), `SequenceSpace.ConvergentSeq 𝕜` (`c`), `lp (fun _ : ι ↦ 𝕜) 1` (`ℓ₁(ι)`), `C(Set.Icc (0 : ℝ) 1, 𝕜)` (`C[0, 1]`), and `MeasureTheory.Lp 𝕜 1 (volume.restrict (Set.Icc (0 : ℝ) 1))` (`L₁[0, 1]`).
- Banach-space invariants and properties: `NormedSpace.IsGrothendieck`, `NormedSpace.HasBanachSaksProperty`, `NormedSpace.weakClusterNoncompactness` (`wck_X`), and `NormedSpace.weakNoncompactness` (`wk_X`).

Supporting literature results invoked in the proofs — Erdős–Magidor's `0`-`1` law (`erdos_magidor`), James's `c₀` and `ℓ₁` distortion theorems (`james_c0_distortion`, `james_l1_distortion`), Bourgain–Pfitzner weak* convex-block compactness (`bourgain_pfitzner_weakStar_convexBlockCompact`), Rosenthal's `ℓ₁` dichotomy (`rosenthal_l1_dichotomy`), and the Angosto–Cascales inequalities (`angosto_cascales_inequalities`) — are proved directly under standard Lean axioms.

## Module Map

- `Papers/arxiv_2102_00857.lean` — Root export importing all 15 submodules.
- `Papers/arxiv_2102_00857/Defs.lean` — Core definitions (`Subseq`, `ConvexBlockSubseq`, `IsWeakNull`, `IsWeakStarTendsto`, `IsWeakStarNull`, `IsWeakStarCauchy`, `WeaklyCompactUnitBallFamily`, `supEvalOn`, `ca`, `cesaroMean`, `cca`, `caRhoStar`, `alpha`, `beta`, `cAlpha`, `HasPropertyK`, `HasPropertyMuS`, `K1`, `K2`, `K3`, `GQuant`, `RQuant`, `muSQuant`, `bsSetQuant`, `bsQuant`, `gammaQuant`) and Lemma 3.7 (`ConvexBlockSubseq.trans`).
- `Papers/arxiv_2102_00857/SequenceAPIs.lean` — Weak/weak* closure lemmas and `supEvalOn`, `ca`, `cesaroMean`, and `cca` APIs.
- `Papers/arxiv_2102_00857/DefectAPIs.lean` — Bounds, monotonicity, scaling, and extraction APIs for `caRhoStar`, `alpha`, `beta`, and `cAlpha`.
- `Papers/arxiv_2102_00857/InvariantAPIs.lean` — Bounds and witness/extraction APIs for `K1`, `K2`, `K3`, `GQuant`, `RQuant`, `muSQuant`, `bsSetQuant`, `bsQuant`, and `gammaQuant`.
- `Papers/arxiv_2102_00857/Preliminaries.lean` — Closed isomorphic embeddings (`EmbedsIso`), diagonalization (`exists_diag_subseq`, `exists_diag_convexBlockSubseq`), weak*-Cauchy convergence, and Mackey-topology equivalences (`main.tex:188, 214-216`).
- `Papers/arxiv_2102_00857/BanachSaksSets.lean` — Tail-shift invariance of `cca`, `IsBanachSaksSet`, Erdős–Magidor Theorem 2.3 (`erdos_magidor`), and `bsSetQuant = 0 ↔ IsBanachSaksSet`.
- `Papers/arxiv_2102_00857/WeakCompactAndGamma.lean` — Lemma 2.1 (Ülger), Lemma 2.2 (Diestel–Ruess–Schachermayer), Lemma 4.1 (`cbs` characterization), and the Angosto–Cascales inequalities (`wck_X ≤ wk_X ≤ γ_X ≤ 2 wck_X`).
- `Papers/arxiv_2102_00857/JamesDistortion.lean` — James's `c₀`-distortion and `ℓ₁`-distortion theorems and the real-to-`RCLike` `ℓ₁`-embedding upgrade.
- `Papers/arxiv_2102_00857/BourgainPfitzner.lean` — Bourgain–Pfitzner weak* convex-block compactness (`[Bo, Prop. 3.11]` / `[Pf, Prop. 11]`) for spaces not containing `ℓ₁`.
- `Papers/arxiv_2102_00857/PropertyK.lean` — Lemmas 3.1, 3.2, 3.3, 3.8, Proposition 3.5, Theorem 3.6, Section 1 4-way TFAE (`propertyK_tfae`), and Section 1 implications (Grothendieck, reflexive, Schur, and failure on `c₀`).
- `Papers/arxiv_2102_00857/ExamplesK.lean` — Example 3.9(a) (`K2(X) = 1` under `c₀ ↪ X` and weak* seq. compact dual ball or `ℓ₁ ⊈ X`; `K2(c₀) = K2(c) = K2(C[0, 1]) = 1`) and Example 3.9(b) (`K2(ℓ₁(ℝ, L₁[0, 1])) = 1`).
- `Papers/arxiv_2102_00857/Grothendieck.lean` — Proposition 4.2, Example 4.4 (`G(c₀) = G(ℓ₁) = G(C[0, 1]) = 1`), Theorem 4.5 (`IsGrothendieck ↔ G = 0`), Lemma 4.10, and Theorem 4.11 (`K₁ ≤ G ≤ R(X*)`).
- `Papers/arxiv_2102_00857/ReflexivityQuant.lean` — Theorems 4.8 (`wck_X(B_X) ≤ R(X)`) and 4.7 (`reflexive ↔ R(X) = 0`), Example 4.9 (`ℓ₁ ↪ X → R(X) = 2`, `R(ℓ₁) = R(C[0, 1]) = R(c) = 2`, `1 ≤ R(c₀) ≤ 4/3`), Rosenthal's `ℓ₁` dichotomy, Lemma 4.12, and Theorem 4.13 (`R(X*) ≤ 8 K₂(X)` for `ℓ₁ ⊈ X`).
- `Papers/arxiv_2102_00857/PropertyMuS.lean` — Tail-shift invariance of `cAlpha`, Mackey formulation of `(μ^s)` (Definition 1.2), Definition 5.1 (`μ^s(X)`), Theorem 5.2 (`HasPropertyMuS ↔ μ^s = 0`), Definition 5.3 & `bsQuant = 0 ↔ HasBanachSaksProperty`, Theorem 5.4 (`(1/3) K₁ ≤ μ^s ≤ bs(X*)`), and Theorem 5.5 (`μ^s ≤ bs(X*) ≤ 4 μ^s` for reflexive spaces).
- `Papers/arxiv_2102_00857/MainTheorems.lean` — Top-level chains `(★)`, `(★★)`, `(★★★)`, Rodríguez's reflexive equivalence, combined weak-noncompactness chain on `B_X`, metrizability of `(B_{X*}, μ(X*, X))` implying property `(K)`, and Banach–Saks corollaries.

## Paper-to-Lean Correspondence

| Paper Reference | Statement / Object | Lean Declaration(s) | Module |
|:--- |:--- |:--- |:--- |
| Definition 1.1 (`main.tex:93-96`) | Convex block subsequence & property `(K)` | `ConvexBlockSubseq`, `HasPropertyK` | `Defs.lean` |
| Section 1 (`main.tex:100`) | Grothendieck, reflexive, and Schur spaces have `(K)`; `c₀` fails `(K)` | `hasPropertyK_of_isGrothendieck`, `hasPropertyK_of_surjective_inclusionInDoubleDual`, `hasPropertyK_of_schur`, `not_hasPropertyK_zeroAtInfty` | `PropertyK.lean` |
| Section 1 (`main.tex:107-113`) | 4-way TFAE for property `(K)` | `propertyK_tfae` | `PropertyK.lean` |
| Section 1, `(★)` (`main.tex:121-124`) | Reflexive `→` Grothendieck `→` `(K)` | `reflexive_implies_isGrothendieck_and_hasPropertyK` | `MainTheorems.lean` |
| Section 1, `(★★)` (`main.tex:129-133`) | `K₁ ≤ G ≤ R(X*) ≤ 8 K₂` and 3-way TFAE when `ℓ₁ ⊈ X` | `K1_le_GQuant_le_RQuant_strongDual_le_eight_mul_K2_of_not_embedsIso_l1`, `tfae_reflexive_isGrothendieck_hasPropertyK_of_not_embedsIso_l1` | `MainTheorems.lean` |
| Section 1 (`main.tex:135-138`) | Banach–Saks sets are relatively weakly compact; Banach–Saks implies reflexive; Erdős–Magidor BS characterization | `isCompact_closure_toWeakSpace_of_isBanachSaksSet`, `surjective_inclusionInDoubleDual_of_hasBanachSaksProperty`, `hasBanachSaksProperty_iff_forall_subseq_cesaro` | `MainTheorems.lean` |
| Definition 1.2 (`main.tex:141`) | Property `(μ^s)` | `HasPropertyMuS`, `hasPropertyMuS_iff_tendsto_mackey` | `Defs.lean`, `PropertyMuS.lean` |
| Section 1, `(★★★)` (`main.tex:142-148`) | `X*` BS `→` `(μ^s)` `→` `(K)`; equivalence for reflexive `X` | `hasPropertyMuS_of_hasBanachSaksProperty_strongDual`, `hasPropertyK_of_hasPropertyMuS`, `hasBanachSaksProperty_strongDual_iff_hasPropertyMuS_of_reflexive` | `MainTheorems.lean` |
| Lemma 2.1 (`main.tex:159-161`) | Ülger's characterization of relative weak compactness | `isCompact_closure_toWeakSpace_iff_ulger` | `WeakCompactAndGamma.lean` |
| Lemma 2.2 (`main.tex:165-172`) | Diestel–Ruess–Schachermayer TFAE | `tfae_isCompact_closure_toWeakSpace_drs` | `WeakCompactAndGamma.lean` |
| Section 2.1 (`main.tex:183, 186`) | `γ_X(A)` and `wck_X ≤ wk_X ≤ γ_X ≤ 2 wck_X` | `gammaQuant`, `angosto_cascales_inequalities`, `weakClusterNoncompactness_le_weakNoncompactness_le_gammaQuant_le_two_mul_RQuant_closedBall` | `Defs.lean`, `WeakCompactAndGamma.lean`, `MainTheorems.lean` |
| Section 2.2 (`main.tex:188`) | Convex `w*`/Mackey closure equality; `(B_{X*}, μ(X*, X))` metrizable `→` `(K)` | `closure_weakStar_eq_closure_mackey_of_convex`, `hasPropertyK_of_firstCountable_mackey_closedBall`, `hasPropertyK_of_metrizable_mackey_closedBall` | `Preliminaries.lean`, `MainTheorems.lean` |
| Section 2.3 & Theorem 2.3 (`main.tex:190-205`) | `ca`, `cca`, Banach–Saks sets, Erdős–Magidor, `bs(A) = 0 ↔` BS set | `ca`, `cesaroMean`, `cca`, `bsSetQuant`, `IsBanachSaksSet`, `erdos_magidor`, `bsSetQuant_eq_zero_iff_isBanachSaksSet` | `Defs.lean`, `BanachSaksSets.lean` |
| Section 3 (`main.tex:213-217`) | `ca_{ρ*}`, `α`, `β` and Mackey characterizations | `caRhoStar`, `alpha`, `beta`, `alpha_eq_zero_iff_tendsto_mackey`, `caRhoStar_eq_zero_iff_cauchySeq_mackey` | `Defs.lean`, `Preliminaries.lean` |
| Lemmas 3.1, 3.2, 3.3 (`main.tex:220-250`) | `β ≤ α ≤ 2β`, `ca_{ρ*}((f_n)) ≤ 2α((f_n - f))`, `α((f_n - f)) ≤ ca_{ρ*}((f_n))` | `beta_le_alpha_and_alpha_le_two_beta`, `caRhoStar_le_two_mul_alpha_sub`, `alpha_sub_le_caRhoStar_of_complete` | `PropertyK.lean` |
| Definition 3.4 & Proposition 3.5 (`main.tex:252-272`) | `K₁`, `K₂`, `K₃` and `K₂ ≤ K₁ ≤ 2 K₂`, `K₁ ≤ K₃ ≤ 4 K₁` | `K1`, `K2`, `K3`, `K2_le_K1_and_K1_le_two_mul_K2`, `K1_le_K3_and_K3_le_four_mul_K1` | `Defs.lean`, `PropertyK.lean` |
| Theorem 3.6 & Lemmas 3.7, 3.8 (`main.tex:286-301`) | `HasPropertyK ↔ K₁ = 0`, `cbs` transitivity, `α` monotonicity | `hasPropertyK_iff_K1_eq_zero`, `hasPropertyK_iff_K2_eq_zero`, `hasPropertyK_iff_K3_eq_zero`, `ConvexBlockSubseq.trans`, `alpha_convexBlockSubseq_le` | `Defs.lean`, `PropertyK.lean` |
| Example 3.9(a) (`main.tex:318`) | `K₂(X) = 1` for `c₀ ↪ X` (`B_{X*}` `w*`-seq compact or `ℓ₁ ⊈ X`); `c₀`, `c`, `C[0, 1]` | `K2_eq_one_of_isSeqCompact_weakStar_or_not_embedsIso_l1`, `K2_eq_one_of_separableSpace_of_embedsIso_c0`, `K2_zeroAtInfty`, `K2_convergentSeq`, `K2_continuousMap_unitInterval` | `ExamplesK.lean` |
| Example 3.9(b) (`main.tex:319, 331-335`) | `K₂(ℓ₁(ℝ, L₁[0, 1])) = 1` | `LambdaIndex`, `nonempty_lambdaIndex_equiv_real`, `K2_lp_one_lambda_L1`, `K2_lp_one_real_L1` | `ExamplesK.lean` |
| Lemma 4.1 (`main.tex:350-357`) | Relative weak compactness via convex block subsequences | `tfae_isCompact_closure_toWeakSpace_cbs` | `WeakCompactAndGamma.lean` |
| Proposition 4.2 & Definition 4.3 (`main.tex:367-377`) | Grothendieck property via norm-null `cbs` and `G(X)` | `isGrothendieck_iff_forall_weakStarNull_cbs_norm_null`, `GQuant` | `Grothendieck.lean`, `Defs.lean` |
| Example 4.4(1)–(3) (`main.tex:381-407`) | `G(c₀) = G(ℓ₁) = G(C[0, 1]) = 1` | `GQuant_zeroAtInfty`, `GQuant_lp_one`, `GQuant_continuousMap_unitInterval` | `Grothendieck.lean` |
| Theorem 4.5 (`main.tex:411-413`) | `IsGrothendieck ↔ G(X) = 0` | `isGrothendieck_iff_GQuant_eq_zero` | `Grothendieck.lean` |
| Definition 4.6 & Theorems 4.7, 4.8 (`main.tex:432-458`) | `R(X)`, `R(X) = 0 ↔` reflexive, `wck_X(B_X) ≤ R(X)` | `RQuant`, `surjective_inclusionInDoubleDual_iff_RQuant_eq_zero`, `weakClusterNoncompactness_closedBall_le_RQuant` | `Defs.lean`, `ReflexivityQuant.lean` |
| Example 4.9(1)–(3) (`main.tex:483-520`) | `ℓ₁ ↪ X → R(X) = 2`, `R(ℓ₁) = R(C[0, 1]) = R(c) = 2`, `1 ≤ R(c₀) ≤ 4/3` | `RQuant_eq_two_of_embedsIso_l1`, `RQuant_lp_one`, `RQuant_continuousMap_unitInterval`, `RQuant_convergentSeq`, `one_le_RQuant_zeroAtInfty_and_le_four_thirds` | `ReflexivityQuant.lean` |
| Lemma 4.10 & Theorem 4.11 (`main.tex:525-534`) | `limsup ‖f_n‖ ≤ ca((f_n)) ≤ 2 limsup ‖f_n‖` and `K₁ ≤ G ≤ R(X*)` | `limsup_norm_le_ca_and_ca_le_two_mul_limsup_norm`, `K1_le_GQuant_and_GQuant_le_RQuant_strongDual` | `Grothendieck.lean` |
| Lemma 4.12 & Theorem 4.13 (`main.tex:538-562`) | Bourgain–Pfitzner, Rosenthal dichotomy, `limsup ‖f_n‖ ≤ 2β`, `R(X*) ≤ 8 K₂` | `bourgain_pfitzner_weakStar_convexBlockCompact`, `rosenthal_l1_dichotomy`, `limsup_norm_le_two_mul_beta_of_not_embedsIso_l1`, `RQuant_strongDual_le_eight_mul_K2_of_not_embedsIso_l1` | `BourgainPfitzner.lean`, `ReflexivityQuant.lean` |
| Definition 5.1 & Theorem 5.2 (`main.tex:567-594`) | `cα`, tail-shift invariance, `μ^s(X)`, `HasPropertyMuS ↔ μ^s(X) = 0` | `cAlpha`, `cAlpha_tail_shift`, `muSQuant`, `hasPropertyMuS_iff_muSQuant_eq_zero` | `Defs.lean`, `PropertyMuS.lean` |
| Definition 5.3 (`main.tex:596-600`) | `bs(X)` and `bs(X) = 0 ↔ HasBanachSaksProperty` | `bsQuant`, `bsQuant_eq_zero_iff_isBanachSaksSet`, `bsQuant_eq_zero_iff_hasBanachSaksProperty` | `Defs.lean`, `PropertyMuS.lean` |
| Theorems 5.4, 5.5 (`main.tex:603-640`) | `(1/3) K₁ ≤ μ^s ≤ bs(X*)`; reflexive `→ μ^s ≤ bs(X*) ≤ 4 μ^s` | `K1_div_three_le_muSQuant_and_muSQuant_le_bsQuant_strongDual`, `muSQuant_le_bsQuant_strongDual_and_le_four_mul_of_reflexive` | `PropertyMuS.lean` |
