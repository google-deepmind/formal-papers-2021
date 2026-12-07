# A Game Characterization for Contrasimilarity (`arXiv:2108.10492`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Benjamin Bisping and Luisa Montanari, *A Game Characterization for Contrasimilarity* (`arXiv:2108.10492`, DOI `10.4204/EPTCS.339.5`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Game Characterization for Contrasimilarity*
- **Author(s)**: Benjamin Bisping, Luisa Montanari
- **Copyright**: Copyright © 2021 Benjamin Bisping, Luisa Montanari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.10492 (`arXiv:2108.10492v1`); DOI: https://doi.org/10.4204/EPTCS.339.5
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Reuse (`Cslib`)

All transition-system and behavioral-equivalence notions build directly on canonical `Cslib` carriers without redefinition:

- `Cslib.LTS`, `Cslib.HasTau`, `Cslib.LTS.τSTr`, `Cslib.LTS.STr`, `Cslib.LTS.SMTr`, `Cslib.LTS.saturate`, `Cslib.LTS.setImage`, and `Cslib.LTS.τClosure` (`Cslib.Foundations.Semantics.LTS.HasTau`)
- `Cslib.LTS.IsSimulation` and `Cslib.LTS.Similarity` (`Cslib.Foundations.Semantics.LTS.Simulation`)
- `Cslib.LTS.IsHomBisimulation`, `Cslib.LTS.HomBisimilarity`, `Cslib.LTS.IsHomWeakBisimulation`, `Cslib.LTS.HomWeakBisimilarity`, and `Cslib.LTS.isWeakBisimulation_iff_isSWBisimulation` (`Cslib.Foundations.Semantics.LTS.Bisimulation`)
- `Cslib.ωSequence` (`Cslib.Foundations.Data.OmegaSequence.Defs`) for infinite plays in simple reachability games

## Module Structure

All declarations live in `namespace Papers.arxiv_2108_10492` and are exported via `Papers/arxiv_2108_10492.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2108_10492/Transitions.lean` | `VisibleAction`, `DelayStep`, `WeakWordStep`, `IsStable`, `delayImage`, `SetDelayStep`, `wordSuccs`, and word-reachability lemmas |
| `Papers/arxiv_2108_10492/Contrasimulation.lean` | Weak simulation, contrasimulation, preorder/equivalence properties, coupling, symmetric contrasimulation, and `τ`-free collapse |
| `Papers/arxiv_2108_10492/SimpleGame.lean` | `SimpleGame`, finite and infinite plays (`PlaySeq`), defender/attacker strategies, consistency, winning regions, and determinacy |
| `Papers/arxiv_2108_10492/ContrasimGame.lean` | Basic word contrasimulation game, subset contrasimulation game `G_C`, finiteness, word challenge building, soundness, `F`-closure, strategy `f_C`, `F`-invariance, completeness, and main characterization theorem |
| `Papers/arxiv_2108_10492/Examples.lean` | Dining Hall Philosophers, Locked-out Philosophers, Instable Choice, generalized `n`-step de-committing family, and `τ`-free branching witnesses |

## Correspondence with Source Paper (`arXiv:2108.10492`)

Every compiled definition, lemma, theorem, and concrete transition-system example in `main.tex` is formalized 1:1:

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2108_10492.*`) |
| :--- | :--- |
| Definition 1 | `Cslib.LTS`, `Cslib.HasTau`, `VisibleAction` |
| Definition 2 | `DelayStep`, `WeakWordStep`, `IsStable`, `delayImage`, `SetDelayStep`, `sTr_iff_delayStep_τSTr` |
| Definition 3 | `IsWeakSimulation`, `WeakSimPreorder`, `WeakSimilar`, `homWeakBisimilarity_iff_exists_symm_weakSim`, `homWeakBisimilarity_imp_weakSimilar` |
| Lemma (Section 2.2, `weak_sim_word`) | `isWeakSimulation_iff_word` |
| Definition 4 | `IsContrasimulation`, `ContrasimPreorder`, `Contrasimilar` |
| Lemma (Section 2.2, properties of `⪯_C`) | `IsContrasimulation.interleavedComp`, `ContrasimPreorder.trans`, `ContrasimPreorder.refl`, `ContrasimPreorder.of_τSTr`, `ContrasimPreorder.isContrasimulation`, `ContrasimPreorder.isGreatest`, `Contrasimilar.equivalence` |
| Lemma (Section 2.3, Bisimulation characterization) | `IsContrasimulation.isWeakSimulation_of_symm`, `IsContrasimulation.homWeakBisimilarity_of_symm` |
| Lemma (Section 2.3, Coupling) | `IsContrasimulation.coupled` |
| Lemma (Section 2.3) | `IsContrasimulation.symm_of_no_tau`, `IsContrasimulation.isHomBisimulation_of_no_tau`, `contrasimPreorder_eq_homWeakBisimilarity_of_no_tau`, `contrasimPreorder_eq_homBisimilarity_of_no_tau` |
| Definition 5 | `SimpleGame` |
| Definition 6 | `PlaySeq`, `SimpleGame.IsStuck`, `SimpleGame.IsPlay`, `SimpleGame.IsMaximalPlay`, `SimpleGame.DefenderWinsPlay`, `SimpleGame.AttackerWinsPlay`, `SimpleGame.defenderWinsPlay_iff_not_attackerWinsPlay` |
| Definition 7 | `SimpleGame.IsDefenderStrategy`, `SimpleGame.IsConsistentWith`, `SimpleGame.IsDefenderWinningStrategy`, `SimpleGame.DefenderWins` |
| Determinacy (Section 3.1) | `SimpleGame.simpleGame_determined`, `SimpleGame.not_defenderWins_and_attackerWins` |
| Basic game (Section 3.1, Figure 3) | `BasicGamePos`, `BasicGameMove`, `basicContrasimGame`, `defenderWins_basicContrasimGame_iff_contrasimPreorder` |
| Definition 8 | `SetGamePos`, `SetGameMove`, `contrasimSetGame`, `finite_setGamePos` |
| Definition 9 | `wordSuccs`, `wordSuccs_nil`, `wordSuccs_concat` |
| Lemma | `weakWordStep_imp_mem_τClosure_wordSuccs`, `mem_wordSuccs_imp_weakWordStep`, `weakWordStep_iff_mem_τClosure_wordSuccs` |
| Lemma | `word_challenge_building` |
| Lemma | `contrasimSetGame_sound` |
| Closure `F`, lift `C`, and Lemma (`R_is_in_F_of_R`) | `contrasimF`, `contrasimLift`, `subset_contrasimF` |
| Lemma | `contrasimF_action_succ`, `contrasimF_tau_succ` |
| Definition 10 (Defender strategy `f_C`) | `IsContrasimStrategy`, `contrasimStrategy`, `contrasimStrategy_isContrasimStrategy` |
| Lemma | `contrasimStrategy_retains_F` |
| Lemma | `isContrasimStrategy_complete`, `contrasimSetGame_complete` |
| Theorem (Section 4.2, main theorem) | `defenderWins_contrasimSetGame_iff_contrasimPreorder`, `contrasimilar_iff_defenderWins_both` |
| Examples 1–4 & Figures 1–2 | `phil_pp_weakSim_pc`, `phil_not_pc_weakSim_pp`, `phil_not_homWeakBisimilar`, `phil_contrasimilar`, `phil_defenderWins_pc_pp`, `phil_not_pc_contrasim_pl`, `phil_attackerWins_pc_pl`, `instable_singleStepContrasim`, `instable_not_contrasim`, `genInstable_boundedWordContrasim`, `genInstable_not_contrasim`, `tauFree_weakSim_but_not_contrasim` |
