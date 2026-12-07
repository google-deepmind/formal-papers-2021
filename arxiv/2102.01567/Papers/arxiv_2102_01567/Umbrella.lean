module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaiwei Chen, Siva Theja Maguluri, Sanjay
   Shakkottai, Karthikeyan Shanmugam, "A Lyapunov Theory for Finite-Sample Guarantees of
   Asynchronous Q-Learning and TD-Learning Variants", arXiv:2102.01567 (v4),
   https://arxiv.org/abs/2102.01567. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_01567.Counterexamples
public import Papers.arxiv_2102_01567.Counterexamples.TDLambdaLag
public import Papers.arxiv_2102_01567.Counterexamples.TDLambdaLagMatrix
public import Papers.arxiv_2102_01567.MarkovianSA.Defs
public import Papers.arxiv_2102_01567.MarkovianSA.Drift
public import Papers.arxiv_2102_01567.MarkovianSA.StepSizes
public import Papers.arxiv_2102_01567.MoreauEnvelope
public import Papers.arxiv_2102_01567.RL.MDP
public import Papers.arxiv_2102_01567.RL.NStepTD
public import Papers.arxiv_2102_01567.RL.QLearning
public import Papers.arxiv_2102_01567.RL.QLearning.Operators
public import Papers.arxiv_2102_01567.RL.TDLambda
public import Papers.arxiv_2102_01567.RL.TDLambda.Operators
public import Papers.arxiv_2102_01567.RL.VTrace
public import Papers.arxiv_2102_01567.RL.VTrace.Operators

/-!
# Finite-Sample Guarantees of Asynchronous Q-Learning and TD-Learning Variants

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

* Zaiwei Chen, Siva Theja Maguluri, Sanjay Shakkottai, and Karthikeyan Shanmugam,
  *A Lyapunov Theory for Finite-Sample Guarantees of Asynchronous Q-Learning and TD-Learning
  Variants*, `arXiv:2102.01567v4` (2021).

## Scope

Re-exports the generalized Moreau envelope theory, Markovian stochastic approximation bounds
(constant, linear, and polynomial step sizes), finite-state MDP and Bellman machinery, finite-sample
convergence and sample-complexity theorems for asynchronous Q-learning, V-trace, on-policy
`n`-step TD, and on-policy `TD(λ)`, together with joint intended-domain non-vacuity inhabitation and
compiling counterexamples for the source discrepancies recorded in
`README.md#formalization-notes`. All declarations live inside `Papers.«arxiv-2102.01567»`.
-/

@[expose] public section

namespace Papers.arxiv_2102_01567

end Papers.arxiv_2102_01567
end
