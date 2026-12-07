# On the $p$-adic Valuation of a Hyperfactorial

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Luca Onnis's paper *"On the $p$-adic valuation of a hyperfactorial"* (`arXiv:2109.05616`).

## Source & Attribution

- **Title**: *On the $p$-adic valuation of a hyperfactorial*
- **Author(s)**: Luca Onnis
- **Copyright**: Copyright © 2021 Luca Onnis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.05616 (`arXiv:2109.05616v1`); arXiv math.NT (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalizable mathematical definitions, exact identities, de Polignac infinite-series expansions, asymptotic equivalences, limit theorems, and numerical evaluations in `arXiv:2109.05616` (Sections 1–4; Section 5 contains only illustrative graphs for $p = 2$) are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The hyperfactorial $H_f(n) = \prod_{k=1}^n k^k$ is modeled directly via `Nat.hyperfactorial` from `PaperLib.Data.Nat.Hyperfactorial`, and the $p$-adic valuation via Mathlib's `padicValNat`.

## Mathematical Overview & Module Structure

- **[`Papers.arxiv_2109_05616`](Papers/arxiv_2109_05616/)**: Root umbrella re-exporting all modules of the formalization.
- **[`ExactFormula.lean`](Papers/arxiv_2109_05616/ExactFormula.lean)** (Sections 1–3 & Numerical Examples):
  - Prime-power divisibility characterization `pow_dvd_hyperfactorial_iff` and maximal prime-power divisibility (`pow_padicValNat_hyperfactorial_dvd`, `not_pow_succ_padicValNat_hyperfactorial_dvd`).
  - Weighted sum expansions `padicValNat_hyperfactorial_eq_sum_pow` ($v_p(H_f(n)) = \sum_{k=1}^n v_p(k^k)$) and `padicValNat_hyperfactorial_eq_sum` ($v_p(H_f(n)) = \sum_{k=1}^n k \, v_p(k)$).
  - Single-step prime-block identities `padicValNat_factorial_step_mul` and `padicValNat_hyperfactorial_add_prime`, leading to **Theorem 1** (`padicValNat_hyperfactorial_eq`, along with `padicValNat_hyperfactorial_add_eq`, `sum_padicValNat_factorial_mul_le`, and `intCast_padicValNat_hyperfactorial_eq`):
    $$v_p(H_f(n)) = p \Bigl\lfloor \frac{n}{p} \Bigr\rfloor v_p(n!) - p \sum_{i=1}^{\lfloor n/p \rfloor - 1} v_p((p i)!).$$
  - Expansion of de Polignac's formula (`padicValNat_hyperfactorial_eq_tsum`, `padicValNat_hyperfactorial_eq_tsum_mul`, `padicValNat_hyperfactorial_add_tsum_eq`, `padicValNat_hyperfactorial_eq_tsum_nat`, together with `summable_div_pow_pnat` and `summable_div_pow_sub_one_pnat`):
    $$v_p(H_f(n)) = p \Bigl\lfloor \frac{n}{p} \Bigr\rfloor \sum_{k=1}^{\infty} \Bigl\lfloor \frac{n}{p^k} \Bigr\rfloor - p \sum_{i=1}^{\lfloor n/p \rfloor - 1} \sum_{k=1}^{\infty} \Bigl\lfloor \frac{i}{p^{k-1}} \Bigr\rfloor.$$
  - Exact numerical evaluations from the paper: `padicValNat_two_hyperfactorial_10` ($v_2(H_f(10)) = 50$), `padicValNat_five_hyperfactorial_60` and `five_pow_465_dvd_hyperfactorial_60` ($v_5(H_f(60)) = 465$), and `padicValNat_seven_hyperfactorial_1000` ($v_7(H_f(1000)) = 82390$).
- **[`Asymptotics.lean`](Papers/arxiv_2109_05616/Asymptotics.lean)** (Section 4):
  - **Lemma 1** (`padicValNat_factorial_sub_isBigO_logb`, `padicValNat_factorial_isEquivalent`, `padicValNat_factorial_isEquivalent_add_isBigO`): $v_p(n!) = \frac{n}{p - 1} + O(\log_p n)$ and $v_p(n!) \sim \frac{n}{p - 1}$ as $n \to \infty$.
  - Explicit logarithmic error bound `abs_padicValNat_hyperfactorial_sub_sq_div_le` and **Theorem 2** (`padicValNat_hyperfactorial_isEquivalent` and `padicValNat_hyperfactorial_isEquivalent_sq`):
    $$v_p(H_f(n)) \sim \frac{n(n + p)}{2(p - 1)} \quad (n \to \infty).$$
  - Asymptotic ratio limits and square-root / quadratic equivalences:
    - `tendsto_padicValNat_factorial_div_hyperfactorial`: $\lim_{n \to \infty} \frac{v_p(n!)}{v_p(H_f(n))} = 0$.
    - `tendsto_padicValNat_factorial_sq_div_hyperfactorial`: $\lim_{n \to \infty} \frac{v_p(n!)^2}{v_p(H_f(n))} = \frac{2}{p - 1}$.
    - `padicValNat_factorial_isEquivalent_sqrt_hyperfactorial`: $v_p(n!) \sim \sqrt{\frac{2}{p - 1} v_p(H_f(n))}$.
    - `padicValNat_hyperfactorial_isEquivalent_factorial_sq`: $v_p(H_f(n)) \sim \frac{(p - 1) v_p(n!)^2}{2}$.
- **`## Formalization Notes`**: Statement discrepancies (`None.`).
