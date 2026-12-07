# Formalization of *A DSA-like digital signature protocol* (`arXiv:2101.09494`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This package formalizes the cryptographic protocol, theorems, security analysis, asymptotic
complexity, and generalized `(n + 1)`-tuple extension from Leila Zahhafi and Omar Khadir,
*A DSA-like digital signature protocol* (`arXiv:2101.09494`), in Lean 4 (`v4.36.0`). All results
are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in `namespace Papers.arxiv_2101_09494`.

## Source & Attribution

- **Title**: *A DSA-like digital signature protocol*
- **Author(s)**: Leila Zahhafi, Omar Khadir
- **Copyright**: Copyright © 2021 Leila Zahhafi, Omar Khadir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.09494v1 (`arXiv:2101.09494v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- [Papers/arxiv_2101_09494.lean](Papers/arxiv_2101_09494/): root export module.
- [Defs.lean](Papers/arxiv_2101_09494/Defs.lean): modular division (`modDiv`), domain keys (`PublicKey`, `KeyPair`,
  `KeyPair.ofPrimitiveRoot`), standard DSA (`DSASignature`, `dsaSign`, `DSAVerifies`), the
  proposed 3-parameter scheme (`Signature`, `signTriple`, `verifyU1`, `verifyU2`, `verifyU3`,
  `verifyValue`, `Verifies`), and the generalized `(n + 1)`-tuple scheme (`GenSignature`,
  `genSignPrefix`, `genSignLast`, `signGenTuple`, `genVerifyValue`, `GenVerifies`).
- [Protocol.lean](Papers/arxiv_2101_09494/Protocol.lean): standard DSA soundness (`dsaSign_verifies`) and nonce-reuse key
  recovery (`dsa_nonce_reuse_recovers_secret`), verification congruence equivalence
  (`verifies_iff_modEq`), Theorem 1 constructive soundness (`signTriple_verifies`), subgroup-sum
  non-divisibility (`PublicKey.sum_alpha_pow_mod_p_not_dvd_q`), sharp existential Theorem 1
  (`theorem_one_exists_of_nondegenerate`, `theorem_one_exists_of_le_cubic`), and boundary
  counterexamples (`keyPairModThreeTwo`, `no_signature_mod_three_two`, `keyPairModThirteenThree`,
  `all_nontrivial_alpha_pow_dvd_three_mod_thirteen`, `signTriple_mod_thirteen_three_not_verifies`).
- [Generalization.lean](Papers/arxiv_2101_09494/Generalization.lean): Section 3.6 Theorem 2 constructive soundness
  (`signGenTuple_verifies`), `n = 2` specialization (`genVerifyValue_two_eq`,
  `genVerifies_two_iff`, `signGenTuple_two_eq`), sharp existential Theorem 2 for all `n ≥ 2`
  (`theorem_two_exists_of_nondegenerate`, `theorem_two_exists_of_le_cubic`), Remark 2
  inner-product formula (`remark2VecU`, `remark2VecV`, `remark2_dotProduct_eq`,
  `remark2_genSignLast_eq_dotProduct`), and boundary counterexamples
  (`no_genSignature_two_mod_three_two`, `signGenTuple_mod_thirteen_three_not_verifies`).
- [SecurityAndComplexity.lean](Papers/arxiv_2101_09494/SecurityAndComplexity.lean): Section 3.4 Attacks 1–5
  (`attack1_secret_key_dlog_eq`, `attack2_fix_rs_dlog_eq`, `attack2_fix_rs_verifies_of_eq`,
  `attack2_fix_rt_eq`, `attack2_fix_st_eq`, `attack3_nonce_reuse_recovers_l`,
  `attack3UnderdeterminedEquiv`, `attack3_underdetermined_card`,
  `attack4SystemSolutionEquiv`, `attack4_system_solution_card`, `attack4_unique_secret_key`,
  `attack5Signature`, `attack5Message`, `attack5_existential_forgery`), Section 3.5 asymptotic
  complexity (`totalTime`, `complexity_isBigO_log_cubed`, `complexity_isBigO_log_sq_add_cubed`),
  intended-domain witnesses on `(p, q) = (23, 11)` (`keyPairModTwentyThreeEleven`,
  `witness_dsa_verifies`, `witness_theorem_one_verifies`, `witness_theorem_two_n3_verifies`,
  `witness_attack5_forgery`, `witness_attack1_mod_q_counterexample`), and the Section 3.3 Example
  hash check (`example_section3_hash_discrepancy`).

## Source-to-Lean Correspondence

All line numbers refer to the compiled body (`main.tex:1-567`) of `arXiv:2101.09494`.

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2101_09494.*`) |
| :--- | :--- |
| §2.1 & §3.1 Keys production (`L148-156`, `L194-203`) | `PublicKey`, `KeyPair`, `KeyPair.ofPrimitiveRoot` |
| §2.2–2.3 Standard DSA signing & verification (`L158-173`) | `DSASignature`, `dsaSign`, `dsaVerifyValue`, `DSAVerifies`, `dsaSign_verifies` |
| §2.4 Standard DSA nonce-reuse attack (`L183-184`) | `dsa_nonce_reuse_recovers_secret` |
| §3.2–3.3 Signature eq. (1)–(2) & verification (`L212-250`) | `Signature`, `verifyU1`, `verifyU2`, `verifyU3`, `verifyValue`, `Verifies`, `verifies_iff_modEq`, `signTriple` |
| §3.2 Theorem 1 (`L217-232`) | `signTriple_verifies`, `exists_k_signTriple_t_ne_zero`, `theorem_one_exists_of_nondegenerate`, `theorem_one_exists_of_le_cubic` |
| §3.3 Numerical example (`L258-302`) | `example_section3_hash_discrepancy` (plus intended-domain witness `witness_theorem_one_verifies`) |
| §3.4 Attack 1 (`L308-314`) | `attack1_secret_key_dlog_eq`, `witness_attack1_mod_q_counterexample` |
| §3.4 Attack 2(i)–(iii) (`L315-329`) | `attack2_fix_rs_dlog_eq`, `attack2_fix_rs_verifies_of_eq`, `attack2_fix_rt_eq`, `attack2_fix_st_eq` |
| §3.4 Attack 3 (`L330-334`) | `attack3_nonce_reuse_recovers_l`, `attack3UnderdeterminedEquiv`, `attack3_underdetermined_card` |
| §3.4 Attack 4 (`L335-353`) | `attack4SystemSolutionEquiv`, `attack4_system_solution_card`, `attack4_unique_secret_key` |
| §3.4 Attack 5 (`L354-370`) | `attack5Signature`, `attack5Message`, `attack5_existential_forgery`, `witness_attack5_forgery` |
| §3.5 Complexity eqs. (3)–(4) (`L384-404`) | `totalTime`, `complexity_isBigO_log_cubed`, `complexity_isBigO_log_sq_add_cubed` |
| §3.6 Generalized protocol eqs. (5)–(6) (`L410-427`) | `GenSignature`, `genSignPrefix`, `genSignLast`, `signGenTuple`, `genVerifyValue`, `GenVerifies`, `genVerifies_iff_modEq` |
| §3.6 Theorem 2 & eq. (7) (`L428-453`) | `signGenTuple_verifies`, `genVerifies_two_iff`, `signGenTuple_two_eq`, `theorem_two_exists_of_nondegenerate`, `theorem_two_exists_of_le_cubic` |
| §3.6 Remark 2 (`L459-466`) | `remark2VecU`, `remark2VecV`, `remark2_dotProduct_eq`, `remark2_genSignLast_eq_dotProduct` |

Informal cryptographic discussions with no formal mathematical claim (Section 1 historical survey,
Attack 6 informal comparison at `main.tex:371-377`, Remark 1 open question at `main.tex:380-383`,
and Section 4 conclusion) are outside theorem scope.

## Formalization Notes

1. **Boundary non-degeneracy conditions in Theorem 1 (`main.tex:217-232`) and Theorem 2
   (`main.tex:410-453`, `arXiv:2101.09494`)**:
   - Section 3.1 specifies concrete cryptographic bit-length bounds (`2^{t-1} < q < 2^t` with
     `t ∈ {160, 256, 384, 512}`, which exclude `q = 2`) that `KeyPair` abstracts away to arbitrary
     primes `p, q` with `q ∣ p - 1`. In contrast, Section 3.6 states Theorem 2 directly for
     arbitrary primes `p, q` with `q ∣ p - 1`, `n ≥ 2`, and `h(m) ∈ {1, ..., q}` without bit-length
     bounds, without excluding `q = 2` or degenerate subgroups where every nontrivial power
     `α^l mod p` is divisible by `q`. As proved in `no_signature_mod_three_two` and
     `no_genSignature_two_mod_three_two`, for the valid key pair `(p, q, α, x, y) = (3, 2, 2, 1, 2)`
     (`keyPairModThreeTwo`) and `h(m) = 2 ∈ {1, 2}`, no triple `(r, s, t)` with `0 < r < 3` and
     `0 < s, t < 2` satisfies eq. (1) / eq. (5) at `n = 2`.
   - Even for odd prime `q`, Alice's explicit formula (2) / (7) (where `main.tex:450` compiles as
     equation (7), though the LaTeX source duplicates the equation label from eq. (6) at
     `main.tex:424`) requires choosing `0 < l < q` (`0 < k_n < q`) such that
     `s = (α^l mod p) mod q ≠ 0` and `t ≠ 0` (`r_n ≠ 0` and `r_{n+1} ≠ 0`). At
     `(p, q, α, x, y) = (13, 3, 3, 1, 3)` (`keyPairModThirteenThree`), both nontrivial powers
     `3^1 = 3` and `3^2 = 9` are divisible by `3`, so Alice's construction never produces
     `0 < s < 3` (`all_nontrivial_alpha_pow_dvd_three_mod_thirteen`,
     `signTriple_mod_thirteen_three_not_verifies`, `signGenTuple_mod_thirteen_three_not_verifies`).
   - Conversely, we prove constructively that for every `0 < l < q` yielding `s ≠ 0` and `t ≠ 0`,
     Alice's formulas verify unconditionally (`signTriple_verifies`, `signGenTuple_verifies`), and
     that whenever `3 ≤ q` and `∃ l ∈ {1, ..., q - 1}` with `(α^l mod p) mod q ≠ 0` (which holds
     unconditionally whenever `2 * p ≤ q ^ 2 * (q - 1)` by
     `PublicKey.exists_l_alpha_pow_mod_q_ne_zero_of_le_cubic`), a valid signature always exists for
     every `n ≥ 2` and every `h(m)` (`theorem_one_exists_of_nondegenerate`,
     `theorem_two_exists_of_nondegenerate`).

2. **Modulus in Attack 1 (`main.tex:311-313`, `arXiv:2101.09494`)**:
   - The printed equation in Attack 1 writes `a^x ≡ b [q]` with `a = α^{r/t} mod p` and
     `b = s * α^{-h(m)/t} * r^{-s/t} mod p`. Because `α^{u₁} * y^{u₂} * r^{u₃} mod p` is only
     congruent to `s` modulo `q` rather than equal to `s` modulo `p` (and modular reduction mod `p`
     does not commute with reduction mod `q`), `a^x ≡ b [MOD q]` need not hold on a valid
     signature. On `(p, q, α, x, y) = (23, 11, 2, 3, 8)` with `h(m) = 7, k = 4, l = 4`
     (`r = 16, s = 5, t = 5`, where `α^4 mod 23 = 16 ≥ 11`), `witness_attack1_mod_q_counterexample`
     proves that `(r, s, t)` verifies while `a^x % 11 = 8 ≠ 3 = b % 11`. The exact algebraic
     identity holds modulo `p` with `z = α^{u₁} * y^{u₂} * r^{u₃}` (`attack1_secret_key_dlog_eq`).

3. **Subgroup hypothesis and modulus in Attack 2 (`main.tex:315-329`, `arXiv:2101.09494`)**:
   - **Subgroup hypothesis in Attack 2(i)–(ii)**: When fixing `(r, s)` to solve for `t` (Attack
     2(i)) or fixing `(r, t)` to solve for `s` (Attack 2(ii)), factoring `t' = 1 / t mod q` out of
     `r^{s/t mod q}` requires `r` to lie in the order-`q` subgroup of `(ℤ/pℤ)ˣ`, i.e.,
     `(sig.r : ZMod p) ^ q = 1`. This holds automatically for honestly generated `r = α^k mod p`,
     but not for an arbitrary `0 < r < p`. Accordingly, `attack2_fix_rs_dlog_eq`,
     `attack2_fix_rs_verifies_of_eq`, and `attack2_fix_rt_eq` assume `(sig.r : ZMod p) ^ q = 1`.
   - **Modulo-`p` repair in Attack 2(iii)**: For fixing `(s, t)` and solving for `r`, the paper
     prints the congruence `a^r * r^b ≡ c [q]` with `a = y^{1/t} mod p`, `b = s / t mod q`, and
     `c = s * α^{-h(m)/t} mod p`. As in Attack 1, modular reduction modulo `p` does not commute
     with reduction modulo `q`, so the printed modulo-`q` congruence need not hold;
     `attack2_fix_st_eq` formalizes the exact modulo-`p` algebraic identity in `ZMod p`.

4. **Printed hash value in the Section 3.3 numerical example (`main.tex:258-302`, `arXiv:2101.09494`)**:
   - Line 286 prints `h(m) = 123456789`, while the accompanying values `q`, `t` (`main.tex:294`),
     and `u₁` (`main.tex:296`) satisfy `(u₁ * t) mod q = 123456789123456789123456789 ≠ 123456789`,
     verified in `example_section3_hash_discrepancy`. Note also that the printed parameter `g`
     (`main.tex:267-271`, from RFC 6979) has order `q` rather than `p - 1` modulo `p`, though
     `α = g^((p-1)/q) mod p` still generates the order-`q` subgroup since `gcd((p-1)/q, q) = 1`.
