# On the Infinitary van der Waerden Theorem (`arXiv:2106.14383v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shahram Mohsenipour's preprint *"On the infinitary van der Waerden Theorem"*
(`arXiv:2106.14383v3`, 248 lines, updated 26 July 2023), giving a direct combinatorial proof of the
uniform and variable-length infinitary van der Waerden theorems via iterated van der Waerden
intervals and nested infinite pigeonhole stabilization.

## Formalization Notes

All original theorem and proposition statements in `arXiv:2106.14383v3`
(`Infinitary_van_der_Waerden.tex`, 248 lines)—specifically the Introduction's finite-coloring
theorem (lines 68–70), Proposition 3.1 (lines 146–152), Theorem 3.2 (lines 183–188), and
Theorem 3.3 (lines 231–237)—hold mathematically as stated without modification and are formalized
in `Papers.arxiv_2106_14383`.

Below we note one strengthening in our proof of Proposition 3.1 and one minor indexing typo in an
intermediate formula inside the proof of Theorem 3.2 (`arXiv:2106.14383v3`):

1. **Stronger step bound in Proposition 3.1 (`Infinitary_van_der_Waerden.tex`, lines 146–152)**:
   - *Paper proof and statement*: Proposition 3.1 states step bounds $d_i \le W_1 \cdots W_i$ for
     $i = 1, \dots, n$, established in Section 3 using disjoint sub-blocks
     $J_i = \mathbb{T}^{i W_n \cdots W_1} \mathcal{I}(I, n)$ (yielding
     $d_{n+1} = W_1 \cdots W_n d^* \le W_1 \cdots W_{n+1}$ at lines 159 and 179).
   - *Lean formalization*: The inductive step in `Papers.arxiv_2106_14383.exists_mono_cube_in_iterInterval`
     uses unit-shifted windows
     $K_i := \mathbb{T}^i \mathcal{I}(I, n) \subseteq \mathcal{I}(I, n + 1)$ for
     $0 \le i < W_{n+1}$ (`Papers.arxiv_2106_14383.shiftFinset_iterInterval_subset_succ`,
     `Papers.arxiv_2106_14383.shiftFinset_shiftFinset_iterInterval`), which establishes the
     stronger step bound $1 \le d_r \le W_r$ for every $1 \le r \le n$. Since
     $W_r \le W_1 \cdots W_r$, this immediately implies Proposition 3.1's stated bound
     $d_r \le W_1 \cdots W_r$.

2. **Iterated-interval order index in the proof of Theorem 3.2 (`Infinitary_van_der_Waerden.tex`,
   line 189)**:
   - *Source expression*: Line 189 sets $J_1 = [1, W_1]$,
     $J_m^* = [1 + \max J_m, W_1 + \max J_m]$, and $J_{m+1} = \mathcal{I}(J_m^*, m)$, and applies
     Proposition 3.1 at dimension $m$ to obtain a monochromatic $m$-cube
     $A_m = \{e_m + j_1 l_{m1} + \cdots + j_m l_{mm} \mid 0 \le j_i \le k - 1\} \subseteq J_m$ for
     every $m \in \mathbb{N}$.
   - *Discrepancy and Lean verification*: With $J_{m+1} = \mathcal{I}(J_m^*, m)$, at $m = 1$ one has
     $J_2 = \mathcal{I}(J_1^*, 1) = J_1^*$, which has order $1$ (cardinality $W_1$) rather than
     order $2$ (cardinality $W_2 W_1$). For $k = 2, c = 2$ ($W_1 = 3$),
     $\mathcal{I}(J_1^*, 1) = [4, 6]$, and under the surjective $2$-coloring
     $4 \mapsto 1, 5 \mapsto 2, 6 \mapsto 1$ no positive integers $e_2, l_{21}, l_{22} \ge 1$ yield
     a monochromatic $2$-cube inside $\mathcal{I}(J_1^*, 1)$
     (`Papers.arxiv_2106_14383.not_exists_mono_two_cube_in_order_one_nextBaseInterval`).
   - *Resolution*: Defining $J_{m+1} = \mathcal{I}(J_m^*, m + 1)$
     (`Papers.arxiv_2106_14383.disjointIterInterval_succ`) gives $J_m$ order $m$ for every
     $m \ge 1$, so Proposition 3.1 applies directly at dimension $m$
     (`Papers.arxiv_2106_14383.exists_mono_cube_in_disjointIterInterval`) and completes the proof
     of Theorem 3.2 (`Papers.arxiv_2106_14383.infinitary_van_der_waerden`).

## Source & Attribution

- **Title**: *On the infinitary van der Waerden Theorem*
- **Author(s)**: Shahram Mohsenipour (School of Mathematics, Institute for Research in Fundamental
  Sciences (IPM), Tehran, Iran)
- **Copyright**: Copyright © 2021 Shahram Mohsenipour (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.14383 (`arXiv:2106.14383v3`, submitted 27 June 2021,
  updated 26 July 2023); arXiv math.CO (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2106_14383.lean` and
  `Papers/arxiv_2106_14383/*.lean`) and companion `README.md` are an AI-generated
  mathematical formalization adapted from `arXiv:2106.14383v3`. No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Mathematical Scope

Every original definition, notation, proposition, proof construction, and theorem in the compiled
source (`Infinitary_van_der_Waerden.tex`, v3, 248 lines) is proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Cited background (Section 2, Theorems 2.1–2.2)**: Section 2 recalls the Hales–Jewett theorem
  (Theorem 2.1) and the Carlson–Simpson theorem (Theorem 2.2) from Walters without proofs in the
  paper to motivate how the infinitary van der Waerden theorem relates to Carlson–Simpson. These
  cited background statements are intentionally omitted from this formalization; Section 3's
  elementary combinatorial proof does not depend on them. Passing remarks in Section 1 mentioning
  Justin–Pirillo uniformly recurrent infinite words and the Furstenberg–Weiss theorem are likewise
  historical motivation rather than numbered results of the paper.
- **Statement fidelity**: All original theorem and proposition statements in `arXiv:2106.14383v3`—the
  Introduction's arbitrary finite-coloring theorem, Proposition 3.1 (with the Lean unit-shift proof
  establishing the stronger step bound $d_r \le W_r$, implying $d_r \le W_1 \cdots W_r$),
  Theorem 3.2, and Theorem 3.3—hold as stated. See `## Formalization Notes` for details on the
  stronger step bound in Proposition 3.1 and the order-index note at line 189 in the proof of
  Theorem 3.2.

## Section-to-Module Mapping

| Paper section | Mathematical content | Module & main declarations |
|:--- |:--- |:--- |
| **Section 1 — Introduction** | Infinitary van der Waerden theorem for arbitrary finite colorings (lines 68–70); positive-integer intervals $I = [a, b]$, 1-based indexing $I[i] = a + i - 1$, cardinality $\lvert I \rvert$, additive shifts $\mathbb{T}^b A = \{a + b \mid a \in A\}$, color palette $[c] = \{1, \dots, c\}$, and van der Waerden numbers $W(k, c)$ | `Papers.arxiv_2106_14383.InfinitaryVanDerWaerden` (`infinitary_van_der_waerden_of_finite`, `infinitary_van_der_waerden_nat`); `Papers.arxiv_2106_14383.IteratedIntervals` (`posInterval`, `IsPosInterval`, `intervalElem`, `shiftIntSet`, `shiftFinset`, `colorPalette`, `colorPaletteEquivFin`, `vanDerWaerden_le_iff_posInterval`, `isLeast_vanDerWaerden_posInterval`) |
| **Section 2 — Arithmetic Progressions and the Carlson–Simpson Theorem** | Cited background statements from Walters without proofs in the paper: **Theorem 2.1** (Hales–Jewett) and **Theorem 2.2** (Carlson–Simpson) | *Intentionally omitted (cited background; Section 3's proof is independent of them)* |
| **Section 3 — Recursive intervals & Proposition 3.1** (lines 146–152) | Recursive sequences $W_1 = W(k, c)$, $c_n = c^{W_n \cdots W_1}$, $W_{n+1} = W(k, c_n)$; iterated intervals $\mathcal{I}(I, n, k, c)$, explicit $n = 2$ decomposition, $\lvert \mathcal{I}(I, n) \rvert = W_n \cdots W_1$, and shift identity $\mathbb{T}^b \mathcal{I}(I, n, k, c) = \mathcal{I}(\mathbb{T}^b I, n, k, c)$; **Proposition 3.1**: monochromatic $n$-cubes $\{a + j_1 d_1 + \cdots + j_n d_n \mid 0 \le j_i \le k - 1\} \subseteq \mathcal{I}(I, n)$ with $1 \le d_r \le W_r$ (implying $d_r \le W_1 \cdots W_r$) | `Papers.arxiv_2106_14383.IteratedIntervals` (`vdwProd`, `vdwSeq`, `colorCountSeq`, `iterInterval`, `iterInterval_two`, `isPosInterval_iterInterval`, `card_iterInterval`, `shiftFinset_iterInterval`, `exists_isPosInterval_shiftFinset_iterInterval`, `progCube`, `uniformProgCube`, `pnatProgCube`, `pnatUniformProgCube`, `exists_mono_cube_in_iterInterval`, `not_forall_exists_mono_cube_lt_vdwSeq_one`) |
| **Section 3 — Theorem 3.2** (lines 183–188) | Disjoint iterated intervals $J_m$ and $J_m^* = [1 + \max J_m, W_1 + \max J_m]$; nested infinite pigeonhole chain $S_0 \supseteq S_1 \supseteq \cdots$ and diagonal minima $s_n = \min S_n$; **Theorem 3.2**: monochromatic $n$-cubes of common color $\gamma \in [c]$ for all $n \in \mathbb{N}$ along fixed positive steps $d_1, d_2, \dots$ | `Papers.arxiv_2106_14383.InfinitaryVanDerWaerden` (`disjointIterInterval`, `nextBaseInterval`, `exists_mono_cube_in_disjointIterInterval`, `exists_antitone_infinite_pigeonhole_chain`, `exists_stabilized_pigeonhole_diagonal`, `infinitary_van_der_waerden`, `infinitary_van_der_waerden_with_bounds`) |
| **Section 3 — Theorem 3.3** (lines 231–237) | Variable-length sequences $k_1 \le k_2 \le \cdots$ ($k_n \ge 2$): variable-length van der Waerden intervals $\widetilde{\mathcal{I}}(I, n)$, variable-length Proposition 3.1, **Theorem 3.3** (and monotonicity-free generalization), finite-palette and `0`-indexed `ℕ` variants, and sharpness/non-vacuity witnesses | `Papers.arxiv_2106_14383.InfinitaryVanDerWaerden` (`varVdwProd`, `varVdwSeq`, `varColorCountSeq`, `varIterInterval`, `exists_mono_cube_in_varIterInterval`, `infinitary_van_der_waerden_seq`, `infinitary_van_der_waerden_seq_general`, `infinitary_van_der_waerden_seq_of_finite`, `infinitary_van_der_waerden_seq_nat`, `not_forall_infinitary_van_der_waerden_infinite_palette`) |

## Verification

Build and verify this formalization from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2106_14383
```
