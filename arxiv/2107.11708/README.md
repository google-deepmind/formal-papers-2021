# Large-Scale Algebraic Riccati Equations with High-Rank Nonlinear Terms and Constant Terms (`arXiv:2107.11708v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the factorized structure-preserving doubling algorithm (FSDA) for large-scale discrete-time algebraic Riccati equations (DAREs) with banded-plus-low-rank coefficient matrices, covering the convergence analysis, factor/kernel deflation, partial truncation and compression (PTC), and residual evaluation/termination criteria from `HrGH.tex`.

## Formalization Notes

The notes below record verified statement discrepancies identified while formalizing Bo Yu and Ning Dong, *Large-Scale Algebraic Riccati Equations with High-Rank Nonlinear Terms and Constant Terms* (`arXiv:2107.11708v1`, compiled `HrGH.tex`, ending at `\end{document}` on line 1959). All counterexamples and amended statements are formally verified in Lean 4 under standard Lean axioms in [`ErrataConvergence.lean`](Papers/arxiv_2107_11708/ErrataConvergence.lean) and [`Errata.lean`](Papers/arxiv_2107_11708/Errata.lean).

---

### 1. Corollary 2.2 (`HrGH.tex` lines 545–564): Banded/Low-Rank Rates and Growing Factor Dimensions

#### Literal statement
Under Theorem 2.1 (`X, Y > 0` solving DARE and dual DARE, `ρ(S) < 1`, `ρ(T) < 1`) with splittings `X = D^X + L^X K^X (L^X)ᵀ` and `Y = D^Y + L^Y K^Y (L^Y)ᵀ`, Corollary 2.2 states:
1. `limsup_{k → ∞} \|L_{1,k}^A K_k^A (L_{2,k}^A)ᵀ\|^{1/2^k} ≤ ρ(T)` (`HrGH.tex` line 548).
2. `D_k^H → D^X` and `D_k^G → D^Y` with quadratic rates `ρ(S)^2` and `ρ(T)^2` (lines 550–555).
3. `L_k^H → L^X`, `L_k^G → L^Y`, `K_k^H → K^X`, and `K_k^G → K^Y` entrywise with rates `ρ(S)^2` and `ρ(T)^2` (lines 550, 556–563).

#### Discrepancies
1. **Closed-loop rate on `L_{1,k}^A K_k^A (L_{2,k}^A)ᵀ`**: Even when `D_0^A = A_0`, `A_k = (I + G_k X) S^{2^k}` is governed by `S`, while `A_k - D_k^A` mixes the full closed-loop matrix `S` and the banded closed-loop matrix `S_D` (recall `ρ(S) = ρ(T)` whenever `ρ(S) < 1` and `ρ(T) < 1`, yet the un-banded residual still depends on `S_D`).
2. **Independent banded iteration**: As observed in Remark 2.1 (`HrGH.tex` line 512), `(D_k^A, D_k^G, D_k^H)` runs standard SDA on `(D_0^A, D_0^G, D_0^H)` independently of the low-rank factors `L_{10}^A, L_{20}^A`. Consequently, `D_k^H → X_D` and `D_k^G → Y_D` (the banded DARE/dual-DARE solutions), which need not equal `D^X` and `D^Y`, and `D_k^A` converges at rate `ρ(S_D)` rather than `ρ(S)`. In fact, `L_{1,k}^A K_k^A (L_{2,k}^A)ᵀ = A_k - D_k^A` decays at rate `max(ρ(S), ρ(S_D))`, and `L_k^H K_k^H (L_k^H)ᵀ` converges to `X - X_D` at rate `max(ρ(S)^2, ρ(S_D)^2)` (and similarly `max(ρ(T)^2, ρ(T_D)^2)` for `G`).
3. **Growing factor and kernel dimensions**: In the un-deflated FSDA recursion of Section 2.1 (Eq. (13)–(22)), column counts grow at least exponentially with `k`, so `L_k^H`, `L_k^G`, `K_k^H`, and `K_k^G` do not have fixed dimensions matching `L^X, L^Y, K^X, K^Y`.
4. **Minor notation misprints**: Lines 542, 546, 548, and 567 omit the transpose on `L_{2,k}^A` in `L_{1,k}^A K_k^A (L_{2,k}^A)^\top`, and line 550 prints "The banded sequences `{L_k^H}`, `{L_k^G}`" in place of `{D_k^H}`, `{D_k^G}`.

#### Lean counterexample & amended theorem
* **Counterexample** (`cor22WitnessInit`, `cor22Witness_hypotheses`, `cor22_counterexample` in [`ErrataConvergence.lean`](Papers/arxiv_2107_11708/ErrataConvergence.lean)): A non-degenerate `2 × 2` rank-`1` system (`D_0^A = diag(2, 40/401)` invertible, `A_0 = diag(0, 40/401) ≠ 0`, `G_0 = H_0 = diag(1, 399/401) > 0`) with stabilizing solutions `X = Y = I_2 > 0` (`S = T = diag(0, 1/20)`, `ρ(S) = ρ(T) = 1/20 < 1`) and banded stabilizing solutions `X_D = Y_D = diag(2 + √5, 1) > 0` (`S_D = T_D = diag((3 - √5)/2, 1/20)`, `ρ(S_D) = ρ(T_D) = (3 - √5)/2 ∈ (3/8, 1/2)`), where `D_k^H → X_D ≠ X` (`(X_D) 0 0 = 2 + √5 > 1 = X 0 0`), `ρ(S)^2 = 1/400 < 9/64 < ((3 - √5)/2)^2 ≤ limsup_{k→∞} ‖D_k^H - D_X‖_1^{1/2^k}` for *every* `2 × 2` matrix `D_X` (and likewise `ρ(T)^2 = 1/400 < 9/64 < ((3 - √5)/2)^2 ≤ limsup_{k→∞} ‖D_k^G - D_Y‖_1^{1/2^k}` for every `2 × 2` matrix `D_Y`), while `ρ(T) = 1/20 < 3/8 < (3 - √5)/2 ≤ limsup_{k→∞} ‖L_{1,k}^A K_k^A (L_{2,k}^A)ᵀ‖_1^{1/2^k}`, and `(fsdaDims 1 k)` grows strictly at every step.
* **Amended statements**: `cor22_repaired` (including Loewner monotonicity of `D_k^H, D_k^G` and all six linear/quadratic `limsup` root bounds) in [`ErrataConvergence.lean`](Papers/arxiv_2107_11708/ErrataConvergence.lean), together with `sdaSeq_A_decay_of_realSpectralRadius_lt_one`, `fsda_lowRankA_decay`, `fsda_lowRankH_tendsto_and_decay`, `fsda_lowRankG_tendsto_and_decay`, and `fsdaBandedSeq_convergence` in [`Convergence.lean`](Papers/arxiv_2107_11708/Convergence.lean).

---

### 2. Appendix A (`HrGH.tex` lines 1467, 1483, 1498, 1511, 1557, 1572): `k = 2` Factor Subscripts

#### Literal statements
1. In the expanded forms of `L_2^G`, `L_2^{Gd}`, `L_{12}^A`, and `L_{12}^{Ad}` (lines 1467, 1483, 1498, 1511), the factor `D_1^{AGHG} L_1^H` is printed as `[D_1^{AGHG} L_{20}^A, D_1^{AGHG} D_0^{A^⊤ GHG} L_{10}^A]` instead of `[D_1^{AGHG} L_{20}^A, D_1^{AGHG} D_0^{A^⊤ HGH} L_{10}^A]`.
2. In `L_{22}^A` (line 1557), the rightmost block is printed as `D_1^{A^⊤ HG} D_0^{A^⊤ HG} L_{10}^A`, and in `L_{22}^{Ad}` (line 1572), the remaining last block is printed as `D_1^{AGH} D_0^{AGH} L_{10}^A`, whereas `L_{21}^A = [L_{20}^A, D_0^{A^⊤ HG} L_{20}^A]` gives `D_1^{A^⊤ HG} D_0^{A^⊤ HG} L_{20}^A`.

#### Lean counterexample & amended definitions
* **Counterexample** (`appAWitnessInit`, `appendixA_typo_GHG_vs_HGH`, `appendixA_typo_L22A` in [`Errata.lean`](Papers/arxiv_2107_11708/Errata.lean)): Evaluated on a non-degenerate `2 × 2` diagonal witness (`D₀^G ≠ D₀^H`, `L₁₀^A ≠ L₂₀^A`), showing `appALitDeflateL2G ≠ appARepDeflateL2G` and `appALitDeflateL22A ≠ deflateL22A ...`.
* **Amended definitions**: `deflateL2G`, `deflateL12A`, and `deflateL22A` in [`Deflation.lean`](Papers/arxiv_2107_11708/Deflation.lean).

---

### 3. Section 3 & Appendix B (`HrGH.tex` lines 719–724, 742, 1596, 1653): `k ≥ 3` Shift-1 Column Range

#### Literal statement
For `k ≥ 3`, Section 3 (lines 719–724, 742) and Appendix B (lines 1596, 1653) specify shifting columns
$$L_{k-1}^G(:, (k-1)m^a + 1 : m_{k-1}^g - m^a) \longrightarrow L_{1,k-1}^A(:, 1 : m_{k-1}^g - k m^a)$$
(and analogously for `L_{k-1}^H`, `L_{2,k-1}^A`, and `K_{k-1}^G`).

#### Note
After step `k - 1`, `L_{k-1}^G` has `(k - 2) m^a` columns in its linear-growth prefix `L_{k-1}^G(1)`, followed by `m_{k-1}^g - (k - 1) m^a` middle columns `L_{k-1}^G(2) = L_{1,k-1}^A(1)`, and `m^a` trailing columns `L_{k-1}^G(3)`. Using `(k - 1) m^a + 1` as the start index:
* Underflows when `m_{k-1}^g < k m^a` (e.g., `k = 3`, `m^a = 2`, `m_2^g = 5 < 6`), and
* When `m_{k-1}^g ≥ k m^a`, drops the first `m^a` middle columns `[(k-2)m^a + 1 : (k-1)m^a]` from the overlap with `L_{1,k-1}^A(:, 1 : m^a)`, breaking both `L_k^{Gd} P^\top = L_k^G` and quadratic reconstruction `L_k^{Gd} K_k^{Gd} (L_k^{Gd})^\top = L_k^G K_k^G (L_k^G)^\top`.

The valid Shift-1 map shifts `L_{k-1}^G(:, (k-2)m^a + 1 : m_{k-1}^g - m^a)` (of width `m_{k-1}^g - (k-1)m^a`) onto `L_{1,k-1}^A(:, 1 : m_{k-1}^g - (k-1)m^a)` (and symmetrically for `H`).

#### Lean counterexample & amended theorem
* **Counterexamples** (`sec3_shift1_counterexample_underflow`, `sec3_shift1_counterexample_nonempty` in [`Errata.lean`](Papers/arxiv_2107_11708/Errata.lean)): Demonstrates both the `m_2^g = 5 < 6` underflow at `k = 3, m^a = 2` and explicit non-reconstruction at `m_2^g = 7 ≥ 6` on `errataFinFourInit`.
* **Formalized statement**: `sec3_shift1_repaired` in [`Errata.lean`](Papers/arxiv_2107_11708/Errata.lean) and `deflateMapGenG`, `deflateKernelGenG_reconstruct`, `deflateKernelGenG_mkKernelGenG_overlay_entry`, `deflateKernelGenG_mkKernelGenG_offDiag_overlay_entry`, `deflateKernelGenA_mkKernelGenA_col_overlay_entry`, `deflateKernelGenA_mkKernelGenA_row_overlay_entry` in [`DeflationGen.lean`](Papers/arxiv_2107_11708/DeflationGen.lean).

---

### 4. Section 4 (`HrGH.tex` line 961 Eq. (27), plus lines 815, 823, 831, 915, 941, 967): PTC Kernel and Notation

#### Literal statement
Eq. (27) (`HrGH.tex` line 961) defines the compressed kernel for `A_k` as
$$K_k^{Adt} := \widehat{U}_{1,k}^A K_k^{Hd} (\widehat{U}_{2,k}^A)^\top \in \mathbb{R}^{m_k^g \times m_k^h}$$
with `\widehat{U}_{1,k}^A = U_k^G \oplus I_{m^a}` and `\widehat{U}_{2,k}^A = U_k^H \oplus I_{m^a}`.

#### Discrepancies
1. **Wrong kernel and incompatible dimensions**: `\widehat{U}_{1,k}^A` has `(m^{g(2)}_k + m^a)` columns (`(k-2)m^a` fewer than `K_k^{Hd}`, which has size `(n_{\mathrm{lin}} + m^{h(2)}_k + m^a)`), so `\widehat{U}_{1,k}^A K_k^{Hd} (\widehat{U}_{2,k}^A)^\top` fails matrix dimension conformability whenever `n_{\mathrm{lin}} > 0` (`k ≥ 3`) or `m_k^{g(2)} ≠ m_k^{h(2)}`. Moreover, even at `k = 2` (or `n_{\mathrm{lin}} = 0`, `m^{g(2)} = m^{h(2)}`), where dimensions accidentally agree, substituting `K_k^{Hd}` for `K_k^{Ad}` produces the wrong compressed kernel and breaks `A_k` low-rank reconstruction. Finally, the output dimension is `(r_k^g + m^a) \times (r_k^h + m^a) = m_k^{a_1} \times m_k^{a_2}`, not `m_k^g \times m_k^h`. The faithful formula is `K_k^{Adt} := \widehat{U}_{1,k}^A K_k^{Ad} (\widehat{U}_{2,k}^A)^\top`.
2. **Additional notation misprints in Section 4**:
   * Line 823 prints `D_0^{A^\top GH} L_{10}^A` in `L_k^{Hd}(1)` instead of `D_0^{AGH} L_{10}^A`, and lines 815, 823, 831 write `D_i^{A^\top GH}` rather than `D_i^{A^\top HG}` (Section 2.1).
   * Line 915 prints `D_{k+1}^{AGHG} L_{2,k}^{Adt}` in `L_{k+1}^G` instead of `D_k^{AGHG} L_{2,k}^{Adt}`.
   * Line 941 prints `Q_{k+1}^G` in `L_{k+1}^{Hdt}` instead of `Q_{k+1}^H`.
   * Line 967 prints `L_k^{Gdt}` twice (second occurrence should be `L_k^{Hdt}`) and writes product index bounds `k - 2` / `k - 3` differing by `1` from the three-part decompositions on lines 831 and 839.

#### Lean counterexamples & amended theorem
* **Counterexamples** (`sec4_kdtgha_dim_mismatch`, `sec4WitnessDf`, `sec4_kdtgha_lit_counterexample` in [`Errata.lean`](Papers/arxiv_2107_11708/Errata.lean)): Proves `m2 + ma ≠ nlin + m2 + ma` whenever `0 < nlin` and exhibits an explicit `4 × 4` witness (`nlin = 0, m2 = 2, ma = 1`) where replacing `K_k^{Ad}` with `K_k^{Hd}` fails both kernel equality and low-rank reconstruction.
* **Amended theorems**: `sec4_kdtgha_repaired` in [`Errata.lean`](Papers/arxiv_2107_11708/Errata.lean) and `ptc_exact_reconstruction` (generalized to `AsymDeflatedFactors N nlin m2G m2H ma` with `m2G ≠ m2H`) in [`PTC.lean`](Papers/arxiv_2107_11708/PTC.lean).

---

### 5. Section 5 (`HrGH.tex` lines 1179, 1228, plus lines 1177, 1264, 1274–1275, 1289): Residual Deflation and Algorithm Misprints

#### Literal statements
1. After merging the leading `L_{20}^A` block of `L_k^R` into the leading `m^a` columns of `L_k^H` (`HrGH.tex` line 1179), line 1228 specifies the deflated lower-right block `\widehat{K}_k^{A^\top HGHA}` of `K_k^{Rd}` as agreeing with `K_k^H` everywhere except `\widehat{K}_k^{A^\top HGHA}(1:m^a, 1:m^a) = \widetilde{K}_k^{A^\top HGHA} - K_k^H(1:m^a, 1:m^a)`.
2. Line 1179 states that `L_{20}^A` can be shifted to `L_k^H(:, 1:m^a)` at iteration `k`.
3. Minor misprints appear in Eq. (30) (line 1177: `\|I + D_0^H D_k^H\|` instead of `\|I + D_0^G D_k^H\|`), Algorithm FSDA Step 4 (line 1264: `K_k^G, K_k^G, K_k^G` instead of `K_k^G, K_k^H, K_k^A`), Steps 11–12 (lines 1274–1275: `B_RRes < tol`, `LR_RRes < tol` instead of `\epsilon_b`, `\epsilon_l`), and Remark 5.1 (1) (line 1289: `D_k^G, D_k^G, D_k^G` instead of `D_k^G, D_k^H, D_k^A`).

#### Discrepancies
1. **Sign in `\widehat{K}_k^{A^\top HGHA}`**: In the un-deflated kernel `K_k^R` of Eq. (28) (line 1155), the `(4, 4)` block is `-K_k^H`. Merging `L_{20}^A` into `L_k^H(:, 1:m^a)` therefore leaves `-K_k^H` (negative sign) outside `(1:m^a, 1:m^a)` and `\widetilde{K}_k^{A^\top HGHA} - K_k^H(1:m^a, 1:m^a)` on `(1:m^a, 1:m^a)`:
   $$\widehat{K}_k^{A^\top HGHA} = -K_k^H + \mathrm{diag}(\widetilde{K}_k^{A^\top HGHA}, 0).$$
   Using `+K_k^H` outside `(1:m^a, 1:m^a)` violates `dareResidual(H_k) = D_k^R + L_k^{Rd} K_k^{Rd} (L_k^{Rd})^\top`.
2. **Column-shift scope beyond `k = 1`**: At step `k = 1`, `L_1^H = [L_{20}^A, D_0^{A^\top HGH} L_{10}^A]` indeed starts with `L_{20}^A`, so the residual deflation works identically (`fsdaStepOne_dareResidual_deflated_of_posSemidef`). For `k ≥ 2` under deflation and PTC, however, the `(1:m^a)` columns of `L_k^{Hd}` / `L_k^{Hdt}` begin with `D_0^{A^\top HGH} L_{10}^A ≠ L_{20}^A` (whereas `L_{20}^A` was merged into the middle block `L_k^{Hd}(2)` and compressed by `Q_k^H`), so shifting `L_{20}^A` onto `L_k^H(:, 1:m^a)` no longer preserves `L_k^R K_k^R (L_k^R)^\top`. At `k ≥ 2`, QR compression applies directly to the un-shifted residual factor `resLR` with kernel `resKR` (`dareResidual_frobNorm_le_of_unshifted_termination`).

#### Lean counterexamples & amended theorem
* **Counterexamples** (`sec5_sign_counterexample`, `sec5_colShift_k2_counterexample` in [`Errata.lean`](Papers/arxiv_2107_11708/Errata.lean)): Constructs a non-degenerate `Fin 4` positive-definite state (`dH = 6 I_4`, `lH = [L_{20}^A, L_{10}^A]`, `kH = I_4`) on `errataFinFourInit` violating residual reconstruction under `+K_k^H`, and proves `(colBlock lH2d 0) = D_0^{A^\top HGH} L_{10}^A ≠ L_{20}^A` at `k = 2`.
* **Amended theorems**: `sec5_residual_deflation_repaired` in [`Errata.lean`](Papers/arxiv_2107_11708/Errata.lean) and `resKRd`, `resLR_mul_resKR_eq_deflated`, `dareResidual_eq_resBand_add_resLRd_of_posSemidef`, `fsdaStepOne_dareResidual_deflated_of_posSemidef`, `dareResidual_frobNorm_le_of_unshifted_termination` in [`Residual.lean`](Papers/arxiv_2107_11708/Residual.lean).

## Source & Attribution

- **Title**: *Large-Scale Algebraic Riccati Equations with High-Rank Nonlinear Terms and Constant Terms*
- **Author(s)**: Bo Yu, Ning Dong
- **Copyright**: Copyright © 2021 Bo Yu, Ning Dong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2107.11708v1 (`arXiv:2107.11708v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: Every declaration in `Papers/arxiv_2107_11708/` is isolated inside `namespace Papers.arxiv_2107_11708` and exported through [`Papers/arxiv_2107_11708.lean`](Papers/arxiv_2107_11708/).
- **Canonical carriers reused**: Banded matrix sparsity (`Matrix.IsBanded`), discrete Schur stability (`Matrix.IsSchurStable`), Loewner limits (`Matrix.loewnerLim`), operator norms (`Matrix.l1OpNorm`, `Matrix.linftyOpNorm`), Gelfand real spectral radius (`Matrix.realSpectralRadius`), Woodbury capacitance invertibility (`Matrix.isUnit_one_add_mul_iff`, `Matrix.one_add_mul_inv_mul_eq`), and thin column-pivoted QR (`Matrix.IsUnitaryCols`, `Matrix.exists_thin_cpqr_factorization`).
- **Compiled `.tex` scope & missing figure files**: `HrGH.tex` compiles Sections 1–5 and Appendices A–C (ending at `\end{document}`, line 1959; no Section 6 exists in the compiled source despite a passing mention in the introduction).
  - Eight image paths referenced in Section 3 (`KG2.png`, `KG21.png`, `KA2.png`, `KA21.png`, `KGk+1.png`, `KGk+12.png`, `KAk+1.png`, `KAk+12.png`) are absent from the source archive. Their kernel deflation constructions are fully specified in Section 3 prose and Appendices A–B and formalized in `Deflation.lean` and `DeflationGen.lean`.
  - Appendix C (lines 1702–1786) consists solely of a floating-point operation count and memory consumption table (no mathematical theorems/proofs) and is outside formalization scope.
- **Statement discrepancies**: Five verified discrepancies in the compiled preprint are formally exhibited via non-degenerate counterexamples and amended statements in `## Formalization Notes`, [`ErrataConvergence.lean`](Papers/arxiv_2107_11708/ErrataConvergence.lean), and [`Errata.lean`](Papers/arxiv_2107_11708/Errata.lean).

## Module Overview

| Module | Source section | Key formalized content |
|:--- |:--- |:--- |
| [`Papers/arxiv_2107_11708.lean`](Papers/arxiv_2107_11708/) | — | Public export umbrella re-exporting all 11 submodules |
| [`Defs.lean`](Papers/arxiv_2107_11708/Defs.lean) | Sec. 1–2 (Eq. (1), (4), (5), (12)) | DARE & dual DARE residuals, SDA iteration, `BandedLRState`, `BandedLRInit`, `fsdaBandedStep`, non-degenerate `Fin 4` and `Fin 2` witnesses |
| [`FSDA.lean`](Papers/arxiv_2107_11708/FSDA.lean) | Sec. 2.1 (Eq. (7)–(22)) | Block Sherman–Morrison–Woodbury capacitance identities, step-`1` and general `k ≥ 2` FSDA steps, exact reconstruction `fsdaStateSeq_eq_sdaSeq_of_posSemidef`, symmetry preservation |
| [`Convergence.lean`](Papers/arxiv_2107_11708/Convergence.lean) | Sec. 2.2 (Theorem 2.1, Corollary 2.2) | Lin–Xu monotone convergence (`linXu_theorem21`), Loewner limits, operator-norm & spectral-radius quadratic decay bounds (`sdaSeq_*_decay_of_realSpectralRadius_lt_one`, amended Corollary 2.2) |
| [`Deflation.lean`](Papers/arxiv_2107_11708/Deflation.lean) | Sec. 3 (`k = 2`), App. A, Rem. 5.1 (2) | Column-merge invariance (`reconstruct_eq_of_colMerge`, `colMergeMatrix_kernel_apply`), concrete `k = 2` deflation (`deflateL2G`, `deflateK2G`, `deflateK2A`), `FSDA` step-`2` bridge & witness |
| [`DeflationGen.lean`](Papers/arxiv_2107_11708/DeflationGen.lean) | Sec. 3 (`k ≥ 3`), App. B | Repaired general `k ≥ 3` Shift-1 deflation (`deflateGenLG`, `deflateMapGenG`, `deflateKernelGenG`), `FSDA` step-`k` bridge, diagonal/off-diagonal overlay formulas, step-`3` witness |
| [`PTC.lean`](Papers/arxiv_2107_11708/PTC.lean) | Sec. 4 (Eq. (23)–(27)) | `AsymDeflatedFactors` (`m2G ≠ m2H`) and `DeflatedFactors`, thin CPQR compression (`ptc_exists_exact_cpqr`), exact reconstruction, `O(τ_g + τ_h)` operator-norm error bounds |
| [`PTCNext.lean`](Papers/arxiv_2107_11708/PTCNext.lean) | Sec. 4 (Eq. (26)), Rem. 5.1 (1),(3) | Step-`1` initialization (`fsdaStepOneToAsym`), next-step `(k + 1)` deflation preservation (`rg ≠ rh`), drop-threshold monitoring bounds, closed-form prefix/tail products, elementwise thresholding |
| [`Residual.lean`](Papers/arxiv_2107_11708/Residual.lean) | Sec. 5 (Eq. (28)–(31)) | Factored residual `dareResidual_eq_resBand_add_resLR`, repaired deflated residual `resKRd`, pre-termination & QR-compressed (`k = 1` shifted and `k ≥ 2` un-shifted) termination Frobenius bounds |
| [`AlgorithmFSDA.lean`](Papers/arxiv_2107_11708/AlgorithmFSDA.lean) | Sec. 5.2 (Algorithm FSDA), Sec. 4–5 | End-to-end Algorithm FSDA trajectory (`k = 1` through general `k ≥ 2` deflation + CPQR PTC), unconditional closed-form prefix/tail identities, all-`k` `sdaSeq` equivalence, and `k = 2` residual termination witness |
| [`ErrataConvergence.lean`](Papers/arxiv_2107_11708/ErrataConvergence.lean) | Sec. 2.2 (Cor. 2.2, Rem. 2.2) | Rank-`1` `Fin 2` Corollary 2.2 counterexample (`cor22_counterexample`), full repaired Loewner + 6-rate theorem (`cor22_repaired`), non-convergence of individual `A`-factors (`remark22_factors_not_convergent`) |
| [`Errata.lean`](Papers/arxiv_2107_11708/Errata.lean) | Sec. 3–5, App. A–B | Concrete `Fin 2` and `Fin 4` counterexamples and amended theorems for Appendix A, `k ≥ 3` Shift 1, Eq. (27), and Section 5 residual deflation |
