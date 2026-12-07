module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dariusz Chruscinski, Ryohei Fujii, Gen
   Kimura, Hiromichi Ohno, "Constraints for the spectra of generators of quantum dynamical
   semigroups", arXiv:2106.08016 (v2), https://arxiv.org/abs/2106.08016, DOI:
   https://doi.org/10.1016/j.laa.2021.08.012. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_08016.Defs

import Papers.arxiv_2106_08016.DiagonalAndBottcherWenzel
import Papers.arxiv_2106_08016.TracelessSharpBounds

/-!
# Universal Constraints on Quantum Dynamical Semigroup Relaxation Rates

This module formalizes the physical application of the relaxation functional $r(A, B)$ to the
spectra of generators of finite-dimensional quantum dynamical semigroups (CPTP semigroups) from
Sections 1, 3, 5, and 6 of Chruściński–Fujii–Kimura–Ohno, *Constraints for the spectra of
generators of quantum dynamical semigroups*
(`RFunctDynamicalSemigroup_LAA.tex`, `arXiv:2106.08016v2`),
strictly inside `namespace Papers.arxiv_2106_08016`.

For an $n$-level open quantum system with quantum dynamical semigroup generator
$\mathcal{L} \in \mathrm{End}_{\mathbb{C}}(M_n(\mathbb{C}))$, erasing one trivial zero root from
$\chi_{\mathcal{L}}$ yields $n^2 - 1$ nonnegative reduced relaxation rates
$\Gamma_\alpha = -\mathrm{Re}\,\lambda_\alpha$ (`relaxationRateMultiset`, counted with algebraic
multiplicity on the traceless invariant subspace, without any diagonalizability assumption on
$\mathcal{L}$). Combining $\Gamma_\alpha = \sum_k r(u_\alpha, L_k)$ on unit traceless
eigenmatrices $u_\alpha$ with $\sum_\alpha \Gamma_\alpha = n \sum_k \|L_k\|_F^2$ for traceless
jump operators yields universal complete-positivity constraints
$\Gamma_\alpha \le r(n) \sum_\beta \Gamma_\beta$ and bounds on the optimal constant
$r_{\mathrm{opt}}(n)$ (`optimalRelaxationBound`):
$$r_{\mathrm{opt}}(n) \le \frac{1 + \sqrt{2(1 - 1 / n)}}{2n} \le \frac{1 + \sqrt{2}}{2n}
  < \frac{\sqrt{2}}{n},$$
with $\frac{1}{n} \le r_{\mathrm{opt}}(n)$ for $n \ge 2$ and a strict gap above $\frac{1}{n}$ for
$n \ge 3$.

## Main declarations

- **Reduced relaxation rates and GKLS eigenmatrix formula (``, ``)**:
  `nonneg_of_mem_relaxationRateMultiset`, `sum_relaxationRateMultiset_nonneg`,
  `exists_ofFn_eq_relaxationRateMultiset`, `neg_re_mem_relaxationRateMultiset_of_eq_smul`,
  `neg_re_eigenvalue_gklsGenerator_eq_sum_relaxationFunctional`,
  `exists_traceless_gklsGenerator_sum_relaxationFunctional`,
  `exists_unit_traceless_eq_sum_relaxationFunctional`, `sum_relaxationRateMultiset_gklsGenerator`.
- **Universal constraints from traceless $r$-bounds (``,
  ``, ``)**:
  `le_div_card_mul_sum_relaxationRateMultiset_of_traceless_bound`,
  `ofFn_le_div_card_mul_sum_of_traceless_bound`,
  `le_sqrt_two_div_card_mul_sum_relaxationRateMultiset`,
  `ofFn_le_sqrt_two_div_card_mul_sum`,
  `le_generalUpper_div_card_mul_sum_relaxationRateMultiset`,
  `ofFn_le_generalUpper_div_card_mul_sum`,
  `le_tracelessUpper_div_card_mul_sum_relaxationRateMultiset`,
  `ofFn_le_tracelessUpper_div_card_mul_sum`.
- **Optimal universal relaxation bound $r_{\mathrm{opt}}(n)$ and `Theorem \ref{Thm:MAIN}`
  (``, ``)**:
  `isUniversalRelaxationBound_one`, `isUniversalRelaxationBound_iff_gkls`,
  `isLeast_optimalRelaxationBound`, `exists_qds_mem_one_and_sum_eq_card`,
  `isUniversalRelaxationBound_iff_forall_of_nontrivial`,
  `isUniversalRelaxationBound_iff_gkls_of_nontrivial`,
  `isLeast_optimalRelaxationBound_forall_of_nontrivial`, `one_div_card_le_optimalRelaxationBound`,
  `optimalRelaxationBound_le_tracelessUpper`, `tracelessUpper_lt_generalUpper_div_card`,
  `tracelessUpper_le_generalUpper_div_card`, `optimalRelaxationBound_bounds`,
  `generalUpper_div_card_lt_sqrt_two_div_card`, `optimalRelaxationBound_lt_sqrt_two_div_card`,
  `optimalRelaxationBound_enclosure`, `one_div_card_lt_tracelessUpper_of_three_le`.

## Source correspondence

- `RFunctDynamicalSemigroup_LAA.tex`:
  - Section 1 (lines 93–117): `` (`Matrix.gklsGenerator`), ``
    (`relaxationRateMultiset`), ``
    (`neg_re_eigenvalue_gklsGenerator_eq_sum_relaxationFunctional`), ``
    (`le_div_card_mul_sum_relaxationRateMultiset_of_traceless_bound`,
    `ofFn_le_div_card_mul_sum_of_traceless_bound`).
  - Section 3 (lines 267–272): ``
    (`le_sqrt_two_div_card_mul_sum_relaxationRateMultiset`, `ofFn_le_sqrt_two_div_card_mul_sum`).
  - Section 5 (``, lines 379–433): ``
    (`IsUniversalRelaxationBound`, `isUniversalRelaxationBound_iff_gkls`, `optimalRelaxationBound`),
    `` (line 405, `one_div_card_le_optimalRelaxationBound`), sum of rates (line 418,
    `sum_relaxationRateMultiset_gklsGenerator`), and Theorem `` (lines 426–432,
    `optimalRelaxationBound_bounds`).
  - Section 6 (``, lines 440–442): open conjecture $r_{\mathrm{opt}}(n) = 1 / n$
    (`CKKSOptimalRelaxationConjecture`) and strict gap for $n \ge 3$
    (`one_div_card_lt_tracelessUpper_of_three_le`).

## Formalization notes

- **Boundary degeneracy at $n = 1$ (`[Subsingleton n]`)**: When $|n| \le 1$, any trace-annihilating
  superoperator has $|n|^2 - 1 = 0$ reduced relaxation rates
  (`relaxationRateMultiset_eq_zero_of_subsingleton`), so every $r \ge 0$ satisfies
  `IsUniversalRelaxationBound` vacuously and `optimalRelaxationBound n = 0`
  (`optimalRelaxationBound_of_subsingleton`). Thus Theorem `\ref{Thm:MAIN}` holds for all
  $n \ge 1$ (`[Nonempty n]`), while $\frac{1}{n} \le r_{\mathrm{opt}}(n)$ in `\eqref{eq:nRC}`
  requires $n \ge 2$ (`[Nontrivial n]`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2106_08016

open Matrix PaperLib

/-! ### 1. Reduced Relaxation Rates and the GKLS Eigenmatrix Formula -/

section RelaxationRatesAndEigenmatrix

variable {n : Type*} [Fintype n]

/-- Every reduced relaxation rate of a quantum dynamical semigroup generator on a nonempty finite
index type is nonnegative. -/
theorem nonneg_of_mem_relaxationRateMultiset [Nonempty n] {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : IsQDSGenerator ℒ) {Γ : ℝ} (hΓ : Γ ∈ relaxationRateMultiset ℒ) : 0 ≤ Γ := by
  obtain ⟨μ, hμ, rfl⟩ := mem_relaxationRateMultiset.mp hΓ
  linarith [(hℒ.exists_norm_eq_one_trace_eq_zero_of_mem_roots_erase_zero hμ).2]

/-- The sum of all reduced relaxation rates of a quantum dynamical semigroup generator is
nonnegative. -/
theorem sum_relaxationRateMultiset_nonneg {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : IsQDSGenerator ℒ) : 0 ≤ (relaxationRateMultiset ℒ).sum := by
  rcases isEmpty_or_nonempty n with _ | _
  · simp
  · exact Multiset.sum_nonneg fun Γ hΓ ↦ nonneg_of_mem_relaxationRateMultiset hℒ hΓ

/-- Every quantum dynamical semigroup generator on a nonempty finite index type admits an indexed
tuple `Γ : Fin (Fintype.card n ^ 2 - 1) → ℝ` enumerating `relaxationRateMultiset ℒ` with
multiplicity. -/
theorem exists_ofFn_eq_relaxationRateMultiset [Nonempty n] {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : IsQDSGenerator ℒ) :
    ∃ Γ : Fin (Fintype.card n ^ 2 - 1) → ℝ,
      (List.ofFn Γ : Multiset ℝ) = relaxationRateMultiset ℒ := by
  obtain ⟨l, hl⟩ := Quotient.exists_rep (relaxationRateMultiset ℒ)
  have hl' : (l : Multiset ℝ) = relaxationRateMultiset ℒ := hl
  have hlen : l.length = Fintype.card n ^ 2 - 1 := by
    rw [← Multiset.coe_card, hl', card_relaxationRateMultiset hℒ]
  refine ⟨fun α ↦ l.get (α.cast hlen.symm), ?_⟩
  have hlist : List.ofFn (fun α : Fin (Fintype.card n ^ 2 - 1) ↦ l.get (α.cast hlen.symm)) = l :=
    List.ext_getElem (by rw [List.length_ofFn, hlen]) fun _ _ _ ↦ by simp
  rw [hlist]; exact hl'

/-- Any nonzero eigenvalue `μ ≠ 0` of a superoperator `ℒ` (witnessed by a nonzero eigenmatrix `u`)
contributes `-μ.re` to `relaxationRateMultiset ℒ`. -/
theorem neg_re_mem_relaxationRateMultiset_of_eq_smul {ℒ : Module.End ℂ (Matrix n n ℂ)}
    {u : Matrix n n ℂ} {μ : ℂ} (hu_ne : u ≠ 0) (hμ_ne : μ ≠ 0) (hu_eig : ℒ u = μ • u) :
    -μ.re ∈ relaxationRateMultiset ℒ := by
  have heig : Module.End.HasEigenvalue ℒ μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hu_eig, hu_ne⟩
  have hroot : ℒ.charpoly.IsRoot μ := (Module.End.hasEigenvalue_iff_isRoot_charpoly ℒ μ).mp heig
  have hmem : μ ∈ ℒ.charpoly.roots :=
    (Polynomial.mem_roots (LinearMap.charpoly_monic ℒ).ne_zero).mpr hroot
  exact mem_relaxationRateMultiset.mpr ⟨μ, (Multiset.mem_erase_of_ne hμ_ne).mpr hmem, rfl⟩

private lemma re_inner_commutator_isHermitian_eq_zero {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (u : Matrix n n ℂ) : (⟪u, (-Complex.I) • (H * u - u * H)⟫_ℂ).re = 0 := by
  have him_zero : (uᴴ * (H * u - u * H)).trace.im = 0 := Complex.conj_eq_iff_im.mp <| by
    rw [← RCLike.star_def, ← trace_conjTranspose]
    simp only [mul_sub, conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, hH.eq,
      trace_sub, Matrix.mul_assoc]
    rw [trace_mul_comm H (uᴴ * u), Matrix.mul_assoc]
  rw [frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
  simp [Complex.mul_re, him_zero]

private lemma re_inner_dissipator_term_eq_neg_relaxationFunctional (u L : Matrix n n ℂ) :
    (⟪u, L * u * Lᴴ - (1 / 2 : ℂ) • (Lᴴ * L * u + u * Lᴴ * L)⟫_ℂ).re =
      -relaxationFunctional u L := by
  rw [frobenius_inner_eq_trace_conjTranspose_mul, mul_sub, Matrix.mul_smul, mul_add, trace_sub,
    trace_smul, trace_add, smul_eq_mul]
  have h1 : (uᴴ * (L * u * Lᴴ)).trace = (uᴴ * L * u * Lᴴ).trace := by simp only [Matrix.mul_assoc]
  have h2 : (uᴴ * (Lᴴ * L * u)).trace = ((u * uᴴ) * (Lᴴ * L)).trace := by
    rw [trace_mul_comm uᴴ (Lᴴ * L * u), Matrix.mul_assoc (Lᴴ * L) u uᴴ,
      trace_mul_comm (Lᴴ * L) (u * uᴴ)]
  have h3 : (uᴴ * (u * Lᴴ * L)).trace = ((uᴴ * u) * (Lᴴ * L)).trace := by
    rw [Matrix.mul_assoc u Lᴴ L, ← Matrix.mul_assoc uᴴ u (Lᴴ * L)]
  have hsum : ((u * uᴴ) * (Lᴴ * L)).trace + ((uᴴ * u) * (Lᴴ * L)).trace =
      (Ring.anticommutator u uᴴ * (Lᴴ * L)).trace := by
    rw [Ring.anticommutator_def, add_mul, trace_add]
  rw [h1, h2, h3, hsum, relaxationFunctional_eq_anticommutator_sub_re_trace]
  simp only [Complex.sub_re, Complex.mul_re]; norm_num

/-- **GKLS Eigenmatrix Relaxation-Rate Formula**: for any Hermitian Hamiltonian `H`, finite family
of jump operators `L : ι → Matrix n n ℂ`, eigenvalue `μ : ℂ`, and unit-Frobenius-norm eigenmatrix
`u` satisfying `gklsGenerator H L u = μ • u`, `-μ.re = ∑ k, relaxationFunctional u (L k)`. -/
theorem neg_re_eigenvalue_gklsGenerator_eq_sum_relaxationFunctional {ι : Type*} [Fintype ι]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (L : ι → Matrix n n ℂ) {u : Matrix n n ℂ} {μ : ℂ}
    (hu_norm : ‖u‖ = 1) (hu_eig : gklsGenerator H L u = μ • u) :
    -μ.re = ∑ k : ι, relaxationFunctional u (L k) := by
  have hinner_rhs : (⟪u, gklsGenerator H L u⟫_ℂ).re = μ.re := by
    rw [hu_eig, frobenius_inner_eq_trace_conjTranspose_mul, Matrix.mul_smul, trace_smul,
      ← frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K, hu_norm]
    simp
  have hinner_lhs : (⟪u, gklsGenerator H L u⟫_ℂ).re =
      -∑ k : ι, relaxationFunctional u (L k) := by
    rw [gklsGenerator_apply, inner_add_right, inner_sum, Complex.add_re,
      re_inner_commutator_isHermitian_eq_zero hH u, zero_add, Complex.re_sum]
    simp_rw [re_inner_dissipator_term_eq_neg_relaxationFunctional, Finset.sum_neg_distrib]
  linarith

/-- Every quantum dynamical semigroup generator `ℒ` admits a Hermitian Hamiltonian `H` and
traceless jump operators `L : (n × n) → Matrix n n ℂ` with `ℒ = gklsGenerator H L` such that
`-μ.re = ∑ s, relaxationFunctional u (L s)` holds for every unit eigenmatrix `ℒ u = μ • u`. -/
theorem exists_traceless_gklsGenerator_sum_relaxationFunctional
    {ℒ : Module.End ℂ (Matrix n n ℂ)} (hℒ : IsQDSGenerator ℒ) :
    ∃ (H : Matrix n n ℂ) (L : (n × n) → Matrix n n ℂ),
      H.IsHermitian ∧ (∀ s, (L s).trace = 0) ∧ ℒ = gklsGenerator H L ∧
        ∀ (u : Matrix n n ℂ) (μ : ℂ), ‖u‖ = 1 → ℒ u = μ • u →
          -μ.re = ∑ s : n × n, relaxationFunctional u (L s) := by
  obtain ⟨H, L, hH, hL, hℒ_eq⟩ := hℒ.exists_traceless_gklsGenerator
  exact ⟨H, L, hH, hL, hℒ_eq, fun _ _ hu_norm hu_eig ↦
    neg_re_eigenvalue_gklsGenerator_eq_sum_relaxationFunctional hH L hu_norm (hℒ_eq ▸ hu_eig)⟩

/-- Every reduced relaxation rate `Γ ∈ relaxationRateMultiset (gklsGenerator H L)` of a GKLS
generator with Hermitian `H` over a nonempty finite index type is represented as
`Γ = ∑ k, relaxationFunctional u (L k)` for some unit traceless eigenmatrix `u`. -/
theorem exists_unit_traceless_eq_sum_relaxationFunctional [Nonempty n] {ι : Type*} [Fintype ι]
    {H : Matrix n n ℂ} (hH : H.IsHermitian) (L : ι → Matrix n n ℂ) {Γ : ℝ}
    (hΓ : Γ ∈ relaxationRateMultiset (gklsGenerator H L)) :
    ∃ u : Matrix n n ℂ, ‖u‖ = 1 ∧ u.trace = 0 ∧
      Γ = ∑ k : ι, relaxationFunctional u (L k) := by
  obtain ⟨μ, hμ, rfl⟩ := mem_relaxationRateMultiset.mp hΓ
  obtain ⟨⟨u, hu_norm, hu_tr, hu_eig⟩, _⟩ :=
    (isQDSGenerator_gklsGenerator hH L).exists_norm_eq_one_trace_eq_zero_of_mem_roots_erase_zero hμ
  exact ⟨u, hu_norm, hu_tr, neg_re_eigenvalue_gklsGenerator_eq_sum_relaxationFunctional hH L
    hu_norm hu_eig⟩

/-- For a nonempty finite index type `n`, any Hamiltonian `H`, and traceless jump operators
`L : ι → Matrix n n ℂ`, the sum of all reduced relaxation rates of `gklsGenerator H L` equals
`Fintype.card n * ∑ k, ‖L k‖ ^ 2`. -/
theorem sum_relaxationRateMultiset_gklsGenerator [Nonempty n] {ι : Type*} [Fintype ι]
    (H : Matrix n n ℂ) {L : ι → Matrix n n ℂ} (hL : ∀ k, (L k).trace = 0) :
    (relaxationRateMultiset (gklsGenerator H L)).sum =
      (Fintype.card n : ℝ) * ∑ k : ι, ‖L k‖ ^ 2 := by
  rw [relaxationRateMultiset_def]; exact sum_neg_re_roots_erase_zero_gklsGenerator H hL

end RelaxationRatesAndEigenmatrix

/-! ### 2. Universal Relaxation-Rate Constraints from Traceless $r$-Bounds -/

section UniversalConstraintsFromTracelessBounds

variable {n : Type*} [Fintype n] [Nonempty n]

/-- **General Universal Relaxation-Rate Constraint**: if a real constant `c` upper-bounds
`relaxationFunctional A B ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2` for all traceless `A : Matrix n n ℂ` and all
`B : Matrix n n ℂ`, then every reduced relaxation rate `Γ ∈ relaxationRateMultiset ℒ` of any
quantum dynamical semigroup generator `ℒ` satisfies
`Γ ≤ (c / Fintype.card n) * (relaxationRateMultiset ℒ).sum`. -/
theorem le_div_card_mul_sum_relaxationRateMultiset_of_traceless_bound {c : ℝ}
    (hc : ∀ A B : Matrix n n ℂ, A.trace = 0 → relaxationFunctional A B ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2)
    {ℒ : Module.End ℂ (Matrix n n ℂ)} (hℒ : IsQDSGenerator ℒ) {Γ : ℝ}
    (hΓ : Γ ∈ relaxationRateMultiset ℒ) :
    Γ ≤ (c / (Fintype.card n : ℝ)) * (relaxationRateMultiset ℒ).sum := by
  obtain ⟨H, L, hH, hL, rfl⟩ := hℒ.exists_traceless_gklsGenerator
  obtain ⟨u, hu_norm, hu_tr, rfl⟩ := exists_unit_traceless_eq_sum_relaxationFunctional hH L hΓ
  have hd_ne : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    ∑ s : n × n, relaxationFunctional u (L s)
        ≤ ∑ s : n × n, c * ‖u‖ ^ 2 * ‖L s‖ ^ 2 := Finset.sum_le_sum fun s _ ↦ hc u (L s) hu_tr
    _ = c * ∑ s : n × n, ‖L s‖ ^ 2 := by simp_rw [hu_norm, one_pow, mul_one, ← Finset.mul_sum]
    _ = (c / (Fintype.card n : ℝ)) * ((Fintype.card n : ℝ) * ∑ s : n × n, ‖L s‖ ^ 2) := by
      field_simp [hd_ne]
    _ = (c / (Fintype.card n : ℝ)) * (relaxationRateMultiset (gklsGenerator H L)).sum := by
      rw [sum_relaxationRateMultiset_gklsGenerator H hL]

/-- Indexed-tuple form of `le_div_card_mul_sum_relaxationRateMultiset_of_traceless_bound` over
`Fin (Fintype.card n ^ 2 - 1)`. -/
theorem ofFn_le_div_card_mul_sum_of_traceless_bound {c : ℝ}
    (hc : ∀ A B : Matrix n n ℂ, A.trace = 0 → relaxationFunctional A B ≤ c * ‖A‖ ^ 2 * ‖B‖ ^ 2)
    {ℒ : Module.End ℂ (Matrix n n ℂ)} (hℒ : IsQDSGenerator ℒ)
    {Γ : Fin (Fintype.card n ^ 2 - 1) → ℝ}
    (hΓ : (List.ofFn Γ : Multiset ℝ) = relaxationRateMultiset ℒ)
    (α : Fin (Fintype.card n ^ 2 - 1)) :
    Γ α ≤ (c / (Fintype.card n : ℝ)) * ∑ β : Fin (Fintype.card n ^ 2 - 1), Γ β := by
  have hmem : Γ α ∈ relaxationRateMultiset ℒ :=
    hΓ ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨α, rfl⟩)
  have hsum : (relaxationRateMultiset ℒ).sum = ∑ β, Γ β := by
    rw [← hΓ, Multiset.sum_coe, Fin.sum_ofFn]
  exact hsum ▸ le_div_card_mul_sum_relaxationRateMultiset_of_traceless_bound hc hℒ hmem

/-- **Kimura–Ajisaka–Watanabe Relaxation-Rate Bound**: for every quantum dynamical semigroup
generator `ℒ` and every `Γ ∈ relaxationRateMultiset ℒ`,
`Γ ≤ (√2 / Fintype.card n) * (relaxationRateMultiset ℒ).sum`. -/
theorem le_sqrt_two_div_card_mul_sum_relaxationRateMultiset
    {ℒ : Module.End ℂ (Matrix n n ℂ)} (hℒ : IsQDSGenerator ℒ) {Γ : ℝ}
    (hΓ : Γ ∈ relaxationRateMultiset ℒ) :
    Γ ≤ (√2 / (Fintype.card n : ℝ)) * (relaxationRateMultiset ℒ).sum :=
  le_div_card_mul_sum_relaxationRateMultiset_of_traceless_bound
    (fun A B _ ↦ relaxationFunctional_le_sqrt_two_mul_norm_sq A B) hℒ hΓ

/-- Indexed-tuple form of the Kimura–Ajisaka–Watanabe relaxation-rate bound. -/
theorem ofFn_le_sqrt_two_div_card_mul_sum {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : IsQDSGenerator ℒ) {Γ : Fin (Fintype.card n ^ 2 - 1) → ℝ}
    (hΓ : (List.ofFn Γ : Multiset ℝ) = relaxationRateMultiset ℒ)
    (α : Fin (Fintype.card n ^ 2 - 1)) :
    Γ α ≤ (√2 / (Fintype.card n : ℝ)) * ∑ β : Fin (Fintype.card n ^ 2 - 1), Γ β :=
  ofFn_le_div_card_mul_sum_of_traceless_bound
    (fun A B _ ↦ relaxationFunctional_le_sqrt_two_mul_norm_sq A B) hℒ hΓ α

/-- **Universal Relaxation-Rate Bound from the General $r$-Bound**: for every quantum dynamical
semigroup generator `ℒ` and every `Γ ∈ relaxationRateMultiset ℒ`,
`Γ ≤ ((1 + √2) / (2 * Fintype.card n)) * (relaxationRateMultiset ℒ).sum`. -/
theorem le_generalUpper_div_card_mul_sum_relaxationRateMultiset
    {ℒ : Module.End ℂ (Matrix n n ℂ)} (hℒ : IsQDSGenerator ℒ) {Γ : ℝ}
    (hΓ : Γ ∈ relaxationRateMultiset ℒ) :
    Γ ≤ ((1 + √2) / (2 * (Fintype.card n : ℝ))) * (relaxationRateMultiset ℒ).sum := by
  rw [← div_div]
  exact le_div_card_mul_sum_relaxationRateMultiset_of_traceless_bound
    (fun A B _ ↦ relaxationFunctional_le A B) hℒ hΓ

/-- Indexed-tuple form of the universal relaxation-rate bound from the general $r$-bound. -/
theorem ofFn_le_generalUpper_div_card_mul_sum {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : IsQDSGenerator ℒ) {Γ : Fin (Fintype.card n ^ 2 - 1) → ℝ}
    (hΓ : (List.ofFn Γ : Multiset ℝ) = relaxationRateMultiset ℒ)
    (α : Fin (Fintype.card n ^ 2 - 1)) :
    Γ α ≤ ((1 + √2) / (2 * (Fintype.card n : ℝ))) * ∑ β : Fin (Fintype.card n ^ 2 - 1), Γ β := by
  rw [← div_div]
  exact ofFn_le_div_card_mul_sum_of_traceless_bound
    (fun A B _ ↦ relaxationFunctional_le A B) hℒ hΓ α

/-- **Tightened Universal Relaxation-Rate Bound from the Traceless $r$-Bound**: for every quantum
dynamical semigroup generator `ℒ` and every `Γ ∈ relaxationRateMultiset ℒ`,
`Γ ≤ ((1 + √(2 * (1 - 1 / Fintype.card n))) / (2 * Fintype.card n)) *
  (relaxationRateMultiset ℒ).sum`. -/
theorem le_tracelessUpper_div_card_mul_sum_relaxationRateMultiset
    {ℒ : Module.End ℂ (Matrix n n ℂ)} (hℒ : IsQDSGenerator ℒ) {Γ : ℝ}
    (hΓ : Γ ∈ relaxationRateMultiset ℒ) :
    Γ ≤ ((1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / (2 * (Fintype.card n : ℝ))) *
      (relaxationRateMultiset ℒ).sum := by
  rw [← div_div]
  exact le_div_card_mul_sum_relaxationRateMultiset_of_traceless_bound
    (fun _ B hA ↦ relaxationFunctional_le_of_trace_eq_zero hA B) hℒ hΓ

/-- Indexed-tuple form of the tightened universal relaxation-rate bound from the traceless
$r$-bound. -/
theorem ofFn_le_tracelessUpper_div_card_mul_sum {ℒ : Module.End ℂ (Matrix n n ℂ)}
    (hℒ : IsQDSGenerator ℒ) {Γ : Fin (Fintype.card n ^ 2 - 1) → ℝ}
    (hΓ : (List.ofFn Γ : Multiset ℝ) = relaxationRateMultiset ℒ)
    (α : Fin (Fintype.card n ^ 2 - 1)) :
    Γ α ≤ ((1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / (2 * (Fintype.card n : ℝ))) *
      ∑ β : Fin (Fintype.card n ^ 2 - 1), Γ β := by
  rw [← div_div]
  exact ofFn_le_div_card_mul_sum_of_traceless_bound
    (fun _ B hA ↦ relaxationFunctional_le_of_trace_eq_zero hA B) hℒ hΓ α

end UniversalConstraintsFromTracelessBounds

/-! ### 3. Optimal Universal Relaxation Constant $r_{\mathrm{opt}}(n)$ and Main Bounds -/

section OptimalRelaxationBound

/-- The trivial constant `1` is always a universal relaxation-rate bound on any finite index type
`n`, since all reduced relaxation rates of a QDS generator are nonnegative. -/
theorem isUniversalRelaxationBound_one (n : Type*) [Fintype n] :
    IsUniversalRelaxationBound n 1 := by
  rw [isUniversalRelaxationBound_iff]
  refine ⟨zero_le_one, fun ℒ hℒ Γ hΓ ↦ ?_⟩
  rw [one_mul]
  rcases isEmpty_or_nonempty n with _ | _
  · simp at hΓ
  · exact Multiset.single_le_sum (fun x hx ↦ nonneg_of_mem_relaxationRateMultiset hℒ hx) Γ hΓ

/-- The set of universal relaxation-rate bounds on `n` is nonempty. -/
theorem nonempty_setOf_isUniversalRelaxationBound (n : Type*) [Fintype n] :
    {r : ℝ | IsUniversalRelaxationBound n r}.Nonempty := ⟨1, isUniversalRelaxationBound_one n⟩

/-- The set of universal relaxation-rate bounds on `n` is bounded below by `0`. -/
theorem bddBelow_setOf_isUniversalRelaxationBound (n : Type*) [Fintype n] :
    BddBelow {r : ℝ | IsUniversalRelaxationBound n r} :=
  ⟨0, fun _ hr ↦ (isUniversalRelaxationBound_iff.mp hr).1⟩

/-- `optimalRelaxationBound n` is the least element of `{r | IsUniversalRelaxationBound n r}` and
therefore itself satisfies `IsUniversalRelaxationBound`. -/
theorem isLeast_optimalRelaxationBound (n : Type*) [Fintype n] :
    IsLeast {r : ℝ | IsUniversalRelaxationBound n r} (optimalRelaxationBound n) := by
  refine ⟨isUniversalRelaxationBound_iff.mpr
    ⟨optimalRelaxationBound_def n ▸ le_csInf (nonempty_setOf_isUniversalRelaxationBound n)
      fun _ hr ↦ (isUniversalRelaxationBound_iff.mp hr).1,
    fun ℒ hℒ Γ hΓ ↦ ?_⟩, fun _ hr ↦
      optimalRelaxationBound_def n ▸ csInf_le (bddBelow_setOf_isUniversalRelaxationBound n) hr⟩
  rcases eq_or_lt_of_le (sum_relaxationRateMultiset_nonneg hℒ) with hS0 | hS_pos
  · have h1 := (isUniversalRelaxationBound_iff.mp (isUniversalRelaxationBound_one n)).2 ℒ hℒ Γ hΓ
    rw [← hS0] at h1 ⊢; linarith
  · rw [← div_le_iff₀ hS_pos, optimalRelaxationBound_def]
    exact le_csInf (nonempty_setOf_isUniversalRelaxationBound n) fun r hr ↦
      (div_le_iff₀ hS_pos).mpr ((isUniversalRelaxationBound_iff.mp hr).2 ℒ hℒ Γ hΓ)

/-- `optimalRelaxationBound n` is itself a universal relaxation-rate bound. -/
theorem isUniversalRelaxationBound_optimalRelaxationBound (n : Type*) [Fintype n] :
    IsUniversalRelaxationBound n (optimalRelaxationBound n) :=
  (isLeast_optimalRelaxationBound n).1

/-- `optimalRelaxationBound n` is nonnegative. -/
theorem optimalRelaxationBound_nonneg (n : Type*) [Fintype n] : 0 ≤ optimalRelaxationBound n :=
  (isUniversalRelaxationBound_iff.mp (isUniversalRelaxationBound_optimalRelaxationBound n)).1

/-- Every reduced relaxation rate `Γ ∈ relaxationRateMultiset ℒ` of a QDS generator is bounded by
`optimalRelaxationBound n * (relaxationRateMultiset ℒ).sum`. -/
theorem le_optimalRelaxationBound_mul_sum_relaxationRateMultiset {n : Type*} [Fintype n]
    {ℒ : Module.End ℂ (Matrix n n ℂ)} (hℒ : IsQDSGenerator ℒ) {Γ : ℝ}
    (hΓ : Γ ∈ relaxationRateMultiset ℒ) :
    Γ ≤ optimalRelaxationBound n * (relaxationRateMultiset ℒ).sum :=
  (isUniversalRelaxationBound_iff.mp (isUniversalRelaxationBound_optimalRelaxationBound n)).2
    ℒ hℒ Γ hΓ

/-- Any universal relaxation-rate bound `r` upper-bounds `optimalRelaxationBound n`. -/
theorem optimalRelaxationBound_le {n : Type*} [Fintype n] {r : ℝ}
    (hr : IsUniversalRelaxationBound n r) : optimalRelaxationBound n ≤ r :=
  (isLeast_optimalRelaxationBound n).2 hr

/-- On a subsingleton index type (`|n| ≤ 1`), `optimalRelaxationBound n = 0`. -/
@[simp]
theorem optimalRelaxationBound_of_subsingleton (n : Type*) [Fintype n] [Subsingleton n] :
    optimalRelaxationBound n = 0 := by
  refine le_antisymm
    (optimalRelaxationBound_le (isUniversalRelaxationBound_iff.mpr ⟨le_rfl, fun _ hℒ Γ hΓ ↦ ?_⟩))
    (optimalRelaxationBound_nonneg n)
  rw [relaxationRateMultiset_eq_zero_of_subsingleton hℒ.trace_apply_eq_zero] at hΓ
  exact (Multiset.notMem_zero Γ hΓ).elim

/-- **GKLS Characterization of Universal Relaxation-Rate Bounds**: `IsUniversalRelaxationBound n r`
holds if and only if `0 ≤ r` and the bound holds for every GKLS generator `gklsGenerator H L`
with Hermitian `H` and jump family `L : (n × n) → Matrix n n ℂ`. -/
theorem isUniversalRelaxationBound_iff_gkls (n : Type*) [Fintype n] (r : ℝ) :
    IsUniversalRelaxationBound n r ↔
      0 ≤ r ∧ ∀ (H : Matrix n n ℂ) (L : (n × n) → Matrix n n ℂ), H.IsHermitian →
        ∀ Γ ∈ relaxationRateMultiset (gklsGenerator H L),
          Γ ≤ r * (relaxationRateMultiset (gklsGenerator H L)).sum := by
  rw [isUniversalRelaxationBound_iff]
  refine and_congr_right fun _ ↦ ⟨fun h H L hH Γ hΓ ↦
    h (gklsGenerator H L) (isQDSGenerator_gklsGenerator hH L) Γ hΓ, fun h ℒ hℒ Γ hΓ ↦ ?_⟩
  obtain ⟨H, L, hH, rfl⟩ := (isQDSGenerator_iff_exists_gklsGenerator ℒ).mp hℒ
  exact h H L hH Γ hΓ

/-- Every universal relaxation-rate bound applies to any finite-family GKLS generator
`gklsGenerator H L` with Hermitian `H`. -/
theorem IsUniversalRelaxationBound.le_mul_sum_gklsGenerator {n ι : Type*} [Fintype n] [Fintype ι]
    {r : ℝ} (hr : IsUniversalRelaxationBound n r) {H : Matrix n n ℂ} (hH : H.IsHermitian)
    (L : ι → Matrix n n ℂ) {Γ : ℝ} (hΓ : Γ ∈ relaxationRateMultiset (gklsGenerator H L)) :
    Γ ≤ r * (relaxationRateMultiset (gklsGenerator H L)).sum :=
  (isUniversalRelaxationBound_iff.mp hr).2 (gklsGenerator H L) (isQDSGenerator_gklsGenerator hH L)
    Γ hΓ

/-! #### Single-jump amplitude-damping witness and standard Lean axioms lower bound `1 / |n| ≤
  r_opt(n)` -/

section SingleJumpLowerBound

variable {n : Type*} [Fintype n]

private lemma single_jump_eigenmatrix_apply [DecidableEq n] {i₀ i₁ : n} (hi : i₀ ≠ i₁) :
    let L : Unit → Matrix n n ℂ := fun _ ↦ Matrix.single i₀ i₁ 1
    let u : Matrix n n ℂ := Matrix.single i₁ i₁ 1 - Matrix.single i₀ i₀ 1
    gklsGenerator 0 L u = (-1 : ℂ) • u := by
  intro L u
  rw [gklsGenerator_apply, Matrix.zero_mul, Matrix.mul_zero, sub_self, smul_zero, zero_add,
    Fintype.sum_unique]
  have hconj : (L ())ᴴ = Matrix.single i₁ i₀ (1 : ℂ) := by simp [L, conjTranspose_single]
  have hLL : (L ())ᴴ * L () = Matrix.single i₁ i₁ (1 : ℂ) := by rw [hconj]; simp [L]
  have hsand : L () * u * (L ())ᴴ = Matrix.single i₀ i₀ (1 : ℂ) := by
    rw [hconj]; simp [L, u, mul_sub, hi.symm]
  have hleft : (L ())ᴴ * L () * u = Matrix.single i₁ i₁ (1 : ℂ) := by
    rw [hLL]; simp [u, mul_sub, hi.symm]
  have hright : u * (L ())ᴴ * L () = Matrix.single i₁ i₁ (1 : ℂ) := by
    rw [Matrix.mul_assoc, hLL]; simp [u, sub_mul, hi]
  rw [hsand, hleft, hright]
  ext a b
  simp only [u, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring

/-- On any nontrivial finite index type `n`, the single-jump amplitude-damping GKLS generator
with jump operator $E_{i_0, i_1}$ ($i_0 \neq i_1$) is a quantum dynamical semigroup generator
having `1 ∈ relaxationRateMultiset ℒ` and `(relaxationRateMultiset ℒ).sum = Fintype.card n`. -/
theorem exists_qds_mem_one_and_sum_eq_card [Nontrivial n] :
    ∃ ℒ : Module.End ℂ (Matrix n n ℂ),
      IsQDSGenerator ℒ ∧ (1 : ℝ) ∈ relaxationRateMultiset ℒ ∧
        (relaxationRateMultiset ℒ).sum = (Fintype.card n : ℝ) := by
  classical
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne n
  let L : Unit → Matrix n n ℂ := fun _ ↦ Matrix.single i₀ i₁ 1
  let ℒ : Module.End ℂ (Matrix n n ℂ) := gklsGenerator 0 L
  have hL_tr : ∀ k : Unit, (L k).trace = 0 := fun _ ↦ by
    simp only [L, Matrix.trace, Matrix.diag_apply, Matrix.single_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hk : i₀ = k
    · subst hk; simp [hi.symm]
    · simp [hk]
  have hL_norm : ‖L ()‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_sum_normSq, Finset.sum_eq_single i₀]
    · rw [Finset.sum_eq_single i₁]
      · simp [L]
      · intro j _ hj; simp [L, hj.symm]
      · exact fun h ↦ (h (Finset.mem_univ i₁)).elim
    · intro i _ hi'; exact Finset.sum_eq_zero fun _ _ ↦ by simp [L, hi'.symm]
    · exact fun h ↦ (h (Finset.mem_univ i₀)).elim
  let u : Matrix n n ℂ := Matrix.single i₁ i₁ 1 - Matrix.single i₀ i₀ 1
  have hu_ne : u ≠ 0 := fun h ↦ by
    have hval := congrFun (congrFun h i₁) i₁; simp [u, hi] at hval
  have h1_mem : (1 : ℝ) ∈ relaxationRateMultiset ℒ := by
    simpa using neg_re_mem_relaxationRateMultiset_of_eq_smul hu_ne
      (by norm_num : (-1 : ℂ) ≠ 0) (single_jump_eigenmatrix_apply hi)
  have hsum : (relaxationRateMultiset ℒ).sum = (Fintype.card n : ℝ) := by
    rw [sum_relaxationRateMultiset_gklsGenerator 0 hL_tr, Fintype.sum_unique, hL_norm, mul_one]
  exact ⟨ℒ, isQDSGenerator_gklsGenerator isHermitian_zero L, h1_mem, hsum⟩

/-- On any nontrivial finite index type `n`, any real number `r` satisfying the universal
relaxation-rate inequality over all QDS generators satisfies `1 / Fintype.card n ≤ r`. -/
theorem one_div_card_le_of_forall_relaxationRateMultiset [Nontrivial n] {r : ℝ}
    (hr : ∀ ℒ : Module.End ℂ (Matrix n n ℂ), IsQDSGenerator ℒ →
      ∀ Γ ∈ relaxationRateMultiset ℒ, Γ ≤ r * (relaxationRateMultiset ℒ).sum) :
    1 / (Fintype.card n : ℝ) ≤ r := by
  obtain ⟨ℒ, hℒ, h1_mem, hsum⟩ := exists_qds_mem_one_and_sum_eq_card (n := n)
  have hd_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hle := hr ℒ hℒ 1 h1_mem
  rw [hsum] at hle; rwa [div_le_iff₀ hd_pos]

/-- On a nontrivial finite index type `n`, `0 ≤ r` is redundant in `IsUniversalRelaxationBound`. -/
theorem isUniversalRelaxationBound_iff_forall_of_nontrivial [Nontrivial n] {r : ℝ} :
    IsUniversalRelaxationBound n r ↔
      ∀ ℒ : Module.End ℂ (Matrix n n ℂ), IsQDSGenerator ℒ →
        ∀ Γ ∈ relaxationRateMultiset ℒ, Γ ≤ r * (relaxationRateMultiset ℒ).sum := by
  rw [isUniversalRelaxationBound_iff]
  refine ⟨fun hr ↦ hr.2, fun hr ↦ ⟨?_, hr⟩⟩
  have hd_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact le_trans (by positivity) (one_div_card_le_of_forall_relaxationRateMultiset hr)

/-- On a nontrivial finite index type `n`, `IsUniversalRelaxationBound n r` holds if and only if
the bound holds for every GKLS generator `gklsGenerator H L` (without prior sign restriction on
`r`). -/
theorem isUniversalRelaxationBound_iff_gkls_of_nontrivial [Nontrivial n] {r : ℝ} :
    IsUniversalRelaxationBound n r ↔
      ∀ (H : Matrix n n ℂ) (L : (n × n) → Matrix n n ℂ), H.IsHermitian →
        ∀ Γ ∈ relaxationRateMultiset (gklsGenerator H L),
          Γ ≤ r * (relaxationRateMultiset (gklsGenerator H L)).sum := by
  rw [isUniversalRelaxationBound_iff_forall_of_nontrivial]
  refine ⟨fun h H L hH Γ hΓ ↦
    h (gklsGenerator H L) (isQDSGenerator_gklsGenerator hH L) Γ hΓ, fun h ℒ hℒ Γ hΓ ↦ ?_⟩
  obtain ⟨H, L, hH, rfl⟩ := (isQDSGenerator_iff_exists_gklsGenerator ℒ).mp hℒ
  exact h H L hH Γ hΓ

/-- On a nontrivial finite index type `n`, `optimalRelaxationBound n` is the least real constant
`r` (without prior sign restriction) satisfying `Γ ≤ r * (relaxationRateMultiset ℒ).sum` across all
QDS generators `ℒ`. -/
theorem isLeast_optimalRelaxationBound_forall_of_nontrivial [Nontrivial n] :
    IsLeast
      {r : ℝ | ∀ ℒ : Module.End ℂ (Matrix n n ℂ), IsQDSGenerator ℒ →
        ∀ Γ ∈ relaxationRateMultiset ℒ, Γ ≤ r * (relaxationRateMultiset ℒ).sum}
      (optimalRelaxationBound n) := by
  have hset : {r : ℝ | ∀ ℒ : Module.End ℂ (Matrix n n ℂ), IsQDSGenerator ℒ →
      ∀ Γ ∈ relaxationRateMultiset ℒ, Γ ≤ r * (relaxationRateMultiset ℒ).sum} =
      {r : ℝ | IsUniversalRelaxationBound n r} := Set.ext fun _ ↦
    isUniversalRelaxationBound_iff_forall_of_nontrivial.symm
  exact hset ▸ isLeast_optimalRelaxationBound n

/-- **Universal Lower Bound on $r_{\mathrm{opt}}(n)$**: for every nontrivial finite index type `n`
(`|n| ≥ 2`), `1 / Fintype.card n ≤ optimalRelaxationBound n`. -/
theorem one_div_card_le_optimalRelaxationBound [Nontrivial n] :
    1 / (Fintype.card n : ℝ) ≤ optimalRelaxationBound n :=
  one_div_card_le_of_forall_relaxationRateMultiset
    (isUniversalRelaxationBound_iff.mp (isUniversalRelaxationBound_optimalRelaxationBound n)).2

end SingleJumpLowerBound

/-! #### Upper bounds on `optimalRelaxationBound n` and `Theorem \ref{Thm:MAIN}` -/

section MainUpperBounds

variable {n : Type*} [Fintype n]

/-- **Tightened Upper Bound on $r_{\mathrm{opt}}(n)$**: for every nonempty finite index type `n`,
`optimalRelaxationBound n ≤ (1 + √(2 * (1 - 1 / |n|))) / (2 * |n|)`. -/
theorem optimalRelaxationBound_le_tracelessUpper [Nonempty n] :
    optimalRelaxationBound n ≤
      (1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / (2 * (Fintype.card n : ℝ)) :=
  optimalRelaxationBound_le (isUniversalRelaxationBound_iff.mpr ⟨by positivity,
    fun _ hℒ _ hΓ ↦ le_tracelessUpper_div_card_mul_sum_relaxationRateMultiset hℒ hΓ⟩)

/-- For every nonempty finite index type `n`, the tightened traceless upper bound on
`optimalRelaxationBound n` is strictly smaller than `(1 + √2) / (2 * |n|)`. -/
theorem tracelessUpper_lt_generalUpper_div_card [Nonempty n] :
    (1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / (2 * (Fintype.card n : ℝ)) <
      (1 + √2) / (2 * (Fintype.card n : ℝ)) := by
  have hd_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← div_div, ← div_div]
  exact div_lt_div_of_pos_right (relaxationTracelessUpper_lt_generalUpper (n := n)) hd_pos

/-- Weak inequality between the traceless and general upper bounds on `optimalRelaxationBound n`
for any nonempty finite index type `n`. -/
theorem tracelessUpper_le_generalUpper_div_card [Nonempty n] :
    (1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / (2 * (Fintype.card n : ℝ)) ≤
      (1 + √2) / (2 * (Fintype.card n : ℝ)) :=
  (tracelessUpper_lt_generalUpper_div_card (n := n)).le

/-- **Main Relaxation-Rate Bound**: for every nonempty finite index type `n`, the optimal universal
relaxation-rate bound for quantum dynamical semigroups satisfies
$$r_{\mathrm{opt}}(n) \le \frac{1 + \sqrt{2(1 - 1 / |n|)}}{2|n|} \le \frac{1 + \sqrt{2}}{2|n|}.$$
-/
theorem optimalRelaxationBound_bounds [Nonempty n] :
    optimalRelaxationBound n ≤
        (1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / (2 * (Fintype.card n : ℝ)) ∧
      (1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / (2 * (Fintype.card n : ℝ)) ≤
        (1 + √2) / (2 * (Fintype.card n : ℝ)) :=
  ⟨optimalRelaxationBound_le_tracelessUpper, tracelessUpper_le_generalUpper_div_card⟩

/-- For every nonempty finite index type `n`, `(1 + √2) / (2 * |n|) < √2 / |n|`. -/
theorem generalUpper_div_card_lt_sqrt_two_div_card [Nonempty n] :
    (1 + √2) / (2 * (Fintype.card n : ℝ)) < √2 / (Fintype.card n : ℝ) := by
  have hd_pos : (0 : ℝ) < (Fintype.card n : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← div_div]; exact div_lt_div_of_pos_right relaxationGeneralUpper_lt_sqrt_two hd_pos

/-- For every nonempty finite index type `n`, `optimalRelaxationBound n < √2 / |n|`. -/
theorem optimalRelaxationBound_lt_sqrt_two_div_card [Nonempty n] :
    optimalRelaxationBound n < √2 / (Fintype.card n : ℝ) :=
  (optimalRelaxationBound_le_tracelessUpper.trans tracelessUpper_le_generalUpper_div_card).trans_lt
    generalUpper_div_card_lt_sqrt_two_div_card

/-- Two-sided enclosure of `optimalRelaxationBound n` for any nontrivial finite index type `n`:
`1 / |n| ≤ optimalRelaxationBound n ≤ (1 + √(2 * (1 - 1 / |n|))) / (2 * |n|)`. -/
theorem optimalRelaxationBound_enclosure [Nontrivial n] :
    1 / (Fintype.card n : ℝ) ≤ optimalRelaxationBound n ∧
      optimalRelaxationBound n ≤
        (1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / (2 * (Fintype.card n : ℝ)) :=
  ⟨one_div_card_le_optimalRelaxationBound, optimalRelaxationBound_le_tracelessUpper⟩

/-- Whenever `3 ≤ Fintype.card n`, `(1 + √(2 * (1 - 1 / |n|))) / (2 * |n|)` is strictly larger than
`1 / |n|`, leaving open whether `optimalRelaxationBound n = 1 / |n|` for `|n| ≥ 3`. -/
theorem one_div_card_lt_tracelessUpper_of_three_le (hn : 3 ≤ Fintype.card n) :
    1 / (Fintype.card n : ℝ) <
      (1 + √(2 * (1 - 1 / (Fintype.card n : ℝ)))) / (2 * (Fintype.card n : ℝ)) := by
  let d : ℝ := (Fintype.card n : ℝ)
  have hd3 : (3 : ℝ) ≤ d := Nat.ofNat_le_cast.mpr hn
  have hd_pos : 0 < d := by linarith
  have hdiv : 1 / d < 1 / 2 := (div_lt_div_iff₀ hd_pos two_pos).mpr (by linarith)
  have hsqrt_gt : 1 < √(2 * (1 - 1 / d)) := by
    have hsq : (1 : ℝ) ^ 2 < (√(2 * (1 - 1 / d))) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]; linarith
    nlinarith [Real.sqrt_nonneg (2 * (1 - 1 / d))]
  calc
    1 / d = 2 / (2 * d) := by field_simp [hd_pos.ne']
    _ < (1 + √(2 * (1 - 1 / d))) / (2 * d) :=
      div_lt_div_of_pos_right (by linarith) (by positivity)

end MainUpperBounds

end OptimalRelaxationBound

end Papers.arxiv_2106_08016
