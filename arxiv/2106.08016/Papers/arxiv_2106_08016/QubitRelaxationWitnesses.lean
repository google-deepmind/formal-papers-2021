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

public import Papers.arxiv_2106_08016.RelaxationRates

/-!
# Qubit Relaxation-Rate Bounds, Bloch Relaxation-Time Relation, and Qutrit Non-Vacuity Witness

This module formalizes the $n = 2$ (qubit) specialization of the universal relaxation-rate bounds,
the equivalence with the triangle inequality $\Gamma_i \le \Gamma_j + \Gamma_k$, the
Bloch longitudinal–transverse relaxation-time inequality and its counterexample/repair, and a
coherent + dissipative qutrit non-vacuity witness from Section 5 of Chruściński–Fujii–Kimura–Ohno,
*Constraints for the spectra of generators of quantum dynamical semigroups*
(`RFunctDynamicalSemigroup_LAA.tex`, `arXiv:2106.08016v2`),
strictly inside `namespace Papers.arxiv_2106_08016`.

## Main declarations

- **Qubit ($n = 2$) exact value, triangle-inequality equivalence, and relaxation-time relation
  (``, ``)**:
  `optimalRelaxationBound_of_card_eq_two`, `optimalRelaxationBound_fin_two`,
  `qubit_le_half_sum_iff_le_add`, `qubit_relaxationRate_le_add_iff`,
  `qubit_relaxationRate_le_add_of_card_eq_two`, `qubit_relaxationRate_le_add`,
  `qubit_transverse_le_two_mul_longitudinal_time`, `relaxationRateMultiset_qubitJumpGenerator`,
  `exists_qubit_qds_transverse_eq_two_mul_longitudinal_time`,
  `exists_qubit_qds_not_two_mul_transverse_le_longitudinal_time`.
- **Joint intended-domain non-vacuity witness (coherent + dissipative qutrit QDS)**:
  `qutritHamiltonian`, `qutritJumpOp`, `qutritCoherentDissipativeGenerator`,
  `isQDSGenerator_qutritCoherentDissipativeGenerator`,
  `card_relaxationRateMultiset_qutritCoherentDissipativeGenerator`,
  `sum_relaxationRateMultiset_qutritCoherentDissipativeGenerator`,
  `qutritCoherentDissipativeGenerator_coherence_eigenmatrix`,
  `qutritCoherentDissipativeGenerator_population_eigenmatrix`,
  `exists_pos_mem_relaxationRateMultiset_qutritCoherentDissipativeGenerator`.

## Source correspondence

- `RFunctDynamicalSemigroup_LAA.tex` (``, lines
  389–402):
  - Qubit triangle inequality and `↔` rephrasing (lines 389–392):
    `qubit_le_half_sum_iff_le_add`, `qubit_relaxationRate_le_add_iff`,
    `qubit_relaxationRate_le_add_of_card_eq_two`, `qubit_relaxationRate_le_add`.
  - Bloch relaxation-time relation `` (lines 393–396):
    `qubit_transverse_le_two_mul_longitudinal_time`,
    `exists_qubit_qds_transverse_eq_two_mul_longitudinal_time`,
    `exists_qubit_qds_not_two_mul_transverse_le_longitudinal_time`.
  - Exact qubit constant `` (line 401):
    `optimalRelaxationBound_of_card_eq_two`, `optimalRelaxationBound_fin_two`.

## Formalization notes

- **Misplaced factor of $2$ upon taking reciprocals in `` (Section 5, lines
  393–395)**: From $\Gamma_1 \le \Gamma_2 + \Gamma_3$ (line 391), setting $\Gamma_2 = \Gamma_3 > 0$
  with $T_L = 1 / \Gamma_1$ and $T_T = 1 / \Gamma_2 = 1 / \Gamma_3$ (also fixing inline typo
  `(=1/\Gamma_2 = \Gamma_3)` on line 393) gives $\Gamma_1 \le 2 \Gamma_2$, i.e., $T_T \le 2 T_L$
  ($2 T_L \ge T_T$), whereas `\eqref{eq:TlTT}` writes $T_L \ge 2 T_T$. On
  `Matrix.qubitJumpGenerator` (`L = E_{0,1}`), $(\Gamma_1, \Gamma_2, \Gamma_3) = (1, 1 / 2, 1 / 2)$
  so $T_L = 1$ and $T_T = 2$, refuting $T_L \ge 2 T_T$ while attaining $T_T = 2 T_L$ sharply
  (`exists_qubit_qds_not_two_mul_transverse_le_longitudinal_time` and
  `qubit_transverse_le_two_mul_longitudinal_time`).
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2106_08016

open Matrix

/-! ### 1. Qubit ($n = 2$) Exact Constant, Triangle Inequality, and Relaxation-Time Relation -/

section QubitSpecialization

/-- **Exact Optimal Qubit Relaxation Bound**: for any two-element index type `Fintype.card n = 2`,
`optimalRelaxationBound n = 1 / 2`. -/
theorem optimalRelaxationBound_of_card_eq_two {n : Type*} [Fintype n] (hn : Fintype.card n = 2) :
    optimalRelaxationBound n = 1 / 2 := by
  have hnt : Nontrivial n := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hlo := one_div_card_le_optimalRelaxationBound (n := n)
  have hhi := optimalRelaxationBound_le_tracelessUpper (n := n)
  have hd2 : (Fintype.card n : ℝ) = 2 := by exact_mod_cast hn
  have hsqrt : √(2 * (1 - 1 / (2 : ℝ))) = 1 := by norm_num
  rw [hd2] at hlo hhi; rw [hsqrt] at hhi; linarith

/-- On `Fin 2`, `optimalRelaxationBound (Fin 2) = 1 / 2`. -/
@[simp]
theorem optimalRelaxationBound_fin_two : optimalRelaxationBound (Fin 2) = 1 / 2 :=
  optimalRelaxationBound_of_card_eq_two (Fintype.card_fin 2)

/-- For any triple of real relaxation rates `Γ : Fin 3 → ℝ`, the universal half-sum bound
`Γ i ≤ (1 / 2) * ∑ β, Γ β` holds for all `i : Fin 3` if and only if the triangle inequality
`Γ i ≤ Γ j + Γ k` holds for all pairwise distinct `i, j, k : Fin 3`. -/
theorem qubit_le_half_sum_iff_le_add (Γ : Fin 3 → ℝ) :
    (∀ i : Fin 3, Γ i ≤ (1 / 2 : ℝ) * ∑ β : Fin 3, Γ β) ↔
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → Γ i ≤ Γ j + Γ k := by
  constructor
  · intro h i j k hij hik hjk
    have hle := h i
    have hperm : ∑ β : Fin 3, Γ β = Γ i + Γ j + Γ k := by
      rw [Fin.sum_univ_three]
      fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all <;> ring
    linarith
  · intro h i
    fin_cases i
    · have h012 := h 0 1 2 (by decide) (by decide) (by decide)
      change Γ 0 ≤ (1 / 2 : ℝ) * ∑ β : Fin 3, Γ β
      rw [Fin.sum_univ_three]; linarith
    · have h102 := h 1 0 2 (by decide) (by decide) (by decide)
      change Γ 1 ≤ (1 / 2 : ℝ) * ∑ β : Fin 3, Γ β
      rw [Fin.sum_univ_three]; linarith
    · have h201 := h 2 0 1 (by decide) (by decide) (by decide)
      change Γ 2 ≤ (1 / 2 : ℝ) * ∑ β : Fin 3, Γ β
      rw [Fin.sum_univ_three]; linarith

/-- Equivalence rephrasing the $r(2) = 1 / 2$ relaxation-rate bound
`∀ γ ∈ relaxationRateMultiset ℒ, γ ≤ (1 / 2) * (relaxationRateMultiset ℒ).sum` as the triangle
inequality `Γ i ≤ Γ j + Γ k` for any enumeration `(List.ofFn Γ : Multiset ℝ) =
relaxationRateMultiset ℒ`. -/
theorem qubit_relaxationRate_le_add_iff {ℒ : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)}
    {Γ : Fin 3 → ℝ} (hΓ : (List.ofFn Γ : Multiset ℝ) = relaxationRateMultiset ℒ) :
    (∀ γ ∈ relaxationRateMultiset ℒ, γ ≤ (1 / 2 : ℝ) * (relaxationRateMultiset ℒ).sum) ↔
      ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k → Γ i ≤ Γ j + Γ k := by
  have hsum : (relaxationRateMultiset ℒ).sum = ∑ β : Fin 3, Γ β := by
    rw [← hΓ, Multiset.sum_coe, Fin.sum_ofFn]
  have hmem : (∀ γ ∈ relaxationRateMultiset ℒ, γ ≤ (1 / 2 : ℝ) * ∑ β : Fin 3, Γ β) ↔
      ∀ i : Fin 3, Γ i ≤ (1 / 2 : ℝ) * ∑ β : Fin 3, Γ β := by
    constructor
    · intro h i
      exact h (Γ i) (hΓ ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩))
    · intro h γ hγ
      rw [← hΓ, Multiset.mem_coe, List.mem_ofFn] at hγ
      obtain ⟨i, rfl⟩ := hγ
      exact h i
  rw [hsum, hmem, qubit_le_half_sum_iff_le_add]

/-- **Qubit Relaxation-Rate Triangle Inequality** (general two-level form): for any finite index
type `n` with `Fintype.card n = 2`, any QDS generator `ℒ` on `Matrix n n ℂ`, any enumeration
`(List.ofFn Γ : Multiset ℝ) = relaxationRateMultiset ℒ` with `Γ : Fin 3 → ℝ`, and any pairwise
distinct indices `i, j, k : Fin 3`, `Γ i ≤ Γ j + Γ k`. -/
theorem qubit_relaxationRate_le_add_of_card_eq_two {n : Type*} [Fintype n]
    (hn : Fintype.card n = 2) {ℒ : Module.End ℂ (Matrix n n ℂ)} (hℒ : IsQDSGenerator ℒ)
    {Γ : Fin 3 → ℝ} (hΓ : (List.ofFn Γ : Multiset ℝ) = relaxationRateMultiset ℒ)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Γ i ≤ Γ j + Γ k := by
  have hsum : (relaxationRateMultiset ℒ).sum = ∑ β : Fin 3, Γ β := by
    rw [← hΓ, Multiset.sum_coe, Fin.sum_ofFn]
  have hall : ∀ m : Fin 3, Γ m ≤ (1 / 2 : ℝ) * ∑ β : Fin 3, Γ β := fun m ↦ by
    have hmem : Γ m ∈ relaxationRateMultiset ℒ :=
      hΓ ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨m, rfl⟩)
    have hle := le_optimalRelaxationBound_mul_sum_relaxationRateMultiset hℒ hmem
    rwa [optimalRelaxationBound_of_card_eq_two hn, hsum] at hle
  exact (qubit_le_half_sum_iff_le_add Γ).mp hall i j k hij hik hjk

/-- **Qubit Relaxation-Rate Triangle Inequality** on `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem qubit_relaxationRate_le_add {ℒ : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)}
    (hℒ : IsQDSGenerator ℒ) {Γ : Fin 3 → ℝ}
    (hΓ : (List.ofFn Γ : Multiset ℝ) = relaxationRateMultiset ℒ)
    {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Γ i ≤ Γ j + Γ k :=
  qubit_relaxationRate_le_add_of_card_eq_two (Fintype.card_fin 2) hℒ hΓ hij hik hjk

/-- **Bloch Longitudinal–Transverse Relaxation-Time Inequality**: for any qubit QDS generator `ℒ`
whose reduced relaxation rates `Γ : Fin 3 → ℝ` satisfy `0 < Γ 0`, `0 < Γ 1`, and `Γ 1 = Γ 2`,
the transverse relaxation time `T_T = 1 / Γ 1` and longitudinal relaxation time `T_L = 1 / Γ 0`
satisfy `1 / Γ 1 ≤ 2 * (1 / Γ 0)` (`T_T ≤ 2 * T_L`, i.e., `2 * T_L ≥ T_T`). -/
theorem qubit_transverse_le_two_mul_longitudinal_time
    {ℒ : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)} (hℒ : IsQDSGenerator ℒ)
    {Γ : Fin 3 → ℝ} (hΓ : (List.ofFn Γ : Multiset ℝ) = relaxationRateMultiset ℒ)
    (h0 : 0 < Γ 0) (h1 : 0 < Γ 1) (h12 : Γ 1 = Γ 2) :
    1 / Γ 1 ≤ 2 * (1 / Γ 0) := by
  have htri : Γ 0 ≤ Γ 1 + Γ 2 :=
    qubit_relaxationRate_le_add hℒ hΓ (by decide) (by decide) (by decide)
  rw [mul_one_div, div_le_div_iff₀ h1 h0]; linarith

private lemma qubitJumpGenerator_offDiag_01 :
    qubitJumpGenerator (Matrix.single 0 1 1) = (-1 / 2 : ℂ) • Matrix.single 0 1 1 := by
  ext i j
  (fin_cases i <;> fin_cases j <;>
    simp [qubitJumpGenerator_def, gklsGenerator_apply, qubitJumpOp_def]); norm_num

private lemma qubitJumpGenerator_offDiag_10 :
    qubitJumpGenerator (Matrix.single 1 0 1) = (-1 / 2 : ℂ) • Matrix.single 1 0 1 := by
  ext i j
  (fin_cases i <;> fin_cases j <;>
    simp [qubitJumpGenerator_def, gklsGenerator_apply, qubitJumpOp_def]); norm_num

/-- Exact reduced relaxation-rate multiset of `Matrix.qubitJumpGenerator`:
`relaxationRateMultiset qubitJumpGenerator = {1, 1 / 2, 1 / 2}`. -/
theorem relaxationRateMultiset_qubitJumpGenerator :
    relaxationRateMultiset qubitJumpGenerator =
      (List.ofFn (![1, 1 / 2, 1 / 2] : Fin 3 → ℝ) : Multiset ℝ) := by
  let hℒ := isQDSGenerator_qubitJumpGenerator
  let T := restrictTraceless qubitJumpGenerator hℒ.trace_apply_eq_zero
  let v₀ : tracelessSubmodule (Fin 2) :=
    ⟨Matrix.single 1 1 1 - Matrix.single 0 0 1,
      mem_tracelessSubmodule.mpr (by simp [Matrix.trace, Fin.sum_univ_two])⟩
  let v₁ : tracelessSubmodule (Fin 2) :=
    ⟨Matrix.single 0 1 1, mem_tracelessSubmodule.mpr (by simp [Matrix.trace])⟩
  let v₂ : tracelessSubmodule (Fin 2) :=
    ⟨Matrix.single 1 0 1, mem_tracelessSubmodule.mpr (by simp [Matrix.trace])⟩
  let v : Fin 3 → tracelessSubmodule (Fin 2) := ![v₀, v₁, v₂]
  have hv_lin : LinearIndependent ℂ v := Fintype.linearIndependent_iff.mpr fun c hc i ↦ by
    have hmat : c 0 • v₀.1 + c 1 • v₁.1 + c 2 • v₂.1 = 0 := by
      simpa [Fin.sum_univ_three, v, add_assoc] using congrArg Subtype.val hc
    fin_cases i
    · simpa [v₀, v₁, v₂] using congrFun (congrFun hmat 1) 1
    · simpa [v₀, v₁, v₂] using congrFun (congrFun hmat 0) 1
    · simpa [v₀, v₁, v₂] using congrFun (congrFun hmat 1) 0
  have hcard : Fintype.card (Fin 3) = Module.finrank ℂ (tracelessSubmodule (Fin 2)) := by
    rw [finrank_tracelessSubmodule, Fintype.card_fin, Fintype.card_fin]; rfl
  let b : Module.Basis (Fin 3) ℂ (tracelessSubmodule (Fin 2)) :=
    basisOfLinearIndependentOfCardEqFinrank hv_lin hcard
  let d : Fin 3 → ℂ := ![-1, -1 / 2, -1 / 2]
  have hTb (j : Fin 3) : T (b j) = d j • b j := by
    apply Subtype.ext; rw [coe_restrictTraceless_apply, SetLike.val_smul]
    fin_cases j
    · simpa [b, v, v₀, d] using qubitJumpGenerator_eigenmatrix
    · simpa [b, v, v₁, d] using qubitJumpGenerator_offDiag_01
    · simpa [b, v, v₂, d] using qubitJumpGenerator_offDiag_10
  have hmat_diag : LinearMap.toMatrix b b T = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, hTb j, map_smul, Finsupp.smul_apply, b.repr_self,
      Finsupp.single_apply, Matrix.diagonal_apply, smul_eq_mul]
    by_cases hij : j = i
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  have hchar : T.charpoly =
      ((Polynomial.X - Polynomial.C (-1 : ℂ)) * (Polynomial.X - Polynomial.C (-1 / 2 : ℂ))) *
        (Polynomial.X - Polynomial.C (-1 / 2 : ℂ)) := by
    rw [← LinearMap.charpoly_toMatrix T b, hmat_diag, Matrix.charpoly_diagonal, Fin.prod_univ_three]
    rfl
  have hroots : T.charpoly.roots = {-1, -1 / 2, -1 / 2} := by
    have hne1 : Polynomial.X - Polynomial.C (-1 : ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    have hne2 : Polynomial.X - Polynomial.C (-1 / 2 : ℂ) ≠ 0 := Polynomial.X_sub_C_ne_zero _
    rw [hchar, Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne2),
      Polynomial.roots_mul (mul_ne_zero hne1 hne2), Polynomial.roots_X_sub_C,
      Polynomial.roots_X_sub_C]; rfl
  have hlist : List.ofFn (![1, 1 / 2, 1 / 2] : Fin 3 → ℝ) = [1, 1 / 2, 1 / 2] := by
    simp [List.ofFn_succ]
  have hv1 : -(-1 : ℂ).re = (1 : ℝ) := by norm_num
  have hv2 : -(-1 / 2 : ℂ).re = (1 / 2 : ℝ) := by norm_num
  rw [relaxationRateMultiset_def, roots_charpoly_erase_zero _ hℒ.trace_apply_eq_zero, hroots, hlist]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, hv1, hv2]; rfl

/-- Sharpness of `qubit_transverse_le_two_mul_longitudinal_time`: `Matrix.qubitJumpGenerator`
attains `1 / Γ 1 = 2 * (1 / Γ 0)` with `Γ = ![1, 1 / 2, 1 / 2]`. -/
theorem exists_qubit_qds_transverse_eq_two_mul_longitudinal_time :
    ∃ (ℒ : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (Γ : Fin 3 → ℝ),
      IsQDSGenerator ℒ ∧ (List.ofFn Γ : Multiset ℝ) = relaxationRateMultiset ℒ ∧
        0 < Γ 0 ∧ 0 < Γ 1 ∧ Γ 1 = Γ 2 ∧ 1 / Γ 1 = 2 * (1 / Γ 0) :=
  ⟨qubitJumpGenerator, ![1, 1 / 2, 1 / 2], isQDSGenerator_qubitJumpGenerator,
    relaxationRateMultiset_qubitJumpGenerator.symm, by norm_num, by norm_num, rfl, by norm_num⟩

/-- Counterexample refuting the reversed inequality `2 * (1 / Γ 1) ≤ 1 / Γ 0` (`T_L ≥ 2 * T_T`)
from `\eqref{eq:TlTT}` on `Matrix.qubitJumpGenerator`, which satisfies all hypotheses with
`Γ = ![1, 1 / 2, 1 / 2]` (`T_L = 1` and `T_T = 2`). -/
theorem exists_qubit_qds_not_two_mul_transverse_le_longitudinal_time :
    ∃ (ℒ : Module.End ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (Γ : Fin 3 → ℝ),
      IsQDSGenerator ℒ ∧ (List.ofFn Γ : Multiset ℝ) = relaxationRateMultiset ℒ ∧
        0 < Γ 0 ∧ 0 < Γ 1 ∧ Γ 1 = Γ 2 ∧ ¬ (2 * (1 / Γ 1) ≤ 1 / Γ 0) :=
  ⟨qubitJumpGenerator, ![1, 1 / 2, 1 / 2], isQDSGenerator_qubitJumpGenerator,
    relaxationRateMultiset_qubitJumpGenerator.symm, by norm_num, by norm_num, rfl, by norm_num⟩

end QubitSpecialization

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness (Coherent + Dissipative Qutrit QDS) -/

section QutritCoherentDissipativeWitness

/-- Nonzero Hermitian qutrit Hamiltonian $H = \mathrm{diag}(1, 0, -1) \in M_3(\mathbb{C})$. -/
def qutritHamiltonian : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 0, -1]

/-- Definitional expansion of `qutritHamiltonian`. -/
theorem qutritHamiltonian_def : qutritHamiltonian = Matrix.diagonal ![1, 0, -1] := by rfl

/-- `qutritHamiltonian` is nonzero. -/
theorem qutritHamiltonian_ne_zero : qutritHamiltonian ≠ 0 := fun h ↦ by
  have h00 := congrFun (congrFun h 0) 0; simp [qutritHamiltonian_def] at h00

/-- `qutritHamiltonian` is Hermitian. -/
theorem isHermitian_qutritHamiltonian : qutritHamiltonian.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [qutritHamiltonian_def]

/-- Two-channel cascade amplitude-damping jump operators $L_0 = E_{0, 1}$ and $L_1 = E_{1, 2}$ on
$M_3(\mathbb{C})$. -/
def qutritJumpOp : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ
  | 0 => Matrix.single 0 1 1
  | 1 => Matrix.single 1 2 1

/-- Definitional expansion of `qutritJumpOp`. -/
theorem qutritJumpOp_def (k : Fin 2) :
    qutritJumpOp k = match k with | 0 => Matrix.single 0 1 1 | 1 => Matrix.single 1 2 1 := by
  fin_cases k <;> rfl

/-- Each channel of `qutritJumpOp` is nonzero. -/
theorem qutritJumpOp_ne_zero (k : Fin 2) : qutritJumpOp k ≠ 0 := by
  fin_cases k
  · intro h; have h01 := congrFun (congrFun h 0) 1; simp [qutritJumpOp_def] at h01
  · intro h; have h12 := congrFun (congrFun h 1) 2; simp [qutritJumpOp_def] at h12

/-- Each channel of `qutritJumpOp` is traceless. -/
@[simp]
theorem trace_qutritJumpOp (k : Fin 2) : (qutritJumpOp k).trace = 0 := by
  fin_cases k <;> simp [qutritJumpOp_def, Matrix.trace]

/-- Each channel of `qutritJumpOp` has unit squared Frobenius norm. -/
@[simp]
theorem norm_sq_qutritJumpOp (k : Fin 2) : ‖qutritJumpOp k‖ ^ 2 = 1 := by
  rw [frobenius_norm_sq_eq_sum_normSq, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three]
  fin_cases k <;> simp [qutritJumpOp_def]

/-- Non-degenerate three-level (`Fin 3`) open quantum system generator combining the nonzero
coherent Hamiltonian `qutritHamiltonian` with the two cascade dissipative channels `qutritJumpOp`.
-/
def qutritCoherentDissipativeGenerator : Module.End ℂ (Matrix (Fin 3) (Fin 3) ℂ) :=
  gklsGenerator qutritHamiltonian qutritJumpOp

/-- Definitional expansion of `qutritCoherentDissipativeGenerator`. -/
theorem qutritCoherentDissipativeGenerator_def :
    qutritCoherentDissipativeGenerator =
      gklsGenerator qutritHamiltonian qutritJumpOp := by rfl

/-- `qutritCoherentDissipativeGenerator` is a quantum dynamical semigroup generator. -/
theorem isQDSGenerator_qutritCoherentDissipativeGenerator :
    IsQDSGenerator qutritCoherentDissipativeGenerator :=
  isQDSGenerator_gklsGenerator isHermitian_qutritHamiltonian qutritJumpOp

/-- `qutritCoherentDissipativeGenerator` has $3^2 - 1 = 8$ reduced relaxation rates. -/
@[simp]
theorem card_relaxationRateMultiset_qutritCoherentDissipativeGenerator :
    (relaxationRateMultiset qutritCoherentDissipativeGenerator).card = 8 := by
  rw [card_relaxationRateMultiset isQDSGenerator_qutritCoherentDissipativeGenerator,
    Fintype.card_fin]; rfl

/-- The sum of the $8$ reduced relaxation rates of `qutritCoherentDissipativeGenerator` is $6$. -/
@[simp]
theorem sum_relaxationRateMultiset_qutritCoherentDissipativeGenerator :
    (relaxationRateMultiset qutritCoherentDissipativeGenerator).sum = 6 := by
  rw [qutritCoherentDissipativeGenerator_def,
    sum_relaxationRateMultiset_gklsGenerator qutritHamiltonian trace_qutritJumpOp,
    Fintype.card_fin, Fin.sum_univ_two, norm_sq_qutritJumpOp, norm_sq_qutritJumpOp]
  norm_num

/-- Coherent-dissipative eigenmatrix $E_{0, 2}$ of `qutritCoherentDissipativeGenerator` with
complex oscillatory-decaying eigenvalue $-\frac{1}{2} - 2\mathrm{i}$. -/
theorem qutritCoherentDissipativeGenerator_coherence_eigenmatrix :
    qutritCoherentDissipativeGenerator (Matrix.single 0 2 1) =
      (-1 / 2 - 2 * Complex.I : ℂ) • Matrix.single 0 2 1 := by
  ext i j
  (fin_cases i <;> fin_cases j <;>
    simp [qutritCoherentDissipativeGenerator_def, gklsGenerator_apply, qutritHamiltonian_def,
      qutritJumpOp_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]); ring

/-- Population eigenmatrix $E_{1, 1} - E_{0, 0}$ of `qutritCoherentDissipativeGenerator` with
eigenvalue $-1$. -/
theorem qutritCoherentDissipativeGenerator_population_eigenmatrix :
    qutritCoherentDissipativeGenerator (Matrix.single 1 1 1 - Matrix.single 0 0 1) =
      (-1 : ℂ) • (Matrix.single 1 1 1 - Matrix.single 0 0 1) := by
  ext i j
  (fin_cases i <;> fin_cases j <;>
    simp [qutritCoherentDissipativeGenerator_def, gklsGenerator_apply, qutritHamiltonian_def,
      qutritJumpOp_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]); norm_num

/-- The oscillatory coherence mode contributes `1 / 2` to
`relaxationRateMultiset qutritCoherentDissipativeGenerator`. -/
theorem half_mem_relaxationRateMultiset_qutritCoherentDissipativeGenerator :
    (1 / 2 : ℝ) ∈ relaxationRateMultiset qutritCoherentDissipativeGenerator := by
  have hu_ne : (Matrix.single 0 2 (1 : ℂ) : Matrix (Fin 3) (Fin 3) ℂ) ≠ 0 := fun h ↦ by
    have h02 := congrFun (congrFun h 0) 2; simp at h02
  have hμ_ne : (-1 / 2 - 2 * Complex.I : ℂ) ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; norm_num at hre
  have hre_eq : -(-1 / 2 - 2 * Complex.I : ℂ).re = 1 / 2 := by norm_num
  exact hre_eq ▸ neg_re_mem_relaxationRateMultiset_of_eq_smul hu_ne hμ_ne
    qutritCoherentDissipativeGenerator_coherence_eigenmatrix

/-- The population decay mode contributes `1` to
`relaxationRateMultiset qutritCoherentDissipativeGenerator`. -/
theorem one_mem_relaxationRateMultiset_qutritCoherentDissipativeGenerator :
    (1 : ℝ) ∈ relaxationRateMultiset qutritCoherentDissipativeGenerator := by
  have hu_ne : (Matrix.single 1 1 (1 : ℂ) - Matrix.single 0 0 1 :
      Matrix (Fin 3) (Fin 3) ℂ) ≠ 0 := fun h ↦ by
    have h11 := congrFun (congrFun h 1) 1; simp at h11
  have hre_eq : -(-1 : ℂ).re = 1 := by norm_num
  exact hre_eq ▸ neg_re_mem_relaxationRateMultiset_of_eq_smul hu_ne (by norm_num : (-1 : ℂ) ≠ 0)
    qutritCoherentDissipativeGenerator_population_eigenmatrix

/-- **Joint Intended-Domain Non-Vacuity Witness**: `qutritCoherentDissipativeGenerator` is a
three-level QDS generator with both a nonzero Hamiltonian and nonzero jump operators, total
relaxation rate `(relaxationRateMultiset ...).sum = 6 > 0`, and strictly positive relaxation rates
satisfying the tightened qutrit bound `Γ ≤ ((1 + √(4 / 3)) / 6) * 6`. -/
theorem exists_pos_mem_relaxationRateMultiset_qutritCoherentDissipativeGenerator :
    IsQDSGenerator qutritCoherentDissipativeGenerator ∧
      (relaxationRateMultiset qutritCoherentDissipativeGenerator).card = 8 ∧
      (relaxationRateMultiset qutritCoherentDissipativeGenerator).sum = 6 ∧
      ∃ Γ ∈ relaxationRateMultiset qutritCoherentDissipativeGenerator,
        0 < Γ ∧
          Γ ≤ ((1 + √(4 / 3)) / 6) *
            (relaxationRateMultiset qutritCoherentDissipativeGenerator).sum := by
  refine ⟨isQDSGenerator_qutritCoherentDissipativeGenerator,
    card_relaxationRateMultiset_qutritCoherentDissipativeGenerator,
    sum_relaxationRateMultiset_qutritCoherentDissipativeGenerator,
    1, one_mem_relaxationRateMultiset_qutritCoherentDissipativeGenerator, zero_lt_one, ?_⟩
  have hbound := le_tracelessUpper_div_card_mul_sum_relaxationRateMultiset
    isQDSGenerator_qutritCoherentDissipativeGenerator
    one_mem_relaxationRateMultiset_qutritCoherentDissipativeGenerator
  have hconst : (1 + √(2 * (1 - 1 / (Fintype.card (Fin 3) : ℝ)))) /
      (2 * (Fintype.card (Fin 3) : ℝ)) = (1 + √(4 / 3)) / 6 := by
    rw [Fintype.card_fin]; norm_num
  rwa [hconst] at hbound

end QutritCoherentDissipativeWitness

end Papers.arxiv_2106_08016
