module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hüseyin Talha Şenyaşa and Gökhan Torun, "Golden states in resource theory of superposition",
arXiv:2111.05690 (v2), https://arxiv.org/abs/2111.05690, Phys. Rev. A 105, 042410 (2022),
DOI: 10.1103/PhysRevA.105.042410. Original paper copyright (c) 2021 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2111_05690.QutritMaximal

/-!
# Full-Rank Kraus Dichotomy and Qutrit Nonexistence Analysis

Formalizes the general-dimension full superposition-rank Kraus conversion dichotomy and coordinate
norm monotonicity for arbitrary superposition-free channels, the concrete counterexample for the
signed qutrit eigenvector sign discrepancy, and the complete analysis of the equal-overlap qutrit
setting $s = 1 / 2$ establishing nonexistence of maximal superposition states and non-sufficiency
of the minimum-eigenvalue and uniform-majorization conditions.

## Main declarations

- Full superposition-rank Kraus dichotomy and norm monotonicity:
  `IsMaximalSuperpositionState.coord_ne_zero`, `full_superposition_rank_kraus_dichotomy`,
  `general_channel_full_rank_norm_sq_ge`.
- Signed qutrit eigenvector sign counterexample:
  `qutrit_signed_inner_eq40_counterexample`.
- Qutrit $s = 1 / 2$ eigensystem, real vs. complex candidate analysis, and nonexistence:
  `qutrit_half_eigensystem`, `qutrit_half_no_real_prop1`, `cubeRootOmega`, `cubeRootOmega_def`,
  `psiHalfOmega`, `psiHalfOmega_def`, `qutrit_half_complex_prop1_counterexample`,
  `qutrit_half_no_maximal_state`, `qutrit_prop1_not_sufficient`.

## Source correspondence

Formalizes the full superposition-rank conversion analysis of Section III (lines 388–390 of
``, ``) and the $s = 1 / 2$ nonexistence analysis of Section IV.B
(``, lines 533–546, together with Eq. (40), lines 519–521)
of `arXiv:2111.05690v2`.

## Formalization Notes

1. In Section IV.B (Eq. (40), lines 519–521 of `arXiv:2111.05690v2`), for the signed real overlap
   setting $\langle c_1 | c_2 \rangle = -s$,
   $\langle c_1 | c_3 \rangle = \langle c_2 | c_3 \rangle = s$, the displayed vector
   $\vec{x}_1 = (1, 0, -1)^{\mathsf{T}}$ is not an eigenvector of $G$ for $s \neq 0$
   (`qutrit_signed_inner_eq40_counterexample`); replacing it by $(1, 0, 1)^{\mathsf{T}}$ alongside
   $\vec{x}_2 = (1, -1, 0)^{\mathsf{T}}$ spans the $(1 + s)$-eigenspace
   (`qutrit_signed_inner_eigensystem`).
2. In Section IV.B (``, lines 541–545 of
   `arXiv:2111.05690v2`), at $s = 1 / 2$ the exclusion of $\tilde{\psi}_i = 1 / 3$ holds for real
   coefficients $a_1, a_2 \in \mathbb{R}$ (`qutrit_half_no_real_prop1`), whereas over $\mathbb{C}$
   the normalized minimum-eigenvalue eigenvector `psiHalfOmega` satisfies both conditions of
   Proposition 1 (`qutrit_half_complex_prop1_counterexample`). Nevertheless, no maximal
   superposition state exists at $s = 1 / 2$ under arbitrary superposition-free channels
   (`qutrit_half_no_maximal_state`), which also refutes the sufficiency conjecture stated at
   lines 388–390 of Section III (`qutrit_prop1_not_sufficient`).
-/

public section

open Module
open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2111_05690

private lemma star_mul_self_eq_ofReal_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have h : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.conj_mul, ← RCLike.ofReal_pow]
    rfl
  exact h

/-! ### Full Superposition-Rank Kraus Dichotomy and Coordinate Norm Monotonicity -/

section FullSuperpositionRank

private lemma exists_preimage_of_freeKrausMatrix_mulVec {d : ℕ} {f : Fin d → Fin d}
    {α ψ φ : Fin d → ℂ} {β₀ : ℂ} (hβ₀ : β₀ ≠ 0) (hφ_ne : ∀ k : Fin d, φ k ≠ 0)
    (hmul : freeKrausMatrix f α *ᵥ ψ = β₀ • φ) (k : Fin d) :
    ∃ j : Fin d, f j = k ∧ ψ j ≠ 0 := by
  have hk := congrFun hmul k
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hk
  by_contra hnone
  push Not at hnone
  have hsum0 : (∑ j : Fin d, freeKrausMatrix f α k j * ψ j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [freeKrausMatrix_apply]
      by_cases hfj : f j = k <;> simp [hfj, hnone j]
  exact mul_ne_zero hβ₀ (hφ_ne k) (hk.symm.trans hsum0)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  {d : ℕ}

/-- Every coordinate of a maximal superposition state `ψ` is nonzero when `c` is linearly
independent. -/
theorem IsMaximalSuperpositionState.coord_ne_zero {c : Fin d → H}
    (hc_li : LinearIndependent ℂ c) {ψ : Fin d → ℂ} (hmax : IsMaximalSuperpositionState c ψ)
    (i : Fin d) : ψ i ≠ 0 := by
  by_cases hd0 : d = 0
  · subst hd0; exact Fin.elim0 i
  · let v : Fin d → ℂ := fun _ ↦ 1
    have hv_ne : v ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 ⟨0, Nat.pos_of_ne_zero hd0⟩)
    have hket_pos : 0 < ‖ketVec c v‖ := norm_pos_iff.mpr fun h0 ↦
      hv_ne (ketVec_injective c hc_li (h0.trans (ketVec_zero c).symm))
    let φ : Fin d → ℂ := (((‖ketVec c v‖⁻¹ : ℝ) : ℂ)) • v
    have hφ_norm : ‖ketVec c φ‖ = 1 := by
      rw [ketVec_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr hket_pos.le), inv_mul_cancel₀ hket_pos.ne']
    have hφ_ne : ∀ k : Fin d, φ k ≠ 0 := fun k ↦ by simp [φ, v, hket_pos.ne']
    obtain ⟨m, K, hK, hkraus⟩ := hmax.2 φ hφ_norm
    obtain ⟨hsmul, hsum⟩ := hK.1.apply_eq_smul_of_krausApply_rankOne hmax.1 hφ_norm hkraus
    choose β hβ_eq hβ_sq using hsmul
    have hβ_sum : ∑ n : Fin m, ‖β n‖ ^ 2 = 1 :=
      (Finset.sum_congr rfl fun n _ ↦ hβ_sq n).trans hsum
    have hex_n : ∃ n : Fin m, β n ≠ 0 := by
      by_contra hall; push Not at hall
      exact one_ne_zero (hβ_sum.symm.trans (Finset.sum_eq_zero fun n _ ↦ by simp [hall n]))
    obtain ⟨n, hβn⟩ := hex_n
    obtain ⟨f, α, hKn⟩ := hK.2 n
    have hmul : freeKrausMatrix f α *ᵥ ψ = β n • φ :=
      ketVec_injective c hc_li (by
        rw [← ketVec_freeKrausMatrix_mulVec c (K n) f α hKn ψ, hβ_eq n, ← ketVec_smul c (β n) φ])
    have hex := exists_preimage_of_freeKrausMatrix_mulVec hβn hφ_ne hmul
    have hinj : Function.Injective f :=
      Finite.injective_iff_surjective.mpr fun k ↦ ⟨(hex k).choose, (hex k).choose_spec.1⟩
    obtain ⟨j, hfj, hψj⟩ := hex (f i)
    exact hinj hfj ▸ hψj

/-- Full superposition-rank Kraus operator dichotomy: when a superposition-free channel `K`
converts a normalized pure state `ketVec c ψ` with nowhere-vanishing coordinates into a normalized
pure state `ketVec c φ` with nowhere-vanishing coordinates, there exist post-measurement amplitudes
`β : ι → ℂ` with `∑ n, ‖β n‖ ^ 2 = 1` such that every `K n` either annihilates `ketVec c ψ` (when
`β n = 0`) or acts on `c` by a rescaled basis permutation (when `β n ≠ 0`). -/
theorem full_superposition_rank_kraus_dichotomy {ι : Type*} [Fintype ι] {c : Fin d → H}
    (hc_li : LinearIndependent ℂ c) {K : ι → (H →ₗ[ℂ] H)} (hK : IsSuperpositionFreeChannel c K)
    {ψ φ : Fin d → ℂ} (hψ_norm : ‖ketVec c ψ‖ = 1) (hφ_norm : ‖ketVec c φ‖ = 1)
    (hψ_ne : ∀ j : Fin d, ψ j ≠ 0) (hφ_ne : ∀ k : Fin d, φ k ≠ 0)
    (hkraus : QuantumInformation.krausApply K
        (InnerProductSpace.rankOne ℂ (ketVec c ψ) (ketVec c ψ)) =
      InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ)) :
    ∃ β : ι → ℂ, (∑ n : ι, ‖β n‖ ^ 2 = 1) ∧ ∀ n : ι,
      (β n = 0 ∧ K n (ketVec c ψ) = 0) ∨
        (β n ≠ 0 ∧ ∃ σ : Equiv.Perm (Fin d),
          ∀ j : Fin d, K n (c j) = (β n * (φ (σ j) / ψ j)) • c (σ j)) := by
  obtain ⟨hsmul, hsum⟩ := hK.1.apply_eq_smul_of_krausApply_rankOne hψ_norm hφ_norm hkraus
  choose β hβ_eq hβ_sq using hsmul
  have hβ_sum : ∑ n : ι, ‖β n‖ ^ 2 = 1 :=
    (Finset.sum_congr rfl fun n _ ↦ hβ_sq n).trans hsum
  refine ⟨β, hβ_sum, fun n ↦ ?_⟩
  by_cases hβ0 : β n = 0
  · exact Or.inl ⟨hβ0, by rw [hβ_eq n, hβ0, zero_smul]⟩
  · refine Or.inr ⟨hβ0, ?_⟩
    obtain ⟨f, α, hKn⟩ := hK.2 n
    have hmul : freeKrausMatrix f α *ᵥ ψ = β n • φ :=
      ketVec_injective c hc_li (by
        rw [← ketVec_freeKrausMatrix_mulVec c (K n) f α hKn ψ, hβ_eq n, ← ketVec_smul c (β n) φ])
    have hsurj : Function.Surjective f := fun k ↦
      let ⟨j, hfj, _⟩ := exists_preimage_of_freeKrausMatrix_mulVec hβ0 hφ_ne hmul k
      ⟨j, hfj⟩
    have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
    refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, fun j ↦ ?_⟩
    change K n (c j) = (β n * (φ (f j) / ψ j)) • c (f j)
    have hj := congrFun hmul (f j)
    rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hj
    have hcollapse : (∑ j' : Fin d, freeKrausMatrix f α (f j) j' * ψ j') = α j * ψ j := by
      have hterm : ∀ j' : Fin d,
          freeKrausMatrix f α (f j) j' * ψ j' = if j' = j then α j * ψ j else 0 := fun j' ↦ by
        rw [freeKrausMatrix_apply]
        by_cases hjj : j' = j
        · subst hjj; simp
        · simp [show f j' ≠ f j from fun h ↦ hjj (hinj h), hjj]
      simp_rw [hterm]; simp
    rw [hcollapse] at hj
    have hα : α j = β n * (φ (f j) / ψ j) := by
      rw [mul_div_assoc', eq_div_iff (hψ_ne j)]
      exact hj
    rw [hKn j, hα]

/-- Coordinate Euclidean norm monotonicity and equality rigidity for arbitrary superposition-free
channels between nowhere-vanishing normalized pure states: `∑ k, ‖φ k‖ ^ 2 ≤ ∑ j, ‖ψ j‖ ^ 2`, and
when `c` spans `H` and equality holds, every Kraus operator with `β n = 0` vanishes identically
while the remaining Kraus operators act as rescaled permutations satisfying
`‖ψ j‖ ^ 2 = ∑ n, ‖β n‖ ^ 2 * ‖φ (σ n j)‖ ^ 2`. -/
theorem general_channel_full_rank_norm_sq_ge {ι : Type*} [Fintype ι] {c : Fin d → H}
    (hc : ∀ i : Fin d, ‖c i‖ = 1) (hc_li : LinearIndependent ℂ c)
    {K : ι → (H →ₗ[ℂ] H)} (hK : IsSuperpositionFreeChannel c K)
    {ψ φ : Fin d → ℂ} (hψ_norm : ‖ketVec c ψ‖ = 1) (hφ_norm : ‖ketVec c φ‖ = 1)
    (hψ_ne : ∀ j : Fin d, ψ j ≠ 0) (hφ_ne : ∀ k : Fin d, φ k ≠ 0)
    (hkraus : QuantumInformation.krausApply K
        (InnerProductSpace.rankOne ℂ (ketVec c ψ) (ketVec c ψ)) =
      InnerProductSpace.rankOne ℂ (ketVec c φ) (ketVec c φ)) :
    (∑ k : Fin d, ‖φ k‖ ^ 2 ≤ ∑ j : Fin d, ‖ψ j‖ ^ 2) ∧
      (Submodule.span ℂ (Set.range c) = ⊤ →
        ∑ k : Fin d, ‖φ k‖ ^ 2 = ∑ j : Fin d, ‖ψ j‖ ^ 2 →
        ∃ (β : ι → ℂ) (σ : ι → Equiv.Perm (Fin d)),
          (∑ n : ι, ‖β n‖ ^ 2 = 1) ∧
          (∀ n : ι, β n = 0 → K n = 0) ∧
          (∀ n : ι, β n ≠ 0 → ∀ j : Fin d,
            K n (c j) = (β n * (φ (σ n j) / ψ j)) • c (σ n j)) ∧
          (∀ j : Fin d, ‖ψ j‖ ^ 2 = ∑ n : ι, ‖β n‖ ^ 2 * ‖φ (σ n j)‖ ^ 2)) := by
  classical
  obtain ⟨β, hβ_sum, hdich⟩ :=
    full_superposition_rank_kraus_dichotomy hc_li hK hψ_norm hφ_norm hψ_ne hφ_ne hkraus
  let σ : ι → Equiv.Perm (Fin d) := fun n ↦
    if h : β n = 0 then Equiv.refl (Fin d)
    else ((hdich n).resolve_left fun h0 ↦ h h0.1).2.choose
  have hσ_act : ∀ n : ι, β n ≠ 0 → ∀ j : Fin d,
      K n (c j) = (β n * (φ (σ n j) / ψ j)) • c (σ n j) := fun n hn j ↦ by
    have hdef : σ n = ((hdich n).resolve_left fun h0 ↦ hn h0.1).2.choose := by simp [σ, hn]
    rw [hdef]
    exact ((hdich n).resolve_left fun h0 ↦ hn h0.1).2.choose_spec j
  let rem : ι → Fin d → ℝ := fun n j ↦ if β n = 0 then ‖ψ j‖ ^ 2 * ‖K n (c j)‖ ^ 2 else 0
  have hrem_nn : ∀ n j, 0 ≤ rem n j := fun n j ↦ by
    dsimp [rem]
    split_ifs
    · positivity
    · exact le_rfl
  have hterm : ∀ (n : ι) (j : Fin d),
      ‖ψ j‖ ^ 2 * ‖K n (c j)‖ ^ 2 = rem n j + ‖β n‖ ^ 2 * ‖φ (σ n j)‖ ^ 2 := fun n j ↦ by
    by_cases hn : β n = 0
    · simp [rem, hn]
    · simp only [rem, hn, ↓reduceIte, zero_add]
      rw [hσ_act n hn j, norm_smul, hc (σ n j), mul_one, norm_mul, norm_div]
      have hψj : ‖ψ j‖ ≠ 0 := norm_ne_zero_iff.mpr (hψ_ne j)
      field_simp
  have hrow : ∀ j : Fin d,
      ‖ψ j‖ ^ 2 = (∑ n : ι, rem n j) + ∑ n : ι, ‖β n‖ ^ 2 * ‖φ (σ n j)‖ ^ 2 := fun j ↦ by
    calc
      ‖ψ j‖ ^ 2 = ‖ψ j‖ ^ 2 * ∑ n : ι, ‖K n (c j)‖ ^ 2 := by
        rw [hK.1.sum_norm_sq_apply_eq_one (hc j), mul_one]
      _ = ∑ n : ι, ‖ψ j‖ ^ 2 * ‖K n (c j)‖ ^ 2 := Finset.mul_sum _ _ _
      _ = ∑ n : ι, (rem n j + ‖β n‖ ^ 2 * ‖φ (σ n j)‖ ^ 2) :=
        Finset.sum_congr rfl fun n _ ↦ hterm n j
      _ = (∑ n : ι, rem n j) + ∑ n : ι, ‖β n‖ ^ 2 * ‖φ (σ n j)‖ ^ 2 :=
        Finset.sum_add_distrib
  have hperm_sum : (∑ j : Fin d, ∑ n : ι, ‖β n‖ ^ 2 * ‖φ (σ n j)‖ ^ 2) =
      ∑ k : Fin d, ‖φ k‖ ^ 2 := by
    rw [Finset.sum_comm]
    have hinner : ∀ n : ι,
        (∑ j : Fin d, ‖β n‖ ^ 2 * ‖φ (σ n j)‖ ^ 2) =
          ‖β n‖ ^ 2 * ∑ k : Fin d, ‖φ k‖ ^ 2 := fun n ↦ by
      rw [← Finset.mul_sum, Equiv.sum_comp (σ n) (fun k ↦ ‖φ k‖ ^ 2)]
    simp_rw [hinner, ← Finset.sum_mul, hβ_sum, one_mul]
  have hmaster : ∑ j : Fin d, ‖ψ j‖ ^ 2 =
      (∑ j : Fin d, ∑ n : ι, rem n j) + ∑ k : Fin d, ‖φ k‖ ^ 2 := by
    calc
      ∑ j : Fin d, ‖ψ j‖ ^ 2 =
          ∑ j : Fin d, ((∑ n : ι, rem n j) + ∑ n : ι, ‖β n‖ ^ 2 * ‖φ (σ n j)‖ ^ 2) :=
        Finset.sum_congr rfl fun j _ ↦ hrow j
      _ = (∑ j : Fin d, ∑ n : ι, rem n j) +
            ∑ j : Fin d, ∑ n : ι, ‖β n‖ ^ 2 * ‖φ (σ n j)‖ ^ 2 :=
        Finset.sum_add_distrib
      _ = (∑ j : Fin d, ∑ n : ι, rem n j) + ∑ k : Fin d, ‖φ k‖ ^ 2 := by
        rw [hperm_sum]
  have hrem_sum_nn : 0 ≤ ∑ j : Fin d, ∑ n : ι, rem n j :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun n _ ↦ hrem_nn n j
  refine ⟨by linarith, fun hc_span heq ↦ ⟨β, σ, hβ_sum, ?_, hσ_act, ?_⟩⟩
  · have hrem_tot_zero : (∑ j : Fin d, ∑ n : ι, rem n j) = 0 := by linarith
    have hrem_zero : ∀ (j : Fin d) (n : ι), rem n j = 0 := fun j n ↦ by
      have hj0 : (∑ n' : ι, rem n' j) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
          Finset.sum_nonneg fun n' _ ↦ hrem_nn n' j').mp hrem_tot_zero j (Finset.mem_univ j)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun n' _ ↦ hrem_nn n' j).mp hj0 n
        (Finset.mem_univ n)
    intro n hn
    have hKn_basis : ∀ j : Fin d, K n (c j) = 0 := fun j ↦ by
      have hr0 := hrem_zero j n
      simp only [rem, hn, ↓reduceIte] at hr0
      have hψj_pos : 0 < ‖ψ j‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (hψ_ne j))
      have hK_sq : ‖K n (c j)‖ ^ 2 = 0 := (mul_eq_zero.mp hr0).resolve_left hψj_pos.ne'
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hK_sq)
    ext x
    induction (hc_span ▸ Submodule.mem_top : x ∈ Submodule.span ℂ (Set.range c))
      using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨j, rfl⟩ := hy
        exact hKn_basis j
    | zero => simp
    | add u v _ _ hu hv => simp [map_add, hu, hv]
    | smul a u _ hu => simp [map_smul, hu]
  · have hrem_tot_zero : (∑ j : Fin d, ∑ n : ι, rem n j) = 0 := by linarith
    intro j
    have hj0 : (∑ n : ι, rem n j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
        Finset.sum_nonneg fun n' _ ↦ hrem_nn n' j').mp hrem_tot_zero j (Finset.mem_univ j)
    rw [hrow j, hj0, zero_add]

end FullSuperpositionRank

/-! ### Signed Qutrit Eigenvector Sign Counterexample -/

section SignedQutritCounterexample

/-- Concrete qutrit basis realization at `s = 1 / 4` for the signed real overlap family
`⟪c 0, c 1⟫ = -1 / 4`, `⟪c 0, c 2⟫ = ⟪c 1, c 2⟫ = 1 / 4` showing that `![1, 0, -1]` is not an
eigenvector of `superpositionGramMatrix c` for any eigenvalue, whereas `![1, 0, 1]` is an
eigenvector with eigenvalue `5 / 4 = 1 + 1 / 4`. -/
theorem qutrit_signed_inner_eq40_counterexample :
    ∃ c : Fin 3 → EuclideanSpace ℂ (Fin 3),
      (∀ i : Fin 3, ‖c i‖ = 1) ∧
      LinearIndependent ℂ c ∧
      Submodule.span ℂ (Set.range c) = ⊤ ∧
      ⟪c 0, c 1⟫_ℂ = -(1 / 4 : ℂ) ∧
      ⟪c 0, c 2⟫_ℂ = (1 / 4 : ℂ) ∧
      ⟪c 1, c 2⟫_ℂ = (1 / 4 : ℂ) ∧
      superpositionGramMatrix c *ᵥ (![1, 0, -1] : Fin 3 → ℂ) ≠
        ((1 + (1 / 4 : ℝ) : ℝ) : ℂ) • (![1, 0, -1] : Fin 3 → ℂ) ∧
      (¬ ∃ μ : ℂ, superpositionGramMatrix c *ᵥ (![1, 0, -1] : Fin 3 → ℂ) =
        μ • (![1, 0, -1] : Fin 3 → ℂ)) ∧
      superpositionGramMatrix c *ᵥ (![1, 0, 1] : Fin 3 → ℂ) =
        ((5 / 4 : ℝ) : ℂ) • (![1, 0, 1] : Fin 3 → ℂ) := by
  let u : Fin 3 → ℂ := ![1, 1, -1]
  have hu : ∀ i : Fin 3, ‖u i‖ = 1 := fun i ↦ by fin_cases i <;> simp [u]
  have hpd := equiangularPhaseGram_posDef (by norm_num : 2 ≤ 3) hu
    (by norm_num : 1 / (1 - (3 : ℝ)) < -1 / 4) (by norm_num : (-1 / 4 : ℝ) ≤ 0)
  obtain ⟨c, hc, hc_li, hc_span, hgram⟩ :=
    exists_basis_of_posDef_diag_eq_one hpd (fun i ↦ by simp)
  have h01 : ⟪c 0, c 1⟫_ℂ = -(1 / 4 : ℂ) := by
    rw [← superpositionGramMatrix_apply, hgram, equiangularPhaseGram_apply]; simp [u]; norm_num
  have h02 : ⟪c 0, c 2⟫_ℂ = (1 / 4 : ℂ) := by
    rw [← superpositionGramMatrix_apply, hgram, equiangularPhaseGram_apply]; simp [u]; norm_num
  have h12 : ⟪c 1, c 2⟫_ℂ = (1 / 4 : ℂ) := by
    rw [← superpositionGramMatrix_apply, hgram, equiangularPhaseGram_apply]; simp [u]; norm_num
  have hnot_eig : ¬ ∃ μ : ℂ, superpositionGramMatrix c *ᵥ (![1, 0, -1] : Fin 3 → ℂ) =
      μ • (![1, 0, -1] : Fin 3 → ℂ) := by
    rintro ⟨μ, hμ⟩
    have h1 := congrFun hμ 1
    rw [hgram] at h1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, equiangularPhaseGram_apply, u,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, smul_eq_mul] at h1
    norm_num at h1
  have heig_rep : superpositionGramMatrix c *ᵥ (![1, 0, 1] : Fin 3 → ℂ) =
      ((5 / 4 : ℝ) : ℂ) • (![1, 0, 1] : Fin 3 → ℂ) := by
    have h := (qutrit_signed_inner_eigensystem c hc
      (s := 1 / 4) (by simpa using h01) (by simpa using h02) (by simpa using h12)).1
    convert h using 2; norm_num
  exact ⟨c, hc, hc_li, hc_span, h01, h02, h12, fun h ↦ hnot_eig ⟨_, h⟩, hnot_eig, heig_rep⟩

end SignedQutritCounterexample

/-! ### Qutrit $s = 1 / 2$ Eigensystem, Complex Candidate, and Nonexistence -/

section QutritHalfAnalysis

/-- Primitive complex cube root of unity `ω = -1 / 2 + (√3 / 2) i`. -/
noncomputable def cubeRootOmega : ℂ :=
  (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I

/-- Definitional equation for `cubeRootOmega`. -/
theorem cubeRootOmega_def :
    cubeRootOmega = (-1 / 2 : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by rfl

/-- Normalized complex qutrit coordinate vector `(√(2 / 3)) • ![1, ω, ω*]` for equal overlaps
`s = 1 / 2`. -/
noncomputable def psiHalfOmega : Fin 3 → ℂ :=
  ((Real.sqrt (2 / 3) : ℝ) : ℂ) • ![1, cubeRootOmega, star cubeRootOmega]

/-- Definitional equation for `psiHalfOmega`. -/
theorem psiHalfOmega_def :
    psiHalfOmega = ((Real.sqrt (2 / 3) : ℝ) : ℂ) • ![1, cubeRootOmega, star cubeRootOmega] := by
  rfl

private lemma cubeRootOmega_sum_zero : 1 + cubeRootOmega + star cubeRootOmega = 0 := by
  apply Complex.ext <;> simp [cubeRootOmega]; ring

private lemma norm_cubeRootOmega : ‖cubeRootOmega‖ = 1 := by
  have hsq : ‖cubeRootOmega‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, cubeRootOmega_def, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
    have hre : (-1 / 2 : ℂ).re = -1 / 2 := by norm_num
    have him : (-1 / 2 : ℂ).im = 0 := by norm_num
    rw [hre, him, zero_add]
    nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  nlinarith [norm_nonneg cubeRootOmega]

private lemma norm_sq_psiHalfOmega (i : Fin 3) : ‖psiHalfOmega i‖ ^ 2 = 2 / 3 := by
  have hu : ‖(![1, cubeRootOmega, star cubeRootOmega] : Fin 3 → ℂ) i‖ = 1 := by
    fin_cases i
    · simp
    · simpa using norm_cubeRootOmega
    · simp [norm_cubeRootOmega]
  rw [psiHalfOmega_def, Pi.smul_apply, smul_eq_mul, norm_mul, hu, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Complete Gram eigensystem, degenerate minimum-eigenspace characterization, and candidate norm
identity for three unit vectors with pairwise inner products `1 / 2`. -/
theorem qutrit_half_eigensystem (c : Fin 3 → H) (hc : ∀ i : Fin 3, ‖c i‖ = 1)
    (hs : ∀ i j : Fin 3, i ≠ j → ⟪c i, c j⟫_ℂ = (1 / 2 : ℂ)) :
    LinearIndependent ℂ c ∧
      superpositionGramMatrix c *ᵥ ![1, 1, 1] = (2 : ℂ) • ![1, 1, 1] ∧
      superpositionGramMatrix c *ᵥ ![1, 0, -1] = (1 / 2 : ℂ) • ![1, 0, -1] ∧
      superpositionGramMatrix c *ᵥ ![1, -1, 0] = (1 / 2 : ℂ) • ![1, -1, 0] ∧
      (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 / 2 ∧
      (∀ ψ : Fin 3 → ℂ,
        superpositionGramMatrix c *ᵥ ψ = (1 / 2 : ℂ) • ψ ↔ ψ 0 + ψ 1 + ψ 2 = 0) ∧
      (∀ ψ : Fin 3 → ℂ,
        ψ 0 + ψ 1 + ψ 2 = 0 ↔ ∃ a₁ a₂ : ℂ, ψ = ![a₁ + a₂, -a₂, -a₁]) ∧
      (∀ a₁ a₂ : ℝ,
        ‖ketVec c ![(a₁ + a₂ : ℂ), -(a₂ : ℂ), -(a₁ : ℂ)]‖ ^ 2 =
          a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2) := by
  have hs_real : ∀ i j : Fin 3, i ≠ j → ⟪c i, c j⟫_ℂ = ((1 / 2 : ℝ) : ℂ) := fun i j hij ↦ by
    rw [hs i j hij]; norm_num
  have hc_li : LinearIndependent ℂ c :=
    (qutrit_equal_inner_det c hc hs_real).2.mpr ⟨by norm_num, by norm_num⟩
  obtain ⟨he1, he2, he3, _, hmin_imp⟩ := qutrit_equal_inner_eigensystem c hc hs_real
  have hmin : (isHermitian_superpositionGramMatrix c).minEigenvalue = 1 / 2 := by
    have hm := hmin_imp ⟨by norm_num, by norm_num⟩; norm_num at hm; exact hm
  have hgram_entry : ∀ i j : Fin 3,
      superpositionGramMatrix c i j = if i = j then 1 else (1 / 2 : ℂ) := fun i j ↦ by
    split_ifs with hij
    · subst hij; exact superpositionGramMatrix_diag_eq_one c hc i
    · exact hs i j hij
  have heig_iff : ∀ ψ : Fin 3 → ℂ,
      superpositionGramMatrix c *ᵥ ψ = (1 / 2 : ℂ) • ψ ↔ ψ 0 + ψ 1 + ψ 2 = 0 := fun ψ ↦ by
    refine ⟨fun h ↦ ?_, fun hsum ↦ ?_⟩
    · have h0 := congrFun h 0
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hgram_entry, Fin.isValue,
        Fin.reduceEq, ↓reduceIte, Pi.smul_apply, smul_eq_mul] at h0
      linear_combination 2 * h0
    · ext i
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hgram_entry, Pi.smul_apply,
        smul_eq_mul]
      fin_cases i <;> simp <;> linear_combination (1 / 2 : ℂ) * hsum
  have hparam_iff : ∀ ψ : Fin 3 → ℂ,
      ψ 0 + ψ 1 + ψ 2 = 0 ↔ ∃ a₁ a₂ : ℂ, ψ = ![a₁ + a₂, -a₂, -a₁] := fun ψ ↦ by
    refine ⟨fun hsum ↦ ⟨-ψ 2, -ψ 1, ?_⟩, ?_⟩
    · ext i
      fin_cases i
      · change ψ 0 = -ψ 2 + -ψ 1; linear_combination hsum
      · simp
      · simp
    · rintro ⟨a₁, a₂, rfl⟩
      change (a₁ + a₂) + -a₂ + -a₁ = 0; ring
  have hnorm_param : ∀ a₁ a₂ : ℝ,
      ‖ketVec c ![(a₁ + a₂ : ℂ), -(a₂ : ℂ), -(a₁ : ℂ)]‖ ^ 2 =
        a₁ ^ 2 + a₁ * a₂ + a₂ ^ 2 := fun a₁ a₂ ↦ by
    let v : Fin 3 → ℂ := ![(a₁ + a₂ : ℂ), -(a₂ : ℂ), -(a₁ : ℂ)]
    have hv0 : v 0 = (a₁ + a₂ : ℂ) := rfl
    have hv1 : v 1 = -(a₂ : ℂ) := rfl
    have hv2 : v 2 = -(a₁ : ℂ) := rfl
    have hv_eig : superpositionGramMatrix c *ᵥ v = (1 / 2 : ℂ) • v :=
      (heig_iff v).mpr (by rw [hv0, hv1, hv2]; ring)
    have hsq := norm_ketVec_sq_eq_dotProduct c v
    rw [hv_eig, dotProduct, Fin.sum_univ_three] at hsq
    simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, hv0, hv1, hv2, Complex.star_def,
      map_add, map_neg, Complex.conj_ofReal] at hsq
    refine Complex.ofReal_injective ?_
    rw [Complex.ofReal_pow, hsq]; push_cast; ring
  refine ⟨hc_li, ?_, ?_, ?_, hmin, heig_iff, hparam_iff, hnorm_param⟩
  · convert he3 using 2; norm_num
  · convert he1 using 2; norm_num
  · convert he2 using 2; norm_num

/-- No real linear combination `![N * (a₁ + a₂), N * (-a₂), N * (-a₁)]` in the `1 / 2`-eigenspace
has uniform majorization vector `(1 / 3, 1 / 3, 1 / 3)` when all pairwise basis overlaps equal
`1 / 2`. -/
theorem qutrit_half_no_real_prop1 (c : Fin 3 → H) (hc : ∀ i : Fin 3, ‖c i‖ = 1)
    (hs : ∀ i j : Fin 3, i ≠ j → ⟪c i, c j⟫_ℂ = (1 / 2 : ℂ)) (a₁ a₂ N : ℝ) :
    let ψ : Fin 3 → ℂ :=
      ![((N * (a₁ + a₂) : ℝ) : ℂ), ((N * (-a₂) : ℝ) : ℂ), ((N * (-a₁) : ℝ) : ℂ)]
    ¬ ∀ i : Fin 3, majorizationVec (superpositionGramMatrix c) ψ i = (1 / 3 : ℂ) := by
  dsimp only
  set ψ : Fin 3 → ℂ :=
    ![((N * (a₁ + a₂) : ℝ) : ℂ), ((N * (-a₂) : ℝ) : ℂ), ((N * (-a₁) : ℝ) : ℂ)]
  have hψ0 : ψ 0 = ((N * (a₁ + a₂) : ℝ) : ℂ) := rfl
  have hψ1 : ψ 1 = ((N * (-a₂) : ℝ) : ℂ) := rfl
  have hψ2 : ψ 2 = ((N * (-a₁) : ℝ) : ℂ) := rfl
  intro hmaj
  have heig : superpositionGramMatrix c *ᵥ ψ = (1 / 2 : ℂ) • ψ :=
    ((qutrit_half_eigensystem c hc hs).2.2.2.2.2.1 ψ).mpr (by
      rw [hψ0, hψ1, hψ2]; push_cast; ring)
  set x : ℝ := N * a₁
  set y : ℝ := N * a₂
  have hm0 := hmaj 0; have hm1 := hmaj 1; have hm2 := hmaj 2
  rw [majorizationVec_apply, heig, Pi.smul_apply, smul_eq_mul] at hm0 hm1 hm2
  rw [hψ0, Complex.star_def, Complex.conj_ofReal] at hm0
  rw [hψ1, Complex.star_def, Complex.conj_ofReal] at hm1
  rw [hψ2, Complex.star_def, Complex.conj_ofReal] at hm2
  have hxy : (x + y) ^ 2 = 2 / 3 := by
    have h0 : (((1 / 2) * (x + y) ^ 2 : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
      dsimp [x, y]; push_cast at hm0 ⊢; linear_combination hm0
    linarith [Complex.ofReal_injective h0]
  have hy : y ^ 2 = 2 / 3 := by
    have h1 : (((1 / 2) * y ^ 2 : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
      dsimp [y]; push_cast at hm1 ⊢; linear_combination hm1
    linarith [Complex.ofReal_injective h1]
  have hx : x ^ 2 = 2 / 3 := by
    have h2 : (((1 / 2) * x ^ 2 : ℝ) : ℂ) = ((1 / 3 : ℝ) : ℂ) := by
      dsimp [x]; push_cast at hm2 ⊢; linear_combination hm2
    linarith [Complex.ofReal_injective h2]
  have hprod : x * y = -1 / 3 := by
    linarith [show (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 by ring]
  have hsq1 : (x * y) ^ 2 = 1 / 9 := by rw [hprod]; norm_num
  have hsq2 : (x * y) ^ 2 = 4 / 9 := by rw [mul_pow, hx, hy]; norm_num
  linarith

/-- At equal overlap `s = 1 / 2`, the complex vector `psiHalfOmega` lies in the parametrized
`(1 / 2)`-eigenspace `![a₁ + a₂, -a₂, -a₁]`, has unit Hilbert-space norm `‖ketVec c psiHalfOmega‖`,
is a minimum-eigenvalue eigenvector of `superpositionGramMatrix c`, and has uniform majorization
vector `(1 / 3, 1 / 3, 1 / 3)`. -/
theorem qutrit_half_complex_prop1_counterexample (c : Fin 3 → H) (hc : ∀ i : Fin 3, ‖c i‖ = 1)
    (hs : ∀ i j : Fin 3, i ≠ j → ⟪c i, c j⟫_ℂ = (1 / 2 : ℂ)) :
    (∃ a₁ a₂ : ℂ, psiHalfOmega = ![a₁ + a₂, -a₂, -a₁]) ∧
      ‖ketVec c psiHalfOmega‖ = 1 ∧
      superpositionGramMatrix c *ᵥ psiHalfOmega =
        ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • psiHalfOmega ∧
      (∀ i : Fin 3, majorizationVec (superpositionGramMatrix c) psiHalfOmega i = (1 / 3 : ℂ)) := by
  obtain ⟨_, _, _, _, hmin, heig_iff, hparam_iff, _⟩ := qutrit_half_eigensystem c hc hs
  have hsum0 : psiHalfOmega 0 + psiHalfOmega 1 + psiHalfOmega 2 = 0 := by
    simp only [psiHalfOmega_def, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    linear_combination ((Real.sqrt (2 / 3) : ℝ) : ℂ) * cubeRootOmega_sum_zero
  have heig_half : superpositionGramMatrix c *ᵥ psiHalfOmega = (1 / 2 : ℂ) • psiHalfOmega :=
    (heig_iff psiHalfOmega).mpr hsum0
  have heig : superpositionGramMatrix c *ᵥ psiHalfOmega =
      ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • psiHalfOmega := by
    rw [hmin]; convert heig_half using 2; norm_num
  have hmaj : ∀ i : Fin 3,
      majorizationVec (superpositionGramMatrix c) psiHalfOmega i = (1 / 3 : ℂ) := fun i ↦ by
    rw [majorizationVec_apply, heig_half, Pi.smul_apply, smul_eq_mul, ← mul_assoc,
      mul_comm (star (psiHalfOmega i)), mul_assoc, star_mul_self_eq_ofReal_norm_sq,
      norm_sq_psiHalfOmega i]
    norm_num
  have hnorm : ‖ketVec c psiHalfOmega‖ = 1 := by
    rw [norm_ketVec_eq_one_iff, ← sum_majorizationVec_eq_dotProduct, Fin.sum_univ_three,
      hmaj 0, hmaj 1, hmaj 2]
    norm_num
  exact ⟨(hparam_iff psiHalfOmega).mp hsum0, hnorm, heig, hmaj⟩

private lemma im_star_mul_ne_zero_of_sum_zero_eq_two_thirds {z₀ z₁ z₂ : ℂ}
    (hsum : z₀ + z₁ + z₂ = 0) (h0 : ‖z₀‖ ^ 2 = 2 / 3) (h1 : ‖z₁‖ ^ 2 = 2 / 3)
    (h2 : ‖z₂‖ ^ 2 = 2 / 3) : (star z₀ * z₁).im ≠ 0 := by
  have hz₂ : z₂ = -(z₀ + z₁) := by linear_combination hsum
  have h01 : ‖z₀ + z₁‖ ^ 2 = 2 / 3 := by rw [← norm_neg, ← hz₂, h2]
  have hre0 : z₀.re ^ 2 + z₀.im ^ 2 = 2 / 3 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h0
    linarith [show z₀.re ^ 2 + z₀.im ^ 2 = z₀.re * z₀.re + z₀.im * z₀.im by ring]
  have hre1 : z₁.re ^ 2 + z₁.im ^ 2 = 2 / 3 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h1
    linarith [show z₁.re ^ 2 + z₁.im ^ 2 = z₁.re * z₁.re + z₁.im * z₁.im by ring]
  have hre01 : (z₀.re + z₁.re) ^ 2 + (z₀.im + z₁.im) ^ 2 = 2 / 3 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h01
    simp only [Complex.add_re, Complex.add_im] at h01
    linarith [show (z₀.re + z₁.re) ^ 2 + (z₀.im + z₁.im) ^ 2 =
      (z₀.re + z₁.re) * (z₀.re + z₁.re) + (z₀.im + z₁.im) * (z₀.im + z₁.im) by ring]
  have hdot : z₀.re * z₁.re + z₀.im * z₁.im = -1 / 3 := by
    linarith [show (z₀.re + z₁.re) ^ 2 + (z₀.im + z₁.im) ^ 2 =
      (z₀.re ^ 2 + z₀.im ^ 2) + (z₁.re ^ 2 + z₁.im ^ 2) +
        2 * (z₀.re * z₁.re + z₀.im * z₁.im) by ring]
  have him_eq : (star z₀ * z₁).im = z₀.re * z₁.im - z₀.im * z₁.re := by
    simp only [Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring
  have hlagrange : (z₀.re * z₁.im - z₀.im * z₁.re) ^ 2 = 1 / 3 := by
    calc
      (z₀.re * z₁.im - z₀.im * z₁.re) ^ 2 =
          (z₀.re ^ 2 + z₀.im ^ 2) * (z₁.re ^ 2 + z₁.im ^ 2) -
            (z₀.re * z₁.re + z₀.im * z₁.im) ^ 2 := by ring
      _ = (2 / 3) * (2 / 3) - (-1 / 3) ^ 2 := by rw [hre0, hre1, hdot]
      _ = 1 / 3 := by norm_num
  rw [him_eq]; intro hzero; rw [hzero] at hlagrange; norm_num at hlagrange

/-- Nonexistence of maximal superposition states at equal qutrit overlap `s = 1 / 2`: for any
normalized spanning family `c : Fin 3 → H` with pairwise inner products `1 / 2`, no coordinate
vector `ψ : Fin 3 → ℂ` is uniform-protocol maximal, pure-state maximal, or mixed-state maximal. -/
theorem qutrit_half_no_maximal_state [FiniteDimensional ℂ H] (c : Fin 3 → H)
    (hc : ∀ i : Fin 3, ‖c i‖ = 1) (hc_span : Submodule.span ℂ (Set.range c) = ⊤)
    (hs : ∀ i j : Fin 3, i ≠ j → ⟪c i, c j⟫_ℂ = (1 / 2 : ℂ)) (ψ : Fin 3 → ℂ) :
    ¬ IsUniformProtocolMaximal c ψ ∧
      ¬ IsMaximalSuperpositionState c ψ ∧
      ¬ IsMixedMaximalSuperpositionState c ψ := by
  obtain ⟨hc_li, _, _, _, hmin, heig_iff, _, _⟩ := qutrit_half_eigensystem c hc hs
  have hnot_pure : ¬ IsMaximalSuperpositionState c ψ := by
    intro hmax
    have hψ_ne : ∀ j : Fin 3, ψ j ≠ 0 := hmax.coord_ne_zero hc_li
    have hGpd : (superpositionGramMatrix c).PosDef := posDef_superpositionGramMatrix c hc_li
    have hψ_quad : star ψ ⬝ᵥ (superpositionGramMatrix c *ᵥ ψ) = 1 :=
      (norm_ketVec_eq_one_iff c ψ).mp hmax.1
    have hψ_sum_le : ∑ j : Fin 3, ‖ψ j‖ ^ 2 ≤ 2 := by
      have hle := sum_norm_sq_le_inv_minEigenvalue hGpd hψ_quad
      rw [show hGpd.isHermitian.minEigenvalue = 1 / 2 from hmin] at hle
      norm_num at hle; exact hle
    have hφ₁_norm : ‖ketVec c psiHalfOmega‖ = 1 :=
      (qutrit_half_complex_prop1_counterexample c hc hs).2.1
    have hφ₁_ne : ∀ k : Fin 3, psiHalfOmega k ≠ 0 := fun k ↦
      norm_ne_zero_iff.mp fun h0 ↦ by
        have hsq := norm_sq_psiHalfOmega k; rw [h0] at hsq; norm_num at hsq
    have hφ₁_sum : ∑ k : Fin 3, ‖psiHalfOmega k‖ ^ 2 = 2 := by
      rw [Fin.sum_univ_three, norm_sq_psiHalfOmega 0, norm_sq_psiHalfOmega 1,
        norm_sq_psiHalfOmega 2]
      norm_num
    obtain ⟨m₁, K₁, hK₁, hkraus₁⟩ := hmax.2 psiHalfOmega hφ₁_norm
    have hgen₁ :=
      general_channel_full_rank_norm_sq_ge hc hc_li hK₁ hmax.1 hφ₁_norm hψ_ne hφ₁_ne hkraus₁
    have hψ_sum : ∑ j : Fin 3, ‖ψ j‖ ^ 2 = 2 := le_antisymm hψ_sum_le (hφ₁_sum ▸ hgen₁.1)
    obtain ⟨β₁, σ₁, hβ₁_sum, _, _, hψ_coord_sq⟩ :=
      hgen₁.2 hc_span (hφ₁_sum.trans hψ_sum.symm)
    have hψ_sq : ∀ j : Fin 3, ‖ψ j‖ ^ 2 = 2 / 3 := fun j ↦ by
      rw [hψ_coord_sq j]; simp_rw [norm_sq_psiHalfOmega]; rw [← Finset.sum_mul, hβ₁_sum, one_mul]
    have hψ_eig : superpositionGramMatrix c *ᵥ ψ = (1 / 2 : ℂ) • ψ := by
      have heig := hGpd.mulVec_eq_minEigenvalue_smul_of_sum_norm_sq_eq hψ_quad (by
        rw [show hGpd.isHermitian.minEigenvalue = 1 / 2 from hmin, hψ_sum]; norm_num)
      rw [show hGpd.isHermitian.minEigenvalue = 1 / 2 from hmin] at heig
      convert heig using 2; norm_num
    have him_ne : (star (ψ 0) * ψ 1).im ≠ 0 :=
      im_star_mul_ne_zero_of_sum_zero_eq_two_thirds ((heig_iff ψ).mp hψ_eig)
        (hψ_sq 0) (hψ_sq 1) (hψ_sq 2)
    let φ₂_re : Fin 3 → ℝ := ![(2 : ℝ) / Real.sqrt 3, -(1 / Real.sqrt 3), -(1 / Real.sqrt 3)]
    let φ₂ : Fin 3 → ℂ := fun k ↦ (φ₂_re k : ℂ)
    have hre0 : φ₂_re 0 = 2 / Real.sqrt 3 := rfl
    have hre1 : φ₂_re 1 = -(1 / Real.sqrt 3) := rfl
    have hre2 : φ₂_re 2 = -(1 / Real.sqrt 3) := rfl
    have hs3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hφ₂_eig : superpositionGramMatrix c *ᵥ φ₂ = (1 / 2 : ℂ) • φ₂ :=
      (heig_iff φ₂).mpr (by simp only [φ₂, hre0, hre1, hre2]; push_cast; ring)
    have hφ₂_sum : ∑ k : Fin 3, ‖φ₂ k‖ ^ 2 = 2 := by
      rw [Fin.sum_univ_three]
      simp only [φ₂, hre0, hre1, hre2, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hs3_ne : Real.sqrt 3 ≠ 0 := hs3_pos.ne'
      field_simp; linarith
    have hφ₂_norm : ‖ketVec c φ₂‖ = 1 := by
      rw [norm_ketVec_eq_one_iff, hφ₂_eig, dotProduct_smul, smul_eq_mul]
      have hdot : star φ₂ ⬝ᵥ φ₂ = 2 := by
        simp only [dotProduct, Pi.star_apply, star_mul_self_eq_ofReal_norm_sq,
          ← Complex.ofReal_sum, hφ₂_sum]
        norm_num
      rw [hdot]; norm_num
    have hφ₂_ne : ∀ k : Fin 3, φ₂ k ≠ 0 := fun k ↦ by fin_cases k <;> simp [φ₂, φ₂_re, hs3_pos.ne']
    obtain ⟨m₂, K₂, hK₂, hkraus₂⟩ := hmax.2 φ₂ hφ₂_norm
    obtain ⟨β₂, σ₂, _, hβ₂_zero, hβ₂_act, _⟩ :=
      (general_channel_full_rank_norm_sq_ge hc hc_li hK₂ hmax.1 hφ₂_norm hψ_ne hφ₂_ne
        hkraus₂).2 hc_span (hφ₂_sum.trans hψ_sum.symm)
    have htp : ∑ n : Fin m₂, ⟪K₂ n (c 0), K₂ n (c 1)⟫_ℂ = (1 / 2 : ℂ) := by
      have h1 := congrArg (fun T : H →ₗ[ℂ] H ↦ ⟪c 0, T (c 1)⟫_ℂ) hK₂.1.sum_adjoint_mul_eq_one
      simp only [LinearMap.sum_apply, mul_apply_eq_comp, one_apply_eq_self, inner_sum,
        LinearMap.adjoint_inner_right] at h1
      exact h1.trans (hs 0 1 (by decide))
    have hterm₂ : ∀ n : Fin m₂,
        ⟪K₂ n (c 0), K₂ n (c 1)⟫_ℂ =
          (((1 / 2) * ‖β₂ n‖ ^ 2 * φ₂_re (σ₂ n 0) * φ₂_re (σ₂ n 1) : ℝ) : ℂ) /
            (star (ψ 0) * ψ 1) := fun n ↦ by
      by_cases hn : β₂ n = 0
      · rw [hβ₂_zero n hn]; simp [hn]
      · rw [hβ₂_act n hn 0, hβ₂_act n hn 1, inner_smul_left, inner_smul_right,
          hs (σ₂ n 0) (σ₂ n 1) ((σ₂ n).injective.ne (by decide))]
        simp only [φ₂, Complex.star_def, map_mul, map_div₀, Complex.conj_ofReal]
        have hβ_sq : (starRingEnd ℂ) (β₂ n) * β₂ n = ((‖β₂ n‖ ^ 2 : ℝ) : ℂ) :=
          star_mul_self_eq_ofReal_norm_sq (β₂ n)
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, ← hβ_sq]
        push_cast; ring
    simp_rw [hterm₂, ← Finset.sum_div, ← Complex.ofReal_sum] at htp
    have hdenom_ne : star (ψ 0) * ψ 1 ≠ 0 := mul_ne_zero (star_ne_zero.mpr (hψ_ne 0)) (hψ_ne 1)
    have hreal_prod : ((1 / 2 : ℝ) : ℂ) * (star (ψ 0) * ψ 1) =
        ((∑ n : Fin m₂, (1 / 2) * ‖β₂ n‖ ^ 2 * φ₂_re (σ₂ n 0) * φ₂_re (σ₂ n 1) : ℝ) : ℂ) := by
      rw [div_eq_iff hdenom_ne] at htp
      convert htp.symm using 2; norm_num
    have him_prod := congrArg Complex.im hreal_prod
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.ofReal_im] at him_prod
    exact him_ne (by linarith)
  refine ⟨fun humax ↦ hnot_pure (humax.isMaximalSuperpositionState hc_li hc_span),
    hnot_pure, fun hmmax ↦ hnot_pure ⟨hmmax.1, fun φ hφ ↦
      hmmax.2 _ (QuantumInformation.isDensityOperator_rankOne hφ)⟩⟩

/-- Concrete realization in `EuclideanSpace ℂ (Fin 3)` showing that the minimum-eigenvalue
eigenvector and uniform-majorization conditions are not sufficient for maximality: at equal overlap
`s = 1 / 2`, `psiHalfOmega` satisfies both conditions for a normalized linearly independent spanning
basis `c`, yet is neither uniform-protocol maximal, pure-state maximal, nor mixed-state maximal. -/
theorem qutrit_prop1_not_sufficient :
    ∃ c : Fin 3 → EuclideanSpace ℂ (Fin 3),
      (∀ i : Fin 3, ‖c i‖ = 1) ∧
      LinearIndependent ℂ c ∧
      Submodule.span ℂ (Set.range c) = ⊤ ∧
      (∀ i j : Fin 3, i ≠ j → ⟪c i, c j⟫_ℂ = (1 / 2 : ℂ)) ∧
      ‖ketVec c psiHalfOmega‖ = 1 ∧
      superpositionGramMatrix c *ᵥ psiHalfOmega =
        ((isHermitian_superpositionGramMatrix c).minEigenvalue : ℂ) • psiHalfOmega ∧
      (∀ i : Fin 3, majorizationVec (superpositionGramMatrix c) psiHalfOmega i = 1 / 3) ∧
      ¬ IsUniformProtocolMaximal c psiHalfOmega ∧
      ¬ IsMaximalSuperpositionState c psiHalfOmega ∧
      ¬ IsMixedMaximalSuperpositionState c psiHalfOmega := by
  let G : Matrix (Fin 3) (Fin 3) ℂ := equiangularPhaseGram (fun _ ↦ 1) (1 / 2)
  have hGpd : G.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (equiangularPhaseGram_isHermitian (fun _ ↦ 1) (1 / 2)) fun v hv ↦ ?_
    have hquad : star v ⬝ᵥ (G *ᵥ v) =
        (((1 / 2) * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) +
          (1 / 2) * ‖v 0 + v 1 + v 2‖ ^ 2 : ℝ) : ℂ) := by
      have hs : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = star z * z := fun z ↦ by
        rw [← Complex.ofReal_pow, star_mul_self_eq_ofReal_norm_sq]
      push_cast
      rw [hs (v 0), hs (v 1), hs (v 2), hs (v 0 + v 1 + v 2)]
      simp only [G, dotProduct, Matrix.mulVec, Fin.sum_univ_three, equiangularPhaseGram_apply,
        Pi.star_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, star_one, star_add]
      push_cast; ring
    have hv_pos : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 := by
      by_contra hle; push Not at hle
      have hnn0 := sq_nonneg ‖v 0‖; have hnn1 := sq_nonneg ‖v 1‖; have hnn2 := sq_nonneg ‖v 2‖
      have h0 : v 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      have h1 : v 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      have h2 : v 2 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
      exact hv (funext fun i ↦ by fin_cases i <;> assumption)
    rw [hquad, Complex.pos_iff]
    exact ⟨by rw [Complex.ofReal_re]; nlinarith [sq_nonneg ‖v 0 + v 1 + v 2‖],
      by rw [Complex.ofReal_im]⟩
  obtain ⟨c, hc, hc_li, hc_span, hgram⟩ :=
    exists_basis_of_posDef_diag_eq_one hGpd (fun i ↦ by simp [G])
  have hs : ∀ i j : Fin 3, i ≠ j → ⟪c i, c j⟫_ℂ = (1 / 2 : ℂ) := fun i j hij ↦ by
    rw [← superpositionGramMatrix_apply, hgram]; simp [G, hij]
  obtain ⟨_, hnorm, heig, hmaj⟩ := qutrit_half_complex_prop1_counterexample c hc hs
  obtain ⟨hnu, hnp, hnm⟩ := qutrit_half_no_maximal_state c hc hc_span hs psiHalfOmega
  exact ⟨c, hc, hc_li, hc_span, hs, hnorm, heig, hmaj, hnu, hnp, hnm⟩

end QutritHalfAnalysis

end Papers.arxiv_2111_05690
