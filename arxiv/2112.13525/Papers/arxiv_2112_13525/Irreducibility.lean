module

public import Papers.arxiv_2112_13525.Endomorphism
public import Mathlib.RingTheory.LocalRing.Basic

/-!
# Irreducibility Criteria for $V^\phi_{\alpha, \beta, \psi}$

Formalizes Theorem 3.1, Corollary 3.1, and Remark 3.1 of
Priyanshu Chakraborty and Punita Batra, *"A class of irreducible modules for loop-Virasoro
algebras"* (`arXiv:2112.13525`, Section 3, lines 189–241):

* **Theorem 3.1** (`isIrreducible_tensorIrreducibleModule_iff`): for
  $\alpha + \beta \notin \mathbb{Z}$ (with $0 \le \mathrm{Re}\alpha < 1$, $\beta \neq 1$),
  $V^\phi_{\alpha, \beta, \psi}$ is irreducible if and only if it is cyclic on
  $v_\phi \otimes v_m$ for every $m \in \mathbb{Z}$.
* **Corollary 3.1** (`isIrreducible_tensorIrreducibleModule_of_eval_ne_zero`) and **Remark 3.1**
  (`exists_nonunit_ker_eval_of_not_isLocalRing`): sufficient irreducibility criterion via an
  element $b \in B$ with $\psi(b) \neq 0$ and $\phi|_{d_0 \otimes \langle b \rangle} = 0$, and
  existence of such a non-unit $b \in B$ when $B$ is not a local ring.

## Main declarations

* `Papers.arxiv_2112_13525.isIrreducible_tensorIrreducibleModule_iff`: Theorem 3.1.
* `Papers.arxiv_2112_13525.isIrreducible_tensorIrreducibleModule_of_eval_ne_zero`,
  `Papers.arxiv_2112_13525.exists_nonunit_ker_eval_of_not_isLocalRing`: Corollary 3.1 and
  Remark 3.1.

## Source correspondence

In `main.tex` (`arXiv:2112.13525`, Section 3):
* Theorem 3.1 (lines 189–225): `isIrreducible_tensorIrreducibleModule_iff`.
* Corollary 3.1 (lines 226–238):
  `isIrreducible_tensorIrreducibleModule_of_eval_ne_zero`.
* Remark 3.1 (lines 239–241): `exists_nonunit_ker_eval_of_not_isLocalRing`.

## Formalization Notes

None (all results in Theorem 3.1, Corollary 3.1, and Remark 3.1 hold as stated under the
standing hypotheses $0 \le \mathrm{Re}\alpha < 1$ and $\beta \neq 1$).
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2112_13525

open LieAlgebra

section Section3

variable {B : Type*} [CommRing B] [Algebra ℂ B]

/-! ### 1. Polynomial Nonvanishing and Tensor-Action Helpers -/

section Helpers

private lemma eventually_linear_ne_zero {b c : ℂ} (hne : b ≠ 0 ∨ c ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → b * (n : ℂ) + c ≠ 0 := by
  by_cases hb : b = 0
  · subst hb
    exact ⟨0, fun n _ ↦ by simpa using hne.resolve_left (by simp)⟩
  · by_cases hex : ∃ n₀ : ℕ, b * (n₀ : ℂ) + c = 0
    · obtain ⟨n₀, hn₀⟩ := hex
      refine ⟨n₀ + 1, fun n hn heq ↦ ?_⟩
      have hdiff : b * ((n : ℂ) - (n₀ : ℂ)) = 0 := by
        calc
          b * ((n : ℂ) - (n₀ : ℂ)) = (b * (n : ℂ) + c) - (b * (n₀ : ℂ) + c) := by ring
          _ = 0 := by rw [heq, hn₀, sub_self]
      rcases mul_eq_zero.mp hdiff with hb0 | hsub0
      · exact hb hb0
      · have : n = n₀ := Nat.cast_injective (sub_eq_zero.mp hsub0)
        omega
    · push Not at hex
      exact ⟨0, fun n _ ↦ hex n⟩

private lemma eventually_quad_ne_zero {a b c : ℂ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → a * (n : ℂ) ^ 2 + b * (n : ℂ) + c ≠ 0 := by
  by_cases ha : a = 0
  · subst ha
    obtain ⟨N, hN⟩ := eventually_linear_ne_zero (hne.resolve_left (by simp))
    exact ⟨N, fun n hn ↦ by simpa using hN n hn⟩
  · by_cases hex1 : ∃ n₁ : ℕ, a * (n₁ : ℂ) ^ 2 + b * (n₁ : ℂ) + c = 0
    · obtain ⟨n₁, hn₁⟩ := hex1
      obtain ⟨N₂, hN₂⟩ := eventually_linear_ne_zero (b := a) (c := a * (n₁ : ℂ) + b) (Or.inl ha)
      refine ⟨max (n₁ + 1) N₂, fun n hn heq ↦ ?_⟩
      have hfac : ((n : ℂ) - (n₁ : ℂ)) * (a * (n : ℂ) + (a * (n₁ : ℂ) + b)) = 0 := by
        calc
          ((n : ℂ) - (n₁ : ℂ)) * (a * (n : ℂ) + (a * (n₁ : ℂ) + b)) =
              (a * (n : ℂ) ^ 2 + b * (n : ℂ) + c) -
                (a * (n₁ : ℂ) ^ 2 + b * (n₁ : ℂ) + c) := by ring
          _ = 0 := by rw [heq, hn₁, sub_self]
      rcases mul_eq_zero.mp hfac with hsub | hlin0
      · have : n = n₁ := Nat.cast_injective (sub_eq_zero.mp hsub)
        have := le_of_max_le_left hn; omega
      · exact hN₂ n (le_of_max_le_right hn) hlin0
    · push Not at hex1
      exact ⟨0, fun n _ ↦ hex1 n⟩


private lemma tmul_loopV_ne_zero {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ}
    {ψ : B →ₐ[ℂ] ℂ} {x : IrreducibleHighestWeight φ} (hx : x ≠ 0) {m : ℤ}
    (hv : loopV B α β ψ m ≠ 0) : x ⊗ₜ[ℂ] loopV B α β ψ m ≠ 0 := by
  intro h0
  set j : {r : ℤ // ¬(α + (r : ℂ) = 0 ∧ (β = 0 ∨ β = 1))} :=
    ⟨m, (loopV_ne_zero_iff α β ψ m).mp hv⟩
  have hcoord := congrArg
    ((TensorProduct.lid ℂ (IrreducibleHighestWeight φ)).toLinearMap ∘ₗ
      LinearMap.rTensor (IrreducibleHighestWeight φ) ((loopBasis α β ψ).coord j) ∘ₗ
      (TensorProduct.comm ℂ (IrreducibleHighestWeight φ)
        (LoopIrreducibleIntermediate B α β ψ)).toLinearMap) h0
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.comm_tmul,
    LinearMap.rTensor_tmul, Module.Basis.coord_apply, map_zero] at hcoord
  rw [← loopBasis_apply α β ψ j, Module.Basis.repr_self, Finsupp.single_eq_same,
    TensorProduct.lid_tmul, one_smul] at hcoord
  exact hx hcoord

private lemma highestWeightVec_tmul_loopV_ne_zero
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    (hβ1 : β ≠ 1) {m : ℤ} (h : α + (m : ℂ) ≠ 0 ∨ β ≠ 0) :
    highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m ≠ 0 :=
  tmul_loopV_ne_zero (highestWeightVec_ne_zero φ) (loopV_ne_zero_of_ne_one ψ hβ1 h)

private lemma nontrivial_tensorIrreducibleModule
    (φ : Module.Dual ℂ (zeroSubalgebra B)) {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ)
    (hβ1 : β ≠ 1) :
    Nontrivial (TensorIrreducibleModule B φ α β ψ) := by
  by_cases hα0 : α = 0
  · exact ⟨⟨highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ 1, 0,
      highestWeightVec_tmul_loopV_ne_zero hβ1 (Or.inl (by simp [hα0]))⟩⟩
  · exact ⟨⟨highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ 0, 0,
      highestWeightVec_tmul_loopV_ne_zero hβ1 (Or.inl (by simp [hα0]))⟩⟩

private lemma lie_tmul_of_lie_left_eq_zero {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [LieRingModule (LoopVirasoro B) M] [LieModule ℂ (LoopVirasoro B) M]
    [AddCommGroup N] [Module ℂ N]
    [LieRingModule (LoopVirasoro B) N] [LieModule ℂ (LoopVirasoro B) N]
    {z : LoopVirasoro B} {x : M} (hx : ⁅z, x⁆ = 0) (y : N) :
    ⁅z, x ⊗ₜ[ℂ] y⁆ = x ⊗ₜ[ℂ] ⁅z, y⁆ := by
  rw [TensorProduct.LieModule.lie_tmul_right, hx, TensorProduct.zero_tmul, zero_add]

private lemma lie_d_tmul_loopV_of_gt_level {φ : Module.Dual ℂ (zeroSubalgebra B)}
    {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ} (hβ1 : β ≠ 1) {i : ℕ} {n : ℤ} (hn : (i : ℤ) < n)
    (b : B) {x : IrreducibleHighestWeight φ}
    (hx : x ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i)) (k : ℤ) :
    ⁅d n b, x ⊗ₜ[ℂ] loopV B α β ψ k⁆ =
      (ψ b * (α + k + n * β)) • (x ⊗ₜ[ℂ] loopV B α β ψ (k + n)) := by
  rw [lie_tmul_of_lie_left_eq_zero (lie_d_eq_zero_of_gt_level φ hn b hx),
    lie_d_loopV_of_ne_one ψ hβ1 n k b, TensorProduct.tmul_smul]

private lemma lie_d₁_tmul_loopV_of_gt_level {φ : Module.Dual ℂ (zeroSubalgebra B)}
    {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ} (hβ1 : β ≠ 1) {i : ℕ} {n : ℤ} (hn : (i : ℤ) < n)
    {x : IrreducibleHighestWeight φ}
    (hx : x ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i)) (k : ℤ) :
    ⁅d₁ B n, x ⊗ₜ[ℂ] loopV B α β ψ k⁆ =
      (α + k + n * β) • (x ⊗ₜ[ℂ] loopV B α β ψ (k + n)) := by
  rw [d₁_def, lie_d_tmul_loopV_of_gt_level hβ1 hn 1 hx k, map_one, one_mul]

private lemma lie_d_mem_weightSpace_sub {φ : Module.Dual ℂ (zeroSubalgebra B)}
    {q r : ℕ} (b : B) {x : IrreducibleHighestWeight φ}
    (hx : x ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - q)) :
    ⁅d (r : ℤ) b, x⁆ ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - (q - r : ℕ)) := by
  by_cases hrq : r ≤ q
  · have hwt := lie_d_mem_weightSpace (n := (r : ℤ)) (b := b) hx
    have heq : phiD0 φ - (q : ℂ) + (r : ℤ) = phiD0 φ - ((q - r : ℕ) : ℂ) := by
      rw [Nat.cast_sub hrq]; push_cast; ring
    rwa [heq] at hwt
  · rw [lie_d_eq_zero_of_gt_level φ (n := (r : ℤ)) (by omega) b hx]; exact zero_mem _

private lemma trim_sum_tmul_loopV {φ : Module.Dual ℂ (zeroSubalgebra B)}
    {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ} (n' : ℕ) (m' : ℤ)
    (x' : ℕ → IrreducibleHighestWeight φ) (hex : ∃ j ≤ n', x' j ≠ 0) :
    ∃ n'' ≤ n', x' n'' ≠ 0 ∧
      (∑ i ∈ Finset.range (n' + 1), x' i ⊗ₜ[ℂ] loopV B α β ψ (m' + i)) =
        ∑ i ∈ Finset.range (n'' + 1), x' i ⊗ₜ[ℂ] loopV B α β ψ (m' + i) := by
  classical
  obtain ⟨j, hj_le, hxj⟩ := hex
  set s_ne : Finset ℕ := (Finset.range (n' + 1)).filter (fun i ↦ x' i ≠ 0)
  have hs_ne : s_ne.Nonempty :=
    ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le), hxj⟩⟩
  set n'' : ℕ := s_ne.max' hs_ne
  have hn''_mem : n'' ∈ s_ne := Finset.max'_mem s_ne hs_ne
  have hn''_le : n'' ≤ n' :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hn''_mem).1)
  refine ⟨n'', hn''_le, (Finset.mem_filter.mp hn''_mem).2, ?_⟩
  refine (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn''_le)) ?_).symm
  intro i hi hinot
  have hxi0 : x' i = 0 := by
    by_contra hne
    exact hinot (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Finset.le_max' s_ne i (Finset.mem_filter.mpr ⟨hi, hne⟩))))
  rw [hxi0, TensorProduct.zero_tmul]

private lemma shift_sum_lie_d_tmul_loopV {φ : Module.Dual ℂ (zeroSubalgebra B)}
    {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ} {n n' r : ℕ} (hn' : n = n' + 1) (hr1 : 1 ≤ r)
    (b : B) (m' : ℤ) (c : ℕ → ℂ) {x : ℕ → IrreducibleHighestWeight φ}
    (hx : ∀ i ≤ n, x i ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i)) :
    (∑ q ∈ Finset.range (n + 1),
      c q • (⁅d (r : ℤ) b, x q⁆ ⊗ₜ[ℂ] loopV B α β ψ (m' + (q : ℤ) - (r : ℤ)))) =
    ∑ i ∈ Finset.range (n' + 1),
      (if i + r ≤ n then c (i + r) • ⁅d (r : ℤ) b, x (i + r)⁆ else 0) ⊗ₜ[ℂ]
        loopV B α β ψ (m' + (i : ℤ)) := by
  rw [← Finset.sum_subset (s₁ := Finset.Ico r (n + 1))
    (fun _ h ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp h).2)
    (fun q hq hqnot ↦ by
      simp only [Finset.mem_Ico, Finset.mem_range, not_and] at hq hqnot
      rw [lie_d_eq_zero_of_gt_level φ (by omega) b (hx q (by omega)),
        TensorProduct.zero_tmul, smul_zero]),
    ← Finset.sum_subset (s₁ := Finset.range (n + 1 - r))
      (Finset.range_mono (by omega))
      (fun i hi hinot ↦ by
        simp only [Finset.mem_range] at hi hinot
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hinot), TensorProduct.zero_tmul])]
  refine Finset.sum_nbij (fun q ↦ q - r)
    (fun q hq ↦ Finset.mem_range.mpr (by
      have h1 := (Finset.mem_Ico.mp hq).1; have h2 := (Finset.mem_Ico.mp hq).2; omega))
    (fun q₁ hq₁ q₂ hq₂ h_eq ↦ by
      have h1 := (Finset.mem_Ico.mp hq₁).1; have h2 := (Finset.mem_Ico.mp hq₂).1
      dsimp only at h_eq; omega)
    (fun i hi ↦ ⟨i + r, Finset.mem_Ico.mpr ⟨Nat.le_add_left r i, by
      have := Finset.mem_range.mp hi; omega⟩, Nat.add_sub_cancel i r⟩)
    (fun q hq ↦ ?_)
  have hqr : r ≤ q := (Finset.mem_Ico.mp hq).1
  have hqn : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hq).2
  simp only [Nat.sub_add_cancel hqr, hqn, ↓reduceIte, TensorProduct.smul_tmul']
  have hidx : m' + (q : ℤ) - (r : ℤ) = m' + ((q - r : ℕ) : ℤ) := by
    rw [Int.ofNat_sub hqr]; ring
  rw [hidx]


end Helpers

/-! ### 4. Theorem 3.1: Cyclicity Criterion for Irreducibility -/

section Theorem31

private lemma lie_d_one_or_two_ne_zero_of_ne_zero
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {i : ℕ} (hi : i ≠ 0)
    {x : IrreducibleHighestWeight φ}
    (hx : x ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i))
    (hx0 : x ≠ 0) :
    (∃ b : B, ⁅d 1 b, x⁆ ≠ 0) ∨
      ((∀ b : B, ⁅d 1 b, x⁆ = 0) ∧ ∃ b : B, ⁅d 2 b, x⁆ ≠ 0) := by
  by_cases h1 : ∃ b : B, ⁅d 1 b, x⁆ ≠ 0
  · exact Or.inl h1
  · push Not at h1
    refine Or.inr ⟨h1, ?_⟩
    by_contra h2
    push Not at h2
    exact hx0 (eq_zero_of_mem_weightSpace_of_pos_eq_zero φ hi hx fun b ↦ ⟨h1 b, h2 b⟩)

private lemma sum_tmul_loopV_ne_zero_of_last_ne_zero
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    {n : ℕ} {m : ℤ} {x : ℕ → IrreducibleHighestWeight φ}
    (hlast : x n ≠ 0) (hv : loopV B α β ψ (m + n) ≠ 0) :
    (∑ i ∈ Finset.range (n + 1), x i ⊗ₜ[ℂ] loopV B α β ψ (m + i)) ≠ 0 := by
  intro h0
  have hnz : ¬(α + ((m + (n : ℤ) : ℤ) : ℂ) = 0 ∧ (β = 0 ∨ β = 1)) :=
    (loopV_ne_zero_iff α β ψ (m + n)).mp hv
  exact hlast ((sum_tmul_loopV_eq_zero_iff n m x).mp h0 n
    (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnz)

private noncomputable def lieActionLin {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ}
    {ψ : B →ₐ[ℂ] ℂ} (z : LoopVirasoro B) :
    TensorIrreducibleModule B φ α β ψ →ₗ[ℂ] TensorIrreducibleModule B φ α β ψ where
  toFun v := ⁅z, v⁆
  map_add' _ _ := by rw [lie_add]
  map_smul' _ _ := by rw [lie_smul]; rfl

private lemma eventually_combo_ne_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    {x₁ x₂ : M} (hx₂ : x₂ ≠ 0) {c₁ c₂ : ℕ → ℂ}
    (hc₂ : ∃ N₂ : ℕ, ∀ l : ℕ, N₂ ≤ l → c₂ l ≠ 0)
    (hcase : (x₁ = 0 ∨ ∀ l, c₁ l = 0) ∨
      (x₁ ≠ 0 ∧ ∀ c₀ : ℂ, ∃ N_c : ℕ, ∀ l : ℕ, N_c ≤ l → c₁ l - c₀ * c₂ l ≠ 0)) :
    ∃ N : ℕ, ∀ l : ℕ, N ≤ l → c₁ l • x₁ - c₂ l • x₂ ≠ 0 := by
  obtain ⟨N₂, hN₂⟩ := hc₂
  rcases hcase with hx₁0 | ⟨hx₁_ne, hfor⟩
  · refine ⟨N₂, fun l hl ↦ ?_⟩
    have h0 : c₁ l • x₁ = 0 := hx₁0.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h l])
    rw [h0, zero_sub, neg_ne_zero, smul_ne_zero_iff]
    exact ⟨hN₂ l hl, hx₂⟩
  · by_cases hlin : ∃ c₀ : ℂ, x₂ = c₀ • x₁
    · obtain ⟨c₀, hc₀⟩ := hlin
      obtain ⟨N_c, hN_c⟩ := hfor c₀
      refine ⟨N_c, fun l hl heq ↦ ?_⟩
      rw [hc₀, smul_smul, ← sub_smul, mul_comm (c₂ l) c₀] at heq
      exact hN_c l hl ((smul_eq_zero.mp heq).resolve_right hx₁_ne)
    · push Not at hlin
      refine ⟨N₂, fun l hl heq ↦ ?_⟩
      have h2 := congrArg (fun v : M ↦ (c₂ l)⁻¹ • v) (sub_eq_zero.mp heq)
      rw [smul_smul, smul_smul, inv_mul_cancel₀ (hN₂ l hl), one_smul] at h2
      exact hlin _ h2.symm

private lemma step_down_of_op_expansion
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    (hαβ_strip : ∀ k : ℤ, α + (k : ℂ) ≠ 0 ∨ β ≠ 0) (hβ1 : β ≠ 1)
    (W : LieSubmodule ℂ (LoopVirasoro B) (TensorIrreducibleModule B φ α β ψ))
    {n r : ℕ} (hn0 : 0 < n) (hr1 : 1 ≤ r) (b : B) (m s : ℤ)
    (A B_coeff : ℕ → ℂ) {x : ℕ → IrreducibleHighestWeight φ}
    (hx : ∀ i ≤ n, x i ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i))
    (X : TensorIrreducibleModule B φ α β ψ →ₗ[ℂ] TensorIrreducibleModule B φ α β ψ)
    (hXW : X (∑ i ∈ Finset.range (n + 1), x i ⊗ₜ[ℂ] loopV B α β ψ (m + i)) ∈ W)
    (hX_q : ∀ q ≤ n, X (x q ⊗ₜ[ℂ] loopV B α β ψ (m + q)) =
      A q • (x q ⊗ₜ[ℂ] loopV B α β ψ ((m + s) + q)) -
        B_coeff q • (⁅d (r : ℤ) b, x q⁆ ⊗ₜ[ℂ] loopV B α β ψ ((m + s) + (q : ℤ) - (r : ℤ))))
    (hAn0 : A n = 0)
    (hex_j : ∃ j < n,
      A j • x j - (if j + r ≤ n then B_coeff (j + r) • ⁅d (r : ℤ) b, x (j + r)⁆ else 0) ≠ 0) :
    ∃ (m' : ℤ) (n' : ℕ) (x' : ℕ → IrreducibleHighestWeight φ),
      n' < n ∧
      (∀ i ≤ n', x' i ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i)) ∧
      (∑ i ∈ Finset.range (n' + 1), x' i ⊗ₜ[ℂ] loopV B α β ψ (m' + i)) ∈ W ∧
      (∑ i ∈ Finset.range (n' + 1), x' i ⊗ₜ[ℂ] loopV B α β ψ (m' + i)) ≠ 0 := by
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_eq_add_one] at hn'
  let x' : ℕ → IrreducibleHighestWeight φ := fun i ↦
    A i • x i - (if i + r ≤ n then B_coeff (i + r) • ⁅d (r : ℤ) b, x (i + r)⁆ else 0)
  have hx' : ∀ i ≤ n', x' i ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i) := by
    intro i hi
    refine Submodule.sub_mem _ (Submodule.smul_mem _ _ (hx i (by omega))) ?_
    split_ifs with hir
    · refine Submodule.smul_mem _ _ ?_
      have hwt := lie_d_mem_weightSpace_sub b (r := r) (hx (i + r) hir)
      rwa [Nat.add_sub_cancel i r] at hwt
    · exact zero_mem _
  have hXn : X (x n ⊗ₜ[ℂ] loopV B α β ψ (m + n)) =
      -B_coeff n • (⁅d (r : ℤ) b, x n⁆ ⊗ₜ[ℂ] loopV B α β ψ ((m + s) + (n : ℤ) - (r : ℤ))) := by
    rw [hX_q n le_rfl, hAn0, zero_smul, zero_sub, neg_smul]
  have hsum_eq : X (∑ i ∈ Finset.range (n + 1), x i ⊗ₜ[ℂ] loopV B α β ψ (m + i)) =
      ∑ i ∈ Finset.range (n' + 1), x' i ⊗ₜ[ℂ] loopV B α β ψ ((m + s) + i) := by
    rw [map_sum]
    conv_lhs => rw [hn', Finset.sum_range_succ]; arg 2; rw [← hn']
    rw [hXn]
    have hsplit : ∀ i ∈ Finset.range (n' + 1),
        X (x i ⊗ₜ[ℂ] loopV B α β ψ (m + i)) =
          (A i • x i) ⊗ₜ[ℂ] loopV B α β ψ ((m + s) + i) -
            B_coeff i • (⁅d (r : ℤ) b, x i⁆ ⊗ₜ[ℂ] loopV B α β ψ ((m + s) + (i : ℤ) - (r : ℤ))) := by
      intro i hi; have := Finset.mem_range.mp hi; rw [hX_q i (by omega), TensorProduct.smul_tmul']
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib, neg_smul, ← sub_eq_add_neg, sub_sub]
    have htot : (∑ i ∈ Finset.range (n' + 1),
        B_coeff i • (⁅d (r : ℤ) b, x i⁆ ⊗ₜ[ℂ] loopV B α β ψ ((m + s) + (i : ℤ) - (r : ℤ)))) +
        B_coeff n • (⁅d (r : ℤ) b, x n⁆ ⊗ₜ[ℂ] loopV B α β ψ ((m + s) + (n : ℤ) - (r : ℤ))) =
        ∑ q ∈ Finset.range (n + 1),
          B_coeff q • (⁅d (r : ℤ) b, x q⁆ ⊗ₜ[ℂ] loopV B α β ψ ((m + s) + (q : ℤ) - (r : ℤ))) := by
      conv_rhs => rw [hn', Finset.sum_range_succ]; arg 2; rw [← hn']
    rw [htot, shift_sum_lie_d_tmul_loopV hn' hr1 b (m + s) B_coeff hx, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [x', TensorProduct.sub_tmul]
  obtain ⟨j, hj_lt, hxj'_ne⟩ := hex_j
  obtain ⟨n'', hn''_le, hx''_last, hsum_trim⟩ :=
    trim_sum_tmul_loopV n' (m + s) x' ⟨j, by omega, hxj'_ne⟩
  refine ⟨m + s, n'', x', by omega, fun i hi ↦ hx' i (le_trans hi hn''_le), ?_, ?_⟩
  · rw [← hsum_trim, ← hsum_eq]; exact hXW
  · exact sum_tmul_loopV_ne_zero_of_last_ne_zero hx''_last
      (loopV_ne_zero_of_ne_one ψ hβ1 (hαβ_strip (m + s + (n'' : ℤ))))

private lemma exists_step_down_beta_ne_zero_at_index
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1)
    (W : LieSubmodule ℂ (LoopVirasoro B) (TensorIrreducibleModule B φ α β ψ))
    {n : ℕ} (hn0 : 0 < n) {m : ℤ} {x : ℕ → IrreducibleHighestWeight φ}
    (hx : ∀ i ≤ n, x i ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i))
    (hwW : (∑ i ∈ Finset.range (n + 1), x i ⊗ₜ[ℂ] loopV B α β ψ (m + i)) ∈ W)
    {r : ℕ} (hr1 : 1 ≤ r) {b : B}
    (hu_ne : α + (m : ℂ) + (n : ℂ) + (r : ℂ) * β ≠ 0)
    {j : ℕ} (hj_lt : j < n)
    (htarget : (ψ b ≠ 0 ∧ x j ≠ 0 ∧ (j + r ≤ n → ⁅d (r : ℤ) b, x (j + r)⁆ = 0)) ∨
      (j + r = n ∧ ⁅d (r : ℤ) b, x n⁆ ≠ 0)) :
    ∃ (m' : ℤ) (n' : ℕ) (x' : ℕ → IrreducibleHighestWeight φ),
      n' < n ∧
      (∀ i ≤ n', x' i ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i)) ∧
      (∑ i ∈ Finset.range (n' + 1), x' i ⊗ₜ[ℂ] loopV B α β ψ (m' + i)) ∈ W ∧
      (∑ i ∈ Finset.range (n' + 1), x' i ⊗ₜ[ℂ] loopV B α β ψ (m' + i)) ≠ 0 := by
  set u : ℕ → ℂ := fun i ↦ α + (m : ℂ) + (i : ℂ)
  have hun_r : u n + (r : ℂ) * β ≠ 0 := by simpa [u] using hu_ne
  obtain ⟨N_D, hN_D⟩ := eventually_linear_ne_zero (b := β)
    (c := u n + (r : ℂ) - (r : ℂ) * β) (Or.inl hβ0)
  obtain ⟨N_E1, hN_E1⟩ := eventually_linear_ne_zero (b := β) (c := u n) (Or.inl hβ0)
  obtain ⟨N_E2, hN_E2⟩ := eventually_linear_ne_zero (b := β)
    (c := u n - (r : ℂ) * β) (Or.inl hβ0)
  let DOf : ℕ → ℂ := fun l ↦ (u n + (r : ℂ) * β) * (u n + (r : ℂ) + ((l : ℤ) - (r : ℤ) : ℂ) * β)
  let N1 : ℕ → ℂ := fun l ↦
    (u n + (l : ℂ) * β) * (u j + (r : ℂ) * β) * (u j + (r : ℂ) + ((l : ℤ) - (r : ℤ) : ℂ) * β)
  let N2 : ℕ → ℂ := fun l ↦ (u n + (l : ℂ) * β) * (u n + ((l : ℤ) - (r : ℤ) : ℂ) * β)
  have hD_ev : ∀ l : ℕ, N_D ≤ l → DOf l ≠ 0 := fun l hl ↦ by
    refine mul_ne_zero hun_r ?_
    have h := hN_D l hl
    have heq : u n + (r : ℂ) + ((l : ℤ) - (r : ℤ) : ℂ) * β =
        β * (l : ℂ) + (u n + (r : ℂ) - (r : ℂ) * β) := by push_cast; ring
    rwa [heq]
  have hN2_ev : ∀ l : ℕ, max N_E1 N_E2 ≤ l → N2 l ≠ 0 := fun l hl ↦ by
    refine mul_ne_zero ?_ ?_
    · have h := hN_E1 l (le_of_max_le_left hl); rwa [mul_comm, add_comm] at h
    · have h := hN_E2 l (le_of_max_le_right hl)
      have heq : u n + ((l : ℤ) - (r : ℤ) : ℂ) * β = β * (l : ℂ) + (u n - (r : ℂ) * β) := by
        push_cast; ring
      rwa [heq]
  have hex_l_nonvanish : ∃ N_y : ℕ, ∀ l : ℕ, N_y ≤ l →
      (ψ b * ((u j + (l : ℂ) * β) - N1 l / DOf l)) • x j -
        (if j + r ≤ n then
          (((u n + (l : ℂ) * β) * (u (j + r) + ((l : ℤ) - (r : ℤ) : ℂ) * β)) / DOf l) •
            ⁅d (r : ℤ) b, x (j + r)⁆
        else 0) ≠ 0 := by
    rcases htarget with ⟨hψ_ne, hxj_ne, hkill⟩ | ⟨hjr, hdr_ne⟩
    · set d_jn : ℂ := (n : ℂ) - (j : ℂ)
      have hd_ne : d_jn ≠ 0 := sub_ne_zero.mpr fun h ↦ by
        have : n = j := Nat.cast_injective h; omega
      obtain ⟨N_j, hN_j⟩ := eventually_quad_ne_zero
        (a := d_jn * β ^ 2)
        (b := d_jn * β * (u j + u n + (r : ℂ) - (r : ℂ) * β))
        (c := u j * (u n + (r : ℂ) * β) * (u n + (r : ℂ) - (r : ℂ) * β) -
          u n * (u j + (r : ℂ) * β) * (u j + (r : ℂ) - (r : ℂ) * β))
        (Or.inl (mul_ne_zero hd_ne (pow_ne_zero 2 hβ0)))
      refine ⟨max N_D N_j, fun l hl ↦ ?_⟩
      have hDl := hD_ev l (le_of_max_le_left hl)
      have hif0 : (if j + r ≤ n then
          (((u n + (l : ℂ) * β) * (u (j + r) + ((l : ℤ) - (r : ℤ) : ℂ) * β)) / DOf l) •
            ⁅d (r : ℤ) b, x (j + r)⁆
        else 0) = 0 := by
        split_ifs with hle
        · rw [hkill hle, smul_zero]
        · rfl
      rw [hif0, sub_zero, smul_ne_zero_iff]
      refine ⟨mul_ne_zero hψ_ne fun h0 ↦ hN_j l (le_of_max_le_right hl) ?_, hxj_ne⟩
      have hmul0 := congrArg (· * DOf l) h0
      rw [zero_mul, sub_mul, div_mul_cancel₀ _ hDl] at hmul0
      have hun : u n = u j + d_jn := by simp only [u, d_jn]; ring
      have hpoly : (d_jn * β ^ 2) * (l : ℂ) ^ 2 +
          (d_jn * β * (u j + u n + (r : ℂ) - (r : ℂ) * β)) * (l : ℂ) +
          (u j * (u n + (r : ℂ) * β) * (u n + (r : ℂ) - (r : ℂ) * β) -
            u n * (u j + (r : ℂ) * β) * (u j + (r : ℂ) - (r : ℂ) * β)) =
          (u j + (l : ℂ) * β) * DOf l - N1 l := by
        dsimp only [DOf, N1]; rw [hun]; push_cast; ring
      rw [hpoly]; exact hmul0
    · have hjr_le : j + r ≤ n := by omega
      have hif_eq : ∀ l : ℕ, (if j + r ≤ n then
          (((u n + (l : ℂ) * β) * (u (j + r) + ((l : ℤ) - (r : ℤ) : ℂ) * β)) / DOf l) •
            ⁅d (r : ℤ) b, x (j + r)⁆
        else 0) = (N2 l / DOf l) • ⁅d (r : ℤ) b, x n⁆ := fun l ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hjr_le h)]; simp only [hjr, N2]
      suffices ∃ N_y : ℕ, ∀ l : ℕ, N_y ≤ l →
          (ψ b * ((u j + (l : ℂ) * β) - N1 l / DOf l)) • x j -
            (N2 l / DOf l) • ⁅d (r : ℤ) b, x n⁆ ≠ 0 by
        obtain ⟨N_y, hN_y⟩ := this
        exact ⟨N_y, fun l hl ↦ by rw [hif_eq l]; exact hN_y l hl⟩
      refine eventually_combo_ne_zero hdr_ne
        ⟨max N_D (max N_E1 N_E2), fun l hl ↦
          div_ne_zero (hN2_ev l (le_of_max_le_right hl)) (hD_ev l (le_of_max_le_left hl))⟩ ?_
      by_cases hψxj : ψ b = 0 ∨ x j = 0
      · left
        rcases hψxj with hψ0 | hxj0
        · right; intro l; simp [hψ0]
        · left; exact hxj0
      · push Not at hψxj
        obtain ⟨hψ_ne, hxj_ne⟩ := hψxj
        right; refine ⟨hxj_ne, fun c₀ ↦ ?_⟩
        have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have huj_un : u j + (r : ℂ) = u n := by
          have : (j : ℂ) + (r : ℂ) = (n : ℂ) := by exact_mod_cast hjr
          simp only [u]; rw [add_assoc, this]
        have huj : u j = u n - (r : ℂ) := eq_sub_of_add_eq huj_un
        set a₂ : ℂ := (ψ b * (r : ℂ) - c₀) * β ^ 2
        set a₁ : ℂ := (ψ b * (r : ℂ) - c₀) * β * (2 * u n - (r : ℂ) * β)
        set a₀ : ℂ := ψ b * (u j * (u n + (r : ℂ) * β) * (u n + (r : ℂ) - (r : ℂ) * β) -
          u n * (u j + (r : ℂ) * β) * (u j + (r : ℂ) - (r : ℂ) * β)) -
          c₀ * u n * (u n - (r : ℂ) * β)
        have ha_ne : a₂ ≠ 0 ∨ a₁ ≠ 0 ∨ a₀ ≠ 0 := by
          by_cases hc₀ : ψ b * (r : ℂ) - c₀ = 0
          · right; right
            have hc₀_eq : c₀ = ψ b * (r : ℂ) := (sub_eq_zero.mp hc₀).symm
            have ha₀_fac : a₀ = ψ b * (r : ℂ) ^ 2 * (u n + (r : ℂ) * β) * (β - 1) := by
              simp only [a₀, hc₀_eq, huj]; ring
            rw [ha₀_fac]
            exact mul_ne_zero (mul_ne_zero (mul_ne_zero hψ_ne (pow_ne_zero 2 hr_ne)) hun_r)
              (sub_ne_zero.mpr hβ1)
          · left; exact mul_ne_zero hc₀ (pow_ne_zero 2 hβ0)
        obtain ⟨N_c, hN_c⟩ := eventually_quad_ne_zero ha_ne
        refine ⟨max N_D N_c, fun l hl heq ↦ ?_⟩
        have hDl := hD_ev l (le_of_max_le_left hl)
        have hmul0 : ψ b * ((u j + (l : ℂ) * β) * DOf l - N1 l) - c₀ * N2 l = 0 := by
          calc ψ b * ((u j + (l : ℂ) * β) * DOf l - N1 l) - c₀ * N2 l
              = (ψ b * ((u j + (l : ℂ) * β) - N1 l / DOf l) - c₀ * (N2 l / DOf l)) * DOf l := by
                  field_simp [hDl]
            _ = 0 := by rw [heq, zero_mul]
        have hpoly : ψ b * ((u j + (l : ℂ) * β) * DOf l - N1 l) - c₀ * N2 l =
            a₂ * (l : ℂ) ^ 2 + a₁ * (l : ℂ) + a₀ := by
          dsimp only [DOf, N1, N2, a₂, a₁, a₀]; rw [huj]; push_cast; ring
        rw [hpoly] at hmul0
        exact hN_c l (le_of_max_le_right hl) hmul0
  obtain ⟨N_y, hN_y⟩ := hex_l_nonvanish
  set l : ℕ := max (max (n + r + 1) N_D) N_y
  have hln : n + r < l := lt_of_lt_of_le (Nat.lt_succ_self _)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hDl : DOf l ≠ 0 := hD_ev l (le_trans (le_max_right _ _) (le_max_left _ _))
  set γ : ℂ := (u n + (l : ℂ) * β) / DOf l
  let X : TensorIrreducibleModule B φ α β ψ →ₗ[ℂ] TensorIrreducibleModule B φ α β ψ :=
    lieActionLin (d (l : ℤ) b) -
      γ • (lieActionLin (d₁ B ((l : ℤ) - (r : ℤ))) ∘ₗ lieActionLin (d (r : ℤ) b))
  let A : ℕ → ℂ := fun q ↦ ψ b * ((u q + (l : ℂ) * β) -
    γ * ((u q + (r : ℂ) * β) * (u q + (r : ℂ) + ((l : ℤ) - (r : ℤ) : ℂ) * β)))
  let B_coeff : ℕ → ℂ := fun q ↦ γ * (u q + ((l : ℤ) - (r : ℤ) : ℂ) * β)
  have hXW : X (∑ i ∈ Finset.range (n + 1), x i ⊗ₜ[ℂ] loopV B α β ψ (m + i)) ∈ W :=
    W.sub_mem (W.lie_mem hwW) (W.smul_mem γ (W.lie_mem (W.lie_mem hwW)))
  have hX_q : ∀ q ≤ n, X (x q ⊗ₜ[ℂ] loopV B α β ψ (m + q)) =
      A q • (x q ⊗ₜ[ℂ] loopV B α β ψ ((m + (l : ℤ)) + q)) -
        B_coeff q • (⁅d (r : ℤ) b, x q⁆ ⊗ₜ[ℂ]
          loopV B α β ψ ((m + (l : ℤ)) + (q : ℤ) - (r : ℤ))) := by
    intro q hqn
    have h1 : ⁅d (l : ℤ) b, x q ⊗ₜ[ℂ] loopV B α β ψ (m + q)⁆ =
        (ψ b * (u q + (l : ℂ) * β)) • (x q ⊗ₜ[ℂ] loopV B α β ψ (m + (l : ℤ) + q)) := by
      have h := lie_d_tmul_loopV_of_gt_level (α := α) (β := β) (ψ := ψ) hβ1
        (n := (l : ℤ)) (by omega) b (hx q hqn) (m + q)
      have hidx : (m + (q : ℤ)) + (l : ℤ) = m + (l : ℤ) + (q : ℤ) := by ring
      have hsc : ψ b * (α + ((m + (q : ℤ) : ℤ) : ℂ) + (l : ℤ) * β) =
          ψ b * (u q + (l : ℂ) * β) := by simp only [u]; push_cast; ring
      rwa [hidx, hsc] at h
    have h2 : ⁅d (r : ℤ) b, x q ⊗ₜ[ℂ] loopV B α β ψ (m + q)⁆ =
        ⁅d (r : ℤ) b, x q⁆ ⊗ₜ[ℂ] loopV B α β ψ (m + q) +
          (ψ b * (u q + (r : ℂ) * β)) • (x q ⊗ₜ[ℂ] loopV B α β ψ (m + q + r)) := by
      rw [TensorProduct.LieModule.lie_tmul_right, lie_d_loopV_of_ne_one ψ hβ1 (r : ℤ) (m + q) b,
        TensorProduct.tmul_smul]
      have hsc : ψ b * (α + ((m + (q : ℤ) : ℤ) : ℂ) + (r : ℤ) * β) =
          ψ b * (u q + (r : ℂ) * β) := by simp only [u]; push_cast; ring
      rw [hsc]
    have h3 : ⁅d₁ B ((l : ℤ) - (r : ℤ)), ⁅d (r : ℤ) b, x q ⊗ₜ[ℂ] loopV B α β ψ (m + q)⁆⁆ =
        (u q + ((l : ℤ) - (r : ℤ) : ℂ) * β) •
          (⁅d (r : ℤ) b, x q⁆ ⊗ₜ[ℂ] loopV B α β ψ (m + (l : ℤ) + (q : ℤ) - (r : ℤ))) +
        (ψ b * (u q + (r : ℂ) * β) * (u q + (r : ℂ) + ((l : ℤ) - (r : ℤ) : ℂ) * β)) •
          (x q ⊗ₜ[ℂ] loopV B α β ψ (m + (l : ℤ) + q)) := by
      rw [h2, lie_add, lie_smul,
        lie_d₁_tmul_loopV_of_gt_level hβ1 (n := (l : ℤ) - (r : ℤ)) (by omega)
          (lie_d_mem_weightSpace_sub b (hx q hqn)) (m + q),
        lie_d₁_tmul_loopV_of_gt_level hβ1 (n := (l : ℤ) - (r : ℤ)) (by omega)
          (hx q hqn) (m + q + r), smul_smul]
      have hidx1 : (m + (q : ℤ)) + ((l : ℤ) - (r : ℤ)) = m + (l : ℤ) + (q : ℤ) - (r : ℤ) := by
        ring
      have hidx2 : (m + (q : ℤ) + (r : ℤ)) + ((l : ℤ) - (r : ℤ)) = m + (l : ℤ) + (q : ℤ) := by
        ring
      rw [hidx1, hidx2]
      congr 2
      · simp only [u]; push_cast; ring
      · congr 1; simp only [u]; push_cast; ring
    change ⁅d (l : ℤ) b, x q ⊗ₜ[ℂ] loopV B α β ψ (m + q)⁆ -
      γ • ⁅d₁ B ((l : ℤ) - (r : ℤ)), ⁅d (r : ℤ) b, x q ⊗ₜ[ℂ] loopV B α β ψ (m + q)⁆⁆ = _
    simp only [A, B_coeff]
    rw [h1, h3, smul_add, smul_smul, smul_smul, sub_add_eq_sub_sub, sub_right_comm, ← sub_smul,
      mul_assoc (ψ b), mul_left_comm γ (ψ b), ← mul_sub]
  have hAn0 : A n = 0 := by
    have hc0 : (u n + (l : ℂ) * β) -
        γ * ((u n + (r : ℂ) * β) * (u n + (r : ℂ) + ((l : ℤ) - (r : ℤ) : ℂ) * β)) = 0 := by
      change (u n + (l : ℂ) * β) - ((u n + (l : ℂ) * β) / DOf l) * DOf l = 0
      rw [div_mul_cancel₀ _ hDl, sub_self]
    simp only [A, hc0, mul_zero]
  have hex_j : ∃ j < n,
      A j • x j - (if j + r ≤ n then B_coeff (j + r) • ⁅d (r : ℤ) b, x (j + r)⁆ else 0) ≠ 0 := by
    refine ⟨j, hj_lt, ?_⟩
    have hrew : A j • x j -
        (if j + r ≤ n then B_coeff (j + r) • ⁅d (r : ℤ) b, x (j + r)⁆ else 0) =
        (ψ b * ((u j + (l : ℂ) * β) - N1 l / DOf l)) • x j -
        (if j + r ≤ n then
          (((u n + (l : ℂ) * β) * (u (j + r) + ((l : ℤ) - (r : ℤ) : ℂ) * β)) / DOf l) •
            ⁅d (r : ℤ) b, x (j + r)⁆
        else 0) := by
      dsimp only [A, B_coeff, γ, N1, DOf]
      split_ifs with hle
      · congr 2 <;> ring
      · congr 2; ring
    rw [hrew]; exact hN_y l (le_max_right _ _)
  exact step_down_of_op_expansion (fun _ ↦ Or.inr hβ0) hβ1 W hn0 hr1 b m (l : ℤ) A B_coeff hx X
    hXW hX_q hAn0 hex_j

private lemma exists_step_down_beta_ne_zero
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    (hβ0 : β ≠ 0) (hβ1 : β ≠ 1) (hαβ : ∀ k : ℤ, α + β ≠ (k : ℂ))
    (W : LieSubmodule ℂ (LoopVirasoro B) (TensorIrreducibleModule B φ α β ψ))
    {n : ℕ} (hn0 : 0 < n) {m : ℤ} {x : ℕ → IrreducibleHighestWeight φ}
    (hx : ∀ i ≤ n, x i ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i))
    (hx_last : x n ≠ 0)
    (hwW : (∑ i ∈ Finset.range (n + 1), x i ⊗ₜ[ℂ] loopV B α β ψ (m + i)) ∈ W) :
    ∃ (m' : ℤ) (n' : ℕ) (x' : ℕ → IrreducibleHighestWeight φ),
      n' < n ∧
      (∀ i ≤ n', x' i ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i)) ∧
      (∑ i ∈ Finset.range (n' + 1), x' i ⊗ₜ[ℂ] loopV B α β ψ (m' + i)) ∈ W ∧
      (∑ i ∈ Finset.range (n' + 1), x' i ⊗ₜ[ℂ] loopV B α β ψ (m' + i)) ≠ 0 := by
  have hu1 : α + (m : ℂ) + (n : ℂ) + (1 : ℕ) * β ≠ 0 := by
    intro heq
    apply hαβ (-(m + (n : ℤ)))
    calc α + β = (α + (m : ℂ) + (n : ℂ) + (1 : ℕ) * β) - ((m : ℂ) + (n : ℂ)) := by
          push_cast; ring
      _ = ((-(m + (n : ℤ)) : ℤ) : ℂ) := by rw [heq]; push_cast; ring
  rcases lie_d_one_or_two_ne_zero_of_ne_zero (by omega : n ≠ 0) (hx n le_rfl) hx_last with
    ⟨b, hd1⟩ | ⟨hd1_all, b, hd2⟩
  · exact exists_step_down_beta_ne_zero_at_index hβ0 hβ1 W hn0 hx hwW
      (r := 1) le_rfl hu1 (j := n - 1) (Nat.sub_lt hn0 one_pos)
      (Or.inr ⟨Nat.sub_add_cancel hn0, hd1⟩)
  · have hn2 : 2 ≤ n := by
      by_contra hn_lt
      exact hd2 (lie_d_eq_zero_of_gt_level φ (n := 2) (by omega) b (hx n le_rfl))
    by_cases hu2 : α + (m : ℂ) + (n : ℂ) + (2 : ℕ) * β = 0
    · obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      let x' : ℕ → IrreducibleHighestWeight φ := fun i ↦
        (if i + 2 ≤ n then ⁅d 2 b, x (i + 2)⁆ else 0) +
          (ψ b * (α + (m : ℂ) + (i : ℂ) + 2 * β)) • x i
      have hx' : ∀ i ≤ n', x' i ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i) := by
        intro i hi
        refine Submodule.add_mem _ ?_ (Submodule.smul_mem _ _ (hx i (by omega)))
        split_ifs with hi2
        · have hwt := lie_d_mem_weightSpace_sub b (r := 2) (hx (i + 2) hi2)
          rwa [Nat.add_sub_cancel i 2] at hwt
        · exact zero_mem _
      have hw'_mem : (∑ i ∈ Finset.range (n' + 1),
          x' i ⊗ₜ[ℂ] loopV B α β ψ ((m + 2) + i)) ∈ W := by
        have hact : ⁅d 2 b, ∑ i ∈ Finset.range (n + 1), x i ⊗ₜ[ℂ] loopV B α β ψ (m + i)⁆ =
            ∑ i ∈ Finset.range (n' + 1), x' i ⊗ₜ[ℂ] loopV B α β ψ ((m + 2) + i) := by
          rw [_root_.lie_sum]
          have hterm : ∀ q ∈ Finset.range (n + 1),
              ⁅d 2 b, x q ⊗ₜ[ℂ] loopV B α β ψ (m + q)⁆ =
                (1 : ℂ) • (⁅d ((2 : ℕ) : ℤ) b, x q⁆ ⊗ₜ[ℂ]
                  loopV B α β ψ ((m + 2) + (q : ℤ) - ((2 : ℕ) : ℤ))) +
                  ((ψ b * (α + (m : ℂ) + (q : ℂ) + 2 * β)) • x q) ⊗ₜ[ℂ]
                    loopV B α β ψ ((m + 2) + q) := by
            intro q _
            rw [TensorProduct.LieModule.lie_tmul_right,
              lie_d_loopV_of_ne_one ψ hβ1 2 (m + q) b, TensorProduct.tmul_smul,
              TensorProduct.smul_tmul', one_smul]
            refine congrArg₂ (· + ·) ?_ ?_
            · congr 2; ring
            · refine congrArg₂ (· ⊗ₜ[ℂ] ·) ?_ ?_
              · congr 1; push_cast; ring
              · congr 1; ring
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib,
            shift_sum_lie_d_tmul_loopV hn' (by omega : 1 ≤ 2) b (m + 2) (fun _ ↦ (1 : ℂ)) hx]
          have h2 : ∑ q ∈ Finset.range (n + 1),
              ((ψ b * (α + (m : ℂ) + (q : ℂ) + 2 * β)) • x q) ⊗ₜ[ℂ]
                loopV B α β ψ ((m + 2) + q) =
              ∑ i ∈ Finset.range (n' + 1),
                ((ψ b * (α + (m : ℂ) + (i : ℂ) + 2 * β)) • x i) ⊗ₜ[ℂ]
                  loopV B α β ψ ((m + 2) + i) := by
            conv_lhs =>
              rw [hn', Finset.sum_range_succ]; arg 2; simp only [← Nat.succ_eq_add_one, ← hn']
            have hu2' : α + (m : ℂ) + (n : ℂ) + 2 * β = 0 := by simpa using hu2
            simp [hu2']
          rw [h2, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [x', one_smul, TensorProduct.add_tmul]; norm_num
        rw [← hact]; exact W.lie_mem hwW
      by_cases hw'_ne : (∑ i ∈ Finset.range (n' + 1),
          x' i ⊗ₜ[ℂ] loopV B α β ψ ((m + 2) + i)) ≠ 0
      · exact ⟨m + 2, n', x', by omega, hx', hw'_mem, hw'_ne⟩
      · push Not at hw'_ne
        have hcomp := (sum_tmul_loopV_eq_zero_iff n' (m + 2) x').mp hw'_ne
        have hnz : ∀ k : ℤ, ¬(α + (k : ℂ) = 0 ∧ (β = 0 ∨ β = 1)) :=
          fun _ h ↦ h.2.elim hβ0 hβ1
        have h0_nm2 := hcomp (n - 2) (Finset.mem_range.mpr (by omega)) (hnz _)
        simp only [x', Nat.sub_add_cancel hn2, le_rfl, ↓reduceIte] at h0_nm2
        have hψ_ne : ψ b ≠ 0 := fun hψ0 ↦ by
          rw [hψ0, zero_mul, zero_smul, add_zero] at h0_nm2; exact hd2 h0_nm2
        have hx_nm2_ne : x (n - 2) ≠ 0 := fun h0 ↦ by
          rw [h0, smul_zero, add_zero] at h0_nm2; exact hd2 h0_nm2
        have h0_nm1 := hcomp (n - 1) (Finset.mem_range.mpr (by omega)) (hnz _)
        simp only [x', show ¬ ((n - 1) + 2 ≤ n) by omega, ↓reduceIte, zero_add] at h0_nm1
        have hu_nm1_ne : α + (m : ℂ) + ((n - 1 : ℕ) : ℂ) + 2 * β ≠ 0 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hu2' : α + (m : ℂ) + (n : ℂ) + 2 * β = 0 := by simpa using hu2
          intro heq
          have : (-1 : ℂ) = 0 := by
            calc (-1 : ℂ) =
                (α + (m : ℂ) + ((n : ℂ) - 1) + 2 * β) - (α + (m : ℂ) + (n : ℂ) + 2 * β) := by
                  ring
              _ = 0 := by rw [heq, hu2', sub_self]
          exact one_ne_zero (neg_eq_zero.mp this)
        have hx_nm1_zero : x (n - 1) = 0 :=
          (smul_eq_zero.mp h0_nm1).resolve_left (mul_ne_zero hψ_ne hu_nm1_ne)
        classical
        set s_low : Finset ℕ := (Finset.range n).filter (fun i ↦ x i ≠ 0)
        have hs_low : s_low.Nonempty :=
          ⟨n - 2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hx_nm2_ne⟩⟩
        set j : ℕ := s_low.max' hs_low
        have hj_mem : j ∈ s_low := Finset.max'_mem s_low hs_low
        have hj_lt : j < n := Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1
        have hkill : j + 1 ≤ n → ⁅d (1 : ℤ) b, x (j + 1)⁆ = 0 := by
          intro _
          by_cases hj1n : j + 1 = n
          · rw [hj1n]; exact hd1_all b
          · have hxj1 : x (j + 1) = 0 := by
              by_contra hne
              have hle := Finset.le_max' s_low (j + 1)
                (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hne⟩)
              omega
            rw [hxj1, lie_zero]
        exact exists_step_down_beta_ne_zero_at_index hβ0 hβ1 W hn0 hx hwW
          (r := 1) le_rfl hu1 (j := j) hj_lt
          (Or.inl ⟨hψ_ne, (Finset.mem_filter.mp hj_mem).2, hkill⟩)
    · exact exists_step_down_beta_ne_zero_at_index hβ0 hβ1 W hn0 hx hwW
        (r := 2) (by omega) hu2 (j := n - 2) (Nat.sub_lt hn0 (by omega))
        (Or.inr ⟨Nat.sub_add_cancel hn2, hd2⟩)

private lemma exists_step_down_beta_eq_zero
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {α : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    (hα_not_int : ∀ k : ℤ, α ≠ (k : ℂ))
    (W : LieSubmodule ℂ (LoopVirasoro B) (TensorIrreducibleModule B φ α 0 ψ))
    {n : ℕ} (hn0 : 0 < n) {m : ℤ} {x : ℕ → IrreducibleHighestWeight φ}
    (hx : ∀ i ≤ n, x i ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i))
    (hx_last : x n ≠ 0)
    (hwW : (∑ i ∈ Finset.range (n + 1), x i ⊗ₜ[ℂ] loopV B α 0 ψ (m + i)) ∈ W) :
    ∃ (m' : ℤ) (n' : ℕ) (x' : ℕ → IrreducibleHighestWeight φ),
      n' < n ∧
      (∀ i ≤ n', x' i ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i)) ∧
      (∑ i ∈ Finset.range (n' + 1), x' i ⊗ₜ[ℂ] loopV B α 0 ψ (m' + i)) ∈ W ∧
      (∑ i ∈ Finset.range (n' + 1), x' i ⊗ₜ[ℂ] loopV B α 0 ψ (m' + i)) ≠ 0 := by
  have hu_ne_all : ∀ k : ℤ, α + (k : ℂ) ≠ 0 := fun k heq ↦ by
    apply hα_not_int (-k); rw [Int.cast_neg]; exact eq_neg_of_add_eq_zero_left heq
  have hβ1 : (0 : ℂ) ≠ 1 := zero_ne_one
  have hex_r : ∃ r : ℕ, 1 ≤ r ∧ r ≤ n ∧ ∃ b : B, ⁅d (r : ℤ) b, x n⁆ ≠ 0 := by
    rcases lie_d_one_or_two_ne_zero_of_ne_zero (by omega : n ≠ 0) (hx n le_rfl) hx_last with
      ⟨b, hd1⟩ | ⟨_, b, hd2⟩
    · exact ⟨1, le_rfl, hn0, b, hd1⟩
    · have hn2 : 2 ≤ n := by
        by_contra hn_lt
        exact hd2 (lie_d_eq_zero_of_gt_level φ (n := 2) (by omega) b (hx n le_rfl))
      exact ⟨2, by omega, hn2, b, hd2⟩
  obtain ⟨r, hr1, hrn, b, hdr_ne⟩ := hex_r
  set u : ℕ → ℂ := fun i ↦ α + (m : ℂ) + (i : ℂ)
  have hu_ne : ∀ i : ℕ, u i ≠ 0 := fun i ↦ by
    have h := hu_ne_all (m + (i : ℤ)); simpa [u, Int.cast_add, add_assoc] using h
  set j : ℕ := n - r
  have hj_lt : j < n := Nat.sub_lt hn0 (by omega)
  have hjr : j + r = n := Nat.sub_add_cancel hrn
  let DOf : ℕ → ℂ := fun l ↦ (u n + (r : ℂ)) * (u n + (l : ℂ))
  let N1 : ℕ → ℂ := fun l ↦ (u j + (r : ℂ)) * (u j + (l : ℂ))
  let N2 : ℕ → ℂ := fun l ↦ u n * (u n + ((l : ℤ) - (r : ℤ) : ℂ))
  have hun_r_ne : u n + (r : ℂ) ≠ 0 := by
    have h := hu_ne_all (m + (n : ℤ) + (r : ℤ)); simpa [u, Int.cast_add, add_assoc] using h
  have hD_ev : ∀ l : ℕ, DOf l ≠ 0 := fun l ↦ mul_ne_zero hun_r_ne (by
    have h := hu_ne_all (m + (n : ℤ) + (l : ℤ)); simpa [u, Int.cast_add, add_assoc] using h)
  have hN2_ev : ∀ l : ℕ, N2 l ≠ 0 := fun l ↦ mul_ne_zero (hu_ne n) (by
    have h := hu_ne_all (m + (n : ℤ) + ((l : ℤ) - (r : ℤ)))
    simpa [u, Int.cast_add, Int.cast_sub, add_assoc] using h)
  have hex_l_nonvanish : ∃ N_y : ℕ, ∀ l : ℕ, N_y ≤ l →
      (ψ b * u j * (1 - N1 l / DOf l)) • x j - (N2 l / DOf l) • ⁅d (r : ℤ) b, x n⁆ ≠ 0 := by
    refine eventually_combo_ne_zero hdr_ne ⟨0, fun l _ ↦ div_ne_zero (hN2_ev l) (hD_ev l)⟩ ?_
    by_cases hψxj : ψ b = 0 ∨ x j = 0
    · left
      rcases hψxj with hψ0 | hxj0
      · right; intro l; simp [hψ0]
      · left; exact hxj0
    · push Not at hψxj
      obtain ⟨hψ_ne, hxj_ne⟩ := hψxj
      right; refine ⟨hxj_ne, fun c₀ ↦ ?_⟩
      have hr_ne : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have huj_un : u j + (r : ℂ) = u n := by
        have : (j : ℂ) + (r : ℂ) = (n : ℂ) := by exact_mod_cast hjr
        simp only [u]; rw [add_assoc, this]
      have huj : u j = u n - (r : ℂ) := eq_sub_of_add_eq huj_un
      have hlin : ∃ N_c : ℕ, ∀ l : ℕ, N_c ≤ l →
          (ψ b * u j * (r : ℂ) - c₀ * u n) * (l : ℂ) +
            (ψ b * u j * (r : ℂ) * (2 * u n) - c₀ * u n * (u n - (r : ℂ))) ≠ 0 := by
        refine eventually_linear_ne_zero ?_
        by_cases h1 : ψ b * u j * (r : ℂ) - c₀ * u n = 0
        · right
          have hc₀_eq : c₀ * u n = ψ b * u j * (r : ℂ) := (sub_eq_zero.mp h1).symm
          have hconst : ψ b * u j * (r : ℂ) * (2 * u n) - c₀ * u n * (u n - (r : ℂ)) =
              ψ b * u j * (r : ℂ) * (u n + (r : ℂ)) := by rw [hc₀_eq]; ring
          rw [hconst]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero hψ_ne (hu_ne j)) hr_ne) hun_r_ne
        · exact Or.inl h1
      obtain ⟨N_c, hN_c⟩ := hlin
      refine ⟨N_c, fun l hl heq ↦ ?_⟩
      have hmul0 : ψ b * u j * DOf l - ψ b * u j * N1 l - c₀ * N2 l = 0 := by
        calc ψ b * u j * DOf l - ψ b * u j * N1 l - c₀ * N2 l
            = (ψ b * u j * (1 - N1 l / DOf l) - c₀ * (N2 l / DOf l)) * DOf l := by
                field_simp [hD_ev l]
          _ = 0 := by rw [heq, zero_mul]
      have hpoly : ψ b * u j * DOf l - ψ b * u j * N1 l - c₀ * N2 l =
          (ψ b * u j * (r : ℂ) - c₀ * u n) * (l : ℂ) +
            (ψ b * u j * (r : ℂ) * (2 * u n) - c₀ * u n * (u n - (r : ℂ))) := by
        dsimp only [DOf, N1, N2]; rw [huj_un, huj]; push_cast; ring
      rw [hpoly] at hmul0
      exact hN_c l hl hmul0
  obtain ⟨N_y, hN_y⟩ := hex_l_nonvanish
  set l : ℕ := max (n + r + 1) N_y
  have hln : n + r < l := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hDl : DOf l ≠ 0 := hD_ev l
  set D : ℂ := DOf l
  let X₀ : TensorIrreducibleModule B φ α 0 ψ →ₗ[ℂ] TensorIrreducibleModule B φ α 0 ψ :=
    lieActionLin (d (2 * (l : ℤ)) b) -
      D⁻¹ • (lieActionLin (d₁ B (l : ℤ)) ∘ₗ
        (lieActionLin (d₁ B ((l : ℤ) - (r : ℤ))) ∘ₗ lieActionLin (d (r : ℤ) b)))
  let A₀ : ℕ → ℂ := fun q ↦ ψ b * u q * (1 - ((u q + (r : ℂ)) * (u q + (l : ℂ))) / D)
  let B₀ : ℕ → ℂ := fun q ↦ (u q * (u q + ((l : ℤ) - (r : ℤ) : ℂ))) / D
  have hX₀W : X₀ (∑ i ∈ Finset.range (n + 1), x i ⊗ₜ[ℂ] loopV B α 0 ψ (m + i)) ∈ W :=
    W.sub_mem (W.lie_mem hwW) (W.smul_mem D⁻¹ (W.lie_mem (W.lie_mem (W.lie_mem hwW))))
  have hX₀_q : ∀ q ≤ n, X₀ (x q ⊗ₜ[ℂ] loopV B α 0 ψ (m + q)) =
      A₀ q • (x q ⊗ₜ[ℂ] loopV B α 0 ψ ((m + 2 * (l : ℤ)) + q)) -
        B₀ q • (⁅d (r : ℤ) b, x q⁆ ⊗ₜ[ℂ]
          loopV B α 0 ψ ((m + 2 * (l : ℤ)) + (q : ℤ) - (r : ℤ))) := by
    intro q hqn
    have h1 : ⁅d (2 * (l : ℤ)) b, x q ⊗ₜ[ℂ] loopV B α 0 ψ (m + q)⁆ =
        (ψ b * u q) • (x q ⊗ₜ[ℂ] loopV B α 0 ψ (m + 2 * (l : ℤ) + q)) := by
      have h := lie_d_tmul_loopV_of_gt_level (α := α) (β := 0) (ψ := ψ) hβ1
        (n := 2 * (l : ℤ)) (by omega) b (hx q hqn) (m + q)
      have hidx : (m + (q : ℤ)) + 2 * (l : ℤ) = m + 2 * (l : ℤ) + (q : ℤ) := by ring
      rw [hidx] at h; refine h.trans ?_; congr 1; simp only [u]; push_cast; ring
    have h2 : ⁅d (r : ℤ) b, x q ⊗ₜ[ℂ] loopV B α 0 ψ (m + q)⁆ =
        ⁅d (r : ℤ) b, x q⁆ ⊗ₜ[ℂ] loopV B α 0 ψ (m + q) +
          (ψ b * u q) • (x q ⊗ₜ[ℂ] loopV B α 0 ψ (m + q + r)) := by
      rw [TensorProduct.LieModule.lie_tmul_right, lie_d_loopV_of_ne_one ψ hβ1 (r : ℤ) (m + q) b,
        TensorProduct.tmul_smul]
      congr 2; simp only [u]; push_cast; ring
    have h3 : ⁅d₁ B ((l : ℤ) - (r : ℤ)), ⁅d (r : ℤ) b, x q ⊗ₜ[ℂ] loopV B α 0 ψ (m + q)⁆⁆ =
        u q • (⁅d (r : ℤ) b, x q⁆ ⊗ₜ[ℂ] loopV B α 0 ψ (m + (l : ℤ) + (q : ℤ) - (r : ℤ))) +
        (ψ b * u q * (u q + (r : ℂ))) • (x q ⊗ₜ[ℂ] loopV B α 0 ψ (m + (l : ℤ) + q)) := by
      rw [h2, lie_add, lie_smul,
        lie_d₁_tmul_loopV_of_gt_level hβ1 (n := (l : ℤ) - (r : ℤ)) (by omega)
          (lie_d_mem_weightSpace_sub b (hx q hqn)) (m + q),
        lie_d₁_tmul_loopV_of_gt_level hβ1 (n := (l : ℤ) - (r : ℤ)) (by omega)
          (hx q hqn) (m + q + r), smul_smul]
      have hidx1 : (m + (q : ℤ)) + ((l : ℤ) - (r : ℤ)) = m + (l : ℤ) + (q : ℤ) - (r : ℤ) := by
        ring
      have hidx2 : (m + (q : ℤ) + (r : ℤ)) + ((l : ℤ) - (r : ℤ)) = m + (l : ℤ) + (q : ℤ) := by
        ring
      rw [hidx1, hidx2]
      congr 2
      · push_cast; ring
      · congr 1; simp only [u]; push_cast; ring
    have h4 : ⁅d₁ B (l : ℤ),
        ⁅d₁ B ((l : ℤ) - (r : ℤ)), ⁅d (r : ℤ) b, x q ⊗ₜ[ℂ] loopV B α 0 ψ (m + q)⁆⁆⁆ =
        (u q * (u q + ((l : ℤ) - (r : ℤ) : ℂ))) •
          (⁅d (r : ℤ) b, x q⁆ ⊗ₜ[ℂ] loopV B α 0 ψ (m + 2 * (l : ℤ) + (q : ℤ) - (r : ℤ))) +
        (ψ b * u q * (u q + (r : ℂ)) * (u q + (l : ℂ))) •
          (x q ⊗ₜ[ℂ] loopV B α 0 ψ (m + 2 * (l : ℤ) + q)) := by
      rw [h3, lie_add, lie_smul, lie_smul,
        lie_d₁_tmul_loopV_of_gt_level hβ1 (n := (l : ℤ)) (by omega)
          (lie_d_mem_weightSpace_sub b (hx q hqn)) (m + (l : ℤ) + (q : ℤ) - (r : ℤ)),
        lie_d₁_tmul_loopV_of_gt_level hβ1 (n := (l : ℤ)) (by omega)
          (hx q hqn) (m + (l : ℤ) + q), smul_smul, smul_smul]
      have hidx1 : (m + (l : ℤ) + (q : ℤ) - (r : ℤ)) + (l : ℤ) =
          m + 2 * (l : ℤ) + (q : ℤ) - (r : ℤ) := by ring
      have hidx2 : (m + (l : ℤ) + (q : ℤ)) + (l : ℤ) = m + 2 * (l : ℤ) + (q : ℤ) := by ring
      rw [hidx1, hidx2]
      congr 2
      · congr 1; simp only [u]; push_cast; ring
      · congr 1; simp only [u]; push_cast; ring
    change ⁅d (2 * (l : ℤ)) b, x q ⊗ₜ[ℂ] loopV B α 0 ψ (m + q)⁆ -
      D⁻¹ • ⁅d₁ B (l : ℤ), ⁅d₁ B ((l : ℤ) - (r : ℤ)),
        ⁅d (r : ℤ) b, x q ⊗ₜ[ℂ] loopV B α 0 ψ (m + q)⁆⁆⁆ = _
    simp only [A₀, B₀]
    rw [h1, h4, smul_add, smul_smul, smul_smul, sub_add_eq_sub_sub, sub_right_comm, ← sub_smul]
    congr 2
    · field_simp [hDl]
    · rw [div_eq_inv_mul]
  have hA₀n : A₀ n = 0 := by
    dsimp only [A₀, D, DOf]
    rw [div_self (hD_ev l), sub_self, mul_zero]
  have hex_j : ∃ j < n,
      A₀ j • x j - (if j + r ≤ n then B₀ (j + r) • ⁅d (r : ℤ) b, x (j + r)⁆ else 0) ≠ 0 := by
    refine ⟨j, hj_lt, ?_⟩
    have hj_le : j + r ≤ n := by omega
    dsimp only [A₀, B₀]; rw [ite_eq_left_iff.mpr (fun h ↦ absurd hj_le h), hjr]
    exact hN_y l (le_max_right _ _)
  exact step_down_of_op_expansion (α := α) (β := 0) (ψ := ψ)
    (fun k ↦ Or.inl (hu_ne_all k)) hβ1 W hn0 hr1 b m (2 * (l : ℤ))
    A₀ B₀ hx X₀ hX₀W hX₀_q hA₀n hex_j

private lemma exists_highestWeightVec_tmul_mem_of_ne_zero
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    (hβ1 : β ≠ 1) (hαβ : ∀ k : ℤ, α + β ≠ (k : ℂ))
    (W : LieSubmodule ℂ (LoopVirasoro B) (TensorIrreducibleModule B φ α β ψ))
    (n : ℕ) :
    ∀ (m : ℤ) (x : ℕ → IrreducibleHighestWeight φ),
      (∀ i ≤ n, x i ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i)) →
      (∑ i ∈ Finset.range (n + 1), x i ⊗ₜ[ℂ] loopV B α β ψ (m + i)) ∈ W →
      (∑ i ∈ Finset.range (n + 1), x i ⊗ₜ[ℂ] loopV B α β ψ (m + i)) ≠ 0 →
      ∃ k : ℤ, highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ k ∈ W := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m x hx hwW hw_ne
    by_cases hxn0 : x n = 0
    · cases n with
      | zero =>
        rw [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero, hxn0,
          TensorProduct.zero_tmul] at hw_ne
        exact absurd rfl hw_ne
      | succ n' =>
        have hsum' : (∑ i ∈ Finset.range (n' + 1 + 1), x i ⊗ₜ[ℂ] loopV B α β ψ (m + i)) =
            ∑ i ∈ Finset.range (n' + 1), x i ⊗ₜ[ℂ] loopV B α β ψ (m + i) := by
          rw [Finset.sum_range_succ, hxn0, TensorProduct.zero_tmul, add_zero]
        rw [hsum'] at hwW hw_ne
        exact ih n' (Nat.lt_succ_self n') m x (fun i hi ↦ hx i (Nat.le_succ_of_le hi)) hwW hw_ne
    · cases n with
      | zero =>
        rw [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, add_zero] at hwW
        have hx0_mem : x 0 ∈ Submodule.span ℂ {highestWeightVec φ} := by
          rw [← weightSpace_irreducibleHighestWeight_zero φ]; simpa using hx 0 le_rfl
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx0_mem
        have hc_ne : c ≠ 0 := by rintro rfl; rw [zero_smul] at hc; exact hxn0 hc.symm
        rw [← hc, ← TensorProduct.smul_tmul'] at hwW
        refine ⟨m, ?_⟩
        have hmem := W.smul_mem c⁻¹ hwW
        rwa [smul_smul, inv_mul_cancel₀ hc_ne, one_smul] at hmem
      | succ n' =>
        have hstep : ∃ (m' : ℤ) (n'' : ℕ) (x' : ℕ → IrreducibleHighestWeight φ),
            n'' < n' + 1 ∧
            (∀ i ≤ n'', x' i ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i)) ∧
            (∑ i ∈ Finset.range (n'' + 1), x' i ⊗ₜ[ℂ] loopV B α β ψ (m' + i)) ∈ W ∧
            (∑ i ∈ Finset.range (n'' + 1), x' i ⊗ₜ[ℂ] loopV B α β ψ (m' + i)) ≠ 0 := by
          by_cases hβ0 : β = 0
          · subst hβ0
            exact exists_step_down_beta_eq_zero
              (fun k heq ↦ hαβ k (by rw [add_zero]; exact heq)) W (Nat.succ_pos n') hx hxn0 hwW
          · exact exists_step_down_beta_ne_zero hβ0 hβ1 hαβ W (Nat.succ_pos n') hx hxn0 hwW
        obtain ⟨m', n'', x', hn''_lt, hx', hwW', hw_ne'⟩ := hstep
        exact ih n'' hn''_lt m' x' hx' hwW' hw_ne'

/-- **Theorem 3.1 (`arXiv:2112.13525`, lines 189–191)**:
For $\beta \neq 1$ and $\alpha + \beta \notin \mathbb{Z}$,
the module $V^\phi_{\alpha, \beta, \psi}$ is irreducible over $\mathrm{Vir}_B$ if and only if it is
cyclic on $v_\phi \otimes v_m$ for every $m \in \mathbb{Z}$. -/
theorem isIrreducible_tensorIrreducibleModule_iff
    (φ : Module.Dual ℂ (zeroSubalgebra B)) {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ)
    (hβ1 : β ≠ 1) (hαβ : ∀ n : ℤ, α + β ≠ (n : ℂ)) :
    LieModule.IsIrreducible ℂ (LoopVirasoro B) (TensorIrreducibleModule B φ α β ψ) ↔
      ∀ m : ℤ, LieSubmodule.lieSpan ℂ (LoopVirasoro B)
        {highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m} = ⊤ := by
  constructor
  · intro hirr m
    have := hirr
    refine TauCeti.lieSpan_singleton_eq_top_of_ne_zero
      (highestWeightVec_tmul_loopV_ne_zero hβ1 ?_)
    by_cases hβ0 : β = 0
    · left; subst hβ0
      intro h0
      apply hαβ (-m)
      rw [add_zero, Int.cast_neg]
      exact eq_neg_of_add_eq_zero_left h0
    · exact Or.inr hβ0
  · intro hcyc
    refine ⟨fun W ↦ ?_⟩
    by_cases hbot : W = ⊥
    · exact Or.inl hbot
    · right
      have hex_w : ∃ w₀ ∈ W, w₀ ≠ 0 := by
        by_contra hall0; push Not at hall0; apply hbot; ext w
        exact ⟨fun hw ↦ (Submodule.mem_bot ℂ).mpr (hall0 w hw),
          fun hw ↦ ((Submodule.mem_bot ℂ).mp hw) ▸ W.zero_mem⟩
      obtain ⟨w₀, hw₀W, hw₀_ne⟩ := hex_w
      have hw₀_sum : w₀ ∈ ⨆ m : ℤ,
          weightSpace B (TensorIrreducibleModule B φ α β ψ) (phiD0 φ + α + m) := by
        rw [iSup_weightSpace_tensorIrreducibleModule]; trivial
      obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp hw₀_sum
      obtain ⟨g, hgw₀⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).mp hs
      have hex_m : ∃ m ∈ s, (g m : TensorIrreducibleModule B φ α β ψ) ≠ 0 := by
        by_contra hall0; push Not at hall0; apply hw₀_ne; rw [← hgw₀]
        exact Finset.sum_eq_zero hall0
      obtain ⟨m, hm_mem, hgm_ne⟩ := hex_m
      classical
      let f : ℂ → TensorIrreducibleModule B φ α β ψ := fun μ ↦
        ∑ r ∈ s, if phiD0 φ + α + (r : ℂ) = μ then (g r : TensorIrreducibleModule B φ α β ψ) else 0
      have hf_at : ∀ r ∈ s, f (phiD0 φ + α + (r : ℂ)) =
          (g r : TensorIrreducibleModule B φ α β ψ) := fun r hr ↦ by
        dsimp only [f]
        refine (Finset.sum_eq_single r (fun r' _ hr' ↦ ?_) (fun hni ↦ absurd hr hni)).trans
          (by simp)
        have hne : phiD0 φ + α + (r' : ℂ) ≠ phiD0 φ + α + (r : ℂ) :=
          fun heq ↦ hr' (Int.cast_injective (add_left_cancel heq))
        simp [hne]
      have hf_wt : ∀ μ ∈ s.image (fun r : ℤ ↦ phiD0 φ + α + (r : ℂ)),
          f μ ∈ weightSpace B (TensorIrreducibleModule B φ α β ψ) μ := by
        intro μ hμ; obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hμ; rw [hf_at r hr]; exact (g r).2
      have hf_sum : ∑ μ ∈ s.image (fun r : ℤ ↦ phiD0 φ + α + (r : ℂ)), f μ = w₀ := by
        rw [Finset.sum_image (fun _ _ _ _ h ↦ Int.cast_injective (add_left_cancel h)), ← hgw₀]
        exact Finset.sum_congr rfl fun r hr ↦ hf_at r hr
      have hwW : (g m : TensorIrreducibleModule B φ α β ψ) ∈ W := by
        have hcomp := mem_weightSpace_component_of_mem_lieSubmodule W hf_wt (hf_sum.symm ▸ hw₀W)
          (phiD0 φ + α + (m : ℂ)) (Finset.mem_image.mpr ⟨m, hm_mem, rfl⟩)
        rwa [hf_at m hm_mem] at hcomp
      obtain ⟨n, x, hx, hsum⟩ := exists_sum_tmul_loopV_of_mem_weightSpace m (g m).2
      rw [hsum] at hwW hgm_ne
      obtain ⟨k, hkW⟩ := exists_highestWeightVec_tmul_mem_of_ne_zero hβ1 hαβ W n m x
        (fun i _ ↦ hx i) hwW hgm_ne
      rw [eq_top_iff, ← hcyc k, LieSubmodule.lieSpan_le]
      rintro _ rfl; exact hkW

end Theorem31

/-! ### 5. Corollary 3.1 and Remark 3.1 -/

section CorollaryAndRemark31

private lemma lie_d_neg_one_highestWeightVec_eq_zero
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {b : B}
    (hφ : ∀ a : B, φ ⟨d 0 (a * b), d_zero_mem_zeroSubalgebra _⟩ = 0) :
    ⁅d (-1) b, highestWeightVec φ⁆ = 0 := by
  refine eq_zero_of_mem_weightSpace_of_pos_eq_zero φ (i := 1) one_ne_zero ?_ ?_
  · have hwt := lie_d_mem_weightSpace (n := -1) (b := b) (highestWeightVec_mem_weightSpace φ)
    have heq : phiD0 φ + ((-1 : ℤ) : ℂ) = phiD0 φ - ((1 : ℕ) : ℂ) := by push_cast; ring
    rwa [heq] at hwt
  · intro a
    refine ⟨?_, ?_⟩
    · rw [leibniz_lie, lie_pos_highestWeightVec φ (d_mem_posSubalgebra (by omega) a),
        lie_zero, add_zero, lie_d]
      simp only [add_neg_cancel, ↓reduceIte, Virasoro.centralCoeff_one, map_zero, zero_smul,
        add_zero]
      rw [show ((-1 : ℤ) - 1) = (-2 : ℤ) by omega, zsmul_lie, lie_d_zero_highestWeightVec, hφ a,
        zero_smul, smul_zero]
    · rw [leibniz_lie, lie_pos_highestWeightVec φ (d_mem_posSubalgebra (by omega) a),
        lie_zero, add_zero, lie_d_of_add_ne_zero (by omega)]
      rw [show ((-1 : ℤ) - 2) = (-3 : ℤ) by omega, show (2 : ℤ) + (-1 : ℤ) = 1 by omega,
        zsmul_lie, lie_pos_highestWeightVec φ (d_mem_posSubalgebra (by omega) (a * b)), smul_zero]

/-- **Corollary 3.1 (`arXiv:2112.13525`, lines 226–228)**:
For $\beta \neq 1$, $\alpha + \beta \notin \mathbb{Z}$, and $\alpha - \beta \notin \mathbb{Z}$, if
there exists $b \in B$ with $\psi(b) \neq 0$ and $\phi|_{d_0 \otimes \langle b \rangle} = 0$, then
$V^\phi_{\alpha, \beta, \psi}$ is irreducible. -/
theorem isIrreducible_tensorIrreducibleModule_of_eval_ne_zero
    (φ : Module.Dual ℂ (zeroSubalgebra B)) {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ)
    (hβ1 : β ≠ 1)
    (hαβ : ∀ n : ℤ, α + β ≠ (n : ℂ))
    (hαβ' : ∀ n : ℤ, α - β ≠ (n : ℂ))
    (hb : ∃ b : B, ψ b ≠ 0 ∧ ∀ a : B, φ ⟨d 0 (a * b), d_zero_mem_zeroSubalgebra _⟩ = 0) :
    LieModule.IsIrreducible ℂ (LoopVirasoro B) (TensorIrreducibleModule B φ α β ψ) := by
  rw [isIrreducible_tensorIrreducibleModule_iff φ ψ hβ1 hαβ]
  obtain ⟨b, hψb, hφb⟩ := hb
  have hd_neg1 : ⁅d (-1) b, highestWeightVec φ⁆ = 0 :=
    lie_d_neg_one_highestWeightVec_eq_zero hφb
  let spanVec : ℤ → LieSubmodule ℂ (LoopVirasoro B) (TensorIrreducibleModule B φ α β ψ) :=
    fun n ↦ LieSubmodule.lieSpan ℂ (LoopVirasoro B) {highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ n}
  have hstep_up : ∀ n : ℤ, spanVec (n + 1) ≤ spanVec n := by
    intro n; rw [LieSubmodule.lieSpan_le]; rintro _ rfl
    have hact : ⁅d 1 b, highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ n⁆ =
        (ψ b * (α + β + (n : ℂ))) • (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ (n + 1)) := by
      rw [lie_tmul_of_lie_left_eq_zero
          (lie_pos_highestWeightVec φ (d_mem_posSubalgebra (by omega) b)),
        lie_d_loopV_of_ne_one ψ hβ1 1 n b, TensorProduct.tmul_smul]
      congr 2; push_cast; ring
    have hsc_ne : ψ b * (α + β + (n : ℂ)) ≠ 0 := mul_ne_zero hψb fun h0 ↦ by
      apply hαβ (-n); rw [Int.cast_neg]; exact eq_neg_of_add_eq_zero_left h0
    have hmem := (spanVec n).lie_mem (x := d 1 b) (LieSubmodule.subset_lieSpan
      (s := {(highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ n)}) rfl)
    rw [hact] at hmem
    have hmem' := (spanVec n).smul_mem (ψ b * (α + β + (n : ℂ)))⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hsc_ne, one_smul] at hmem'
  have hstep_down : ∀ n : ℤ, spanVec n ≤ spanVec (n + 1) := by
    intro n; rw [LieSubmodule.lieSpan_le]; rintro _ rfl
    have hact : ⁅d (-1) b, highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ (n + 1)⁆ =
        (ψ b * (α - β + ((n + 1 : ℤ) : ℂ))) • (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ n) := by
      rw [lie_tmul_of_lie_left_eq_zero hd_neg1,
        lie_d_loopV_of_ne_one ψ hβ1 (-1) (n + 1) b, TensorProduct.tmul_smul,
        show n + 1 + (-1 : ℤ) = n by omega]
      congr 2; push_cast; ring
    have hsc_ne : ψ b * (α - β + ((n + 1 : ℤ) : ℂ)) ≠ 0 := mul_ne_zero hψb fun h0 ↦ by
      apply hαβ' (-(n + 1)); rw [Int.cast_neg]; exact eq_neg_of_add_eq_zero_left h0
    have hmem := (spanVec (n + 1)).lie_mem (x := d (-1) b) (LieSubmodule.subset_lieSpan
      (s := {(highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ (n + 1))}) rfl)
    rw [hact] at hmem
    have hmem' := (spanVec (n + 1)).smul_mem (ψ b * (α - β + ((n + 1 : ℤ) : ℂ)))⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hsc_ne, one_smul] at hmem'
  have hspan_eq : ∀ m n : ℤ, spanVec n = spanVec m := by
    have hle_add : ∀ (m : ℤ) (k : ℕ), spanVec (m + (k : ℤ)) ≤ spanVec m := by
      intro m k; induction k with
      | zero => simp
      | succ k ih =>
        have hidx : m + ((k + 1 : ℕ) : ℤ) = (m + (k : ℤ)) + 1 := by push_cast; ring
        rw [hidx]; exact (hstep_up (m + (k : ℤ))).trans ih
    have hle_sub : ∀ (m : ℤ) (k : ℕ), spanVec (m - (k : ℤ)) ≤ spanVec m := by
      intro m k; induction k with
      | zero => simp
      | succ k ih =>
        have hidx : (m - ((k + 1 : ℕ) : ℤ)) + 1 = m - (k : ℤ) := by push_cast; ring
        exact (hstep_down (m - ((k + 1 : ℕ) : ℤ))).trans (hidx ▸ ih)
    intro m n; refine le_antisymm ?_ ?_
    · by_cases hmn : m ≤ n
      · exact (show m + ((n - m).toNat : ℤ) = n by omega) ▸ hle_add m (n - m).toNat
      · exact (show m - ((m - n).toNat : ℤ) = n by omega) ▸ hle_sub m (m - n).toNat
    · by_cases hnm : n ≤ m
      · exact (show n + ((m - n).toNat : ℤ) = m by omega) ▸ hle_add n (m - n).toNat
      · exact (show n - ((n - m).toNat : ℤ) = m by omega) ▸ hle_sub n (n - m).toNat
  intro m; refine eq_top_iff.mpr ?_
  rw [← lieSpan_highestWeightVec_tmul_loopV_all_eq_top φ α β ψ, LieSubmodule.lieSpan_le]
  rintro _ ⟨n, rfl⟩
  change highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ n ∈ spanVec m
  rw [← hspan_eq m n]; exact LieSubmodule.subset_lieSpan rfl

/-- **Remark 3.1 (`arXiv:2112.13525`, lines 239–241)**:
If `B` is not a local ring, then for any `ℂ`-algebra homomorphism `ψ : B →ₐ[ℂ] ℂ`, there exists a
non-unit `b : B` with `ψ b ≠ 0` and `Ideal.span {b} ≠ ⊤`. -/
theorem exists_nonunit_ker_eval_of_not_isLocalRing
    (ψ : B →ₐ[ℂ] ℂ) (hB : ¬ IsLocalRing B) :
    ∃ b : B, ¬ IsUnit b ∧ ψ b ≠ 0 ∧ Ideal.span {b} ≠ ⊤ := by
  have hnt : Nontrivial B := ⟨⟨1, 0, fun h10 ↦ by
    have h := congrArg ψ h10; rw [map_one, map_zero] at h; exact one_ne_zero h⟩⟩
  have hex : ∃ a : B, ¬ IsUnit a ∧ ¬ IsUnit (1 - a) := by
    by_contra hall; push Not at hall
    exact hB (IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a ↦
      or_iff_not_imp_left.mpr (hall a))
  obtain ⟨a, ha_nu, h1a_nu⟩ := hex
  by_cases hψa : ψ a = 0
  · refine ⟨1 - a, h1a_nu, ?_, Ideal.span_singleton_eq_top.not.mpr h1a_nu⟩
    rw [map_sub, map_one, hψa, sub_zero]; exact one_ne_zero
  · exact ⟨a, ha_nu, hψa, Ideal.span_singleton_eq_top.not.mpr ha_nu⟩

end CorollaryAndRemark31

end Section3

end Papers.arxiv_2112_13525
