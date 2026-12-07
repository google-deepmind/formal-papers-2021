module

public import Papers.arxiv_2112_13525.TensorIntermediate

/-!
# Generation and Endomorphism Ring of $V^\phi_{\alpha, \beta, \psi}$

Formalizes Lemma 3.1 and Proposition 3.1 of Priyanshu Chakraborty
and Punita Batra, *"A class of irreducible modules for loop-Virasoro algebras"*
(`arXiv:2112.13525`, Section 3, lines 153–188):

* **Lemma 3.1** (`lieSpan_highestWeightVec_tmul_loopV_eq_top`,
  `lieSpan_highestWeightVec_tmul_loopV_all_eq_top`,
  `lieSpan_highestWeightVec_tmul_loopV_zero_zero_eq_top`): generation of
  $V^\phi_{\alpha, \beta, \psi} = V(\phi) \otimes V'_{\alpha, \beta, \psi}$ over
  $\mathrm{Vir}_B$ by $\{v_\phi \otimes v_m : m \in \mathbb{Z}\}$ when
  $(\alpha, \beta) \neq (0, 0)$ and by $\{v_\phi \otimes v_m : m \in \mathbb{Z} \setminus \{0\}\}$
  when $(\alpha, \beta) = (0, 0)$.
* **Proposition 3.1** (`endTensorIrreducibleModuleEquiv`,
  `endTensorIrreducibleModuleAlgEquiv`,
  `indecomposable_tensorIrreducibleModule`): $\mathbb{C}$-algebra/module equivalence
  $\mathrm{End}_{\mathrm{Vir}_B}(V^\phi_{\alpha, \beta, \psi}) \simeq \mathbb{C}$ (under
  $0 \le \mathrm{Re}\alpha < 1$, $\beta \neq 1$) and indecomposability of
  $V^\phi_{\alpha, \beta, \psi}$.

## Main declarations

* `Papers.arxiv_2112_13525.lieSpan_highestWeightVec_tmul_loopV_all_eq_top`,
  `Papers.arxiv_2112_13525.lieSpan_highestWeightVec_tmul_loopV_zero_zero_eq_top`,
  `Papers.arxiv_2112_13525.lieSpan_highestWeightVec_tmul_loopV_eq_top`: Lemma 3.1.
* `Papers.arxiv_2112_13525.endTensorIrreducibleModuleEquiv`,
  `Papers.arxiv_2112_13525.end_tensorIrreducibleModule_equiv_symm_apply`,
  `Papers.arxiv_2112_13525.eq_end_tensorIrreducibleModule_equiv_smul_id`,
  `Papers.arxiv_2112_13525.end_tensorIrreducibleModule_equiv_id`,
  `Papers.arxiv_2112_13525.endTensorIrreducibleModuleEquiv_comp`,
  `Papers.arxiv_2112_13525.endTensorIrreducibleModuleAlgEquiv`,
  `Papers.arxiv_2112_13525.indecomposable_tensorIrreducibleModule`: Proposition 3.1.

## Source correspondence

In `main.tex` (`arXiv:2112.13525`, Section 3):
* Lemma 3.1 (lines 154–159): `lieSpan_highestWeightVec_tmul_loopV_eq_top`,
  `lieSpan_highestWeightVec_tmul_loopV_all_eq_top`,
  `lieSpan_highestWeightVec_tmul_loopV_zero_zero_eq_top`.
* Proposition 3.1 (lines 160–188): `endTensorIrreducibleModuleEquiv`,
  `endTensorIrreducibleModuleAlgEquiv`,
  `indecomposable_tensorIrreducibleModule`.

## Formalization Notes

See `README.md#formalization-notes` (Proposition 3.1, Eq. `(3.2)`, lines 171–175):
when $(\alpha, \beta) = (0, 0)$, $m = -1$, and $i = 1$, the tensor summand
$x_{-1} \otimes v_0$ already vanishes in $V^\phi_{0, 0, \psi}$ since $v_0 = 0$ in $V'_{0, 0}$, so
Eq. `(3.2)` is restricted to indices $1 \le i \le k$ with $v_{m+i} \neq 0$, leaving
Proposition 3.1 valid as stated.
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

private lemma not_add_int_eq_zero_of_re {α : ℂ} (hα0 : 0 ≤ α.re) (hα1 : α.re < 1)
    {k : ℤ} (hk : k ≠ 0) : α + (k : ℂ) ≠ 0 := by
  intro h
  have hre : (α + (k : ℂ)).re = (0 : ℂ).re := congrArg Complex.re h
  simp only [Complex.add_re, Complex.intCast_re, Complex.zero_re] at hre
  rcases lt_or_gt_of_ne hk with hneg | hpos
  · have hle : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    linarith
  · have hge : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    linarith

private lemma alpha_add_int_ne_zero {α : ℂ} (hα0 : 0 ≤ α.re) (hα1 : α.re < 1)
    {k : ℤ} (h : α ≠ 0 ∨ k ≠ 0) : α + (k : ℂ) ≠ 0 := by
  rcases h with hα | hk
  · intro heq
    have hk0 : k = 0 := by
      by_contra hkne
      exact not_add_int_eq_zero_of_re hα0 hα1 hkne heq
    subst hk0
    rw [Int.cast_zero, add_zero] at heq
    exact hα heq
  · exact not_add_int_eq_zero_of_re hα0 hα1 hk

private lemma loopV_ne_zero_of_strip {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ)
    (hα0 : 0 ≤ α.re) (hα1 : α.re < 1) (hβ1 : β ≠ 1) {k : ℤ}
    (h : (α ≠ 0 ∨ β ≠ 0) ∨ k ≠ 0) : loopV B α β ψ k ≠ 0 := by
  refine loopV_ne_zero_of_ne_one ψ hβ1 ?_
  rcases h with (hα | hβ) | hk
  · exact Or.inl (alpha_add_int_ne_zero hα0 hα1 (Or.inl hα))
  · exact Or.inr hβ
  · exact Or.inl (alpha_add_int_ne_zero hα0 hα1 (Or.inr hk))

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
    (hα0 : 0 ≤ α.re) (hα1 : α.re < 1) (hβ1 : β ≠ 1) {m : ℤ}
    (h : (α ≠ 0 ∨ β ≠ 0) ∨ m ≠ 0) :
    highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m ≠ 0 :=
  tmul_loopV_ne_zero (highestWeightVec_ne_zero φ) (loopV_ne_zero_of_strip ψ hα0 hα1 hβ1 h)

private lemma nontrivial_tensorIrreducibleModule
    (φ : Module.Dual ℂ (zeroSubalgebra B)) {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ)
    (hα0 : 0 ≤ α.re) (hα1 : α.re < 1) (hβ1 : β ≠ 1) :
    Nontrivial (TensorIrreducibleModule B φ α β ψ) :=
  ⟨⟨highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ 1, 0,
    highestWeightVec_tmul_loopV_ne_zero hα0 hα1 hβ1 (Or.inr one_ne_zero)⟩⟩

private lemma lie_d₁_tmul_loopV_of_gt_level {φ : Module.Dual ℂ (zeroSubalgebra B)}
    {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ} (hβ1 : β ≠ 1) {i : ℕ} {n : ℤ} (hn : (i : ℤ) < n)
    {x : IrreducibleHighestWeight φ}
    (hx : x ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i)) (k : ℤ) :
    ⁅d₁ B n, x ⊗ₜ[ℂ] loopV B α β ψ k⁆ =
      (α + k + n * β) • (x ⊗ₜ[ℂ] loopV B α β ψ (k + n)) := by
  rw [d₁_def, TensorProduct.LieModule.lie_tmul_right,
    lie_d_eq_zero_of_gt_level φ hn 1 hx, TensorProduct.zero_tmul, zero_add,
    lie_d_loopV_of_ne_one ψ hβ1 n k 1, map_one, one_mul, TensorProduct.tmul_smul]

private lemma tmul_loopV_mem_of_forall_int {φ : Module.Dual ℂ (zeroSubalgebra B)}
    {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    (L : LieSubmodule ℂ (LoopVirasoro B) (TensorIrreducibleModule B φ α β ψ))
    {x : IrreducibleHighestWeight φ} (hx : ∀ m : ℤ, x ⊗ₜ[ℂ] loopV B α β ψ m ∈ L)
    (y : LoopIrreducibleIntermediate B α β ψ) : x ⊗ₜ[ℂ] y ∈ L := by
  classical
  rw [← (loopBasis α β ψ).linearCombination_repr y, Finsupp.linearCombination_apply,
    Finsupp.sum, TensorProduct.tmul_sum]
  refine L.sum_mem fun j _ ↦ ?_
  rw [TensorProduct.tmul_smul, loopBasis_apply]
  exact L.smul_mem _ (hx j.1)

end Helpers

/-! ### 2. Lemma 3.1: Generation of $V^\phi_{\alpha, \beta, \psi}$ -/

section Lemma31

/-- **Lemma 3.1 (full basis form, `arXiv:2112.13525`, lines 154–156)**:
`TensorIrreducibleModule B φ α β ψ` is generated as a `LoopVirasoro B`-module by
`{highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m | m : ℤ}`. -/
theorem lieSpan_highestWeightVec_tmul_loopV_all_eq_top
    (φ : Module.Dual ℂ (zeroSubalgebra B)) (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    LieSubmodule.lieSpan ℂ (LoopVirasoro B)
      {highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m | m : ℤ} = ⊤ := by
  set L := LieSubmodule.lieSpan ℂ (LoopVirasoro B)
    {highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m | m : ℤ}
  have hrep : ∀ (u : UniversalEnvelopingAlgebra ℂ (negSubalgebra B))
      (z : IrreducibleHighestWeight φ),
      (∀ m : ℤ, z ⊗ₜ[ℂ] loopV B α β ψ m ∈ L) → ∀ m : ℤ,
        (TauCeti.UniversalEnvelopingAlgebra.representation ℂ (LoopVirasoro B)
          (IrreducibleHighestWeight φ)
          (TauCeti.UniversalEnvelopingAlgebra.map ℂ (negSubalgebra B).incl u) z) ⊗ₜ[ℂ]
          loopV B α β ψ m ∈ L := by
    intro u
    induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
    | ι x' =>
      intro z hz m
      rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,
        TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply]
      change ⁅(x' : LoopVirasoro B), z⁆ ⊗ₜ[ℂ] loopV B α β ψ m ∈ L
      have hsub : ⁅(x' : LoopVirasoro B), z⁆ ⊗ₜ[ℂ] loopV B α β ψ m =
          ⁅(x' : LoopVirasoro B), z ⊗ₜ[ℂ] loopV B α β ψ m⁆ -
            z ⊗ₜ[ℂ] ⁅(x' : LoopVirasoro B), loopV B α β ψ m⁆ := by
        rw [TensorProduct.LieModule.lie_tmul_right, add_sub_cancel_right]
      rw [hsub]
      exact L.sub_mem (L.lie_mem (hz m)) (tmul_loopV_mem_of_forall_int L hz _)
    | algebraMap r =>
      intro z hz m
      rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
        ← TensorProduct.smul_tmul']
      exact L.smul_mem r (hz m)
    | add a b ha hb =>
      intro z hz m
      rw [map_add, map_add, LinearMap.add_apply, TensorProduct.add_tmul]
      exact L.add_mem (ha z hz m) (hb z hz m)
    | mul a b ha hb =>
      intro z hz m
      rw [map_mul, map_mul, mul_apply_eq_comp]
      exact ha _ (hb z hz) m
  have hall : ∀ (x : IrreducibleHighestWeight φ) (m : ℤ), x ⊗ₜ[ℂ] loopV B α β ψ m ∈ L := by
    intro x m
    obtain ⟨u, rfl⟩ := exists_u_neg_smul_highestWeightVec φ x
    exact hrep u (highestWeightVec φ) (fun k ↦ LieSubmodule.subset_lieSpan ⟨k, rfl⟩) m
  rw [eq_top_iff]
  intro t _
  exact TensorProduct.inductionOn t
    (fun x y ↦ tmul_loopV_mem_of_forall_int L (hall x) y) (fun _ _ ha hb ↦ L.add_mem ha hb)

/-- **Lemma 3.1 (`(α, β) = (0, 0)` case, `arXiv:2112.13525`, lines 154–156)**:
`TensorIrreducibleModule B φ 0 0 ψ` is generated as a `LoopVirasoro B`-module by
`{highestWeightVec φ ⊗ₜ[ℂ] loopV B 0 0 ψ m | (m : ℤ) (_ : m ≠ 0)}`. -/
theorem lieSpan_highestWeightVec_tmul_loopV_zero_zero_eq_top
    (φ : Module.Dual ℂ (zeroSubalgebra B)) (ψ : B →ₐ[ℂ] ℂ) :
    LieSubmodule.lieSpan ℂ (LoopVirasoro B)
      {highestWeightVec φ ⊗ₜ[ℂ] loopV B 0 0 ψ m | (m : ℤ) (_ : m ≠ 0)} = ⊤ := by
  refine top_le_iff.mp ?_
  rw [← lieSpan_highestWeightVec_tmul_loopV_all_eq_top φ 0 0 ψ, LieSubmodule.lieSpan_le]
  rintro _ ⟨m, rfl⟩
  by_cases hm : m = 0
  · subst hm; simp [loopV_eq_zero_of_zero_zero]
  · exact LieSubmodule.subset_lieSpan ⟨m, hm, rfl⟩

/-- **Lemma 3.1 (`arXiv:2112.13525`, lines 154–156)**:
`TensorIrreducibleModule B φ α β ψ` is generated as a `LoopVirasoro B`-module by
`{highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m | m : ℤ}` when `(α, β) ≠ (0, 0)`, and by
`{highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m | (m : ℤ) (_ : m ≠ 0)}` when `(α, β) = (0, 0)`. -/
theorem lieSpan_highestWeightVec_tmul_loopV_eq_top
    (φ : Module.Dual ℂ (zeroSubalgebra B)) (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) :
    LieSubmodule.lieSpan ℂ (LoopVirasoro B)
      (if α = 0 ∧ β = 0 then
        {highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m | (m : ℤ) (_ : m ≠ 0)}
      else
        {highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m | m : ℤ}) = ⊤ := by
  split_ifs with h0
  · obtain ⟨rfl, rfl⟩ := h0
    exact lieSpan_highestWeightVec_tmul_loopV_zero_zero_eq_top φ ψ
  · exact lieSpan_highestWeightVec_tmul_loopV_all_eq_top φ α β ψ

end Lemma31

/-! ### 3. Proposition 3.1: Endomorphism Ring and Indecomposability -/

section Proposition31

private lemma end_eq_3_1_eventually
    {α β : ℂ} (hα0 : 0 ≤ α.re) (hα1 : α.re < 1) {m : ℤ}
    (hm : (α ≠ 0 ∨ (β ≠ 0 ∧ β ≠ -1)) ∨ m ≠ 0) :
    ∃ N₁ : ℕ, ∀ n : ℕ, N₁ ≤ n →
      (α + m + (n : ℂ) * β) * (α + m + (n : ℂ) + (n : ℂ) * β) ≠ 0 := by
  by_cases hβ0 : β = 0
  · subst hβ0
    have ham : α + (m : ℂ) ≠ 0 := alpha_add_int_ne_zero hα0 hα1 (by
      rcases hm with (hα | hβ) | hm0
      · exact Or.inl hα
      · exact absurd rfl hβ.1
      · exact Or.inr hm0)
    obtain ⟨N₁, hN₁⟩ := eventually_linear_ne_zero (b := (1 : ℂ)) (c := α + m) (Or.inl one_ne_zero)
    refine ⟨N₁, fun n hn ↦ ?_⟩
    simp only [mul_zero, add_zero]
    have h := hN₁ n hn; rw [one_mul, add_comm] at h
    exact mul_ne_zero ham h
  · obtain ⟨Na, hNa⟩ := eventually_linear_ne_zero (b := β) (c := α + m) (Or.inl hβ0)
    obtain ⟨Nb, hNb⟩ := eventually_linear_ne_zero (b := 1 + β) (c := α + m)
      (by
        by_cases hβneg : β = -1
        · right
          apply alpha_add_int_ne_zero hα0 hα1
          rcases hm with (hα | hβ) | hm0
          · exact Or.inl hα
          · exact absurd hβneg hβ.2
          · exact Or.inr hm0
        · left
          intro heq
          exact hβneg (eq_neg_of_add_eq_zero_right heq))
    refine ⟨max Na Nb, fun n hn ↦ mul_ne_zero ?_ ?_⟩
    · have h := hNa n (le_of_max_le_left hn); rwa [mul_comm β (n : ℂ), add_comm] at h
    · have h := hNb n (le_of_max_le_right hn)
      have heq : α + (m : ℂ) + (n : ℂ) + (n : ℂ) * β = (1 + β) * (n : ℂ) + (α + (m : ℂ)) := by
        ring
      rwa [heq]

private lemma end_eq_3_2_eventually
    {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ) (hα0 : 0 ≤ α.re) (hα1 : α.re < 1) {m : ℤ}
    (hm : (α ≠ 0 ∨ (β ≠ 0 ∧ β ≠ -1)) ∨ m ≠ 0) {i : ℕ} (hi1 : 1 ≤ i)
    (hvi : loopV B α β ψ (m + i) ≠ 0) :
    ∃ N₂ : ℕ, ∀ n : ℕ, N₂ ≤ n →
      (α + (i : ℂ) + m + 2 * (n : ℂ) * β) * (α + m + (n : ℂ) * β) *
          (α + (n : ℂ) + m + (n : ℂ) * β) -
        (α + m + 2 * (n : ℂ) * β) * (α + (i : ℂ) + m + (n : ℂ) * β) *
          (α + (i : ℂ) + (n : ℂ) + m + (n : ℂ) * β) ≠ 0 := by
  have hi_ne : (i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set u : ℂ := α + (m : ℂ)
  have hcoeff : -((i : ℂ) * (β * (1 + 3 * β))) ≠ 0 ∨
      -((i : ℂ) * (2 * β * (2 * u + (i : ℂ)))) ≠ 0 ∨
      -((i : ℂ) * (u * (u + (i : ℂ)))) ≠ 0 := by
    by_cases hβ0 : β = 0
    · right; right
      have hu0 : u ≠ 0 := alpha_add_int_ne_zero hα0 hα1 (by
        rcases hm with (hα | hβ) | hm0
        · exact Or.inl hα
        · exact absurd hβ0 hβ.1
        · exact Or.inr hm0)
      have hui0 : u + (i : ℂ) ≠ 0 := by
        intro heq
        apply (loopV_ne_zero_iff α β ψ (m + i)).mp hvi
        refine ⟨?_, Or.inl hβ0⟩
        push_cast; simpa [u, add_assoc] using heq
      simp [hi_ne, hu0, hui0]
    · by_cases hβ3 : 1 + 3 * β = 0
      · by_cases h2u : 2 * u + (i : ℂ) = 0
        · right; right
          have hu_eq : u = -((i : ℂ) / 2) := eq_neg_of_add_eq_zero_left (by
            calc u + (i : ℂ) / 2 = (2 * u + (i : ℂ)) / 2 := by ring
            _ = 0 := by rw [h2u, zero_div])
          have hprod : -((i : ℂ) * (u * (u + (i : ℂ)))) =
              (i : ℂ) * (((i : ℂ) / 2) * ((i : ℂ) / 2)) := by rw [hu_eq]; ring
          rw [hprod]; simp [hi_ne]
        · right; left; simp [hi_ne, hβ0, h2u]
      · left; simp [hi_ne, hβ0, hβ3]
  obtain ⟨N₂, hN₂⟩ := eventually_quad_ne_zero hcoeff
  refine ⟨N₂, fun n hn ↦ ?_⟩
  have hpoly :
      (α + (i : ℂ) + m + 2 * (n : ℂ) * β) * (α + m + (n : ℂ) * β) *
          (α + (n : ℂ) + m + (n : ℂ) * β) -
        (α + m + 2 * (n : ℂ) * β) * (α + (i : ℂ) + m + (n : ℂ) * β) *
          (α + (i : ℂ) + (n : ℂ) + m + (n : ℂ) * β) =
      -((i : ℂ) * (β * (1 + 3 * β))) * (n : ℂ) ^ 2 +
        -((i : ℂ) * (2 * β * (2 * u + (i : ℂ)))) * (n : ℂ) +
        -((i : ℂ) * (u * (u + (i : ℂ)))) := by simp only [u]; ring
  rw [hpoly]; exact hN₂ n hn

private lemma end_apply_highestWeightVec_tmul_eq_smul
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    (hα0 : 0 ≤ α.re) (hα1 : α.re < 1) (hβ1 : β ≠ 1)
    (T : TensorIrreducibleModule B φ α β ψ →ₗ⁅ℂ,LoopVirasoro B⁆
      TensorIrreducibleModule B φ α β ψ)
    {m : ℤ} (hm : (α ≠ 0 ∨ (β ≠ 0 ∧ β ≠ -1)) ∨ m ≠ 0) :
    ∃ c : ℂ, T (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m) =
      c • (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m) := by
  classical
  have h0_wt : highestWeightVec φ ∈
      weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - (0 : ℕ)) := by
    rw [Nat.cast_zero, sub_zero]; exact highestWeightVec_mem_weightSpace φ
  have hwt0 : highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m ∈
      weightSpace B (TensorIrreducibleModule B φ α β ψ) (phiD0 φ + α + m) := by
    have h := tmul_loopV_mem_weightSpace (α := α) (β := β) (ψ := ψ) (k := m) h0_wt
    rwa [Nat.cast_zero, sub_zero] at h
  obtain ⟨k, x, hx, hsum⟩ :=
    exists_sum_tmul_loopV_of_mem_weightSpace m (lieModuleHom_map_mem_weightSpace T hwt0)
  obtain ⟨N₁, hN₁⟩ := end_eq_3_1_eventually hα0 hα1 hm
  have hex_N₂_sub : ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 k →
      ∃ N₂ : ℕ, ∀ i ∈ S, loopV B α β ψ (m + i) ≠ 0 →
        ∀ n : ℕ, N₂ ≤ n →
          (α + (i : ℂ) + m + 2 * (n : ℂ) * β) * (α + m + (n : ℂ) * β) *
              (α + (n : ℂ) + m + (n : ℂ) * β) -
            (α + m + 2 * (n : ℂ) * β) * (α + (i : ℂ) + m + (n : ℂ) * β) *
              (α + (i : ℂ) + (n : ℂ) + m + (n : ℂ) * β) ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro _; exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
    | @insert a s _ ih =>
      intro hsub
      obtain ⟨Ns, hNs⟩ := ih (Finset.Subset.trans (Finset.subset_insert a s) hsub)
      by_cases hva : loopV B α β ψ (m + a) = 0
      · refine ⟨Ns, fun i hi hvi n hn ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact absurd hva hvi
        · exact hNs i his hvi n hn
      · have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hsub (Finset.mem_insert_self a s))).1
        obtain ⟨Na, hNa⟩ := end_eq_3_2_eventually ψ hα0 hα1 hm ha1 hva
        refine ⟨max Na Ns, fun i hi hvi n hn ↦ ?_⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hNa n (le_of_max_le_left hn)
        · exact hNs i his hvi n (le_of_max_le_right hn)
  obtain ⟨N₂, hN₂⟩ := hex_N₂_sub (Finset.Icc 1 k) (Finset.Subset.refl _)
  set n : ℕ := max (max (k + 1) (m.natAbs + 1)) (max N₁ N₂)
  have hkn : k < n := lt_of_lt_of_le (Nat.lt_succ_self k)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  have hmn : m.natAbs < n := lt_of_lt_of_le (Nat.lt_succ_self _)
    (le_trans (le_max_right _ _) (le_max_left _ _))
  have hA : (α + m + (n : ℂ) * β) * (α + m + (n : ℂ) + (n : ℂ) * β) ≠ 0 :=
    hN₁ n (le_trans (le_max_left _ _) (le_max_right _ _))
  set A : ℂ := (α + m + (n : ℂ) * β) * (α + m + (n : ℂ) + (n : ℂ) * β)
  set γ : ℂ := (α + m + 2 * (n : ℂ) * β) / A
  let W : TensorIrreducibleModule B φ α β ψ → TensorIrreducibleModule B φ α β ψ :=
    fun v ↦ ⁅d₁ B (2 * (n : ℤ)), v⁆ - γ • ⁅d₁ B (n : ℤ), ⁅d₁ B (n : ℤ), v⁆⁆
  have hTW : ∀ v, T (W v) = W (T v) := fun v ↦ by simp only [W, map_sub, map_smul, T.map_lie]
  have hW_term : ∀ {i : ℕ} {z : IrreducibleHighestWeight φ},
      i ≤ k → z ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - i) →
      W (z ⊗ₜ[ℂ] loopV B α β ψ (m + i)) =
        ((α + (m : ℂ) + (i : ℂ) + 2 * (n : ℂ) * β) -
          γ * ((α + (m : ℂ) + (i : ℂ) + (n : ℂ) * β) *
            (α + (m : ℂ) + (i : ℂ) + (n : ℂ) + (n : ℂ) * β))) •
          (z ⊗ₜ[ℂ] loopV B α β ψ (m + 2 * (n : ℤ) + i)) := by
    intro i z hik hz
    have hin1 : (i : ℤ) < (n : ℤ) := by exact_mod_cast lt_of_le_of_lt hik hkn
    have hidx : (m + (i : ℤ)) + 2 * (n : ℤ) = m + 2 * (n : ℤ) + (i : ℤ) := by ring
    simp only [W]
    rw [lie_d₁_tmul_loopV_of_gt_level hβ1 (by omega) hz (m + i),
      lie_d₁_tmul_loopV_of_gt_level hβ1 hin1 hz (m + i), lie_smul,
      lie_d₁_tmul_loopV_of_gt_level hβ1 hin1 hz (m + i + n),
      add_assoc (m + (i : ℤ)) (n : ℤ) (n : ℤ), ← two_mul, hidx, smul_smul, smul_smul, ← sub_smul]
    congr 1; push_cast; ring
  have hW_zero : W (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m) = 0 := by
    have h0' := hW_term (Nat.zero_le k) h0_wt
    simp only [Nat.cast_zero, add_zero] at h0'
    have hc0 : (α + (m : ℂ) + 2 * (n : ℂ) * β) -
        γ * ((α + (m : ℂ) + (n : ℂ) * β) * (α + (m : ℂ) + (n : ℂ) + (n : ℂ) * β)) = 0 := by
      change (α + (m : ℂ) + 2 * (n : ℂ) * β) - ((α + (m : ℂ) + 2 * (n : ℂ) * β) / A) * A = 0
      rw [div_mul_cancel₀ _ hA, sub_self]
    rw [h0', hc0, zero_smul]
  have hW_sum : (∑ i ∈ Finset.range (k + 1),
      (((α + (m : ℂ) + (i : ℂ) + 2 * (n : ℂ) * β) -
        γ * ((α + (m : ℂ) + (i : ℂ) + (n : ℂ) * β) *
          (α + (m : ℂ) + (i : ℂ) + (n : ℂ) + (n : ℂ) * β))) • x i) ⊗ₜ[ℂ]
        loopV B α β ψ (m + 2 * (n : ℤ) + i)) = 0 := by
    have h1 : W (T (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m)) = 0 := by
      rw [← hTW, hW_zero, map_zero]
    rw [hsum] at h1
    have hW_lin : W (∑ i ∈ Finset.range (k + 1), x i ⊗ₜ[ℂ] loopV B α β ψ (m + i)) =
        ∑ i ∈ Finset.range (k + 1), W (x i ⊗ₜ[ℂ] loopV B α β ψ (m + i)) := by
      simp only [W, _root_.lie_sum, Finset.smul_sum, Finset.sum_sub_distrib]
    rw [hW_lin] at h1; rw [← h1]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [hW_term (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) (hx i), TensorProduct.smul_tmul']
  have hcoeff_all := (sum_tmul_loopV_eq_zero_iff k (m + 2 * (n : ℤ)) _).mp hW_sum
  have hterm_zero : ∀ i ∈ Finset.range (k + 1), i ≠ 0 →
      x i ⊗ₜ[ℂ] loopV B α β ψ (m + i) = 0 := by
    intro i hi hi0
    by_cases hvi : loopV B α β ψ (m + i) = 0
    · rw [hvi, TensorProduct.tmul_zero]
    · have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hP := hN₂ i (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hi0, hik⟩) hvi n
        (le_trans (le_max_right _ _) (le_max_right _ _))
      have hnz_shift : ¬(α + ((m + 2 * (n : ℤ) + (i : ℤ) : ℤ) : ℂ) = 0 ∧ (β = 0 ∨ β = 1)) :=
        fun ⟨h0', _⟩ ↦ not_add_int_eq_zero_of_re hα0 hα1 (by omega) h0'
      have hscal_ne : (α + (m : ℂ) + (i : ℂ) + 2 * (n : ℂ) * β) -
          γ * ((α + (m : ℂ) + (i : ℂ) + (n : ℂ) * β) *
            (α + (m : ℂ) + (i : ℂ) + (n : ℂ) + (n : ℂ) * β)) ≠ 0 := by
        intro h0'
        apply hP
        have hmul0 := congrArg (· * A) h0'
        rw [zero_mul, sub_mul] at hmul0
        have hdiv : γ * ((α + (m : ℂ) + (i : ℂ) + (n : ℂ) * β) *
            (α + (m : ℂ) + (i : ℂ) + (n : ℂ) + (n : ℂ) * β)) * A =
            (α + m + 2 * (n : ℂ) * β) * ((α + (m : ℂ) + (i : ℂ) + (n : ℂ) * β) *
              (α + (m : ℂ) + (i : ℂ) + (n : ℂ) + (n : ℂ) * β)) := by
          dsimp only [γ]; rw [mul_right_comm, div_mul_cancel₀ _ hA, mul_comm]
        rw [hdiv] at hmul0
        have hpoly : (α + (i : ℂ) + m + 2 * (n : ℂ) * β) * (α + m + (n : ℂ) * β) *
              (α + (n : ℂ) + m + (n : ℂ) * β) -
            (α + m + 2 * (n : ℂ) * β) * (α + (i : ℂ) + m + (n : ℂ) * β) *
              (α + (i : ℂ) + (n : ℂ) + m + (n : ℂ) * β) =
            (α + (m : ℂ) + (i : ℂ) + 2 * (n : ℂ) * β) * A -
              (α + m + 2 * (n : ℂ) * β) * ((α + (m : ℂ) + (i : ℂ) + (n : ℂ) * β) *
                (α + (m : ℂ) + (i : ℂ) + (n : ℂ) + (n : ℂ) * β)) := by simp only [A]; ring
        rw [hpoly]; exact hmul0
      rw [(smul_eq_zero.mp (hcoeff_all i hi hnz_shift)).resolve_left hscal_ne,
        TensorProduct.zero_tmul]
  have hx0_mem : x 0 ∈ Submodule.span ℂ {highestWeightVec φ} := by
    rw [← weightSpace_irreducibleHighestWeight_zero φ]; simpa using hx 0
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx0_mem
  refine ⟨c, ?_⟩
  rw [hsum, Finset.sum_eq_single 0 (fun i hi hi0 ↦ hterm_zero i hi hi0)
    (fun h0' ↦ absurd (Finset.mem_range.mpr (Nat.succ_pos k)) h0')]
  simp only [Nat.cast_zero, add_zero]; rw [← hc, TensorProduct.smul_tmul']

private lemma end_scalar_eq_of_step
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    (hβ1 : β ≠ 1)
    (T : TensorIrreducibleModule B φ α β ψ →ₗ⁅ℂ,LoopVirasoro B⁆
      TensorIrreducibleModule B φ α β ψ)
    {m l : ℤ} (hl : 0 < l) {cm cml : ℂ}
    (hTm : T (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m) =
      cm • (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m))
    (hTml : T (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ (m + l)) =
      cml • (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ (m + l)))
    (hcoeff : α + (m : ℂ) + (l : ℂ) * β ≠ 0) (hv : loopV B α β ψ (m + l) ≠ 0) :
    cml = cm := by
  have h0_wt : highestWeightVec φ ∈
      weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - (0 : ℕ)) := by
    rw [Nat.cast_zero, sub_zero]; exact highestWeightVec_mem_weightSpace φ
  have hact : ⁅d₁ B l, highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m⁆ =
      (α + (m : ℂ) + (l : ℂ) * β) • (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ (m + l)) :=
    lie_d₁_tmul_loopV_of_gt_level hβ1 (by exact_mod_cast hl) h0_wt m
  have h1 := congrArg T hact
  rw [T.map_lie, hTm, lie_smul, map_smul, hTml, hact, smul_smul, smul_smul] at h1
  have hsc : ((α + (m : ℂ) + (l : ℂ) * β) * cml - cm * (α + (m : ℂ) + (l : ℂ) * β)) •
      (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ (m + l)) = 0 := by rw [sub_smul, h1, sub_self]
  have hsc0 := (smul_eq_zero.mp hsc).resolve_right
    (tmul_loopV_ne_zero (highestWeightVec_ne_zero φ) hv)
  have hmul : (α + (m : ℂ) + (l : ℂ) * β) * (cml - cm) = 0 := by
    rw [mul_sub, mul_comm _ cm]; exact hsc0
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hcoeff)

private lemma end_exists_scalar
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    (hα0 : 0 ≤ α.re) (hα1 : α.re < 1) (hβ1 : β ≠ 1)
    (T : TensorIrreducibleModule B φ α β ψ →ₗ⁅ℂ,LoopVirasoro B⁆
      TensorIrreducibleModule B φ α β ψ) :
    ∃ c : ℂ, T = c • LieModuleHom.id := by
  classical
  let valid : ℤ → Prop := fun m ↦ (α ≠ 0 ∨ (β ≠ 0 ∧ β ≠ -1)) ∨ m ≠ 0
  let cOf : ℤ → ℂ := fun m ↦
    if hm : valid m then
      Classical.choose (end_apply_highestWeightVec_tmul_eq_smul hα0 hα1 hβ1 T hm)
    else 0
  have hcOf : ∀ {m : ℤ} (hm : valid m),
      T (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m) =
        cOf m • (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m) := by
    intro m hm; dsimp only [cOf]; rw [dite_eq_left hm]
    exact Classical.choose_spec (end_apply_highestWeightVec_tmul_eq_smul hα0 hα1 hβ1 T hm)
  have hcOf_eq : ∀ {m n : ℤ}, valid m → valid n → cOf m = cOf n := by
    intro m n hm hn
    have hex_l : ∃ l : ℕ, 0 < (l : ℤ) ∧ 0 < (l : ℤ) + m - n ∧ 0 < m + (l : ℤ) ∧
        α + (m : ℂ) + (l : ℂ) * β ≠ 0 ∧
        α + (n : ℂ) + (((l : ℤ) + m - n : ℤ) : ℂ) * β ≠ 0 := by
      by_cases hβ0 : β = 0
      · subst hβ0
        have ham : α + (m : ℂ) ≠ 0 := alpha_add_int_ne_zero hα0 hα1 (by
          rcases hm with (hα | hβ) | hm0
          · exact Or.inl hα
          · exact absurd rfl hβ.1
          · exact Or.inr hm0)
        have han : α + (n : ℂ) ≠ 0 := alpha_add_int_ne_zero hα0 hα1 (by
          rcases hn with (hα | hβ) | hn0
          · exact Or.inl hα
          · exact absurd rfl hβ.1
          · exact Or.inr hn0)
        refine ⟨m.natAbs + n.natAbs + 1, by omega, by omega, by omega, ?_, ?_⟩
        · simpa using ham
        · simpa using han
      · obtain ⟨N₁, hN₁⟩ := eventually_linear_ne_zero (b := β) (c := α + m) (Or.inl hβ0)
        obtain ⟨N₂, hN₂⟩ := eventually_linear_ne_zero (b := β)
          (c := α + (n : ℂ) + ((m - n : ℤ) : ℂ) * β) (Or.inl hβ0)
        set M := max (max N₁ N₂) (m.natAbs + n.natAbs + 1)
        refine ⟨M, by omega, by omega, by omega, ?_, ?_⟩
        · have h := hN₁ M (le_trans (le_max_left _ _) (le_max_left _ _))
          rwa [mul_comm β (M : ℂ), add_comm] at h
        · have h := hN₂ M (le_trans (le_max_right _ _) (le_max_left _ _))
          have heq : α + (n : ℂ) + (((M : ℤ) + m - n : ℤ) : ℂ) * β =
              β * (M : ℂ) + (α + (n : ℂ) + ((m - n : ℤ) : ℂ) * β) := by push_cast; ring
          rwa [heq]
    obtain ⟨l, hl1, hl2, hml_pos, hcm1, hcm2⟩ := hex_l
    have hml_val : valid (m + (l : ℤ)) := Or.inr (by omega)
    have hv_ml := loopV_ne_zero_of_strip ψ hα0 hα1 hβ1
      (by rcases hml_val with (h1 | h2) | h3
          · exact Or.inl (Or.inl h1)
          · exact Or.inl (Or.inr h2.1)
          · exact Or.inr h3)
    have hidx : n + ((l : ℤ) + m - n) = m + (l : ℤ) := by omega
    rw [← end_scalar_eq_of_step hβ1 T hl1 (hcOf hm) (hcOf hml_val) hcm1 hv_ml]
    have hstep2 := end_scalar_eq_of_step hβ1 T hl2 (hcOf hn) (hidx ▸ hcOf hml_val) hcm2
      (hidx ▸ hv_ml)
    rw [hidx] at hstep2
    exact hstep2
  refine ⟨cOf 1, ?_⟩
  have h1_val : valid 1 := Or.inr one_ne_zero
  let K : LieSubmodule ℂ (LoopVirasoro B) (TensorIrreducibleModule B φ α β ψ) :=
    { carrier := {v | T v = cOf 1 • v}
      zero_mem' := by simp
      add_mem' := fun ha hb ↦ by
        rw [Set.mem_ofPred_eq] at ha hb ⊢; rw [map_add, ha, hb, smul_add]
      smul_mem' := fun r {v} ha ↦ by
        rw [Set.mem_ofPred_eq] at ha ⊢; rw [map_smul, ha, smul_comm r (cOf 1)]
      lie_mem := fun {z v} ha ↦ by
        rw [Set.mem_ofPred_eq] at ha ⊢; rw [T.map_lie, ha, lie_smul] }
  have hK_top : K = ⊤ := by
    rw [eq_top_iff, ← lieSpan_highestWeightVec_tmul_loopV_all_eq_top φ α β ψ,
      LieSubmodule.lieSpan_le]
    rintro _ ⟨m, rfl⟩
    change T (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m) =
      cOf 1 • (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ m)
    by_cases hm : valid m
    · rw [hcOf hm, hcOf_eq hm h1_val]
    · dsimp only [valid] at hm; push Not at hm
      obtain ⟨⟨hα0', hβ_cases⟩, hm0⟩ := hm
      subst hm0
      subst hα0'
      by_cases hβ0 : β = 0
      · subst hβ0
        rw [loopV_eq_zero_of_zero_zero, TensorProduct.tmul_zero, map_zero, smul_zero]
      · have hβneg : β = -1 := hβ_cases hβ0
        subst hβneg
        have hm1_val : valid (-1) := Or.inr (by omega)
        have h0_wt : highestWeightVec φ ∈
            weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - (0 : ℕ)) := by
          rw [Nat.cast_zero, sub_zero]; exact highestWeightVec_mem_weightSpace φ
        have hact : ⁅d₁ B 1, highestWeightVec φ ⊗ₜ[ℂ] loopV B 0 (-1) ψ (-1)⁆ =
            (-2 : ℂ) • (highestWeightVec φ ⊗ₜ[ℂ] loopV B 0 (-1) ψ 0) := by
          have h := lie_d₁_tmul_loopV_of_gt_level (α := 0) (β := -1) (ψ := ψ)
            (i := 0) (n := 1) (by norm_num) (by omega) h0_wt (-1)
          have hidx : (-1 : ℤ) + 1 = 0 := by omega
          rw [hidx] at h
          have hcoeff : (0 : ℂ) + ((-1 : ℤ) : ℂ) + (1 : ℤ) * (-1 : ℂ) = (-2 : ℂ) := by
            push_cast; ring
          rwa [hcoeff] at h
        have hTact : T ⁅d₁ B 1, highestWeightVec φ ⊗ₜ[ℂ] loopV B 0 (-1) ψ (-1)⁆ =
            T ((-2 : ℂ) • (highestWeightVec φ ⊗ₜ[ℂ] loopV B 0 (-1) ψ 0)) :=
          congrArg T hact
        rw [T.map_lie, hcOf hm1_val, hcOf_eq hm1_val h1_val, lie_smul, map_smul, hact,
          smul_comm] at hTact
        have h2ne : (-2 : ℂ) ≠ 0 := by norm_num
        exact smul_right_injective _ h2ne hTact.symm
  ext v
  have hvK : v ∈ K := hK_top.symm ▸ LieSubmodule.mem_top v
  exact hvK

/-- **Proposition 3.1 (`arXiv:2112.13525`, lines 160–161)**:
For $0 \le \mathrm{Re}\alpha < 1$ and $\beta \neq 1$, the `LoopVirasoro B`-module
endomorphism algebra of $V^\phi_{\alpha, \beta, \psi}$ is isomorphic to `ℂ` via
`c ↦ c • LieModuleHom.id`. -/
noncomputable def endTensorIrreducibleModuleEquiv
    (φ : Module.Dual ℂ (zeroSubalgebra B)) {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ)
    (hα0 : 0 ≤ α.re) (hα1 : α.re < 1) (hβ1 : β ≠ 1) :
    (TensorIrreducibleModule B φ α β ψ →ₗ⁅ℂ,LoopVirasoro B⁆
      TensorIrreducibleModule B φ α β ψ) ≃ₗ[ℂ] ℂ :=
  (LinearEquiv.ofBijective
    { toFun := fun c : ℂ ↦ c • (LieModuleHom.id :
        TensorIrreducibleModule B φ α β ψ →ₗ⁅ℂ,LoopVirasoro B⁆
          TensorIrreducibleModule B φ α β ψ)
      map_add' := fun a b ↦ add_smul a b _
      map_smul' := fun r a ↦ mul_smul r a _ }
    ⟨fun a b hab ↦ by
      have := nontrivial_tensorIrreducibleModule φ ψ hα0 hα1 hβ1
      obtain ⟨v, hv⟩ := exists_ne (0 : TensorIrreducibleModule B φ α β ψ)
      have hv' := DFunLike.congr_fun hab v
      change a • LieModuleHom.id v = b • LieModuleHom.id v at hv'
      rw [LieModuleHom.id_apply] at hv'
      exact smul_left_injective ℂ hv hv',
    fun T ↦ by
      obtain ⟨c, hc⟩ := end_exists_scalar hα0 hα1 hβ1 T
      exact ⟨c, hc.symm⟩⟩).symm

/-- The inverse of `endTensorIrreducibleModuleEquiv` sends `c : ℂ` to scalar multiplication
`c • LieModuleHom.id`. -/
@[simp] theorem end_tensorIrreducibleModule_equiv_symm_apply
    (φ : Module.Dual ℂ (zeroSubalgebra B)) {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ)
    (hα0 : 0 ≤ α.re) (hα1 : α.re < 1) (hβ1 : β ≠ 1) (c : ℂ) :
    (endTensorIrreducibleModuleEquiv φ ψ hα0 hα1 hβ1).symm c = c • LieModuleHom.id := by
  rfl

/-- Every `LoopVirasoro B`-endomorphism `T` of `TensorIrreducibleModule B φ α β ψ` equals
`endTensorIrreducibleModuleEquiv ... T • LieModuleHom.id`. -/
theorem eq_end_tensorIrreducibleModule_equiv_smul_id
    (φ : Module.Dual ℂ (zeroSubalgebra B)) {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ)
    (hα0 : 0 ≤ α.re) (hα1 : α.re < 1) (hβ1 : β ≠ 1)
    (T : TensorIrreducibleModule B φ α β ψ →ₗ⁅ℂ,LoopVirasoro B⁆
      TensorIrreducibleModule B φ α β ψ) :
    T = endTensorIrreducibleModuleEquiv φ ψ hα0 hα1 hβ1 T • LieModuleHom.id := by
  rw [← end_tensorIrreducibleModule_equiv_symm_apply φ ψ hα0 hα1 hβ1,
    LinearEquiv.symm_apply_apply]

/-- `endTensorIrreducibleModuleEquiv` maps the identity endomorphism to `1 : ℂ`. -/
@[simp] theorem end_tensorIrreducibleModule_equiv_id
    (φ : Module.Dual ℂ (zeroSubalgebra B)) {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ)
    (hα0 : 0 ≤ α.re) (hα1 : α.re < 1) (hβ1 : β ≠ 1) :
    endTensorIrreducibleModuleEquiv φ ψ hα0 hα1 hβ1 LieModuleHom.id = 1 := by
  apply (endTensorIrreducibleModuleEquiv φ ψ hα0 hα1 hβ1).symm.injective; simp

/-- `endTensorIrreducibleModuleEquiv` preserves composition (multiplication of endomorphisms),
showing that it is a `ℂ`-algebra isomorphism onto `ℂ`. -/
@[simp] theorem endTensorIrreducibleModuleEquiv_comp
    (φ : Module.Dual ℂ (zeroSubalgebra B)) {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ)
    (hα0 : 0 ≤ α.re) (hα1 : α.re < 1) (hβ1 : β ≠ 1)
    (T₁ T₂ : TensorIrreducibleModule B φ α β ψ →ₗ⁅ℂ,LoopVirasoro B⁆
      TensorIrreducibleModule B φ α β ψ) :
    endTensorIrreducibleModuleEquiv φ ψ hα0 hα1 hβ1 (T₁.comp T₂) =
      endTensorIrreducibleModuleEquiv φ ψ hα0 hα1 hβ1 T₁ *
        endTensorIrreducibleModuleEquiv φ ψ hα0 hα1 hβ1 T₂ := by
  have h1 := eq_end_tensorIrreducibleModule_equiv_smul_id φ ψ hα0 hα1 hβ1 T₁
  have h2 := eq_end_tensorIrreducibleModule_equiv_smul_id φ ψ hα0 hα1 hβ1 T₂
  have hcomp : T₁.comp T₂ =
      (endTensorIrreducibleModuleEquiv φ ψ hα0 hα1 hβ1 T₁ *
        endTensorIrreducibleModuleEquiv φ ψ hα0 hα1 hβ1 T₂) • LieModuleHom.id := by
    ext v
    have hv1 := congrArg (fun f ↦ f (T₂ v)) h1
    have hv2 := congrArg (fun f ↦ f v) h2
    simp only [LieModuleHom.comp_apply, smul_apply, LieModuleHom.id_apply]
      at hv1 hv2 ⊢
    rw [hv1, hv2, smul_smul]
  rw [hcomp]
  exact (endTensorIrreducibleModuleEquiv φ ψ hα0 hα1 hβ1).apply_symm_apply _

/-- **Proposition 3.1 (`arXiv:2112.13525`, lines 160–161, algebra form)**:
Explicit `ℂ`-algebra isomorphism `End_{Vir_B}(V^φ_{α, β, ψ}) ≃ₐ[ℂ] ℂ`, realizing the
endomorphism algebra as the centralizer of the `LoopVirasoro B`-action inside
`Module.End ℂ (TensorIrreducibleModule B φ α β ψ)`. -/
noncomputable def endTensorIrreducibleModuleAlgEquiv
    (φ : Module.Dual ℂ (zeroSubalgebra B)) {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ)
    (hα0 : 0 ≤ α.re) (hα1 : α.re < 1) (hβ1 : β ≠ 1) :
    Subalgebra.centralizer ℂ
      (Set.range (LieModule.toEnd ℂ (LoopVirasoro B)
        (TensorIrreducibleModule B φ α β ψ))) ≃ₐ[ℂ] ℂ :=
  (AlgEquiv.ofBijective
    (Algebra.ofId ℂ (Subalgebra.centralizer ℂ
      (Set.range (LieModule.toEnd ℂ (LoopVirasoro B)
        (TensorIrreducibleModule B φ α β ψ)))))
    ⟨fun a b hab ↦ by
      have := nontrivial_tensorIrreducibleModule φ ψ hα0 hα1 hβ1
      obtain ⟨v, hv⟩ := exists_ne (0 : TensorIrreducibleModule B φ α β ψ)
      have hv' := congrArg (fun f ↦ f.1 v) hab
      simp only [Algebra.ofId_apply] at hv'
      exact smul_left_injective ℂ hv hv',
    fun T ↦ by
      let T' : TensorIrreducibleModule B φ α β ψ →ₗ⁅ℂ,LoopVirasoro B⁆
          TensorIrreducibleModule B φ α β ψ :=
        { T.1 with
          map_lie' := fun {z v} ↦ by
            have hcomm := T.2 (LieModule.toEnd ℂ (LoopVirasoro B) _ z) ⟨z, rfl⟩
            have hv := congrArg (fun f : Module.End ℂ _ ↦ f v) hcomm
            simpa [mul_apply_eq_comp, LieModule.toEnd_apply_apply] using hv.symm }
      obtain ⟨c, hc⟩ := end_exists_scalar hα0 hα1 hβ1 T'
      refine ⟨c, Subtype.ext (LinearMap.ext fun v ↦ ?_)⟩
      have hv := DFunLike.congr_fun hc v
      simpa [T', Module.algebraMap_end_apply] using hv.symm⟩).symm

/-- **Indecomposability consequence of Proposition 3.1 (`arXiv:2112.13525`, line 188)**:
For $0 \le \mathrm{Re}\alpha < 1$ and $\beta \neq 1$, $V^\phi_{\alpha, \beta, \psi}$ admits
no nontrivial direct sum decomposition into `LoopVirasoro B`-submodules. -/
theorem indecomposable_tensorIrreducibleModule
    (φ : Module.Dual ℂ (zeroSubalgebra B)) {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ)
    (hα0 : 0 ≤ α.re) (hα1 : α.re < 1) (hβ1 : β ≠ 1)
    (M₁ M₂ : LieSubmodule ℂ (LoopVirasoro B) (TensorIrreducibleModule B φ α β ψ))
    (h : IsCompl M₁ M₂) :
    M₁ = ⊥ ∨ M₂ = ⊥ := by
  classical
  have hdisj : ∀ {u v : TensorIrreducibleModule B φ α β ψ},
      u ∈ M₁ → v ∈ M₂ → u + v = 0 → u = 0 ∧ v = 0 := by
    intro u v hu hv huv
    have hu0 : u = 0 := (disjoint_iff.mp h.1).le
      ⟨hu, (eq_neg_of_add_eq_zero_left huv) ▸ M₂.neg_mem hv⟩
    exact ⟨hu0, by rw [hu0, zero_add] at huv; exact huv⟩
  have hex_decomp : ∀ w : TensorIrreducibleModule B φ α β ψ,
      ∃ u ∈ M₁, ∃ v ∈ M₂, w = u + v := by
    intro w
    have hw_top : w ∈ M₁ ⊔ M₂ := h.2.eq_top.symm ▸ LieSubmodule.mem_top w
    obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp
      (show w ∈ M₁.toSubmodule ⊔ M₂.toSubmodule from hw_top)
    exact ⟨u, hu, v, hv, huv.symm⟩
  let pFun : TensorIrreducibleModule B φ α β ψ → TensorIrreducibleModule B φ α β ψ :=
    fun w ↦ Classical.choose (hex_decomp w)
  have hp_spec : ∀ w, pFun w ∈ M₁ ∧ w - pFun w ∈ M₂ := by
    intro w
    obtain ⟨hu, v, hv, hw⟩ := Classical.choose_spec (hex_decomp w)
    exact ⟨hu, (sub_eq_of_eq_add' hw) ▸ hv⟩
  have hp_unique : ∀ {w u v : TensorIrreducibleModule B φ α β ψ},
      u ∈ M₁ → v ∈ M₂ → w = u + v → pFun w = u := by
    intro w u v hu hv hw
    have hdiff : (pFun w - u) + ((w - pFun w) - v) = 0 := by
      have : (pFun w - u) + ((w - pFun w) - v) = w - (u + v) := by abel
      rw [this, sub_eq_zero.mpr hw]
    exact sub_eq_zero.mp (hdisj (M₁.sub_mem (hp_spec w).1 hu) (M₂.sub_mem (hp_spec w).2 hv) hdiff).1
  let p : TensorIrreducibleModule B φ α β ψ →ₗ⁅ℂ,LoopVirasoro B⁆
      TensorIrreducibleModule B φ α β ψ :=
    { toFun := pFun
      map_add' := fun w₁ w₂ ↦ hp_unique (M₁.add_mem (hp_spec w₁).1 (hp_spec w₂).1)
        (M₂.add_mem (hp_spec w₁).2 (hp_spec w₂).2) (by abel)
      map_smul' := fun r w ↦ hp_unique (M₁.smul_mem r (hp_spec w).1)
        (M₂.smul_mem r (hp_spec w).2) (by simp only [RingHom.id_apply, ← smul_add, add_sub_cancel])
      map_lie' := fun {z w} ↦ hp_unique (M₁.lie_mem (hp_spec w).1)
        (M₂.lie_mem (hp_spec w).2) (by rw [← lie_add, add_sub_cancel]) }
  set c : ℂ := endTensorIrreducibleModuleEquiv φ ψ hα0 hα1 hβ1 p
  have hp_eq : p = c • LieModuleHom.id :=
    eq_end_tensorIrreducibleModule_equiv_smul_id φ ψ hα0 hα1 hβ1 p
  have hidem : p.comp p = p := by
    ext w; exact hp_unique (hp_spec w).1 M₂.zero_mem (by rw [add_zero]; rfl)
  have := nontrivial_tensorIrreducibleModule φ ψ hα0 hα1 hβ1
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : TensorIrreducibleModule B φ α β ψ)
  have hc2 : c * c = c := by
    have hv_eq := DFunLike.congr_fun hidem v₀
    rw [hp_eq] at hv_eq
    simp only [LieModuleHom.comp_apply, FunLike.coe_smul, Pi.smul_apply,
      LieModuleHom.id_apply, smul_smul] at hv_eq
    exact smul_left_injective ℂ hv₀ hv_eq
  have hfac : c * (c - 1) = 0 := by rw [mul_sub, mul_one, sub_eq_zero]; exact hc2
  rcases mul_eq_zero.mp hfac with hc0 | h1
  · left; rw [eq_bot_iff]; intro x hx
    have hpx : p x = x := hp_unique hx M₂.zero_mem (add_zero x).symm
    rw [hp_eq, hc0] at hpx
    change (0 : ℂ) • LieModuleHom.id x = x at hpx
    rw [zero_smul] at hpx
    rw [← hpx]; exact LieSubmodule.zero_mem ⊥
  · right; rw [eq_bot_iff]; intro x hx
    have hpx : p x = 0 := hp_unique M₁.zero_mem hx (zero_add x).symm
    have hc1 : c = 1 := sub_eq_zero.mp h1
    rw [hp_eq, hc1] at hpx
    change (1 : ℂ) • LieModuleHom.id x = 0 at hpx
    rw [one_smul, LieModuleHom.id_apply] at hpx
    rw [hpx]; exact LieSubmodule.zero_mem ⊥

end Proposition31

end Section3

end Papers.arxiv_2112_13525
