module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2112_13525.TensorIntermediate
import Mathlib.Tactic.LinearCombination

/-!
# Isomorphism Classification of Tensor Product Modules $V^\phi_{\alpha, \beta, \psi}$

Formalizes Section 4 of `main.tex` (`arXiv:2112.13525`, lines
242–353), establishing the complete isomorphism classification of the tensor product modules
$V^\phi_{\alpha, \beta, \psi} = V(\phi) \otimes_{\mathbb{C}} V'_{\alpha, \beta, \psi}$ over
`Papers.arxiv_2112_13525.LoopVirasoro B`, together with intended-domain non-vacuity witnesses on
the non-local polynomial algebra $B = \mathbb{C}[X]$ and compiling counterexamples for the
source discrepancies recorded in `README.md#formalization-notes`.

## Main declarations

* `Papers.arxiv_2112_13525.eval_eq_of_nonempty_lieModuleEquiv`: Lemma 4.1,
  showing that
  $V^{\phi_1}_{\alpha_1, \beta_1, \psi_1} \simeq V^{\phi_2}_{\alpha_2, \beta_2, \psi_2}$
  as $\mathrm{Vir}_B$-modules implies $\psi_1 = \psi_2$.
* `Papers.arxiv_2112_13525.nonempty_lieModuleEquiv_iff`: Theorem 4.1, proving
  that for $0 \le \mathrm{Re}(\alpha_i) < 1$ and $\beta_i \ne 1$,
  $V^{\phi_1}_{\alpha_1, \beta_1, \psi_1} \simeq V^{\phi_2}_{\alpha_2, \beta_2, \psi_2}$ if and
  only if $\psi_1 = \psi_2$, $\phi_1 = \phi_2$, $\alpha_1 = \alpha_2$, and $\beta_1 = \beta_2$.
* `Papers.arxiv_2112_13525.not_nonempty_lieModuleEquiv_of_ne`: Remark 4.1, showing that distinct
  parameter quadruples in the normalized domain yield pairwise non-isomorphic modules.
* `Papers.arxiv_2112_13525.polyEvalCharacter`, `Papers.arxiv_2112_13525.polyZeroDual`,
  `Papers.arxiv_2112_13525.exists_nonisomorphic_tensorIrreducibleModules`: intended-domain
  non-vacuity on $B = \mathbb{C}[X]$ yielding infinitely many pairwise non-isomorphic nontrivial
  modules satisfying all hypotheses of Corollary 3.1 and Theorem 4.1.
* `Papers.arxiv_2112_13525.erratum_lemma_2_1_part_2_counterexample`,
  `Papers.arxiv_2112_13525.erratum_eq_3_2_counterexample`: compiling counterexamples for the
  two source discrepancies documented in `README.md#formalization-notes`.

## Source correspondence

In `main.tex` (`arXiv:2112.13525`, Section 4):
* Lemma 4.1 (lines 244–263): `eval_eq_of_nonempty_lieModuleEquiv`.
* Theorem 4.1 (lines 268–346): `nonempty_lieModuleEquiv_iff`.
* Remark 4.1 (lines 350–352): `not_nonempty_lieModuleEquiv_of_ne` and
  `exists_nonisomorphic_tensorIrreducibleModules`.

## Formalization Notes

See `README.md#formalization-notes`:
* `erratum_lemma_2_1_part_2_counterexample`: disproves the literal conjunction
  "$\alpha \notin \mathbb{Z}$ and $\beta \notin \{0, 1\}$" in Lemma 2.1(2) (line
  115) via $V_{0, 2}$ and $V_{1/2, 0}$.
* `erratum_eq_3_2_counterexample`: disproves the assertion in Proposition 3.1 (lines 171–175)
  that Eq. (3.2) has only finitely many solutions for $n$ when $(\alpha, \beta) = (0, 0)$,
  $m = -1$, and $i = 1$.
-/

public section

open scoped TensorProduct

namespace Papers.arxiv_2112_13525

open LieAlgebra

/-! ### 1. Lemma 4.1: Equality of Evaluation Characters -/

section Lemma41

private lemma exists_dual_apply_ne_zero {M : Type*} [AddCommGroup M] [Module ℂ M]
    {x : M} (hx : x ≠ 0) : ∃ f : Module.Dual ℂ M, f x ≠ 0 := by
  classical
  obtain ⟨Q, hQ⟩ := Submodule.exists_isCompl (Submodule.span ℂ {x})
  let φ₀ : ℂ →ₗ[ℂ] Submodule.span ℂ {x} :=
    LinearMap.codRestrict (Submodule.span ℂ {x}) (LinearMap.toSpanSingleton ℂ M x)
      (fun r ↦ Submodule.mem_span_singleton.mpr ⟨r, rfl⟩)
  let e : (Submodule.span ℂ {x}) ≃ₗ[ℂ] ℂ :=
    (LinearEquiv.ofBijective φ₀
      ⟨fun r₁ r₂ h ↦ smul_left_injective ℂ hx (congrArg Subtype.val h),
       fun ⟨_, hy⟩ ↦ by obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy; exact ⟨r, rfl⟩⟩).symm
  let p : M →ₗ[ℂ] ℂ := e.toLinearMap.comp (Submodule.projectionOnto _ _ hQ)
  refine ⟨p, ?_⟩
  have hmem : x ∈ Submodule.span ℂ {x} := Submodule.mem_span_singleton_self x
  have hproj : Submodule.projectionOnto (Submodule.span ℂ {x}) Q hQ x = ⟨x, hmem⟩ :=
    Submodule.projectionOnto_apply_left hQ ⟨x, hmem⟩
  simp only [p, LinearMap.comp_apply, LinearEquiv.coe_coe, hproj]
  intro h0
  have hinj := congrArg e.symm h0
  simp only [LinearEquiv.symm_apply_apply, map_zero, Subtype.ext_iff,
    ZeroMemClass.coe_zero] at hinj
  exact hx hinj

private lemma tmul_ne_zero_of_ne_zero {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] {x : M} {y : N} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ⊗ₜ[ℂ] y ≠ 0 := by
  obtain ⟨f, hf⟩ := exists_dual_apply_ne_zero hx
  obtain ⟨g, hg⟩ := exists_dual_apply_ne_zero hy
  intro h0
  have h := congrArg ((TensorProduct.lid ℂ ℂ).toLinearMap.comp (TensorProduct.map f g)) h0
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, smul_eq_mul, map_zero, mul_eq_zero] at h
  exact h.elim hf hg

private lemma algHom_eq_of_ker_le {B : Type*} [CommRing B] [Algebra ℂ B]
    {ψ₁ ψ₂ : B →ₐ[ℂ] ℂ} (h : ∀ b : B, ψ₁ b = 0 → ψ₂ b = 0) : ψ₁ = ψ₂ := by
  ext b
  have hsub : ψ₁ (b - algebraMap ℂ B (ψ₁ b)) = 0 := by simp
  have h2 := h _ hsub
  simp only [map_sub, AlgHom.commutes, sub_eq_zero] at h2
  exact h2.symm

private lemma add_pos_nat_ne_zero {α : ℂ} (hα : 0 ≤ α.re) (n : ℕ) (hn : 0 < n) :
    α + (n : ℤ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.intCast_re, Complex.zero_re] at hre
  have hpos : (0 : ℝ) < (n : ℤ) := Int.cast_pos.mpr (Int.natCast_pos.mpr hn)
  linarith

private lemma exists_nat_gt_coeff_ne_zero {α : ℂ} (hα : 0 ≤ α.re) (β : ℂ) (n : ℕ) :
    ∃ l : ℕ, n < l ∧ α + 1 + (l : ℂ) * β ≠ 0 := by
  by_cases hβ : β = 0
  · refine ⟨n + 1, Nat.lt_succ_self n, ?_⟩
    rw [hβ, mul_zero, add_zero]
    intro h
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith
  · by_cases h1 : α + 1 + ((n + 1 : ℕ) : ℂ) * β = 0
    · refine ⟨n + 2, by omega, fun h2 ↦ hβ ?_⟩
      have hdiff : (α + 1 + ((n + 2 : ℕ) : ℂ) * β) - (α + 1 + ((n + 1 : ℕ) : ℂ) * β) = β := by
        push_cast; ring
      rw [h2, h1, sub_zero] at hdiff
      exact hdiff.symm
    · exact ⟨n + 1, Nat.lt_succ_self n, h1⟩

private lemma exists_int_eq_add_of_mem_weightSpace_ne_zero
    {B : Type*} [CommRing B] [Algebra ℂ B]
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    {μ : ℂ} {u : TensorIrreducibleModule B φ α β ψ}
    (hu : u ∈ weightSpace B (TensorIrreducibleModule B φ α β ψ) μ) (hu0 : u ≠ 0) :
    ∃ p : ℤ, μ = phiD0 φ + α + p := by
  by_contra hnone
  push Not at hnone
  have hle : (⨆ p : ℤ, weightSpace B (TensorIrreducibleModule B φ α β ψ) (phiD0 φ + α + p)) ≤
      ⨆ ν ≠ μ, weightSpace B (TensorIrreducibleModule B φ α β ψ) ν :=
    iSup_le fun p ↦ le_iSup₂
      (f := fun ν (_ : ν ≠ μ) ↦ weightSpace B (TensorIrreducibleModule B φ α β ψ) ν)
      (phiD0 φ + α + p) (hnone p).symm
  have htop : (⊤ : Submodule ℂ (TensorIrreducibleModule B φ α β ψ)) ≤
      ⨆ ν ≠ μ, weightSpace B (TensorIrreducibleModule B φ α β ψ) ν :=
    iSup_weightSpace_tensorIrreducibleModule.ge.trans hle
  have hdisj : Disjoint (weightSpace B (TensorIrreducibleModule B φ α β ψ) μ)
      (⨆ ν ≠ μ, weightSpace B (TensorIrreducibleModule B φ α β ψ) ν) :=
    iSupIndep_weightSpace B (TensorIrreducibleModule B φ α β ψ) μ
  exact hu0 ((Submodule.mem_bot ℂ).mp ((disjoint_iff.mp hdisj).le ⟨hu, htop trivial⟩))

private lemma lie_tmul_tensor {B : Type*} [CommRing B] [Algebra ℂ B]
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    (z : LoopVirasoro B) (x : IrreducibleHighestWeight φ)
    (y : LoopIrreducibleIntermediate B α β ψ) :
    ⁅z, x ⊗ₜ[ℂ] y⁆ = ⁅z, x⁆ ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] ⁅z, y⁆ :=
  TensorProduct.LieModule.lie_tmul_right z x y

private lemma equiv_map_lie {R L M N : Type*} [CommRing R] [LieRing L]
    [AddCommGroup M] [Module R M] [LieRingModule L M]
    [AddCommGroup N] [Module R N] [LieRingModule L N]
    (T : M ≃ₗ⁅R,L⁆ N) (x : L) (m : M) : T ⁅x, m⁆ = ⁅x, T m⁆ :=
  T.map_lie x m

/-- **Lemma 4.1**: If `V^{φ₁}_{α₁, β₁, ψ₁}` and `V^{φ₂}_{α₂, β₂, ψ₂}` are
isomorphic as `LoopVirasoro B`-modules (under `0 ≤ Re(αᵢ) < 1` and `βᵢ ≠ 1`), then `ψ₁ = ψ₂`. -/
theorem eval_eq_of_nonempty_lieModuleEquiv
    {B : Type*} [CommRing B] [Algebra ℂ B]
    {φ₁ φ₂ : Module.Dual ℂ (zeroSubalgebra B)} {α₁ β₁ α₂ β₂ : ℂ}
    (_hα₁ : 0 ≤ α₁.re ∧ α₁.re < 1) (_hβ₁ : β₁ ≠ 1)
    (hα₂ : 0 ≤ α₂.re ∧ α₂.re < 1) (hβ₂ : β₂ ≠ 1)
    {ψ₁ ψ₂ : B →ₐ[ℂ] ℂ}
    (hiso : Nonempty (TensorIrreducibleModule B φ₁ α₁ β₁ ψ₁ ≃ₗ⁅ℂ,LoopVirasoro B⁆
      TensorIrreducibleModule B φ₂ α₂ β₂ ψ₂)) :
    ψ₁ = ψ₂ := by
  obtain ⟨T⟩ := hiso
  refine algHom_eq_of_ker_le fun b hb₁ ↦ ?_
  by_contra hb₂
  let target : TensorIrreducibleModule B φ₂ α₂ β₂ ψ₂ :=
    highestWeightVec φ₂ ⊗ₜ[ℂ] loopV B α₂ β₂ ψ₂ 1
  have hloop1 : loopV B α₂ β₂ ψ₂ 1 ≠ 0 :=
    loopV_ne_zero_of_ne_one ψ₂ hβ₂ (Or.inl (by simpa using add_pos_nat_ne_zero hα₂.1 1 one_pos))
  have htarget_ne : target ≠ 0 :=
    tmul_ne_zero_of_ne_zero (highestWeightVec_ne_zero φ₂) hloop1
  have htarget_wt : target ∈
      weightSpace B (TensorIrreducibleModule B φ₂ α₂ β₂ ψ₂) (phiD0 φ₂ + α₂ + 1) := by
    have hhw0 : highestWeightVec φ₂ ∈
        weightSpace B (IrreducibleHighestWeight φ₂) (phiD0 φ₂ - (0 : ℕ)) := by
      simpa using highestWeightVec_mem_weightSpace φ₂
    have h := tmul_loopV_mem_weightSpace (α := α₂) (β := β₂) (ψ := ψ₂) (k := 1) hhw0
    have heq : phiD0 φ₂ + α₂ + (((1 : ℤ) - (0 : ℕ) : ℤ) : ℂ) = phiD0 φ₂ + α₂ + 1 := by simp
    rwa [heq] at h
  let u : TensorIrreducibleModule B φ₁ α₁ β₁ ψ₁ := T.symm target
  have hu_wt : u ∈ weightSpace B (TensorIrreducibleModule B φ₁ α₁ β₁ ψ₁) (phiD0 φ₂ + α₂ + 1) :=
    lieModuleHom_map_mem_weightSpace T.symm.toLieModuleHom htarget_wt
  have hu_ne : u ≠ 0 := fun hu0 ↦ htarget_ne (by simpa [u] using congrArg T hu0)
  obtain ⟨p, hp⟩ := exists_int_eq_add_of_mem_weightSpace_ne_zero hu_wt hu_ne
  rw [hp] at hu_wt
  obtain ⟨n, x, hx_wt, hu_sum⟩ := exists_sum_tmul_loopV_of_mem_weightSpace p hu_wt
  obtain ⟨l, hnl, hcoeff⟩ := exists_nat_gt_coeff_ne_zero hα₂.1 β₂ n
  have hl_pos : (0 : ℤ) < (l : ℤ) := Int.natCast_pos.mpr (by omega)
  have hlhs : ⁅d (l : ℤ) b, u⁆ = 0 := by
    rw [hu_sum, _root_.lie_sum]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hil : (i : ℤ) < (l : ℤ) := Int.ofNat_lt.mpr (by have := Finset.mem_range.mp hi; omega)
    rw [lie_tmul_tensor, lie_d_eq_zero_of_gt_level φ₁ hil b (hx_wt i),
      TensorProduct.zero_tmul, zero_add, lie_d_loopV_of_ne_one ψ₁ _hβ₁, hb₁, zero_mul, zero_smul,
      TensorProduct.tmul_zero]
  have hrhs : ⁅d (l : ℤ) b, target⁆ ≠ 0 := by
    dsimp [target]
    rw [lie_tmul_tensor,
      lie_pos_highestWeightVec φ₂ (d_mem_posSubalgebra hl_pos b),
      TensorProduct.zero_tmul, zero_add, lie_d_loopV_of_ne_one ψ₂ hβ₂, TensorProduct.tmul_smul]
    refine smul_ne_zero (mul_ne_zero hb₂ ?_) ?_
    · simpa [add_assoc] using hcoeff
    · have hloop_l : loopV B α₂ β₂ ψ₂ (1 + (l : ℤ)) ≠ 0 := by
        refine loopV_ne_zero_of_ne_one ψ₂ hβ₂ (Or.inl ?_)
        have hpos := add_pos_nat_ne_zero hα₂.1 (1 + l) (by omega)
        simpa [add_assoc] using hpos
      exact tmul_ne_zero_of_ne_zero (highestWeightVec_ne_zero φ₂) hloop_l
  have hcomm : T ⁅d (l : ℤ) b, u⁆ = ⁅d (l : ℤ) b, target⁆ := by
    have hTu : T u = target := T.apply_symm_apply target
    rw [equiv_map_lie, hTu]
  rw [hlhs, map_zero] at hcomm
  exact hrhs hcomm.symm

end Lemma41

/-! ### 2. Theorem 4.1: Complete Isomorphism Classification -/

section Theorem41

private lemma add_int_eq_zero_iff_of_re {α : ℂ} (hα : 0 ≤ α.re ∧ α.re < 1) (l : ℤ) :
    α + l = 0 ↔ α = 0 ∧ l = 0 := by
  refine ⟨fun h ↦ ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.intCast_re, Complex.zero_re] at hre
  have hl1 : (-1 : ℤ) < l := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  have hl2 : l ≤ 0 := (Int.cast_le (R := ℝ)).mp (by push_cast; linarith)
  have hl0 : l = 0 := by omega
  subst hl0
  simpa using h

private lemma int_eq_of_add_eq_of_re {α₁ α₂ : ℂ}
    (hα₁ : 0 ≤ α₁.re ∧ α₁.re < 1) (hα₂ : 0 ≤ α₂.re ∧ α₂.re < 1)
    {m₁ m₂ : ℤ} (h : α₁ + m₁ = α₂ + m₂) :
    α₁ = α₂ ∧ m₁ = m₂ := by
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.intCast_re] at hre
  have hlt1 : (-1 : ℤ) < m₁ - m₂ := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  have hlt2 : m₁ - m₂ < (1 : ℤ) := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  have hm : m₁ = m₂ := by omega
  subst hm
  exact ⟨add_right_cancel h, rfl⟩

private lemma polynomial_coeffs_of_vanish_large (A₁ β₁ A₂ β₂ : ℂ) (M : ℕ)
    (hvan : ∀ m n : ℕ, M < m → M < n →
      (A₁ + ((m + n : ℕ) : ℂ) * β₁) * (A₂ + (n : ℂ) * β₂) *
        (A₂ + (n : ℂ) + (m : ℂ) * β₂) =
      (A₁ + (n : ℂ) * β₁) * (A₁ + (n : ℂ) + (m : ℂ) * β₁) *
        (A₂ + ((m + n : ℕ) : ℂ) * β₂)) :
    β₁ * β₂ * (β₂ - β₁) = 0 ∧
      β₁ * β₂ * (A₂ - A₁) = 0 ∧
      (A₁ * β₂ * (β₂ - 1 - 2 * β₁) + β₁ * A₂ * (1 + 2 * β₂ - β₁) = 0) ∧
      (A₁ * A₂ * (β₂ - β₁) + β₁ * A₂ ^ 2 - β₂ * A₁ ^ 2 = 0) ∧
      A₁ * (A₂ - A₁) * A₂ = 0 := by
  let f : ℂ → ℂ → ℂ := fun m n ↦
    (A₁ + (m + n) * β₁) * (A₂ + n * β₂) * (A₂ + n + m * β₂) -
      (A₁ + n * β₁) * (A₁ + n + m * β₁) * (A₂ + (m + n) * β₂)
  have hf_zero : ∀ m n : ℕ, M < m → M < n → f m n = 0 := by
    intro m n hm hn
    have h := hvan m n hm hn
    push_cast at h
    exact sub_eq_zero.mpr h
  let m₀ : ℂ := ((M + 1 : ℕ) : ℂ)
  let n₀ : ℂ := ((M + 1 : ℕ) : ℂ)
  have hm₀ : f m₀ n₀ = 0 := hf_zero (M + 1) (M + 1) (by omega) (by omega)
  have hm₁ : f (m₀ + 1) n₀ = 0 := by
    have h := hf_zero (M + 2) (M + 1) (by omega) (by omega)
    convert h using 2; dsimp [m₀]; push_cast; ring
  have hm₂ : f (m₀ + 2) n₀ = 0 := by
    have h := hf_zero (M + 3) (M + 1) (by omega) (by omega)
    convert h using 2; dsimp [m₀]; push_cast; ring
  have hn₁ : f m₀ (n₀ + 1) = 0 := by
    have h := hf_zero (M + 1) (M + 2) (by omega) (by omega)
    convert h using 2; dsimp [n₀]; push_cast; ring
  have hmn₁ : f (m₀ + 1) (n₀ + 1) = 0 := by
    have h := hf_zero (M + 2) (M + 2) (by omega) (by omega)
    convert h using 2 <;> dsimp [m₀, n₀] <;> push_cast <;> ring
  have hm₂n₁ : f (m₀ + 2) (n₀ + 1) = 0 := by
    have h := hf_zero (M + 3) (M + 2) (by omega) (by omega)
    convert h using 2 <;> dsimp [m₀, n₀] <;> push_cast <;> ring
  have hc₃_2 : 2 * (β₁ * β₂ * (β₂ - β₁)) = 0 := by
    have id_c₃ : (f (m₀ + 2) (n₀ + 1) - 2 * f (m₀ + 1) (n₀ + 1) + f m₀ (n₀ + 1)) -
        (f (m₀ + 2) n₀ - 2 * f (m₀ + 1) n₀ + f m₀ n₀) =
        2 * (β₁ * β₂ * (β₂ - β₁)) := by dsimp [f]; ring
    linear_combination -id_c₃ + (hm₂n₁ - 2 * hmn₁ + hn₁) - (hm₂ - 2 * hm₁ + hm₀)
  have hc₃ : β₁ * β₂ * (β₂ - β₁) = 0 :=
    mul_eq_zero.mp hc₃_2 |>.resolve_left (by norm_num)
  have hc₂₃ : β₁ * β₂ * (A₂ - A₁) = 0 := by
    have id2 : f (m₀ + 2) n₀ - 2 * f (m₀ + 1) n₀ + f m₀ n₀ =
        2 * n₀ * (β₁ * β₂ * (β₂ - β₁)) + 2 * (β₁ * β₂ * (A₂ - A₁)) := by dsimp [f]; ring
    have h2 : 2 * (β₁ * β₂ * (A₂ - A₁)) = 0 := by
      linear_combination -id2 + hm₂ - 2 * hm₁ + hm₀ - 2 * n₀ * hc₃
    exact mul_eq_zero.mp h2 |>.resolve_left (by norm_num)
  have hc₂₂ : A₁ * β₂ * (β₂ - 1 - 2 * β₁) + β₁ * A₂ * (1 + 2 * β₂ - β₁) = 0 := by
    have id11 : f (m₀ + 1) (n₀ + 1) - f (m₀ + 1) n₀ - f m₀ (n₀ + 1) + f m₀ n₀ =
        2 * (m₀ + n₀ + 1) * (β₁ * β₂ * (β₂ - β₁)) +
          (A₁ * β₂ * (β₂ - 1 - 2 * β₁) + β₁ * A₂ * (1 + 2 * β₂ - β₁)) := by dsimp [f]; ring
    linear_combination -id11 + hmn₁ - hm₁ - hn₁ + hm₀ - 2 * (m₀ + n₀ + 1) * hc₃
  have hc₂₁ : A₁ * A₂ * (β₂ - β₁) + β₁ * A₂ ^ 2 - β₂ * A₁ ^ 2 = 0 := by
    have id1 : f (m₀ + 1) n₀ - f m₀ n₀ =
        (2 * m₀ * n₀ + n₀ ^ 2 + n₀) * (β₁ * β₂ * (β₂ - β₁)) +
          (2 * m₀ + 1) * (β₁ * β₂ * (A₂ - A₁)) +
          n₀ * (A₁ * β₂ * (β₂ - 1 - 2 * β₁) + β₁ * A₂ * (1 + 2 * β₂ - β₁)) +
          (A₁ * A₂ * (β₂ - β₁) + β₁ * A₂ ^ 2 - β₂ * A₁ ^ 2) := by dsimp [f]; ring
    linear_combination -id1 + hm₁ - hm₀ - (2 * m₀ * n₀ + n₀ ^ 2 + n₀) * hc₃ -
      (2 * m₀ + 1) * hc₂₃ - n₀ * hc₂₂
  have hc₀ : A₁ * (A₂ - A₁) * A₂ = 0 := by
    have id0 : f m₀ n₀ =
        (m₀ ^ 2 * n₀ + m₀ * n₀ ^ 2) * (β₁ * β₂ * (β₂ - β₁)) +
          (m₀ ^ 2 + n₀ ^ 2) * (β₁ * β₂ * (A₂ - A₁)) +
          (m₀ * n₀) * (A₁ * β₂ * (β₂ - 1 - 2 * β₁) + β₁ * A₂ * (1 + 2 * β₂ - β₁)) +
          (m₀ + n₀) * (A₁ * A₂ * (β₂ - β₁) + β₁ * A₂ ^ 2 - β₂ * A₁ ^ 2) +
          A₁ * (A₂ - A₁) * A₂ := by dsimp [f]; ring
    linear_combination -id0 + hm₀ - (m₀ ^ 2 * n₀ + m₀ * n₀ ^ 2) * hc₃ -
      (m₀ ^ 2 + n₀ ^ 2) * hc₂₃ - (m₀ * n₀) * hc₂₂ - (m₀ + n₀) * hc₂₁
  exact ⟨hc₃, hc₂₃, hc₂₂, hc₂₁, hc₀⟩

private lemma params_eq_of_coeffs_eq_zero {α₁ β₁ α₂ β₂ : ℂ}
    (hα₁ : 0 ≤ α₁.re ∧ α₁.re < 1) (hβ₁ : β₁ ≠ 1)
    (hα₂ : 0 ≤ α₂.re ∧ α₂.re < 1) (hβ₂ : β₂ ≠ 1)
    (l p : ℤ) (i : ℕ) (hl_ne : (α₁, β₁) ≠ (0, 0) ∨ l ≠ 0)
    (hA₂_nz : ¬(α₂ + ((p + (i : ℤ) : ℤ) : ℂ) = 0 ∧ (β₂ = 0 ∨ β₂ = 1)))
    (hc₃ : β₁ * β₂ * (β₂ - β₁) = 0)
    (hc₂₃ : β₁ * β₂ * ((α₂ + ((p + (i : ℤ) : ℤ) : ℂ)) - (α₁ + l)) = 0)
    (hc₂₂ : (α₁ + l) * β₂ * (β₂ - 1 - 2 * β₁) +
      β₁ * (α₂ + ((p + (i : ℤ) : ℤ) : ℂ)) * (1 + 2 * β₂ - β₁) = 0)
    (hc₀ : (α₁ + l) * ((α₂ + ((p + (i : ℤ) : ℤ) : ℂ)) - (α₁ + l)) *
      (α₂ + ((p + (i : ℤ) : ℤ) : ℂ)) = 0) :
    α₁ = α₂ ∧ β₁ = β₂ ∧ p + (i : ℤ) = l := by
  by_cases hβ₁_zero : β₁ = 0
  · have hA₁_ne : α₁ + l ≠ 0 := by
      intro h0
      obtain ⟨rfl, rfl⟩ := (add_int_eq_zero_iff_of_re hα₁ l).mp h0
      exact hl_ne.elim (fun h ↦ h (Prod.ext rfl hβ₁_zero)) (· rfl)
    simp only [hβ₁_zero, mul_zero, zero_mul, sub_zero, add_zero] at hc₂₂
    have hβ₂_zero : β₂ = 0 := by
      rcases mul_eq_zero.mp hc₂₂ with h1 | hsub
      · exact (mul_eq_zero.mp h1).resolve_left hA₁_ne
      · exact absurd (sub_eq_zero.mp hsub) hβ₂
    have hA₂_ne : α₂ + ((p + (i : ℤ) : ℤ) : ℂ) ≠ 0 :=
      fun h0 ↦ hA₂_nz ⟨h0, Or.inl hβ₂_zero⟩
    have hA_eq : α₁ + l = α₂ + ((p + (i : ℤ) : ℤ) : ℂ) := by
      rcases mul_eq_zero.mp hc₀ with h1 | h2
      · have hdiff := (mul_eq_zero.mp h1).resolve_left hA₁_ne
        exact (sub_eq_zero.mp hdiff).symm
      · exact absurd h2 hA₂_ne
    obtain ⟨hα_eq, hm_eq⟩ := int_eq_of_add_eq_of_re hα₁ hα₂ hA_eq
    exact ⟨hα_eq, hβ₁_zero.trans hβ₂_zero.symm, hm_eq.symm⟩
  · by_cases hβ₂_zero : β₂ = 0
    · have hA₂_ne : α₂ + ((p + (i : ℤ) : ℤ) : ℂ) ≠ 0 :=
        fun h0 ↦ hA₂_nz ⟨h0, Or.inl hβ₂_zero⟩
      simp only [hβ₂_zero, mul_zero, zero_mul, zero_add, add_zero] at hc₂₂
      have h1β₁ : 1 - β₁ = 0 := by
        rcases mul_eq_zero.mp hc₂₂ with h1 | hsub
        · rcases mul_eq_zero.mp h1 with hβ | hA
          · exact absurd hβ hβ₁_zero
          · exact absurd hA hA₂_ne
        · exact hsub
      exact absurd (sub_eq_zero.mp h1β₁).symm hβ₁
    · have hβ₁₂ : β₁ * β₂ ≠ 0 := mul_ne_zero hβ₁_zero hβ₂_zero
      have hβ_eq : β₁ = β₂ :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hc₃).resolve_left hβ₁₂)).symm
      have hA_eq : α₁ + l = α₂ + ((p + (i : ℤ) : ℤ) : ℂ) :=
        (sub_eq_zero.mp ((mul_eq_zero.mp hc₂₃).resolve_left hβ₁₂)).symm
      obtain ⟨hα_eq, hm_eq⟩ := int_eq_of_add_eq_of_re hα₁ hα₂ hA_eq
      exact ⟨hα_eq, hβ_eq, hm_eq.symm⟩

private lemma image_tmul_loopV_eq
    {B : Type*} [CommRing B] [Algebra ℂ B]
    {φ₁ φ₂ : Module.Dual ℂ (zeroSubalgebra B)} {α₁ β₁ α₂ β₂ : ℂ}
    (hα₁ : 0 ≤ α₁.re ∧ α₁.re < 1) (hβ₁ : β₁ ≠ 1)
    (hα₂ : 0 ≤ α₂.re ∧ α₂.re < 1) (hβ₂ : β₂ ≠ 1)
    {ψ : B →ₐ[ℂ] ℂ}
    (T : TensorIrreducibleModule B φ₁ α₁ β₁ ψ ≃ₗ⁅ℂ,LoopVirasoro B⁆
      TensorIrreducibleModule B φ₂ α₂ β₂ ψ)
    {l : ℤ} (hl_ne : (α₁, β₁) ≠ (0, 0) ∨ l ≠ 0) :
    α₁ = α₂ ∧ β₁ = β₂ ∧
      ∃ (d : ℕ) (y : IrreducibleHighestWeight φ₂),
        y ∈ weightSpace B (IrreducibleHighestWeight φ₂) (phiD0 φ₂ - d) ∧ y ≠ 0 ∧
          T (highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ l) =
            y ⊗ₜ[ℂ] loopV B α₂ β₂ ψ l := by
  have hloop_l : loopV B α₁ β₁ ψ l ≠ 0 := by
    refine loopV_ne_zero_of_ne_one ψ hβ₁ ?_
    by_cases hβ₀ : β₁ = 0
    · left
      intro h0
      obtain ⟨rfl, rfl⟩ := (add_int_eq_zero_iff_of_re hα₁ l).mp h0
      exact hl_ne.elim (fun h ↦ h (Prod.ext rfl hβ₀)) (· rfl)
    · exact Or.inr hβ₀
  have hv_ne : highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ l ≠ 0 :=
    tmul_ne_zero_of_ne_zero (highestWeightVec_ne_zero φ₁) hloop_l
  have hv_wt : highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ l ∈
      weightSpace B (TensorIrreducibleModule B φ₁ α₁ β₁ ψ) (phiD0 φ₁ + α₁ + l) := by
    have hhw0 : highestWeightVec φ₁ ∈
        weightSpace B (IrreducibleHighestWeight φ₁) (phiD0 φ₁ - (0 : ℕ)) := by
      simpa using highestWeightVec_mem_weightSpace φ₁
    have h := tmul_loopV_mem_weightSpace (α := α₁) (β := β₁) (ψ := ψ) (k := l) hhw0
    have heq : phiD0 φ₁ + α₁ + ((l - (0 : ℕ) : ℤ) : ℂ) = phiD0 φ₁ + α₁ + l := by simp
    rwa [heq] at h
  let w : TensorIrreducibleModule B φ₂ α₂ β₂ ψ :=
    T (highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ l)
  have hw_ne : w ≠ 0 := fun h ↦ hv_ne (T.injective (by simpa [w] using h))
  have hw_wt : w ∈ weightSpace B (TensorIrreducibleModule B φ₂ α₂ β₂ ψ) (phiD0 φ₁ + α₁ + l) :=
    lieModuleHom_map_mem_weightSpace T.toLieModuleHom hv_wt
  obtain ⟨p, hp⟩ := exists_int_eq_add_of_mem_weightSpace_ne_zero hw_wt hw_ne
  rw [hp] at hw_wt
  obtain ⟨k, x, hx_wt, hw_sum⟩ := exists_sum_tmul_loopV_of_mem_weightSpace p hw_wt
  let M : ℕ := max k p.natAbs
  have hvan : ∀ m n : ℕ, M < m → M < n → ∀ i ∈ Finset.range (k + 1),
      x i ⊗ₜ[ℂ] loopV B α₂ β₂ ψ (p + i) ≠ 0 →
      ((α₁ + l) + ((m + n : ℕ) : ℂ) * β₁) *
        ((α₂ + ((p + (i : ℤ) : ℤ) : ℂ)) + (n : ℂ) * β₂) *
        ((α₂ + ((p + (i : ℤ) : ℤ) : ℂ)) + (n : ℂ) + (m : ℂ) * β₂) =
      ((α₁ + l) + (n : ℂ) * β₁) *
        ((α₁ + l) + (n : ℂ) + (m : ℂ) * β₁) *
        ((α₂ + ((p + (i : ℤ) : ℤ) : ℂ)) + ((m + n : ℕ) : ℂ) * β₂) := by
    intro m n hm hn i hi hterm
    have hm_pos : (0 : ℤ) < (m : ℤ) := Int.natCast_pos.mpr (by omega)
    have hn_pos : (0 : ℤ) < (n : ℤ) := Int.natCast_pos.mpr (by omega)
    have hmn_pos : (0 : ℤ) < ((m + n : ℕ) : ℤ) := Int.natCast_pos.mpr (by omega)
    have hact_mn :
        ((α₁ + l + (n : ℂ) * β₁) * (α₁ + l + (n : ℂ) + (m : ℂ) * β₁)) •
          T (highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ (l + (n : ℤ) + (m : ℤ))) =
        ∑ j ∈ Finset.range (k + 1),
          (((α₂ + ((p + (j : ℤ) : ℤ) : ℂ) + (n : ℂ) * β₂) *
            (α₂ + ((p + (j : ℤ) : ℤ) : ℂ) + (n : ℂ) + (m : ℂ) * β₂)) • x j) ⊗ₜ[ℂ]
            loopV B α₂ β₂ ψ ((p + (n : ℤ) + (m : ℤ)) + (j : ℤ)) := by
      have hL : ⁅d₁ B (m : ℤ), ⁅d₁ B (n : ℤ),
          highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ l⁆⁆ =
          ((α₁ + l + (n : ℂ) * β₁) * (α₁ + l + (n : ℂ) + (m : ℂ) * β₁)) •
            (highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ (l + (n : ℤ) + (m : ℤ))) := by
        rw [lie_tmul_tensor, d₁_def, d₁_def,
          lie_pos_highestWeightVec φ₁ (d_mem_posSubalgebra hn_pos 1),
          TensorProduct.zero_tmul, zero_add, lie_d_loopV_of_ne_one ψ hβ₁, map_one, one_mul,
          TensorProduct.tmul_smul, lie_smul, lie_tmul_tensor,
          lie_pos_highestWeightVec φ₁ (d_mem_posSubalgebra hm_pos 1),
          TensorProduct.zero_tmul, zero_add, lie_d_loopV_of_ne_one ψ hβ₁, map_one, one_mul,
          TensorProduct.tmul_smul, smul_smul, mul_comm (α₁ + l + (n : ℂ) * β₁)]
        push_cast; ring_nf
      have hR : ⁅d₁ B (m : ℤ), ⁅d₁ B (n : ℤ), w⁆⁆ =
          ∑ j ∈ Finset.range (k + 1),
            (((α₂ + ((p + (j : ℤ) : ℤ) : ℂ) + (n : ℂ) * β₂) *
              (α₂ + ((p + (j : ℤ) : ℤ) : ℂ) + (n : ℂ) + (m : ℂ) * β₂)) • x j) ⊗ₜ[ℂ]
              loopV B α₂ β₂ ψ ((p + (n : ℤ) + (m : ℤ)) + (j : ℤ)) := by
        rw [hw_sum, _root_.lie_sum, _root_.lie_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjl : (j : ℤ) < (n : ℤ) := Int.ofNat_lt.mpr (by have := Finset.mem_range.mp hj; omega)
        have hjm : (j : ℤ) < (m : ℤ) := Int.ofNat_lt.mpr (by have := Finset.mem_range.mp hj; omega)
        rw [lie_tmul_tensor, d₁_def, d₁_def,
          lie_d_eq_zero_of_gt_level φ₂ hjl 1 (hx_wt j),
          TensorProduct.zero_tmul, zero_add, lie_d_loopV_of_ne_one ψ hβ₂, map_one, one_mul,
          TensorProduct.tmul_smul, lie_smul]
        rw [lie_tmul_tensor,
          lie_d_eq_zero_of_gt_level φ₂ hjm 1 (hx_wt j),
          TensorProduct.zero_tmul, zero_add, lie_d_loopV_of_ne_one ψ hβ₂, map_one, one_mul,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_smul,
          mul_comm (α₂ + ((p + (j : ℤ) : ℤ) : ℂ) + (n : ℂ) * β₂)]
        have hidx : p + (j : ℤ) + (n : ℤ) + (m : ℤ) = (p + (n : ℤ) + (m : ℤ)) + (j : ℤ) := by
          omega
        rw [hidx]
        push_cast; ring_nf
      have hT := congrArg T hL
      rw [map_smul, equiv_map_lie, equiv_map_lie] at hT
      exact hT.symm.trans hR
    have hact_sum :
        (α₁ + l + ((m + n : ℕ) : ℂ) * β₁) •
          T (highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ (l + (n : ℤ) + (m : ℤ))) =
        ∑ j ∈ Finset.range (k + 1),
          ((α₂ + ((p + (j : ℤ) : ℤ) : ℂ) + ((m + n : ℕ) : ℂ) * β₂) • x j) ⊗ₜ[ℂ]
            loopV B α₂ β₂ ψ ((p + (n : ℤ) + (m : ℤ)) + (j : ℤ)) := by
      have hL : ⁅d₁ B ((m + n : ℕ) : ℤ),
          highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ l⁆ =
          (α₁ + l + ((m + n : ℕ) : ℂ) * β₁) •
            (highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ (l + (n : ℤ) + (m : ℤ))) := by
        rw [lie_tmul_tensor, d₁_def,
          lie_pos_highestWeightVec φ₁ (d_mem_posSubalgebra hmn_pos 1),
          TensorProduct.zero_tmul, zero_add, lie_d_loopV_of_ne_one ψ hβ₁, map_one, one_mul,
          TensorProduct.tmul_smul]
        have hidx : l + ((m + n : ℕ) : ℤ) = l + (n : ℤ) + (m : ℤ) := by push_cast; omega
        simp only [Int.cast_natCast]
        rw [hidx]
      have hR : ⁅d₁ B ((m + n : ℕ) : ℤ), w⁆ =
          ∑ j ∈ Finset.range (k + 1),
            ((α₂ + ((p + (j : ℤ) : ℤ) : ℂ) + ((m + n : ℕ) : ℂ) * β₂) • x j) ⊗ₜ[ℂ]
              loopV B α₂ β₂ ψ ((p + (n : ℤ) + (m : ℤ)) + (j : ℤ)) := by
        rw [hw_sum, _root_.lie_sum]
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjmn : (j : ℤ) < ((m + n : ℕ) : ℤ) :=
          Int.ofNat_lt.mpr (by have := Finset.mem_range.mp hj; omega)
        rw [lie_tmul_tensor, d₁_def,
          lie_d_eq_zero_of_gt_level φ₂ hjmn 1 (hx_wt j),
          TensorProduct.zero_tmul, zero_add, lie_d_loopV_of_ne_one ψ hβ₂, map_one, one_mul,
          TensorProduct.tmul_smul, TensorProduct.smul_tmul']
        have hidx : p + (j : ℤ) + ((m + n : ℕ) : ℤ) = (p + (n : ℤ) + (m : ℤ)) + (j : ℤ) := by
          push_cast; omega
        simp only [Int.cast_natCast]
        rw [hidx]
      have hT := congrArg T hL
      rw [map_smul, equiv_map_lie] at hT
      exact hT.symm.trans hR
    have hcomb :
        ∑ j ∈ Finset.range (k + 1),
          ((((α₁ + l + ((m + n : ℕ) : ℂ) * β₁) *
              ((α₂ + ((p + (j : ℤ) : ℤ) : ℂ) + (n : ℂ) * β₂) *
                (α₂ + ((p + (j : ℤ) : ℤ) : ℂ) + (n : ℂ) + (m : ℂ) * β₂))) -
            (((α₁ + l + (n : ℂ) * β₁) * (α₁ + l + (n : ℂ) + (m : ℂ) * β₁)) *
              (α₂ + ((p + (j : ℤ) : ℤ) : ℂ) + ((m + n : ℕ) : ℂ) * β₂))) • x j) ⊗ₜ[ℂ]
            loopV B α₂ β₂ ψ ((p + (n : ℤ) + (m : ℤ)) + (j : ℤ)) = 0 := by
      have hdiff := congrArg₂ (· - ·)
        (congrArg ((α₁ + l + ((m + n : ℕ) : ℂ) * β₁) • ·) hact_mn)
        (congrArg (((α₁ + l + (n : ℂ) * β₁) * (α₁ + l + (n : ℂ) + (m : ℂ) * β₁)) • ·) hact_sum)
      rw [smul_smul, smul_smul, mul_comm (α₁ + l + ((m + n : ℕ) : ℂ) * β₁), sub_self,
        Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib] at hdiff
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hdiff.symm
      rw [sub_smul, TensorProduct.sub_tmul, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
        smul_smul, smul_smul]
    have hcoeff_j :=
      (sum_tmul_loopV_eq_zero_iff k (p + (n : ℤ) + (m : ℤ)) _).mp hcomb i hi (by
        intro ⟨h0, _⟩
        have hpos_idx : 0 < p + (n : ℤ) + (m : ℤ) + (i : ℤ) := by
          have hp_bound : -(p.natAbs : ℤ) ≤ p := by rcases le_total 0 p with hp0 | hp0 <;> omega
          omega
        have hre := congrArg Complex.re h0
        simp only [Complex.add_re, Complex.intCast_re, Complex.zero_re] at hre
        have hpos_r : (0 : ℝ) < (p + (n : ℤ) + (m : ℤ) + (i : ℤ) : ℤ) := Int.cast_pos.mpr hpos_idx
        linarith)
    have hxi_ne : x i ≠ 0 := fun h0 ↦ hterm (by simp [h0])
    have hscal0 :
        ((α₁ + l + ((m + n : ℕ) : ℂ) * β₁) *
          ((α₂ + ((p + (i : ℤ) : ℤ) : ℂ) + (n : ℂ) * β₂) *
            (α₂ + ((p + (i : ℤ) : ℤ) : ℂ) + (n : ℂ) + (m : ℂ) * β₂))) -
        (((α₁ + l + (n : ℂ) * β₁) * (α₁ + l + (n : ℂ) + (m : ℂ) * β₁)) *
          (α₂ + ((p + (i : ℤ) : ℤ) : ℂ) + ((m + n : ℕ) : ℂ) * β₂)) = 0 :=
      (smul_eq_zero.mp hcoeff_j).resolve_right hxi_ne
    linear_combination hscal0
  have hexists_i : ∃ i ∈ Finset.range (k + 1), x i ⊗ₜ[ℂ] loopV B α₂ β₂ ψ (p + i) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hw_ne (hw_sum.trans (Finset.sum_eq_zero hall))
  obtain ⟨i₀, hi₀, hterm₀⟩ := hexists_i
  have hA₂_nz₀ : ¬(α₂ + ((p + (i₀ : ℤ) : ℤ) : ℂ) = 0 ∧ (β₂ = 0 ∨ β₂ = 1)) := by
    rw [← loopV_ne_zero_iff α₂ β₂ ψ (p + i₀)]
    intro h0
    exact hterm₀ (by simp [h0])
  obtain ⟨hc₃, hc₂₃, hc₂₂, _, hc₀⟩ :=
    polynomial_coeffs_of_vanish_large (α₁ + l) β₁ (α₂ + ((p + (i₀ : ℤ) : ℤ) : ℂ)) β₂ M
      (fun m n hm hn ↦ hvan m n hm hn i₀ hi₀ hterm₀)
  obtain ⟨hα_eq, hβ_eq, hpi₀⟩ :=
    params_eq_of_coeffs_eq_zero hα₁ hβ₁ hα₂ hβ₂ l p i₀ hl_ne hA₂_nz₀ hc₃ hc₂₃ hc₂₂ hc₀
  have hpi_all : ∀ i ∈ Finset.range (k + 1), p + (i : ℤ) ≠ l →
      x i ⊗ₜ[ℂ] loopV B α₂ β₂ ψ (p + i) = 0 := by
    intro i hi hne
    by_contra hterm
    have hA₂_nz : ¬(α₂ + ((p + (i : ℤ) : ℤ) : ℂ) = 0 ∧ (β₂ = 0 ∨ β₂ = 1)) := by
      rw [← loopV_ne_zero_iff α₂ β₂ ψ (p + i)]
      intro h0
      exact hterm (by simp [h0])
    obtain ⟨hc₃', hc₂₃', hc₂₂', _, hc₀'⟩ :=
      polynomial_coeffs_of_vanish_large (α₁ + l) β₁ (α₂ + ((p + (i : ℤ) : ℤ) : ℂ)) β₂ M
        (fun m n hm hn ↦ hvan m n hm hn i hi hterm)
    obtain ⟨_, _, hpi⟩ :=
      params_eq_of_coeffs_eq_zero hα₁ hβ₁ hα₂ hβ₂ l p i hl_ne hA₂_nz hc₃' hc₂₃' hc₂₂' hc₀'
    exact hne hpi
  refine ⟨hα_eq, hβ_eq, i₀, x i₀, hx_wt i₀, fun h0 ↦ hterm₀ (by simp [h0]), ?_⟩
  have hsingle : w = x i₀ ⊗ₜ[ℂ] loopV B α₂ β₂ ψ (p + i₀) := by
    rw [hw_sum]
    refine Finset.sum_eq_single i₀ (fun i hi hne ↦ hpi_all i hi (by omega))
      (fun hni ↦ absurd hi₀ hni)
  rwa [hpi₀] at hsingle

private noncomputable def levelGe (B : Type*) [CommRing B] [Algebra ℂ B]
    (φ : Module.Dual ℂ (zeroSubalgebra B)) (α β : ℂ) (ψ : B →ₐ[ℂ] ℂ) (m : ℕ) :
    Submodule ℂ (TensorIrreducibleModule B φ α β ψ) :=
  Submodule.span ℂ
    {t | ∃ (j : ℕ) (q : ℤ) (x : IrreducibleHighestWeight φ),
      m ≤ j ∧ x ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - j) ∧
        t = x ⊗ₜ[ℂ] loopV B α β ψ q}

private lemma tmul_loopV_mem_levelGe {B : Type*} [CommRing B] [Algebra ℂ B]
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ} {ψ : B →ₐ[ℂ] ℂ}
    {m j : ℕ} (hmj : m ≤ j) {x : IrreducibleHighestWeight φ}
    (hx : x ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - j)) (q : ℤ) :
    x ⊗ₜ[ℂ] loopV B α β ψ q ∈ levelGe B φ α β ψ m :=
  Submodule.subset_span ⟨j, q, x, hmj, hx, rfl⟩

private lemma lie_d_neg_mem_levelGe {B : Type*} [CommRing B] [Algebra ℂ B]
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ} (hβ : β ≠ 1) {ψ : B →ₐ[ℂ] ℂ}
    {m : ℕ} {r : ℤ} (hr : r < 0) (b : B) {w : TensorIrreducibleModule B φ α β ψ}
    (hw : w ∈ levelGe B φ α β ψ m) :
    ⁅d r b, w⁆ ∈ levelGe B φ α β ψ m := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨j, q, x, hmj, hx, rfl⟩
    rw [lie_tmul_tensor, lie_d_loopV_of_ne_one ψ hβ, TensorProduct.tmul_smul]
    refine add_mem ?_ (Submodule.smul_mem _ _ (tmul_loopV_mem_levelGe hmj hx (q + r)))
    set s : ℕ := (-r).toNat
    have hrs : r = -(s : ℤ) := by omega
    have hwt : ⁅d r b, x⁆ ∈
        weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - ((j + s : ℕ) : ℂ)) := by
      have h := lie_d_mem_weightSpace (n := r) (b := b) hx
      have heq : phiD0 φ - (j : ℂ) + (r : ℂ) = phiD0 φ - ((j + s : ℕ) : ℂ) := by
        rw [hrs]; push_cast; ring
      rwa [heq] at h
    exact tmul_loopV_mem_levelGe (by omega) hwt q
  · rw [lie_zero]; exact zero_mem _
  · intro _ _ _ _ ha hb; rw [lie_add]; exact add_mem ha hb
  · intro r₀ _ _ ha; rw [lie_smul]; exact Submodule.smul_mem _ r₀ ha

private lemma lie_negSubalgebra_mem_levelGe {B : Type*} [CommRing B] [Algebra ℂ B]
    {φ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ} (hβ : β ≠ 1) {ψ : B →ₐ[ℂ] ℂ}
    {m : ℕ} {z : LoopVirasoro B} (hz : z ∈ negSubalgebra B)
    {w : TensorIrreducibleModule B φ α β ψ} (hw : w ∈ levelGe B φ α β ψ m) :
    ⁅z, w⁆ ∈ levelGe B φ α β ψ m := by
  have hz' := mem_negSubalgebra.mp hz
  have hzsum : z = (toFinsupp z).1.sum d := by
    conv_lhs => rw [eq_sum_d_add_c z, hz'.2, c_zero, add_zero]
  rw [hzsum, Finsupp.sum, _root_.sum_lie]
  refine Submodule.sum_mem _ fun r hr ↦ ?_
  have hr_neg : r < 0 := by_contra fun h ↦
    (Finsupp.mem_support_iff.mp hr) (by rw [← modeCoeff_eq_toFinsupp]; exact hz'.1 r (by omega))
  exact lie_d_neg_mem_levelGe hβ hr_neg ((toFinsupp z).1 r) hw

private lemma highestWeightVec_tmul_loopV_notMem_levelGe_one
    {B : Type*} [CommRing B] [Algebra ℂ B]
    (φ : Module.Dual ℂ (zeroSubalgebra B)) {α β : ℂ} (ψ : B →ₐ[ℂ] ℂ)
    {l : ℤ} (hl : loopV B α β ψ l ≠ 0) :
    highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ l ∉ levelGe B φ α β ψ 1 := by
  intro hmem
  let equiv := AddEquiv.ofBijective
    (DirectSum.coeAddMonoidHom
      (fun j : ℕ ↦ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - j)))
    (isInternal_weightSpace_irreducibleHighestWeight_nat φ)
  have hequiv_smul : ∀ (r : ℂ) (y), equiv (r • y) = r • equiv y := fun r y ↦
    (DirectSum.coeLinearMap
      (fun j : ℕ ↦ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - j))).map_smul r y
  let p₀ : IrreducibleHighestWeight φ →ₗ[ℂ]
      weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - (0 : ℕ)) :=
    { toFun := fun x ↦ DirectSum.component ℂ ℕ
        (fun j : ℕ ↦ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - j)) 0 (equiv.symm x)
      map_add' := fun x y ↦ by simp
      map_smul' := fun r x ↦ by
        have h : equiv.symm (r • x) = r • equiv.symm x := equiv.injective (by
          rw [equiv.apply_symm_apply, hequiv_smul, equiv.apply_symm_apply])
        simp [h] }
  have hp₀_of_ge : ∀ {j : ℕ} (hj : 1 ≤ j) {x : IrreducibleHighestWeight φ}
      (hx : x ∈ weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - j)), p₀ x = 0 := by
    intro j hj x hx
    have hxj : equiv (DirectSum.of (fun k : ℕ ↦ weightSpace B (IrreducibleHighestWeight φ)
        (phiD0 φ - k)) j ⟨x, hx⟩) = x :=
      DirectSum.coeAddMonoidHom_of _ j ⟨x, hx⟩
    rw [← hxj]
    have hj0 : j ≠ 0 := by omega
    simp only [p₀, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.symm_apply_apply]
    rw [← DirectSum.lof_eq_of ℂ, DirectSum.component.of]
    exact dite_eq_right_iff.mpr (fun h ↦ absurd h hj0)
  have hp₀_hw :
      (p₀ (highestWeightVec φ) : IrreducibleHighestWeight φ) = highestWeightVec φ := by
    have hhw0 : highestWeightVec φ ∈
        weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - (0 : ℕ)) := by
      simpa using highestWeightVec_mem_weightSpace φ
    have hhw_eq : equiv (DirectSum.of (fun k : ℕ ↦ weightSpace B (IrreducibleHighestWeight φ)
        (phiD0 φ - k)) 0 ⟨highestWeightVec φ, hhw0⟩) = highestWeightVec φ :=
      DirectSum.coeAddMonoidHom_of _ 0 ⟨highestWeightVec φ, hhw0⟩
    conv_lhs => rw [← hhw_eq]
    simp only [p₀, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.symm_apply_apply]
    rw [← DirectSum.lof_eq_of ℂ, DirectSum.component.lof_self]
  let proj : TensorIrreducibleModule B φ α β ψ →ₗ[ℂ]
      weightSpace B (IrreducibleHighestWeight φ) (phiD0 φ - (0 : ℕ)) ⊗[ℂ]
        LoopIrreducibleIntermediate B α β ψ :=
    LinearMap.rTensor (LoopIrreducibleIntermediate B α β ψ) p₀
  have hle : levelGe B φ α β ψ 1 ≤ LinearMap.ker proj := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, q, x, hj, hx, rfl⟩
    simp [proj, hp₀_of_ge hj hx]
  have hproj0 : proj (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ l) = 0 := hle hmem
  have hsub :
      (Submodule.subtype _).rTensor (LoopIrreducibleIntermediate B α β ψ)
        (proj (highestWeightVec φ ⊗ₜ[ℂ] loopV B α β ψ l)) = 0 := by
    rw [hproj0, map_zero]
  simp only [proj, LinearMap.rTensor_tmul, Submodule.coe_subtype, hp₀_hw] at hsub
  exact tmul_ne_zero_of_ne_zero (highestWeightVec_ne_zero φ) hl hsub

private lemma image_tmul_loopV_eq_smul_highestWeightVec
    {B : Type*} [CommRing B] [Algebra ℂ B]
    {φ₁ φ₂ : Module.Dual ℂ (zeroSubalgebra B)} {α β : ℂ}
    (hα : 0 ≤ α.re ∧ α.re < 1) (hβ : β ≠ 1) {ψ : B →ₐ[ℂ] ℂ}
    (T : TensorIrreducibleModule B φ₁ α β ψ ≃ₗ⁅ℂ,LoopVirasoro B⁆
      TensorIrreducibleModule B φ₂ α β ψ) :
    ∀ {l : ℤ}, (α, β) ≠ (0, 0) ∨ l ≠ 0 →
      ∃ c₀ : ℂ, c₀ ≠ 0 ∧
        T (highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α β ψ l) =
          (c₀ • highestWeightVec φ₂) ⊗ₜ[ℂ] loopV B α β ψ l := by
  have h1_cond : (α, β) ≠ (0, 0) ∨ (1 : ℤ) ≠ 0 := Or.inr one_ne_zero
  obtain ⟨_, _, d₀, y₀, hy₀_wt, hy₀_ne, hT1⟩ := image_tmul_loopV_eq hα hβ hα hβ T h1_cond
  have hd_eq_all : ∀ {l : ℤ} (hl : (α, β) ≠ (0, 0) ∨ l ≠ 0),
      ∃ y : IrreducibleHighestWeight φ₂,
        y ∈ weightSpace B (IrreducibleHighestWeight φ₂) (phiD0 φ₂ - d₀) ∧ y ≠ 0 ∧
          T (highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α β ψ l) = y ⊗ₜ[ℂ] loopV B α β ψ l := by
    intro l hl
    obtain ⟨_, _, d, y, hy_wt, hy_ne, hTl⟩ := image_tmul_loopV_eq hα hβ hα hβ T hl
    have hloop1 : loopV B α β ψ 1 ≠ 0 :=
      loopV_ne_zero_of_ne_one ψ hβ (Or.inl (by simpa using add_pos_nat_ne_zero hα.1 1 one_pos))
    have hloop_l : loopV B α β ψ l ≠ 0 := by
      refine loopV_ne_zero_of_ne_one ψ hβ ?_
      by_cases hβ₀ : β = 0
      · left; intro h0
        obtain ⟨rfl, rfl⟩ := (add_int_eq_zero_iff_of_re hα l).mp h0
        exact hl.elim (fun h ↦ h (Prod.ext rfl hβ₀)) (· rfl)
      · exact Or.inr hβ₀
    have hhw0 : highestWeightVec φ₁ ∈
        weightSpace B (IrreducibleHighestWeight φ₁) (phiD0 φ₁ - (0 : ℕ)) := by
      simpa using highestWeightVec_mem_weightSpace φ₁
    have hw1 : T (highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α β ψ 1) ∈
        weightSpace B (TensorIrreducibleModule B φ₂ α β ψ) (phiD0 φ₁ + α + (1 : ℤ)) := by
      have h := lieModuleHom_map_mem_weightSpace T.toLieModuleHom
        (tmul_loopV_mem_weightSpace (α := α) (β := β) (ψ := ψ) (k := 1) hhw0)
      have heq : phiD0 φ₁ + α + (((1 : ℤ) - (0 : ℕ) : ℤ) : ℂ) = phiD0 φ₁ + α + (1 : ℤ) := by simp
      rwa [heq] at h
    rw [hT1] at hw1
    have hw1' : y₀ ⊗ₜ[ℂ] loopV B α β ψ 1 ∈
        weightSpace B (TensorIrreducibleModule B φ₂ α β ψ)
          (phiD0 φ₂ + α + ((1 - (d₀ : ℤ) : ℤ) : ℂ)) :=
      tmul_loopV_mem_weightSpace hy₀_wt
    have hw1_ne : y₀ ⊗ₜ[ℂ] loopV B α β ψ 1 ≠ 0 := tmul_ne_zero_of_ne_zero hy₀_ne hloop1
    have hwt1_eq : phiD0 φ₁ + α + (1 : ℤ) = phiD0 φ₂ + α + ((1 - (d₀ : ℤ) : ℤ) : ℂ) := by
      by_contra hne
      have hdisj :=
        iSupIndep_weightSpace B (TensorIrreducibleModule B φ₂ α β ψ) (phiD0 φ₁ + α + (1 : ℤ))
      have hle : weightSpace B (TensorIrreducibleModule B φ₂ α β ψ)
          (phiD0 φ₂ + α + ((1 - (d₀ : ℤ) : ℤ) : ℂ)) ≤
          ⨆ ν ≠ phiD0 φ₁ + α + (1 : ℤ), weightSpace B (TensorIrreducibleModule B φ₂ α β ψ) ν :=
        le_iSup₂ (f := fun ν (_ : ν ≠ phiD0 φ₁ + α + (1 : ℤ)) ↦
          weightSpace B (TensorIrreducibleModule B φ₂ α β ψ) ν) _ (Ne.symm hne)
      exact hw1_ne ((Submodule.mem_bot ℂ).mp ((disjoint_iff.mp hdisj).le ⟨hw1, hle hw1'⟩))
    have hwl : T (highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α β ψ l) ∈
        weightSpace B (TensorIrreducibleModule B φ₂ α β ψ) (phiD0 φ₁ + α + l) := by
      have h := lieModuleHom_map_mem_weightSpace T.toLieModuleHom
        (tmul_loopV_mem_weightSpace (α := α) (β := β) (ψ := ψ) (k := l) hhw0)
      have heq : phiD0 φ₁ + α + ((l - (0 : ℕ) : ℤ) : ℂ) = phiD0 φ₁ + α + l := by simp
      rwa [heq] at h
    rw [hTl] at hwl
    have hwl' : y ⊗ₜ[ℂ] loopV B α β ψ l ∈
        weightSpace B (TensorIrreducibleModule B φ₂ α β ψ)
          (phiD0 φ₂ + α + ((l - (d : ℤ) : ℤ) : ℂ)) :=
      tmul_loopV_mem_weightSpace hy_wt
    have hwl_ne : y ⊗ₜ[ℂ] loopV B α β ψ l ≠ 0 := tmul_ne_zero_of_ne_zero hy_ne hloop_l
    have hwtl_eq : phiD0 φ₁ + α + l = phiD0 φ₂ + α + ((l - (d : ℤ) : ℤ) : ℂ) := by
      by_contra hne
      have hdisj := iSupIndep_weightSpace B (TensorIrreducibleModule B φ₂ α β ψ) (phiD0 φ₁ + α + l)
      have hle : weightSpace B (TensorIrreducibleModule B φ₂ α β ψ)
          (phiD0 φ₂ + α + ((l - (d : ℤ) : ℤ) : ℂ)) ≤
          ⨆ ν ≠ phiD0 φ₁ + α + l, weightSpace B (TensorIrreducibleModule B φ₂ α β ψ) ν :=
        le_iSup₂ (f := fun ν (_ : ν ≠ phiD0 φ₁ + α + l) ↦
          weightSpace B (TensorIrreducibleModule B φ₂ α β ψ) ν) _ (Ne.symm hne)
      exact hwl_ne ((Submodule.mem_bot ℂ).mp ((disjoint_iff.mp hdisj).le ⟨hwl, hle hwl'⟩))
    have hd_cast : (d : ℂ) = (d₀ : ℂ) := by
      push_cast at hwt1_eq hwtl_eq
      have hsub : (d : ℂ) - (d₀ : ℂ) = 0 := by linear_combination hwtl_eq - hwt1_eq
      exact sub_eq_zero.mp hsub
    have hd_eq : d = d₀ := Nat.cast_injective hd_cast
    subst hd_eq
    exact ⟨y, hy_wt, hy_ne, hTl⟩
  have hd₀_zero : d₀ = 0 := by
    by_contra hd₀_ne
    have hd₀_ge : 1 ≤ d₀ := Nat.one_le_iff_ne_zero.mpr hd₀_ne
    have hbase_all : ∀ l : ℤ,
        T (highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α β ψ l) ∈ levelGe B φ₂ α β ψ 1 := by
      intro l
      by_cases hl : (α, β) ≠ (0, 0) ∨ l ≠ 0
      · obtain ⟨y, hy_wt, _, hTl⟩ := hd_eq_all hl
        rw [hTl]
        exact tmul_loopV_mem_levelGe hd₀_ge hy_wt l
      · push Not at hl
        rcases hl with ⟨h00, rfl⟩
        have hα0 : α = 0 := congrArg Prod.fst h00
        have hβ0 : β = 0 := congrArg Prod.snd h00
        subst hα0 hβ0
        simp [zero_mem]
    have hstep_u : ∀ (u : UniversalEnvelopingAlgebra ℂ (negSubalgebra B))
        (a : IrreducibleHighestWeight φ₁),
        (∀ l : ℤ, T (a ⊗ₜ[ℂ] loopV B α β ψ l) ∈ levelGe B φ₂ α β ψ 1) →
        ∀ l : ℤ,
          T ((TauCeti.UniversalEnvelopingAlgebra.representation ℂ (LoopVirasoro B)
              (IrreducibleHighestWeight φ₁)
              (TauCeti.UniversalEnvelopingAlgebra.map ℂ (negSubalgebra B).incl u) a) ⊗ₜ[ℂ]
            loopV B α β ψ l) ∈ levelGe B φ₂ α β ψ 1 := by
      intro u
      induction u using TauCeti.UniversalEnvelopingAlgebra.induction_ι with
      | ι z =>
        intro a ha l
        rw [TauCeti.UniversalEnvelopingAlgebra.map_ι,
          TauCeti.UniversalEnvelopingAlgebra.representation_ι_apply]
        change T (⁅(z : LoopVirasoro B), a⁆ ⊗ₜ[ℂ] loopV B α β ψ l) ∈ levelGe B φ₂ α β ψ 1
        have hleib : ⁅(z : LoopVirasoro B), a⁆ ⊗ₜ[ℂ] loopV B α β ψ l =
            ⁅(z : LoopVirasoro B), a ⊗ₜ[ℂ] loopV B α β ψ l⁆ -
              a ⊗ₜ[ℂ] ⁅(z : LoopVirasoro B), loopV B α β ψ l⁆ := by
          rw [lie_tmul_tensor, add_sub_cancel_right]
        rw [hleib, map_sub, equiv_map_lie]
        refine sub_mem (lie_negSubalgebra_mem_levelGe hβ z.2 (ha l)) ?_
        have hz' := mem_negSubalgebra.mp z.2
        have hzsum : (z : LoopVirasoro B) = (toFinsupp (z : LoopVirasoro B)).1.sum d := by
          conv_lhs => rw [eq_sum_d_add_c (z : LoopVirasoro B), hz'.2, c_zero, add_zero]
        rw [hzsum, Finsupp.sum, _root_.sum_lie, TensorProduct.tmul_sum, map_sum]
        refine Submodule.sum_mem _ fun r _ ↦ ?_
        rw [lie_d_loopV_of_ne_one ψ hβ, TensorProduct.tmul_smul, map_smul]
        exact Submodule.smul_mem _ _ (ha (l + r))
      | algebraMap r =>
        intro a ha l
        rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply,
          TensorProduct.smul_tmul, TensorProduct.tmul_smul, map_smul]
        exact Submodule.smul_mem _ r (ha l)
      | add u₁ u₂ ih₁ ih₂ =>
        intro a ha l
        rw [map_add, map_add, LinearMap.add_apply, TensorProduct.add_tmul, map_add]
        exact add_mem (ih₁ a ha l) (ih₂ a ha l)
      | mul u₁ u₂ ih₁ ih₂ =>
        intro a ha l
        rw [map_mul, map_mul, mul_apply_eq_comp]
        exact ih₁ _ (ih₂ a ha) l
    have hrange : ∀ z : TensorIrreducibleModule B φ₁ α β ψ,
        T z ∈ levelGe B φ₂ α β ψ 1 := by
      intro z
      refine TensorProduct.inductionOn z (fun a b ↦ ?_) (fun _ _ ha hb ↦ by
        rw [map_add]; exact add_mem ha hb)
      obtain ⟨u, rfl⟩ := exists_u_neg_smul_highestWeightVec φ₁ a
      rw [← (loopBasis α β ψ).linearCombination_repr b, Finsupp.linearCombination_apply,
        Finsupp.sum, TensorProduct.tmul_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rw [TensorProduct.tmul_smul, loopBasis_apply, map_smul]
      exact Submodule.smul_mem _ _ (hstep_u u (highestWeightVec φ₁) hbase_all j.1)
    have hloop1 : loopV B α β ψ 1 ≠ 0 :=
      loopV_ne_zero_of_ne_one ψ hβ (Or.inl (by simpa using add_pos_nat_ne_zero hα.1 1 one_pos))
    have hmem1 := hrange (T.symm (highestWeightVec φ₂ ⊗ₜ[ℂ] loopV B α β ψ 1))
    rw [T.apply_symm_apply] at hmem1
    exact highestWeightVec_tmul_loopV_notMem_levelGe_one φ₂ ψ hloop1 hmem1
  intro l hl
  obtain ⟨y, hy_wt, hy_ne, hTl⟩ := hd_eq_all hl
  rw [hd₀_zero, Nat.cast_zero, sub_zero, weightSpace_irreducibleHighestWeight_zero φ₂,
    Submodule.mem_span_singleton] at hy_wt
  obtain ⟨c₀, rfl⟩ := hy_wt
  exact ⟨c₀, fun hc0 ↦ hy_ne (by simp [hc0]), hTl⟩

/-- **Theorem 4.1**: Under `0 ≤ Re(αᵢ) < 1` and `βᵢ ≠ 1` (`i = 1, 2`),
`V^{φ₁}_{α₁, β₁, ψ₁} ≃ V^{φ₂}_{α₂, β₂, ψ₂}` as `LoopVirasoro B`-modules if and only if
`ψ₁ = ψ₂`, `φ₁ = φ₂`, `α₁ = α₂`, and `β₁ = β₂`. -/
theorem nonempty_lieModuleEquiv_iff
    {B : Type*} [CommRing B] [Algebra ℂ B]
    {φ₁ φ₂ : Module.Dual ℂ (zeroSubalgebra B)} {α₁ β₁ α₂ β₂ : ℂ}
    (hα₁ : 0 ≤ α₁.re ∧ α₁.re < 1) (hβ₁ : β₁ ≠ 1)
    (hα₂ : 0 ≤ α₂.re ∧ α₂.re < 1) (hβ₂ : β₂ ≠ 1)
    {ψ₁ ψ₂ : B →ₐ[ℂ] ℂ} :
    Nonempty (TensorIrreducibleModule B φ₁ α₁ β₁ ψ₁ ≃ₗ⁅ℂ,LoopVirasoro B⁆
      TensorIrreducibleModule B φ₂ α₂ β₂ ψ₂) ↔
      ψ₁ = ψ₂ ∧ φ₁ = φ₂ ∧ α₁ = α₂ ∧ β₁ = β₂ := by
  refine ⟨fun hiso ↦ ?_, by
    rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨LieModuleEquiv.refl⟩⟩
  have hψ : ψ₁ = ψ₂ := eval_eq_of_nonempty_lieModuleEquiv hα₁ hβ₁ hα₂ hβ₂ hiso
  subst hψ
  obtain ⟨T⟩ := hiso
  obtain ⟨hα, hβ, _⟩ := image_tmul_loopV_eq hα₁ hβ₁ hα₂ hβ₂ T (Or.inr one_ne_zero)
  subst hα hβ
  obtain ⟨c₀, hc_ne, hT1⟩ :=
    image_tmul_loopV_eq_smul_highestWeightVec hα₁ hβ₁ T (Or.inr one_ne_zero)
  have hloop1 : loopV B α₁ β₁ ψ₁ 1 ≠ 0 :=
    loopV_ne_zero_of_ne_one ψ₁ hβ₁ (Or.inl (by simpa using add_pos_nat_ne_zero hα₁.1 1 one_pos))
  have hv1_ne : highestWeightVec φ₂ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ₁ 1 ≠ 0 :=
    tmul_ne_zero_of_ne_zero (highestWeightVec_ne_zero φ₂) hloop1
  have hd0_eq : ∀ b : B,
      φ₁ ⟨d 0 b, d_zero_mem_zeroSubalgebra b⟩ = φ₂ ⟨d 0 b, d_zero_mem_zeroSubalgebra b⟩ := by
    intro b
    have hL : T ⁅d 0 b, highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ₁ 1⁆ =
        ((φ₁ ⟨d 0 b, d_zero_mem_zeroSubalgebra b⟩ + ψ₁ b * (α₁ + 1)) * c₀) •
          (highestWeightVec φ₂ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ₁ 1) := by
      rw [lie_tmul_tensor, lie_d_zero_highestWeightVec, lie_d_zero_loopV,
        TensorProduct.smul_tmul, ← TensorProduct.tmul_add, ← add_smul, TensorProduct.tmul_smul,
        map_smul, hT1, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
      congr 1; ring
    have hR : ⁅d 0 b, T (highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ₁ 1)⁆ =
        ((φ₂ ⟨d 0 b, d_zero_mem_zeroSubalgebra b⟩ + ψ₁ b * (α₁ + 1)) * c₀) •
          (highestWeightVec φ₂ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ₁ 1) := by
      rw [hT1, TensorProduct.smul_tmul, TensorProduct.tmul_smul, lie_smul, lie_tmul_tensor,
        lie_d_zero_highestWeightVec, lie_d_zero_loopV, TensorProduct.smul_tmul,
        ← TensorProduct.tmul_add, ← add_smul, TensorProduct.tmul_smul, smul_smul]
      congr 1; ring
    have heq := (T.toLieModuleHom.map_lie (d 0 b) _).symm.trans hL |>.symm.trans hR
    have hscal := smul_left_injective ℂ hv1_ne heq
    exact add_right_cancel (mul_right_cancel₀ hc_ne hscal)
  have hc_eq : ∀ b : B,
      φ₁ ⟨c b, c_mem_zeroSubalgebra b⟩ = φ₂ ⟨c b, c_mem_zeroSubalgebra b⟩ := by
    intro b
    have hL : T ⁅c b, highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ₁ 1⁆ =
        (φ₁ ⟨c b, c_mem_zeroSubalgebra b⟩ * c₀) •
          (highestWeightVec φ₂ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ₁ 1) := by
      rw [lie_tmul_tensor, lie_c_highestWeightVec, lie_c_loopV,
        TensorProduct.tmul_zero, add_zero, TensorProduct.smul_tmul, TensorProduct.tmul_smul,
        map_smul, hT1, TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
    have hR : ⁅c b, T (highestWeightVec φ₁ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ₁ 1)⁆ =
        (φ₂ ⟨c b, c_mem_zeroSubalgebra b⟩ * c₀) •
          (highestWeightVec φ₂ ⊗ₜ[ℂ] loopV B α₁ β₁ ψ₁ 1) := by
      rw [hT1, TensorProduct.smul_tmul, TensorProduct.tmul_smul, lie_smul, lie_tmul_tensor,
        lie_c_highestWeightVec, lie_c_loopV, TensorProduct.tmul_zero, add_zero,
        TensorProduct.smul_tmul, TensorProduct.tmul_smul, smul_smul]
      congr 1; ring
    have heq := (T.toLieModuleHom.map_lie (c b) _).symm.trans hL |>.symm.trans hR
    have hscal := smul_left_injective ℂ hv1_ne heq
    exact mul_right_cancel₀ hc_ne hscal
  refine ⟨rfl, ?_, rfl, rfl⟩
  ext z
  have hz_eq : z =
      ⟨d 0 (modeCoeff 0 z.1), d_zero_mem_zeroSubalgebra _⟩ +
        ⟨c (centralCoeff z.1), c_mem_zeroSubalgebra _⟩ := by
    refine Subtype.ext (ext (fun n ↦ ?_) (by simp))
    by_cases hn : n = 0
    · subst hn; simp
    · simp [hn, mem_zeroSubalgebra.mp z.2 n hn]
  rw [hz_eq, map_add, map_add, hd0_eq, hc_eq]

/-- **Remark 4.1**: Distinct parameter quadruples `(ψ, φ, α, β)` with `0 ≤ Re(α) < 1` and `β ≠ 1`
yield non-isomorphic `LoopVirasoro B`-modules `V^φ_{α, β, ψ}`. -/
theorem not_nonempty_lieModuleEquiv_of_ne
    {B : Type*} [CommRing B] [Algebra ℂ B]
    {φ₁ φ₂ : Module.Dual ℂ (zeroSubalgebra B)} {α₁ β₁ α₂ β₂ : ℂ}
    (hα₁ : 0 ≤ α₁.re ∧ α₁.re < 1) (hβ₁ : β₁ ≠ 1)
    (hα₂ : 0 ≤ α₂.re ∧ α₂.re < 1) (hβ₂ : β₂ ≠ 1)
    {ψ₁ ψ₂ : B →ₐ[ℂ] ℂ}
    (hne : ψ₁ ≠ ψ₂ ∨ φ₁ ≠ φ₂ ∨ α₁ ≠ α₂ ∨ β₁ ≠ β₂) :
    ¬ Nonempty (TensorIrreducibleModule B φ₁ α₁ β₁ ψ₁ ≃ₗ⁅ℂ,LoopVirasoro B⁆
      TensorIrreducibleModule B φ₂ α₂ β₂ ψ₂) := by
  rw [nonempty_lieModuleEquiv_iff hα₁ hβ₁ hα₂ hβ₂]
  tauto

end Theorem41

/-! ### 3. Intended-Domain Non-Vacuity on `B = Polynomial ℂ` -/

section NonVacuity

/-- Evaluation character `Polynomial.aeval a : Polynomial ℂ →ₐ[ℂ] ℂ` at `a : ℂ`. -/
noncomputable def polyEvalCharacter (a : ℂ) : Polynomial ℂ →ₐ[ℂ] ℂ :=
  Polynomial.aeval a

/-- Linear functional on `zeroSubalgebra (Polynomial ℂ)` evaluating `d 0 p` at `p(1)` scaled by `u`
and `c q` at `q(1)` scaled by `v`, hence vanishing on `d 0 (p * (X - 1))`. -/
noncomputable def polyZeroDual (u v : ℂ) : Module.Dual ℂ (zeroSubalgebra (Polynomial ℂ)) where
  toFun z :=
    u * Polynomial.aeval (1 : ℂ) (modeCoeff 0 z.1) +
      v * Polynomial.aeval (1 : ℂ) (centralCoeff z.1)
  map_add' x y := by simp; ring
  map_smul' r x := by simp; ring

/-- Intended-domain non-vacuity on the concrete non-local commutative `ℂ`-algebra
`B = Polynomial ℂ`: there exist a non-unit `b = X - 1`, an evaluation character
`ψ = polyEvalCharacter 0` with `ψ b ≠ 0`, parameters `(α, β) = (1/2, 1/3)` with `0 ≤ Re(α) < 1`,
`β ≠ 1`, `α ± β ∉ ℤ`, and a `ℂ`-indexed family of nontrivial modules
`TensorIrreducibleModule (Polynomial ℂ) (polyZeroDual u 0) (1/2) (1/3) (polyEvalCharacter 0)`
whose functionals vanish on `d 0 (p * b)` for all `p : Polynomial ℂ` and which are pairwise
non-isomorphic for `u₁ ≠ u₂`. -/
theorem exists_nonisomorphic_tensorIrreducibleModules :
    ∃ (b : Polynomial ℂ) (ψ : Polynomial ℂ →ₐ[ℂ] ℂ) (α β : ℂ)
      (φ : ℂ → Module.Dual ℂ (zeroSubalgebra (Polynomial ℂ))),
      ¬ IsUnit b ∧
        ψ b ≠ 0 ∧
        (0 ≤ α.re ∧ α.re < 1) ∧
        β ≠ 1 ∧
        (∀ m : ℤ, α + β ≠ (m : ℂ) ∧ α - β ≠ (m : ℂ)) ∧
        (∀ u : ℂ, ∀ p : Polynomial ℂ,
          φ u ⟨d 0 (p * b), d_zero_mem_zeroSubalgebra _⟩ = 0) ∧
        (∀ u : ℂ,
          Nontrivial (TensorIrreducibleModule (Polynomial ℂ) (φ u) α β ψ)) ∧
        (∀ {u₁ u₂ : ℂ}, u₁ ≠ u₂ →
          ¬ Nonempty
            (TensorIrreducibleModule (Polynomial ℂ) (φ u₁) α β ψ ≃ₗ⁅ℂ,LoopVirasoro (Polynomial ℂ)⁆
              TensorIrreducibleModule (Polynomial ℂ) (φ u₂) α β ψ)) := by
  refine ⟨Polynomial.X - Polynomial.C 1, polyEvalCharacter 0, (1 / 2 : ℂ), (1 / 3 : ℂ),
    fun u ↦ polyZeroDual u 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hu
    have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [Polynomial.natDegree_X_sub_C] at hdeg
    exact one_ne_zero hdeg
  · simp [polyEvalCharacter]
  · norm_num
  · norm_num
  · intro m
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hre := congrArg Complex.re h
      norm_num at hre
      have hm1 : (0 : ℤ) < m := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
      have hm2 : m < (1 : ℤ) := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
      omega
    · have hre := congrArg Complex.re h
      norm_num at hre
      have hm1 : (0 : ℤ) < m := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
      have hm2 : m < (1 : ℤ) := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
      omega
  · intro u p
    simp [polyZeroDual]
  · intro u
    refine ⟨⟨highestWeightVec (polyZeroDual u 0) ⊗ₜ[ℂ]
      loopV (Polynomial ℂ) (1 / 2) (1 / 3) (polyEvalCharacter 0) 0, 0, ?_⟩⟩
    have hloop0 : loopV (Polynomial ℂ) (1 / 2) (1 / 3) (polyEvalCharacter 0) 0 ≠ 0 :=
      loopV_ne_zero_of_ne_one _ (by norm_num) (Or.inr (by norm_num))
    exact tmul_ne_zero_of_ne_zero (highestWeightVec_ne_zero _) hloop0
  · intro u₁ u₂ hu
    refine not_nonempty_lieModuleEquiv_of_ne (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (Or.inr (Or.inl fun hφ ↦ hu ?_))
    have heval := congrArg (fun f : Module.Dual ℂ (zeroSubalgebra (Polynomial ℂ)) ↦
      f ⟨d₁ (Polynomial ℂ) 0, d₁_zero_mem_zeroSubalgebra _⟩) hφ
    simpa [polyZeroDual, d₁_def] using heval

end NonVacuity

/-! ### 4. Compiling Counterexamples (`README.md#formalization-notes`) -/

section SourceErrata

/-- **Formalization Note 1 (Lemma 2.1, part 2, line 115)**: Disproves the literal conjunction
"`α ∉ ℤ` and `β ∉ {0, 1}`" in Lemma 2.1(2) by exhibiting irreducible intermediate series modules
`V_{0, 2}` (where `α = 0 ∈ ℤ`) and `V_{1/2, 0}` (where `β = 0 ∈ {0, 1}`). -/
theorem erratum_lemma_2_1_part_2_counterexample :
    LieModule.IsIrreducible ℂ (Virasoro ℂ) (Virasoro.IntermediateSeries ℂ 0 2) ∧
      LieModule.IsIrreducible ℂ (Virasoro ℂ) (Virasoro.IntermediateSeries ℂ (1 / 2 : ℂ) 0) := by
  refine ⟨(intermediate_isIrreducible_iff 0 2).mpr (Or.inr ⟨by norm_num, by norm_num⟩),
    (intermediate_isIrreducible_iff (1 / 2 : ℂ) 0).mpr (Or.inl fun m h ↦ ?_)⟩
  have hre := congrArg Complex.re h
  norm_num at hre
  have hm1 : (0 : ℤ) < m := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  have hm2 : m < (1 : ℤ) := (Int.cast_lt (R := ℝ)).mp (by push_cast; linarith)
  omega

/-- **Formalization Note 2 (Proposition 3.1, Eq. `(3.2)`, lines 171–175)**: Disproves the assertion
that Eq. `(3.2)` has only finitely many solutions for `n` by showing that for `(α, β) = (0, 0)`,
`m = -1`, and `i = 1`, both sides vanish identically for every `n : ℕ`. -/
theorem erratum_eq_3_2_counterexample :
    ∀ n : ℕ,
      ((0 : ℂ) + (1 : ℕ) + (-1 : ℤ) + 2 * n * (0 : ℂ)) *
        ((0 : ℂ) + (-1 : ℤ) + n * (0 : ℂ)) *
        ((0 : ℂ) + n + (-1 : ℤ) + n * (0 : ℂ)) =
      ((0 : ℂ) + (-1 : ℤ) + 2 * n * (0 : ℂ)) *
        ((0 : ℂ) + (1 : ℕ) + (-1 : ℤ) + n * (0 : ℂ)) *
        ((0 : ℂ) + (1 : ℕ) + n + (-1 : ℤ) + n * (0 : ℂ)) := by
  intro n
  push_cast
  ring

end SourceErrata

end Papers.arxiv_2112_13525
