module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. P. Sowa, J. Fransson, "Solving the
   Bose-Hubbard model in new ways", arXiv:2106.09324 (v3), https://arxiv.org/abs/2106.09324,
   DOI: https://doi.org/10.22331/q-2022-06-02-728. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09324.KastrupModel
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Fourier Equivalence of the Kastrup Model and Tensor-Product Decomposition

Completes Subsection 4.2 (`diagram`, `circ_observ`, `Ks_coord`, `pmcoord`, `creat-annihil`,
lines 422–490) of Sowa & Fransson (`arXiv:2106.09324v3`) under standard Lean axioms:

1. **Coprime-fiber and single-mode intertwining**: `hardyModeFiberEmbed` and `hardyCoreEmbed`
   embed `HardyCore` along $m p^{\mathbb{N}}$ ($p \nmid m$), match `singlePrimeHardyEmbed` under
   `heckeSubspaceEquivArithmetic` at $m = 1$, and intertwine all seven Kastrup/bosonic operators.
2. **Multi-prime tensor-product decomposition**: `hardyProdBasis` and `hardyTensorEmbed` embed
   $\bigotimes_{p \in S} H_2(U(1))$ into `ArithmeticCore` and `heckeProductSubspace`, factorize on
   `DualTorus`, preserve the product inner product, and span dense subspaces.
3. **Toeplitz realization**: `hardyNumOp` realizes $\frac{1}{2\pi i}\partial_\mu$ on `HardyCore`,
   and `TauCeti.toeplitz` realizes `hardyRightShiftOp`, `hardyLeftShiftOp`, `hardyCosOp`, and
   `hardySinOp` matching `kastrupK0`, `kastrupPlus`, `kastrupMinus`, `kastrupK1`, and `kastrupK2`.
-/

public section

namespace Papers.arxiv_2106_09324

open Complex MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

section SharedHelpers

private lemma hardy_embed_lhom_ext {f g : HardyCore →ₗ[ℂ] ArithmeticCore}
    (h : ∀ n : ℕ, f (Finsupp.single n 1) = g (Finsupp.single n 1)) : f = g :=
  (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).ext fun n ↦ by
    simpa [Finsupp.coe_basisSingleOne] using h n

private lemma mul_prime_pow_injective (p : Nat.Primes) (m : ℕ+) :
    Function.Injective fun k : ℕ ↦ m * (p : ℕ+) ^ k := fun j k h ↦
  (Nat.pow_right_injective p.prop.two_le) (Nat.eq_of_mul_eq_mul_left m.pos (by
    simpa [PNat.mul_coe, PNat.pow_coe, Nat.Primes.coe_pnat_nat] using congrArg PNat.val h))

private lemma pnatEquivPrimeFinsupp_pow (p : Nat.Primes) (k : ℕ) :
    pnatEquivPrimeFinsupp ((p : ℕ+) ^ k) = Finsupp.single p k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, pnatEquivPrimeFinsupp_mul, ih, pnatEquivPrimeFinsupp_prime,
        ← Finsupp.single_add]

private lemma pnatEquivPrimeFinsupp_prod_pow (s : Finset Nat.Primes) (k : Nat.Primes → ℕ) :
    pnatEquivPrimeFinsupp (∏ p ∈ s, (p : ℕ+) ^ k p) = ∑ p ∈ s, Finsupp.single p (k p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
      rw [Finset.prod_insert hp, pnatEquivPrimeFinsupp_mul, ih, Finset.sum_insert hp,
        pnatEquivPrimeFinsupp_pow]

private lemma primeMult_mul_prime_pow (p : Nat.Primes) {m : ℕ+} (hm : ¬ (p : ℕ) ∣ (m : ℕ))
    (k : ℕ) : primeMult p (m * (p : ℕ+) ^ k) = k := by
  rw [primeMult_mul, primeMult_eq_zero_of_not_dvd hm, zero_add, ← pnatEquivPrimeFinsupp_apply,
    pnatEquivPrimeFinsupp_pow, Finsupp.single_eq_same]

private lemma primeMult_prod_prime_pow {S : Finset Nat.Primes} (k : S → ℕ) (q : S) :
    primeMult q.1 (∏ p : S, (p.1 : ℕ+) ^ (k p)) = k q := by
  classical
  have h : ∀ s : Finset S, primeMult q.1 (∏ p ∈ s, (p.1 : ℕ+) ^ (k p)) =
      ∑ p ∈ s, if p = q then k p else 0 := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert p s hp ih =>
        rw [Finset.prod_insert hp, primeMult_mul, ih, Finset.sum_insert hp,
          ← pnatEquivPrimeFinsupp_apply, pnatEquivPrimeFinsupp_pow, Finsupp.single_apply]
        by_cases hpq : p = q
        · subst hpq; simp
        · have hne : p.1 ≠ q.1 := fun h ↦ hpq (Subtype.ext h); simp [hpq, hne]
  simpa using h Finset.univ

private lemma prod_prime_pow_injective (S : Finset Nat.Primes) :
    Function.Injective (fun k : S → ℕ ↦ ∏ p : S, (p.1 : ℕ+) ^ (k p)) := fun k₁ k₂ h ↦ by
  dsimp only at h
  exact funext fun q ↦ by rw [← primeMult_prod_prime_pow k₁ q, h, primeMult_prod_prime_pow k₂ q]

private lemma coe_fn_finset_sum_L2 {ι : Type*} (s : Finset ι) (F : ι → L2DualTorus) :
    ((∑ i ∈ s, F i : L2DualTorus) : DualTorus → ℂ) =ᵐ[dVecMu]
      fun χ ↦ ∑ i ∈ s, (F i : DualTorus → ℂ) χ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Lp.coeFn_zero ℂ 2 dVecMu
  | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      filter_upwards [Lp.coeFn_add (F i) (∑ j ∈ s, F j), ih] with χ h1 h2; rw [h1, Pi.add_apply, h2]

private lemma circle_coe_prod {ι : Type*} (s : Finset ι) (z : ι → Circle) :
    ((∏ i ∈ s, z i : Circle) : ℂ) = ∏ i ∈ s, (z i : ℂ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => rw [Finset.prod_insert hi, Circle.coe_mul, ih, Finset.prod_insert hi]

private lemma prod_sum_piFinset {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ι → Finset ℕ) (g : ι → ℕ → ℂ) :
    ∏ i : ι, ∑ j ∈ t i, g i j = ∑ k ∈ Fintype.piFinset t, ∏ i : ι, g i (k i) := by
  rw [Finset.prod_sum (Finset.univ : Finset ι) t g]
  exact Finset.sum_bij (fun k _ i ↦ k i (Finset.mem_univ i))
    (fun k hk ↦ Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_pi.mp hk i (Finset.mem_univ i))
    (fun _ _ _ _ h ↦ by funext i hi; exact congrFun h i)
    (fun k hk ↦ ⟨fun i _ ↦ k i, Finset.mem_pi.mpr fun i _ ↦ Fintype.mem_piFinset.mp hk i, rfl⟩)
    (fun k _ ↦ Finset.prod_attach _ fun i ↦ g i (k i (Finset.mem_univ i)))

private lemma kastrupK1_eq_half_sum : kastrupK1 = (1 / 2 : ℂ) • (kastrupPlus + kastrupMinus) := by
  rw [kastrupPlus_def, kastrupMinus_def]; module

private lemma kastrupK2_eq_neg_half_I_sub :
    kastrupK2 = (-(Complex.I / 2)) • (kastrupPlus - kastrupMinus) := by
  rw [kastrupPlus_def, kastrupMinus_def,
    show kastrupK1 + Complex.I • kastrupK2 - (kastrupK1 - Complex.I • kastrupK2) =
      (2 * Complex.I) • kastrupK2 by module, smul_smul,
    show -(Complex.I / 2) * (2 * Complex.I) = 1 by linear_combination -Complex.I_mul_I, one_smul]

end SharedHelpers

/-! ### 1. Coprime-Fiber and Single-Mode Intertwining -/

section ModeFiberIntertwining

/-- Isometric embedding of `HardyCore` into `ArithmeticCore` along `m * p ^ k` ($p \nmid m$). -/
noncomputable def hardyModeFiberEmbed (p : Nat.Primes) (m : ℕ+)
    (_hm : ¬ (p : ℕ) ∣ (m : ℕ)) : HardyCore →ₗ[ℂ] ArithmeticCore :=
  (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ fun k ↦ Finsupp.single (m * (p : ℕ+) ^ k) 1

theorem hardyModeFiberEmbed_def (p : Nat.Primes) (m : ℕ+) (hm : ¬ (p : ℕ) ∣ (m : ℕ)) :
    hardyModeFiberEmbed p m hm = (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ
      fun k ↦ Finsupp.single (m * (p : ℕ+) ^ k) 1 := by rfl

/-- Single-prime embedding of `HardyCore` into `ArithmeticCore` along `p ^ k` ($m = 1$). -/
noncomputable def hardyCoreEmbed (p : Nat.Primes) : HardyCore →ₗ[ℂ] ArithmeticCore :=
  hardyModeFiberEmbed p 1 p.prop.not_dvd_one

theorem hardyCoreEmbed_def (p : Nat.Primes) :
    hardyCoreEmbed p = hardyModeFiberEmbed p 1 p.prop.not_dvd_one := by rfl

theorem hardyModeFiberEmbed_single_one (p : Nat.Primes) (m : ℕ+)
    (hm : ¬ (p : ℕ) ∣ (m : ℕ)) (k : ℕ) :
    hardyModeFiberEmbed p m hm (Finsupp.single k 1) = Finsupp.single (m * (p : ℕ+) ^ k) 1 := by
  change hardyModeFiberEmbed p m hm (Finsupp.basisSingleOne k) = _
  rw [hardyModeFiberEmbed_def, Module.Basis.constr_basis]

@[simp] theorem hardyModeFiberEmbed_single (p : Nat.Primes) (m : ℕ+)
    (hm : ¬ (p : ℕ) ∣ (m : ℕ)) (k : ℕ) (c : ℂ) :
    hardyModeFiberEmbed p m hm (Finsupp.single k c) = Finsupp.single (m * (p : ℕ+) ^ k) c := by
  rw [show Finsupp.single k c = c • Finsupp.single k (1 : ℂ) by simp, map_smul,
    hardyModeFiberEmbed_single_one, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem hardyCoreEmbed_single_one (p : Nat.Primes) (k : ℕ) :
    hardyCoreEmbed p (Finsupp.single k 1) = Finsupp.single ((p : ℕ+) ^ k) 1 := by
  rw [hardyCoreEmbed_def, hardyModeFiberEmbed_single_one p 1 p.prop.not_dvd_one k, one_mul]

@[simp] theorem hardyCoreEmbed_single (p : Nat.Primes) (k : ℕ) (c : ℂ) :
    hardyCoreEmbed p (Finsupp.single k c) = Finsupp.single ((p : ℕ+) ^ k) c := by
  rw [hardyCoreEmbed_def, hardyModeFiberEmbed_single p 1 p.prop.not_dvd_one k c, one_mul]

@[simp] theorem hardyModeFiberEmbed_apply_mul_pow (p : Nat.Primes) (m : ℕ+)
    (hm : ¬ (p : ℕ) ∣ (m : ℕ)) (f : HardyCore) (k : ℕ) :
    hardyModeFiberEmbed p m hm f (m * (p : ℕ+) ^ k) = f k := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add j a f' _ _ ih =>
      rw [map_add, Finsupp.add_apply, hardyModeFiberEmbed_single, ih, Finsupp.add_apply,
        Finsupp.single_apply, Finsupp.single_apply]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : m * (p : ℕ+) ^ j ≠ m * (p : ℕ+) ^ k :=
          fun h ↦ hjk (mul_prime_pow_injective p m h)
        simp [hjk, hne]

theorem hardyModeFiberEmbed_injective (p : Nat.Primes) (m : ℕ+) (hm : ¬ (p : ℕ) ∣ (m : ℕ)) :
    Function.Injective (hardyModeFiberEmbed p m hm) := fun f g h ↦ by
  ext k; simpa using congrArg (fun v : ArithmeticCore ↦ v (m * (p : ℕ+) ^ k)) h

/-- Under `heckeSubspaceEquivArithmetic`, `hardyCoreEmbed p` matches `singlePrimeHardyEmbed p`.
-/
theorem heckeSubspaceEquivArithmetic_hardyCoreEmbed (p : Nat.Primes) (f : HardyCore) :
    heckeSubspaceEquivArithmetic (coreToHilbert (hardyCoreEmbed p f)) =
      singlePrimeHardyEmbed p (hardyCoreToSpace f) := by
  let L : HardyCore →ₗ[ℂ] heckeProductSubspace :=
    heckeSubspaceEquivArithmetic.toLinearMap ∘ₗ coreToHilbert ∘ₗ hardyCoreEmbed p
  let R : HardyCore →ₗ[ℂ] heckeProductSubspace :=
    (singlePrimeHardyEmbed p).toLinearMap ∘ₗ hardyCoreToSpace
  suffices h : L = R from congrArg (fun T : HardyCore →ₗ[ℂ] heckeProductSubspace ↦ T f) h
  refine (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).ext fun k ↦ Subtype.ext ?_
  change (heckeSubspaceEquivArithmetic (coreToHilbert (hardyCoreEmbed p (Finsupp.single k 1))) :
      L2DualTorus) =
    (singlePrimeHardyEmbed p (hardyCoreToSpace (Finsupp.single k 1)) : L2DualTorus)
  rw [hardyCoreEmbed_single_one, coreToHilbert_single_one, coe_heckeSubspaceEquivArithmetic_delta,
    hardyCoreToSpace_single_one, singlePrimeHardyEmbed_hardyBasis]
  dsimp only; congr 2

/-- Isometric inner-product preservation on every coprime fiber $m p^{\mathbb{N}}$. -/
theorem inner_coreToHilbert_hardyModeFiberEmbed (p : Nat.Primes) (m : ℕ+)
    (hm : ¬ (p : ℕ) ∣ (m : ℕ)) (f g : HardyCore) :
    ⟪coreToHilbert (hardyModeFiberEmbed p m hm f),
        coreToHilbert (hardyModeFiberEmbed p m hm g)⟫_ℂ =
      ⟪hardyCoreToSpace f, hardyCoreToSpace g⟫_ℂ := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add j a f' _ _ ih =>
      rw [map_add, map_add, inner_add_left, map_add, inner_add_left, ih]; congr 1
      rw [show Finsupp.single j a = a • Finsupp.single j (1 : ℂ) by simp, map_smul, map_smul,
        map_smul, inner_smul_left, Submodule.coe_inner, Submodule.coe_smul, inner_smul_left,
        ← Submodule.coe_inner, hardyModeFiberEmbed_single_one,
        coreToHilbert_single_one, inner_delta_left, coreToHilbert_apply,
        hardyModeFiberEmbed_apply_mul_pow, hardyCoreToSpace_single_one,
        ← HilbertBasis.repr_apply_apply, hardyBasis_repr_hardyCoreToSpace]

theorem inner_coreToHilbert_hardyCoreEmbed (p : Nat.Primes) (f g : HardyCore) :
    ⟪coreToHilbert (hardyCoreEmbed p f), coreToHilbert (hardyCoreEmbed p g)⟫_ℂ =
      ⟪hardyCoreToSpace f, hardyCoreToSpace g⟫_ℂ :=
  inner_coreToHilbert_hardyModeFiberEmbed p 1 p.prop.not_dvd_one f g

/-- Fiber intertwining for $K_{0,p}$, $K_{+,p}$, $K_{-,p}$, $K_{1,p}$, $K_{2,p}$, $\hat{a}_p$,
and $\hat{a}_p^\dagger$. -/
theorem kastrupZeroCore_hardyModeFiberEmbed (p : Nat.Primes) (m : ℕ+) (hm : ¬ (p : ℕ) ∣ (m : ℕ)) :
    kastrupZeroCore p ∘ₗ hardyModeFiberEmbed p m hm = hardyModeFiberEmbed p m hm ∘ₗ kastrupK0 :=
  hardy_embed_lhom_ext fun k ↦ by
    simp only [LinearMap.comp_apply, hardyModeFiberEmbed_single_one, kastrupZeroCore_single,
      kastrupK0_single, map_smul, primeMult_mul_prime_pow p hm k]

theorem kastrupPlusCore_hardyModeFiberEmbed (p : Nat.Primes) (m : ℕ+) (hm : ¬ (p : ℕ) ∣ (m : ℕ)) :
    kastrupPlusCore p ∘ₗ hardyModeFiberEmbed p m hm = hardyModeFiberEmbed p m hm ∘ₗ kastrupPlus :=
  hardy_embed_lhom_ext fun k ↦ by
    simp only [LinearMap.comp_apply, hardyModeFiberEmbed_single_one, kastrupPlusCore_single,
      kastrupPlus_single, map_smul, primeMult_mul_prime_pow p hm k, mul_assoc, ← pow_succ]

theorem kastrupMinusCore_hardyModeFiberEmbed (p : Nat.Primes) (m : ℕ+)
    (hm : ¬ (p : ℕ) ∣ (m : ℕ)) :
    kastrupMinusCore p ∘ₗ hardyModeFiberEmbed p m hm =
      hardyModeFiberEmbed p m hm ∘ₗ kastrupMinus :=
  hardy_embed_lhom_ext fun k ↦ by
    cases k with
    | zero =>
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hardyModeFiberEmbed_single_one, pow_zero,
          mul_one, kastrupMinusCore_single_of_not_dvd p hm, kastrupMinus_single_zero, map_zero]
    | succ k' =>
        simp only [LinearMap.comp_apply, hardyModeFiberEmbed_single_one, kastrupMinus_single_succ,
          map_smul, pow_succ, ← mul_assoc, kastrupMinusCore_single_mul,
          primeMult_mul_prime_pow p hm k']

theorem kastrupOneCore_hardyModeFiberEmbed (p : Nat.Primes) (m : ℕ+) (hm : ¬ (p : ℕ) ∣ (m : ℕ)) :
    kastrupOneCore p ∘ₗ hardyModeFiberEmbed p m hm = hardyModeFiberEmbed p m hm ∘ₗ kastrupK1 := by
  rw [kastrupOneCore_def, kastrupK1_eq_half_sum, LinearMap.smul_comp, LinearMap.comp_smul,
    LinearMap.add_comp, LinearMap.comp_add, kastrupPlusCore_hardyModeFiberEmbed p m hm,
    kastrupMinusCore_hardyModeFiberEmbed p m hm]

theorem kastrupTwoCore_hardyModeFiberEmbed (p : Nat.Primes) (m : ℕ+) (hm : ¬ (p : ℕ) ∣ (m : ℕ)) :
    kastrupTwoCore p ∘ₗ hardyModeFiberEmbed p m hm = hardyModeFiberEmbed p m hm ∘ₗ kastrupK2 := by
  rw [kastrupTwoCore_def, kastrupK2_eq_neg_half_I_sub, LinearMap.smul_comp, LinearMap.comp_smul,
    LinearMap.sub_comp, LinearMap.comp_sub, kastrupPlusCore_hardyModeFiberEmbed p m hm,
    kastrupMinusCore_hardyModeFiberEmbed p m hm]

theorem annihilCore_hardyModeFiberEmbed (p : Nat.Primes) (m : ℕ+) (hm : ¬ (p : ℕ) ∣ (m : ℕ)) :
    annihilCore p ∘ₗ hardyModeFiberEmbed p m hm = hardyModeFiberEmbed p m hm ∘ₗ hardyAnnihil :=
  hardy_embed_lhom_ext fun k ↦ by
    cases k with
    | zero =>
        rw [LinearMap.comp_apply, LinearMap.comp_apply, hardyModeFiberEmbed_single_one, pow_zero,
          mul_one, annihilCore_single_of_not_dvd p hm, hardyAnnihil_single_zero, map_zero]
    | succ k' =>
        simp only [LinearMap.comp_apply, hardyModeFiberEmbed_single_one, hardyAnnihil_single_succ,
          map_smul, pow_succ, ← mul_assoc, annihilCore_single_mul, primeMult_mul_prime_pow p hm k']

theorem createCore_hardyModeFiberEmbed (p : Nat.Primes) (m : ℕ+) (hm : ¬ (p : ℕ) ∣ (m : ℕ)) :
    createCore p ∘ₗ hardyModeFiberEmbed p m hm = hardyModeFiberEmbed p m hm ∘ₗ hardyCreate :=
  hardy_embed_lhom_ext fun k ↦ by
    simp only [LinearMap.comp_apply, hardyModeFiberEmbed_single_one, createCore_single,
      hardyCreate_single, map_smul, primeMult_mul_prime_pow p hm k, mul_assoc, ← pow_succ]

theorem kastrupZeroCore_hardyCoreEmbed (p : Nat.Primes) :
    kastrupZeroCore p ∘ₗ hardyCoreEmbed p = hardyCoreEmbed p ∘ₗ kastrupK0 :=
  kastrupZeroCore_hardyModeFiberEmbed p 1 p.prop.not_dvd_one
theorem kastrupPlusCore_hardyCoreEmbed (p : Nat.Primes) :
    kastrupPlusCore p ∘ₗ hardyCoreEmbed p = hardyCoreEmbed p ∘ₗ kastrupPlus :=
  kastrupPlusCore_hardyModeFiberEmbed p 1 p.prop.not_dvd_one
theorem kastrupMinusCore_hardyCoreEmbed (p : Nat.Primes) :
    kastrupMinusCore p ∘ₗ hardyCoreEmbed p = hardyCoreEmbed p ∘ₗ kastrupMinus :=
  kastrupMinusCore_hardyModeFiberEmbed p 1 p.prop.not_dvd_one
theorem kastrupOneCore_hardyCoreEmbed (p : Nat.Primes) :
    kastrupOneCore p ∘ₗ hardyCoreEmbed p = hardyCoreEmbed p ∘ₗ kastrupK1 :=
  kastrupOneCore_hardyModeFiberEmbed p 1 p.prop.not_dvd_one
theorem kastrupTwoCore_hardyCoreEmbed (p : Nat.Primes) :
    kastrupTwoCore p ∘ₗ hardyCoreEmbed p = hardyCoreEmbed p ∘ₗ kastrupK2 :=
  kastrupTwoCore_hardyModeFiberEmbed p 1 p.prop.not_dvd_one
theorem annihilCore_hardyCoreEmbed (p : Nat.Primes) :
    annihilCore p ∘ₗ hardyCoreEmbed p = hardyCoreEmbed p ∘ₗ hardyAnnihil :=
  annihilCore_hardyModeFiberEmbed p 1 p.prop.not_dvd_one
theorem createCore_hardyCoreEmbed (p : Nat.Primes) :
    createCore p ∘ₗ hardyCoreEmbed p = hardyCoreEmbed p ∘ₗ hardyCreate :=
  createCore_hardyModeFiberEmbed p 1 p.prop.not_dvd_one

end ModeFiberIntertwining

/-! ### 2. Multi-Prime Tensor-Product Structure of `heckeProductSubspace` (`diagram`) -/

section TensorProductStructure

/-- Elementary occupation-number tensor basis vector supported on a finite prime set `S`. -/
noncomputable def hardyProdBasis (S : Finset Nat.Primes) (k : Nat.Primes → ℕ) : ArithmeticCore :=
  Finsupp.single (∏ p ∈ S, (p : ℕ+) ^ (k p)) 1

theorem hardyProdBasis_def (S : Finset Nat.Primes) (k : Nat.Primes → ℕ) :
    hardyProdBasis S k = Finsupp.single (∏ p ∈ S, (p : ℕ+) ^ (k p)) 1 := by rfl

/-- Finite-product tensor embedding $\bigotimes_{p \in S} H_2(U(1)) \to \mathrm{ArithmeticCore}$.
-/
noncomputable def hardyTensorEmbed (S : Finset Nat.Primes) (f : S → HardyCore) :
    ArithmeticCore :=
  ∑ k ∈ Fintype.piFinset (fun p : S ↦ (f p).support),
    (∏ p : S, f p (k p)) • Finsupp.single (∏ p : S, (p.1 : ℕ+) ^ (k p)) 1

theorem hardyTensorEmbed_def (S : Finset Nat.Primes) (f : S → HardyCore) :
    hardyTensorEmbed S f = ∑ k ∈ Fintype.piFinset (fun p : S ↦ (f p).support),
      (∏ p : S, f p (k p)) • Finsupp.single (∏ p : S, (p.1 : ℕ+) ^ (k p)) 1 := by rfl

private lemma posRatOfPNat_prod_prime_pow {ι : Type*} (s : Finset ι) (p : ι → Nat.Primes)
    (k : ι → ℕ) :
    posRatOfPNat (∏ i ∈ s, (p i : ℕ+) ^ (k i)) = ∏ i ∈ s, posRatOfPrime (p i) ^ (k i) := by
  simp [map_prod, map_pow, posRatOfPrime_def]

private lemma coeFn_singlePrime_hardyBasis (p : Nat.Primes) (n : ℕ) :
    ((singlePrimeHardyEmbed p (TauCeti.hardyBasis n) : L2DualTorus) : DualTorus → ℂ) =ᵐ[dVecMu]
      fun χ ↦ (χ p : ℂ) ^ n := by
  rw [← hardyCoreToSpace_single_one, ← heckeSubspaceEquivArithmetic_hardyCoreEmbed,
    hardyCoreEmbed_single_one, coreToHilbert_single_one, coe_heckeSubspaceEquivArithmetic_delta,
    map_pow, ← posRatOfPrime_def]
  filter_upwards [coeFn_torusCharBasis (posRatOfPrime p ^ n)] with χ hχ
  rw [hχ, map_pow, posRatChar_posRatOfPrime, Circle.coe_pow]

private lemma coeFn_singlePrime_hardyCore (p : Nat.Primes) (g : HardyCore) :
    ((singlePrimeHardyEmbed p (hardyCoreToSpace g) : L2DualTorus) : DualTorus → ℂ) =ᵐ[dVecMu]
      fun χ ↦ g.sum fun j c ↦ c * (χ p : ℂ) ^ j := by
  induction g using Finsupp.induction with
  | zero => filter_upwards [Lp.coeFn_zero ℂ 2 dVecMu] with χ _; simp
  | single_add j a g' hj ha ih =>
      have hs : ((singlePrimeHardyEmbed p (hardyCoreToSpace (Finsupp.single j a)) : L2DualTorus) :
          DualTorus → ℂ) =ᵐ[dVecMu] fun χ ↦ a * (χ p : ℂ) ^ j := by
        rw [show Finsupp.single j a = a • Finsupp.single j (1 : ℂ) by simp, map_smul, map_smul,
          Submodule.coe_smul, hardyCoreToSpace_single_one]
        filter_upwards [Lp.coeFn_smul a (singlePrimeHardyEmbed p (TauCeti.hardyBasis j) :
          L2DualTorus), coeFn_singlePrime_hardyBasis p j] with χ h1 h2
        rw [h1, Pi.smul_apply, smul_eq_mul, h2]
      rw [map_add, map_add, Submodule.coe_add]
      filter_upwards [Lp.coeFn_add
          (singlePrimeHardyEmbed p (hardyCoreToSpace (Finsupp.single j a)) : L2DualTorus)
          (singlePrimeHardyEmbed p (hardyCoreToSpace g') : L2DualTorus), hs, ih] with χ h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Finsupp.sum_add_index' (fun _ ↦ zero_mul _)
        (fun _ _ _ ↦ add_mul _ _ _), Finsupp.sum_single_index (zero_mul _)]

@[simp] theorem hardyTensorEmbed_single (S : Finset Nat.Primes) (k : S → ℕ) :
    hardyTensorEmbed S (fun p ↦ Finsupp.single (k p) 1) =
      Finsupp.single (∏ p : S, (p.1 : ℕ+) ^ (k p)) 1 := by
  have hsupp : (fun p : S ↦ (Finsupp.single (k p) (1 : ℂ)).support) = fun p : S ↦ {k p} :=
    funext fun p ↦ by simp [Finsupp.support_single]
  rw [hardyTensorEmbed_def, hsupp, Fintype.piFinset_singleton, Finset.sum_singleton]; simp

theorem hardyTensorEmbed_single_eq_hardyProdBasis (S : Finset Nat.Primes) (k : Nat.Primes → ℕ) :
    hardyTensorEmbed S (fun p ↦ Finsupp.single (k p.1) 1) = hardyProdBasis S k := by
  rw [hardyTensorEmbed_single, hardyProdBasis_def]
  congr 1; exact Finset.prod_coe_sort S fun p ↦ (p : ℕ+) ^ (k p)

theorem heckeSubspaceEquivArithmetic_hardyProdBasis (S : Finset Nat.Primes) (k : Nat.Primes → ℕ) :
    (heckeSubspaceEquivArithmetic (coreToHilbert (hardyProdBasis S k)) : L2DualTorus) =
      torusCharBasis (∏ p ∈ S, posRatOfPrime p ^ (k p)) := by
  rw [hardyProdBasis_def, coreToHilbert_single_one, coe_heckeSubspaceEquivArithmetic_delta,
    posRatOfPNat_prod_prime_pow]

/-- Almost everywhere on `DualTorus`, the Fourier transform of `hardyTensorEmbed S f` is the
pointwise product of the single-prime Hardy functions. -/
theorem coeFn_hecke_hardyTensorEmbed (S : Finset Nat.Primes) (f : S → HardyCore) :
    ((heckeSubspaceEquivArithmetic (coreToHilbert (hardyTensorEmbed S f)) :
        L2DualTorus) : DualTorus → ℂ) =ᵐ[dVecMu]
      fun χ ↦ ∏ p : S, ((singlePrimeHardyEmbed p.1 (hardyCoreToSpace (f p)) : L2DualTorus) :
        DualTorus → ℂ) χ := by
  classical
  let t := Fintype.piFinset fun p : S ↦ (f p).support
  let qk (k : S → ℕ) := ∏ p : S, posRatOfPrime p.1 ^ (k p)
  have hlhs : (heckeSubspaceEquivArithmetic (coreToHilbert (hardyTensorEmbed S f)) :
        L2DualTorus) = ∑ k ∈ t, (∏ p : S, f p (k p)) • torusCharBasis (qk k) := by
    rw [hardyTensorEmbed_def, map_sum, map_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, map_smul, Submodule.coe_smul, coreToHilbert_single_one,
      coe_heckeSubspaceEquivArithmetic_delta, posRatOfPNat_prod_prime_pow]
  have hsum_ae : ∀ᶠ χ in ae dVecMu, ∀ k ∈ t,
      (((∏ p : S, f p (k p)) • torusCharBasis (qk k) : L2DualTorus) : DualTorus → ℂ) χ =
        (∏ p : S, f p (k p)) * ∏ p : S, (χ p.1 : ℂ) ^ (k p) :=
    t.eventually_all.mpr fun k _ ↦ by
      filter_upwards [Lp.coeFn_smul (∏ p : S, f p (k p)) (torusCharBasis (qk k)),
        coeFn_torusCharBasis (qk k)] with χ h1 h2
      rw [h1, Pi.smul_apply, smul_eq_mul, h2, map_prod, circle_coe_prod]
      exact congrArg ((∏ p : S, f p (k p)) * ·)
        (Finset.prod_congr rfl fun p _ ↦ by rw [map_pow, posRatChar_posRatOfPrime, Circle.coe_pow])
  have hrhs := Finset.univ.eventually_all.mpr fun (p : S) _ ↦ coeFn_singlePrime_hardyCore p.1 (f p)
  rw [hlhs]
  filter_upwards [coe_fn_finset_sum_L2 t _, hsum_ae, hrhs] with χ h1 hk hp
  rw [h1, Finset.sum_congr rfl (fun k hkm ↦ (hk k hkm).trans (Finset.prod_mul_distrib.symm)),
    ← prod_sum_piFinset (fun p : S ↦ (f p).support) fun p j ↦ f p j * (χ p.1 : ℂ) ^ j]
  exact Finset.prod_congr rfl fun p _ ↦ (hp p (Finset.mem_univ p)).symm

theorem coeFn_hecke_hardyProdBasis (S : Finset Nat.Primes) (k : Nat.Primes → ℕ) :
    ((heckeSubspaceEquivArithmetic (coreToHilbert (hardyProdBasis S k)) :
        L2DualTorus) : DualTorus → ℂ) =ᵐ[dVecMu] fun χ ↦ ∏ p ∈ S, (χ p : ℂ) ^ (k p) := by
  rw [heckeSubspaceEquivArithmetic_hardyProdBasis]
  filter_upwards [coeFn_torusCharBasis (∏ p ∈ S, posRatOfPrime p ^ (k p))] with χ hχ
  rw [hχ, map_prod, circle_coe_prod]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [map_pow, posRatChar_posRatOfPrime, Circle.coe_pow]

theorem coeFn_hecke_hardyProdBasis_eq_prod_hardyBasis (S : Finset Nat.Primes)
    (k : Nat.Primes → ℕ) :
    ((heckeSubspaceEquivArithmetic (coreToHilbert (hardyProdBasis S k)) :
        L2DualTorus) : DualTorus → ℂ) =ᵐ[dVecMu]
      fun χ ↦ ∏ p ∈ S,
        ((TauCeti.hardyBasis (k p) : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
          AddCircle (1 : ℝ) → ℂ)
          (Multiplicative.toAdd (PontryaginDual.circleAddEquiv.symm (χ p))) := by
  have hall := S.eventually_all.mpr fun p _ ↦
    coeFn_singlePrimeHardyEmbed p (TauCeti.hardyBasis (k p))
  have hten := coeFn_hecke_hardyTensorEmbed S (fun p ↦ Finsupp.single (k p.1) 1)
  rw [hardyTensorEmbed_single_eq_hardyProdBasis] at hten
  filter_upwards [hten, hall] with χ hχ hp
  rw [hχ, ← Finset.prod_coe_sort S]
  exact Finset.prod_congr rfl fun p _ ↦ by simpa [hardyCoreToSpace_single_one] using hp p.1 p.2

/-- Cylinder-product integral factorization on `DualTorus`. -/
theorem integral_dualTorus_prod_eq_prod (S : Finset Nat.Primes) (φ : S → Circle → ℂ)
    (hφ : ∀ p : S, AEStronglyMeasurable (φ p) (TauCeti.haarProb Circle)) :
    ∫ χ : DualTorus, (∏ p : S, φ p (χ p.1)) ∂dVecMu =
      ∏ p : S, ∫ z : Circle, φ p z ∂TauCeti.haarProb Circle := by
  have hF : AEStronglyMeasurable (fun w : S → Circle ↦ ∏ p : S, φ p (w p))
      (Measure.pi fun _ : S ↦ TauCeti.haarProb Circle) :=
    Finset.aestronglyMeasurable_fun_prod Finset.univ fun p _ ↦
      (hφ p).comp_quasiMeasurePreserving (MeasureTheory.measurePreserving_eval
        (fun _ : S ↦ TauCeti.haarProb Circle) p).quasiMeasurePreserving
  change ∫ χ : DualTorus, (∏ p : S, φ p (S.restrict χ p)) ∂dVecMu = _
  rw [PontryaginDual.integral_restrict_haarProb_pi (ι := Nat.Primes) (s := S) hF,
    MeasureTheory.integral_fintype_prod_eq_prod]

/-- Hilbert-space tensor-product inner product formula
$\langle \bigotimes_p f_p \mid \bigotimes_p g_p \rangle = \prod_p \langle f_p \mid g_p \rangle$.
-/
theorem inner_coreToHilbert_hardyTensorEmbed (S : Finset Nat.Primes) (f g : S → HardyCore) :
    ⟪coreToHilbert (hardyTensorEmbed S f), coreToHilbert (hardyTensorEmbed S g)⟫_ℂ =
      ∏ p : S, ⟪hardyCoreToSpace (f p), hardyCoreToSpace (g p)⟫_ℂ := by
  classical
  rw [hardyTensorEmbed_def, hardyTensorEmbed_def, map_sum, map_sum]; simp_rw [map_smul]
  rw [sum_inner]
  have hsum : (∑ k₁ ∈ Fintype.piFinset (fun p : S ↦ (f p).support),
      ⟪(∏ p : S, f p (k₁ p)) • coreToHilbert (Finsupp.single (∏ p : S, (p.1 : ℕ+) ^ (k₁ p)) 1),
        ∑ k₂ ∈ Fintype.piFinset (fun p : S ↦ (g p).support), (∏ p : S, g p (k₂ p)) •
          coreToHilbert (Finsupp.single (∏ p : S, (p.1 : ℕ+) ^ (k₂ p)) 1)⟫_ℂ) =
      ∑ k₁ ∈ Fintype.piFinset (fun p : S ↦ (f p).support),
        ∏ p : S, starRingEnd ℂ (f p (k₁ p)) * g p (k₁ p) := by
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [inner_sum]
    have hterm : ∀ k₂ : S → ℕ,
        ⟪(∏ p : S, f p (k₁ p)) • coreToHilbert (Finsupp.single (∏ p : S, (p.1 : ℕ+) ^ (k₁ p)) 1),
          (∏ p : S, g p (k₂ p)) •
            coreToHilbert (Finsupp.single (∏ p : S, (p.1 : ℕ+) ^ (k₂ p)) 1)⟫_ℂ =
          if k₁ = k₂ then ∏ p : S, starRingEnd ℂ (f p (k₁ p)) * g p (k₁ p) else 0 := fun k₂ ↦ by
      rw [inner_smul_left, inner_smul_right, coreToHilbert_single_one, coreToHilbert_single_one,
        inner_delta_left, delta_apply]
      by_cases hk : k₁ = k₂
      · subst hk; simp only [↓reduceIte, mul_one, map_prod, Finset.prod_mul_distrib]
      · have hne : (∏ p : S, (p.1 : ℕ+) ^ (k₁ p)) ≠ ∏ p : S, (p.1 : ℕ+) ^ (k₂ p) :=
          fun h ↦ hk (prod_prime_pow_injective S h)
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hne h)), mul_zero, mul_zero,
          ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h))]
    rw [Finset.sum_congr rfl (fun k₂ _ ↦ hterm k₂), Finset.sum_ite_eq]
    split_ifs with hmem
    · rfl
    · rw [Fintype.mem_piFinset] at hmem; push Not at hmem; obtain ⟨p₀, hp₀⟩ := hmem
      have hg0 : g p₀ (k₁ p₀) = 0 := by simpa [Finsupp.mem_support_iff] using hp₀
      exact (Finset.prod_eq_zero (Finset.mem_univ p₀) (by simp [hg0])).symm
  rw [hsum, ← prod_sum_piFinset (fun p : S ↦ (f p).support)
    fun p j ↦ starRingEnd ℂ (f p j) * g p j]
  exact Finset.prod_congr rfl fun p _ ↦ by rw [inner_hardyCoreToSpace, Finsupp.sum]

theorem inner_hecke_hardyTensorEmbed (S : Finset Nat.Primes) (f g : S → HardyCore) :
    ⟪(heckeSubspaceEquivArithmetic (coreToHilbert (hardyTensorEmbed S f)) : L2DualTorus),
        (heckeSubspaceEquivArithmetic (coreToHilbert (hardyTensorEmbed S g)) : L2DualTorus)⟫_ℂ =
      ∏ p : S, ⟪(singlePrimeHardyEmbed p.1 (hardyCoreToSpace (f p)) : L2DualTorus),
          (singlePrimeHardyEmbed p.1 (hardyCoreToSpace (g p)) : L2DualTorus)⟫_ℂ := by
  rw [← Submodule.coe_inner, heckeSubspaceEquivArithmetic.inner_map_map,
    inner_coreToHilbert_hardyTensorEmbed]
  exact Finset.prod_congr rfl fun p _ ↦ by
    rw [← Submodule.coe_inner, (singlePrimeHardyEmbed p.1).inner_map_map]

/-- Every basis ket `delta n` is realized by `hardyTensorEmbed` on the prime factors of `n`. -/
theorem coreToHilbert_hardyTensorEmbed_primeFactors (n : ℕ+) :
    coreToHilbert (hardyTensorEmbed (pnatEquivPrimeFinsupp n).support
      fun p ↦ Finsupp.single (primeMult p.1 n) 1) = delta n := by
  rw [hardyTensorEmbed_single, coreToHilbert_single_one]
  congr 1; apply pnatEquivPrimeFinsupp.injective
  simp_rw [← pnatEquivPrimeFinsupp_apply]
  rw [Finset.prod_coe_sort (pnatEquivPrimeFinsupp n).support
    fun p ↦ (p : ℕ+) ^ (pnatEquivPrimeFinsupp n p), pnatEquivPrimeFinsupp_prod_pow]
  exact (pnatEquivPrimeFinsupp n).sum_single

theorem topologicalClosure_span_hardyTensor :
    (Submodule.span ℂ {v : ArithmeticHilbert |
      ∃ (S : Finset Nat.Primes) (f : S → HardyCore),
        v = coreToHilbert (hardyTensorEmbed S f)}).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  refine delta_hilbertBasis.dense_span.ge.trans
    (Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_))
  rintro _ ⟨n, rfl⟩; rw [delta_hilbertBasis_apply]
  exact Submodule.subset_span ⟨(pnatEquivPrimeFinsupp n).support,
    fun p ↦ Finsupp.single (primeMult p.1 n) 1,
    (coreToHilbert_hardyTensorEmbed_primeFactors n).symm⟩

theorem topologicalClosure_span_L2_hardyTensor :
    (Submodule.span ℂ {F : L2DualTorus |
      ∃ (S : Finset Nat.Primes) (f : S → HardyCore),
        F = (heckeSubspaceEquivArithmetic (coreToHilbert (hardyTensorEmbed S f)) :
          L2DualTorus)}).topologicalClosure = heckeProductSubspace := by
  apply le_antisymm
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      isClosed_heckeProductSubspace
    rintro _ ⟨S, f, rfl⟩; exact (heckeSubspaceEquivArithmetic (coreToHilbert _)).2
  · conv_lhs => rw [heckeProductSubspace_def]
    refine Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨n, rfl⟩
    refine Submodule.subset_span ⟨(pnatEquivPrimeFinsupp n).support,
      fun p ↦ Finsupp.single (primeMult p.1 n) 1, ?_⟩
    rw [coreToHilbert_hardyTensorEmbed_primeFactors, coe_heckeSubspaceEquivArithmetic_delta]

theorem topologicalClosure_span_hecke_hardyTensor :
    (Submodule.span ℂ {F : heckeProductSubspace |
      ∃ (S : Finset Nat.Primes) (f : S → HardyCore),
        F = heckeSubspaceEquivArithmetic
          (coreToHilbert (hardyTensorEmbed S f))}).topologicalClosure = ⊤ := by
  let A : Submodule ℂ ArithmeticHilbert := Submodule.span ℂ {v : ArithmeticHilbert |
    ∃ (S : Finset Nat.Primes) (f : S → HardyCore), v = coreToHilbert (hardyTensorEmbed S f)}
  let B : Submodule ℂ heckeProductSubspace := Submodule.span ℂ {H : heckeProductSubspace |
    ∃ (S : Finset Nat.Primes) (f : S → HardyCore),
      H = heckeSubspaceEquivArithmetic (coreToHilbert (hardyTensorEmbed S f))}
  have him : A.map heckeSubspaceEquivArithmetic.toLinearMap = B := by
    rw [Submodule.map_span]; congr 1; ext H
    exact ⟨by rintro ⟨_, ⟨S, f, rfl⟩, rfl⟩; exact ⟨S, f, rfl⟩,
      by rintro ⟨S, f, rfl⟩; exact ⟨_, ⟨S, f, rfl⟩, rfl⟩⟩
  rw [eq_top_iff]; intro F _
  have hmem : heckeSubspaceEquivArithmetic.symm F ∈ A.topologicalClosure := by
    rw [topologicalClosure_span_hardyTensor]; trivial
  change F ∈ closure (B : Set heckeProductSubspace)
  rw [Metric.mem_closure_iff]; intro ε hε
  obtain ⟨v, hv, hvdist⟩ := Metric.mem_closure_iff.mp hmem ε hε
  refine ⟨heckeSubspaceEquivArithmetic v, him ▸ Submodule.mem_map_of_mem hv, ?_⟩
  calc dist F (heckeSubspaceEquivArithmetic v)
      = dist (heckeSubspaceEquivArithmetic (heckeSubspaceEquivArithmetic.symm F))
          (heckeSubspaceEquivArithmetic v) := by rw [heckeSubspaceEquivArithmetic.apply_symm_apply]
    _ = dist (heckeSubspaceEquivArithmetic.symm F) v :=
        heckeSubspaceEquivArithmetic.isometry.dist_eq _ _
    _ < ε := hvdist

end TensorProductStructure

/-! ### 3. Toeplitz Operator Realizations (`circ_observ`) -/

section ToeplitzRealization

/-- Number operator $\hat{N} \sim \frac{1}{2\pi i} \partial_\mu$ on `HardyCore`, sending
$e_n \mapsto n e_n$. -/
noncomputable def hardyNumOp : HardyCore →ₗ[ℂ] HardyCore :=
  (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ fun n ↦ (n : ℂ) • Finsupp.single n (1 : ℂ)

theorem hardyNumOp_def : hardyNumOp = (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ
    fun n ↦ (n : ℂ) • Finsupp.single n (1 : ℂ) := by rfl

@[simp] theorem hardyNumOp_single (n : ℕ) :
    hardyNumOp (Finsupp.single n 1) = (n : ℂ) • Finsupp.single n 1 := by
  change hardyNumOp (Finsupp.basisSingleOne n) = _; rw [hardyNumOp_def, Module.Basis.constr_basis]

@[simp] theorem hardyNumOp_apply (f : HardyCore) (m : ℕ) : hardyNumOp f m = (m : ℂ) * f m := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add n a f' _ _ ih =>
      rw [map_add, Finsupp.add_apply, ih, show Finsupp.single n a = a • Finsupp.single n (1 : ℂ) by
        simp, map_smul, hardyNumOp_single]
      simp only [Finsupp.coe_smul, Finsupp.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      by_cases hnm : n = m
      · subst hnm; simp; ring
      · simp [hnm]

theorem kastrupK0_eq_hardyNumOp_add : kastrupK0 = hardyNumOp + (1 / 2 : ℂ) • LinearMap.id :=
  (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).ext fun n ↦ by
    simp only [Finsupp.coe_basisSingleOne, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, kastrupK0_single, hardyNumOp_single, add_smul]

/-- Differential operator realization of `hardyNumOp` as $\frac{1}{2\pi i}\partial_\mu$. -/
theorem hardyEval_hardyNumOp (f : HardyCore) (μ : ℝ) :
    hardyEval (hardyNumOp f) μ = (1 / (2 * Real.pi * Complex.I)) * deriv (hardyEval f) μ := by
  have hk0 := congrArg (fun T : HardyCore →ₗ[ℂ] HardyCore ↦ T f) kastrupK0_eq_hardyNumOp_add
  have hnum : hardyNumOp f = kastrupK0 f - (1 / 2 : ℂ) • f := eq_sub_of_add_eq hk0.symm
  rw [hnum, sub_eq_add_neg, ← neg_one_smul ℂ ((1 / 2 : ℂ) • f), hardyEval_add, hardyEval_smul,
    hardyEval_smul, hardyEval_kastrupK0]; ring

theorem numberCore_hardyModeFiberEmbed (p : Nat.Primes) (m : ℕ+) (hm : ¬ (p : ℕ) ∣ (m : ℕ)) :
    numberCore p ∘ₗ hardyModeFiberEmbed p m hm = hardyModeFiberEmbed p m hm ∘ₗ hardyNumOp :=
  hardy_embed_lhom_ext fun k ↦ by
    simp only [LinearMap.comp_apply, hardyModeFiberEmbed_single_one, numberCore_single,
      hardyNumOp_single, map_smul, primeMult_mul_prime_pow p hm k]

theorem numberCore_hardyCoreEmbed (p : Nat.Primes) :
    numberCore p ∘ₗ hardyCoreEmbed p = hardyCoreEmbed p ∘ₗ hardyNumOp :=
  numberCore_hardyModeFiberEmbed p 1 p.prop.not_dvd_one

/-- Right shift Toeplitz operator $T_{e_1}$ on `TauCeti.HardySpace`. -/
noncomputable def hardyRightShiftOp : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)

/-- Left shift Toeplitz operator $T_{e_{-1}}$ on `TauCeti.HardySpace`. -/
noncomputable def hardyLeftShiftOp : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.toeplitz (fourierLp (T := 1) ∞ (-1))

/-- Cosine Toeplitz operator $\frac{1}{2}(T_{e_1} + T_{e_{-1}})$ on `TauCeti.HardySpace`. -/
noncomputable def hardyCosOp : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.toeplitz ((1 / 2 : ℂ) • (fourierLp (T := 1) ∞ 1 + fourierLp (T := 1) ∞ (-1)))

/-- Sine Toeplitz operator $\frac{1}{2i}(T_{e_1} - T_{e_{-1}})$ on `TauCeti.HardySpace`. -/
noncomputable def hardySinOp : TauCeti.HardySpace →L[ℂ] TauCeti.HardySpace :=
  TauCeti.toeplitz ((1 / (2 * Complex.I)) • (fourierLp (T := 1) ∞ 1 - fourierLp (T := 1) ∞ (-1)))

theorem hardyRightShiftOp_def : hardyRightShiftOp = TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) := by
  rfl
theorem hardyLeftShiftOp_def :
    hardyLeftShiftOp = TauCeti.toeplitz (fourierLp (T := 1) ∞ (-1)) := by rfl
theorem hardyCosOp_def : hardyCosOp = TauCeti.toeplitz
    ((1 / 2 : ℂ) • (fourierLp (T := 1) ∞ 1 + fourierLp (T := 1) ∞ (-1))) := by rfl
theorem hardySinOp_def : hardySinOp = TauCeti.toeplitz
    ((1 / (2 * Complex.I)) • (fourierLp (T := 1) ∞ 1 - fourierLp (T := 1) ∞ (-1))) := by rfl

theorem hardyLeftShiftOp_eq_adjoint :
    hardyLeftShiftOp = ContinuousLinearMap.adjoint hardyRightShiftOp := by
  rw [hardyLeftShiftOp_def, hardyRightShiftOp_def]; exact TauCeti.toeplitz_fourierLp_neg 1

theorem hardyCosOp_eq : hardyCosOp = (1 / 2 : ℂ) • (hardyRightShiftOp + hardyLeftShiftOp) := by
  rw [hardyCosOp_def, map_smul, map_add, hardyRightShiftOp_def, hardyLeftShiftOp_def]

theorem hardySinOp_eq :
    hardySinOp = (1 / (2 * Complex.I)) • (hardyRightShiftOp - hardyLeftShiftOp) := by
  rw [hardySinOp_def, map_smul, map_sub, hardyRightShiftOp_def, hardyLeftShiftOp_def]

@[simp] theorem hardyRightShiftOp_hardyBasis (n : ℕ) :
    hardyRightShiftOp (TauCeti.hardyBasis n) = TauCeti.hardyBasis (n + 1) :=
  TauCeti.toeplitz_fourierLp_one_hardyBasis n

@[simp] theorem hardyLeftShiftOp_hardyBasis_zero : hardyLeftShiftOp (TauCeti.hardyBasis 0) = 0 := by
  apply TauCeti.hardyBasis.repr.injective; ext m
  rw [hardyLeftShiftOp_eq_adjoint, hardyRightShiftOp_def,
    hardyBasis_repr_adjoint_toeplitz_fourierLp_one]
  simp only [HilbertBasis.repr_self, lp.single_apply, Pi.single_apply, map_zero, lp.coeFn_zero,
    Pi.zero_apply]; simp

@[simp] theorem hardyLeftShiftOp_hardyBasis_succ (k : ℕ) :
    hardyLeftShiftOp (TauCeti.hardyBasis (k + 1)) = TauCeti.hardyBasis k := by
  apply TauCeti.hardyBasis.repr.injective; ext m
  rw [hardyLeftShiftOp_eq_adjoint, hardyRightShiftOp_def,
    hardyBasis_repr_adjoint_toeplitz_fourierLp_one]
  simp only [HilbertBasis.repr_self, lp.single_apply, Pi.single_apply, Nat.add_right_cancel_iff]

/-- Toeplitz realizations of $K_0$, $K_+$, $K_-$, $K_1$, and $K_2$ on `TauCeti.HardySpace`
(`circ_observ`, lines 433–458). -/
theorem hardyCoreToSpace_kastrupK0 (f : HardyCore) :
    hardyCoreToSpace (kastrupK0 f) =
      hardyCoreToSpace (hardyNumOp f) + (1 / 2 : ℂ) • hardyCoreToSpace f := by
  have hk0 := congrArg (fun T : HardyCore →ₗ[ℂ] HardyCore ↦ T f) kastrupK0_eq_hardyNumOp_add
  rw [hk0, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, map_add, map_smul]

theorem hardyCoreToSpace_kastrupPlus (f : HardyCore) :
    hardyCoreToSpace (kastrupPlus f) = hardyRightShiftOp (hardyCoreToSpace (hardyNumOp f + f)) := by
  suffices h : hardyCoreToSpace ∘ₗ kastrupPlus =
      hardyRightShiftOp.toLinearMap ∘ₗ hardyCoreToSpace ∘ₗ (hardyNumOp + LinearMap.id) from
    congrArg (fun T : HardyCore →ₗ[ℂ] TauCeti.HardySpace ↦ T f) h
  refine (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).ext fun n ↦ ?_
  simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Finsupp.coe_basisSingleOne,
    LinearMap.add_apply, LinearMap.id_apply, kastrupPlus_single, hardyNumOp_single, map_add,
    map_smul, hardyCoreToSpace_single_one, hardyRightShiftOp_hardyBasis, add_smul, one_smul]

theorem hardyCoreToSpace_kastrupMinus (f : HardyCore) :
    hardyCoreToSpace (kastrupMinus f) = hardyLeftShiftOp (hardyCoreToSpace (hardyNumOp f)) := by
  suffices h : hardyCoreToSpace ∘ₗ kastrupMinus =
      hardyLeftShiftOp.toLinearMap ∘ₗ hardyCoreToSpace ∘ₗ hardyNumOp from
    congrArg (fun T : HardyCore →ₗ[ℂ] TauCeti.HardySpace ↦ T f) h
  refine (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).ext fun n ↦ ?_
  cases n with
  | zero => simp
  | succ k =>
      simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, Finsupp.coe_basisSingleOne,
        kastrupMinus_single_succ, hardyNumOp_single, map_smul, hardyCoreToSpace_single_one,
        hardyLeftShiftOp_hardyBasis_succ]; push_cast; rfl

theorem hardyCoreToSpace_kastrupK1 (f : HardyCore) :
    hardyCoreToSpace (kastrupK1 f) = hardyCosOp (hardyCoreToSpace (hardyNumOp f)) +
      (1 / 2 : ℂ) • hardyRightShiftOp (hardyCoreToSpace f) := by
  have hk1 := congrArg (fun T : HardyCore →ₗ[ℂ] HardyCore ↦ T f) kastrupK1_eq_half_sum
  rw [hk1, LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add,
    hardyCoreToSpace_kastrupPlus, hardyCoreToSpace_kastrupMinus, map_add, map_add,
    hardyCosOp_eq, smul_apply, add_apply, smul_add]; module

theorem hardyCoreToSpace_kastrupK2 (f : HardyCore) :
    hardyCoreToSpace (kastrupK2 f) = hardySinOp (hardyCoreToSpace (hardyNumOp f)) +
      (1 / (2 * Complex.I)) • hardyRightShiftOp (hardyCoreToSpace f) := by
  have hI : -(Complex.I / 2) = 1 / (2 * Complex.I) := by
    rw [eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]; linear_combination -Complex.I_mul_I
  have hk2 := congrArg (fun T : HardyCore →ₗ[ℂ] HardyCore ↦ T f) kastrupK2_eq_neg_half_I_sub
  rw [hk2, hI, LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub,
    hardyCoreToSpace_kastrupPlus, hardyCoreToSpace_kastrupMinus, map_add, map_add,
    hardySinOp_eq, smul_apply, sub_apply, smul_sub]; module

end ToeplitzRealization

end Papers.arxiv_2106_09324
