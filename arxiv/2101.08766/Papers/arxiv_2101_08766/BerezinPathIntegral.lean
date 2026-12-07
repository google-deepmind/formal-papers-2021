module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bastien Marguet, Elisabeth Agoritsas,
   Léonie Canet, Vivien Lecomte, "Supersymmetries in non-equilibrium Langevin dynamics",
   arXiv:2101.08766 (v4), https://arxiv.org/abs/2101.08766, DOI:
   https://doi.org/10.1103/PhysRevE.104.044120. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Superalgebra.Exterior
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Finite-Dimensional Berezin–Lebesgue Algebra and Coordinate Super-Derivatives

Self-contained finite-dimensional Berezin–Grassmann algebra and coordinate differentiation
infrastructure for discrete-time MSRJD path integrals in `arXiv:2101.08766v4`:

1. **Complex Grassmann algebra, Berezin integral, and Gaussian Wick formula**
   (`ComplexGrassmannAlgebra`, `berezinIntegral`, `berezinIntegral_map`,
   `berezinIntegral_contractLeft_eq_zero`, `berezinIntegral_exp_quadratic`, and
   `berezinIntegral_conjGen_mul_gen_exp_quadratic`).
2. **Coordinate super-derivatives** (`Superfield`, `AlgDiffAt`, `coordPartialAlg`, `dH`, `dK`,
   `dPsi`, `dPsiBar`, `coordPartialAlg_grassmannEvenExp_neg`,
   `exteriorAlgebra_ι_mul_eq_involute_mul_ι`).
-/

public section

open scoped ExteriorAlgebra Matrix
open Superalgebra CliffordAlgebra

namespace Papers.arxiv_2101_08766

/-! ### 1. Complex Grassmann algebra, Berezin integral, and Gaussian Wick formula -/

section BerezinAlgebra

/-- The `2 * K`-generator complex Grassmann algebra `Λ_ℂ(ℂ^K ⊕ ℂ^K)`. -/
abbrev ComplexGrassmannAlgebra (K : ℕ) : Type :=
  ExteriorAlgebra ℂ (Fin K ⊕ Fin K → ℂ)

/-- Canonical `ZMod 2`-grading on `ComplexGrassmannAlgebra K`. -/
abbrev grassmannGrading (K : ℕ) : ZMod 2 → Submodule ℂ (ComplexGrassmannAlgebra K) :=
  CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Fin K ⊕ Fin K → ℂ))

theorem grassmannGrading_def (K : ℕ) :
    grassmannGrading K = CliffordAlgebra.evenOdd (0 : QuadraticForm ℂ (Fin K ⊕ Fin K → ℂ)) :=
  rfl

/-- Odd Grassmann generator `Ψ_p` (`Sum.inl p`). -/
noncomputable def grassmannGen (K : ℕ) (p : Fin K) : ComplexGrassmannAlgebra K :=
  ExteriorAlgebra.ι ℂ (Pi.single (Sum.inl p) (1 : ℂ))

theorem grassmannGen_def (K : ℕ) (p : Fin K) :
    grassmannGen K p = ExteriorAlgebra.ι ℂ (Pi.single (Sum.inl p) (1 : ℂ)) := by rw [grassmannGen]

/-- Conjugate odd Grassmann generator `barΨ_p` (`Sum.inr p`). -/
noncomputable def grassmannConjGen (K : ℕ) (p : Fin K) : ComplexGrassmannAlgebra K :=
  ExteriorAlgebra.ι ℂ (Pi.single (Sum.inr p) (1 : ℂ))

theorem grassmannConjGen_def (K : ℕ) (p : Fin K) :
    grassmannConjGen K p = ExteriorAlgebra.ι ℂ (Pi.single (Sum.inr p) (1 : ℂ)) := by
  rw [grassmannConjGen]

/-- Dual coordinate functional projecting onto `Sum.inl p`. -/
noncomputable def grassmannGenDual (K : ℕ) (p : Fin K) :
    Module.Dual ℂ (Fin K ⊕ Fin K → ℂ) :=
  LinearMap.proj (Sum.inl p)

/-- Dual coordinate functional projecting onto `Sum.inr p`. -/
noncomputable def grassmannConjGenDual (K : ℕ) (p : Fin K) :
    Module.Dual ℂ (Fin K ⊕ Fin K → ℂ) :=
  LinearMap.proj (Sum.inr p)

@[simp]
theorem grassmannGen_mem_one (K : ℕ) (p : Fin K) :
    grassmannGen K p ∈ grassmannGrading K 1 :=
  CliffordAlgebra.ι_mem_evenOdd_one _ _

@[simp]
theorem grassmannConjGen_mem_one (K : ℕ) (p : Fin K) :
    grassmannConjGen K p ∈ grassmannGrading K 1 :=
  CliffordAlgebra.ι_mem_evenOdd_one _ _

@[simp]
theorem grassmannGen_sq (K : ℕ) (p : Fin K) :
    grassmannGen K p ^ 2 = 0 := by
  rw [grassmannGen, sq, ExteriorAlgebra.ι_sq_zero]

@[simp]
theorem grassmannConjGen_sq (K : ℕ) (p : Fin K) :
    grassmannConjGen K p ^ 2 = 0 := by
  rw [grassmannConjGen, sq, ExteriorAlgebra.ι_sq_zero]

@[simp]
theorem contractLeft_genDual_gen (K : ℕ) (p q : Fin K) :
    CliffordAlgebra.contractLeft (Q := 0) (grassmannGenDual K p) (grassmannGen K q) =
      if p = q then 1 else 0 := by
  rw [grassmannGen, CliffordAlgebra.contractLeft_ι, grassmannGenDual, LinearMap.proj_apply]
  by_cases h : p = q
  · subst h; simp
  · simp [h]

@[simp]
theorem contractLeft_genDual_conjGen (K : ℕ) (p q : Fin K) :
    CliffordAlgebra.contractLeft (Q := 0) (grassmannGenDual K p) (grassmannConjGen K q) = 0 := by
  rw [grassmannConjGen, CliffordAlgebra.contractLeft_ι, grassmannGenDual, LinearMap.proj_apply]
  simp

@[simp]
theorem contractLeft_conjGenDual_conjGen (K : ℕ) (p q : Fin K) :
    CliffordAlgebra.contractLeft (Q := 0) (grassmannConjGenDual K p) (grassmannConjGen K q) =
      if p = q then 1 else 0 := by
  rw [grassmannConjGen, CliffordAlgebra.contractLeft_ι, grassmannConjGenDual,
    LinearMap.proj_apply]
  by_cases h : p = q
  · subst h; simp
  · simp [h]

@[simp]
theorem contractLeft_conjGenDual_gen (K : ℕ) (p q : Fin K) :
    CliffordAlgebra.contractLeft (Q := 0) (grassmannConjGenDual K p) (grassmannGen K q) = 0 := by
  rw [grassmannGen, CliffordAlgebra.contractLeft_ι, grassmannConjGenDual, LinearMap.proj_apply]
  simp

theorem grassmannGen_mul_grassmannConjGen (K : ℕ) (p q : Fin K) :
    grassmannGen K p * grassmannConjGen K q = -(grassmannConjGen K q * grassmannGen K p) := by
  have h := IsSuperCommutative.mul_comm_koszul (𝒜 := grassmannGrading K)
    (grassmannGen_mem_one K p) (grassmannConjGen_mem_one K q)
  simpa [koszulSign_one_one] using h

theorem grassmannGen_mul_comm (K : ℕ) (p q : Fin K) :
    grassmannGen K p * grassmannGen K q = -(grassmannGen K q * grassmannGen K p) := by
  have h := IsSuperCommutative.mul_comm_koszul (𝒜 := grassmannGrading K)
    (grassmannGen_mem_one K p) (grassmannGen_mem_one K q)
  simpa [koszulSign_one_one] using h

theorem grassmannConjGen_mul_comm (K : ℕ) (p q : Fin K) :
    grassmannConjGen K p * grassmannConjGen K q =
      -(grassmannConjGen K q * grassmannConjGen K p) := by
  have h := IsSuperCommutative.mul_comm_koszul (𝒜 := grassmannGrading K)
    (grassmannConjGen_mem_one K p) (grassmannConjGen_mem_one K q)
  simpa [koszulSign_one_one] using h

/-- Scalar body projection `ComplexGrassmannAlgebra K →ₐ[ℂ] ℂ`. -/
noncomputable def grassmannBody (K : ℕ) : ComplexGrassmannAlgebra K →ₐ[ℂ] ℂ :=
  exteriorAugmentation ℂ (Fin K ⊕ Fin K → ℂ)

@[simp]
theorem grassmannBody_gen (K : ℕ) (p : Fin K) :
    grassmannBody K (grassmannGen K p) = 0 := by
  simp [grassmannBody, grassmannGen]

@[simp]
theorem grassmannBody_conjGen (K : ℕ) (p : Fin K) :
    grassmannBody K (grassmannConjGen K p) = 0 := by
  simp [grassmannBody, grassmannConjGen]

/-- Nilpotent soul `x - algebraMap ℂ _ (grassmannBody K x)`. -/
noncomputable def grassmannSoul (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    ComplexGrassmannAlgebra K :=
  x - algebraMap ℂ (ComplexGrassmannAlgebra K) (grassmannBody K x)

@[simp]
theorem grassmannBody_add_soul (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    algebraMap ℂ (ComplexGrassmannAlgebra K) (grassmannBody K x) + grassmannSoul K x = x :=
  add_sub_cancel _ _

@[simp]
theorem grassmannBody_soul (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    grassmannBody K (grassmannSoul K x) = 0 := by
  simp [grassmannSoul]

@[simp]
theorem grassmannSoul_algebraMap (K : ℕ) (z : ℂ) :
    grassmannSoul K (algebraMap ℂ (ComplexGrassmannAlgebra K) z) = 0 := by
  simp [grassmannSoul]

@[simp]
theorem grassmannSoul_zero (K : ℕ) : grassmannSoul K 0 = 0 := by
  simp [grassmannSoul]

@[simp]
theorem grassmannSoul_add (K : ℕ) (x y : ComplexGrassmannAlgebra K) :
    grassmannSoul K (x + y) = grassmannSoul K x + grassmannSoul K y := by
  simp only [grassmannSoul, map_add]; abel

@[simp]
theorem grassmannSoul_smul (K : ℕ) (z : ℂ) (x : ComplexGrassmannAlgebra K) :
    grassmannSoul K (z • x) = z • grassmannSoul K x := by
  rw [grassmannSoul, grassmannSoul, map_smul, smul_eq_mul, map_mul,
    ← Algebra.smul_def, smul_sub]

theorem grassmannSoul_mem_zero {K : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) : grassmannSoul K x ∈ grassmannGrading K 0 :=
  sub_mem hx (SetLike.algebraMap_mem_graded (grassmannGrading K) (grassmannBody K x))

/-- Subspace of Grassmann elements of exterior degree at most `m`. -/
noncomputable def grassmannDegLe (K m : ℕ) : Submodule ℂ (ComplexGrassmannAlgebra K) :=
  ⨆ (d : ℕ) (_ : d ≤ m), ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ)

private noncomputable def exteriorPowerGe (K m : ℕ) : Submodule ℂ (ComplexGrassmannAlgebra K) :=
  ⨆ (d : ℕ) (_ : m ≤ d), ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ)

private lemma ι_mem_exteriorPower_one (K : ℕ) (v : Fin K ⊕ Fin K → ℂ) :
    ExteriorAlgebra.ι ℂ v ∈ ⋀[ℂ]^1 (Fin K ⊕ Fin K → ℂ) := by
  change ExteriorAlgebra.ι ℂ v ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ 1
  rw [pow_one]
  exact LinearMap.mem_range_self _ v

private lemma mem_grassmannDegLe {K d m : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ)) (hdm : d ≤ m) : x ∈ grassmannDegLe K m :=
  Submodule.mem_iSup_of_mem d (Submodule.mem_iSup_of_mem hdm hx)

private lemma mul_mem_grassmannDegLe {K m₁ m₂ : ℕ} {x y : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannDegLe K m₁) (hy : y ∈ grassmannDegLe K m₂) :
    x * y ∈ grassmannDegLe K (m₁ + m₂) := by
  have hle : grassmannDegLe K m₁ * grassmannDegLe K m₂ ≤ grassmannDegLe K (m₁ + m₂) := by
    rw [grassmannDegLe, grassmannDegLe]
    simp_rw [Submodule.iSup_mul, Submodule.mul_iSup]
    exact iSup₂_le fun d₁ hd₁ ↦ iSup₂_le fun d₂ hd₂ ↦ Submodule.mul_le.mpr fun a ha b hb ↦
      mem_grassmannDegLe (SetLike.mul_mem_graded ha hb) (by omega)
  exact hle (Submodule.mul_mem_mul hx hy)

private lemma pow_mem_grassmannDegLe {K m : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannDegLe K m) (n : ℕ) : x ^ n ∈ grassmannDegLe K (n * m) := by
  induction n with
  | zero =>
    simpa using mem_grassmannDegLe
      (SetLike.algebraMap_mem_graded (fun d ↦ ⋀[ℂ]^d _) (1 : ℂ)) (Nat.zero_le 0)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_grassmannDegLe ih hx

private lemma mul_mem_exteriorPowerGe {K m₁ m₂ : ℕ} {x y : ComplexGrassmannAlgebra K}
    (hx : x ∈ exteriorPowerGe K m₁) (hy : y ∈ exteriorPowerGe K m₂) :
    x * y ∈ exteriorPowerGe K (m₁ + m₂) := by
  have hle : exteriorPowerGe K m₁ * exteriorPowerGe K m₂ ≤ exteriorPowerGe K (m₁ + m₂) := by
    rw [exteriorPowerGe, exteriorPowerGe]
    simp_rw [Submodule.iSup_mul, Submodule.mul_iSup]
    exact iSup₂_le fun d₁ hd₁ ↦ iSup₂_le fun d₂ hd₂ ↦ Submodule.mul_le.mpr fun a ha b hb ↦
      Submodule.mem_iSup_of_mem (d₁ + d₂)
        (Submodule.mem_iSup_of_mem (by omega) (SetLike.mul_mem_graded ha hb))
  exact hle (Submodule.mul_mem_mul hx hy)

private lemma pow_mem_exteriorPowerGe {K m : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ exteriorPowerGe K m) (n : ℕ) : x ^ n ∈ exteriorPowerGe K (n * m) := by
  induction n with
  | zero =>
    rw [pow_zero, Nat.zero_mul, exteriorPowerGe]
    exact Submodule.mem_iSup_of_mem 0
      (Submodule.mem_iSup_of_mem le_rfl (SetLike.one_mem_graded (fun d ↦ ⋀[ℂ]^d _)))
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact mul_mem_exteriorPowerGe ih hx

private lemma exteriorPower_eq_bot_of_lt (K : ℕ) {d : ℕ} (hd : 2 * K < d) :
    ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  have hrank : Module.finrank ℂ (Fin K ⊕ Fin K → ℂ) < d := by
    simp [two_mul] at hd ⊢; omega
  exact congrArg Subtype.val (exteriorPower.eq_zero_of_finrank_lt d hrank ⟨x, hx⟩)

private lemma grassmannBody_eq_zero_of_mem_exteriorPower_pos {K n : ℕ} (hn : 0 < n)
    {x : ComplexGrassmannAlgebra K} (hx : x ∈ ⋀[ℂ]^n (Fin K ⊕ Fin K → ℂ)) :
    grassmannBody K x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  change x ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ (m + 1) at hx
  rw [pow_succ] at hx
  have hle : ((LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ m) *
      LinearMap.range (ExteriorAlgebra.ι ℂ) ≤ LinearMap.ker (grassmannBody K).toLinearMap := by
    rw [Submodule.mul_le]
    rintro a _ _ ⟨v, rfl⟩
    change grassmannBody K (a * ExteriorAlgebra.ι ℂ v) = 0
    rw [map_mul, grassmannBody, exteriorAugmentation_ι, mul_zero]
  exact hle hx

private lemma eq_algebraMap_body_of_mem_exteriorPower_zero {K : ℕ}
    {x : ComplexGrassmannAlgebra K} (hx : x ∈ ⋀[ℂ]^0 (Fin K ⊕ Fin K → ℂ)) :
    x = algebraMap ℂ (ComplexGrassmannAlgebra K) (grassmannBody K x) := by
  change x ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ 0 at hx
  rw [pow_zero, Submodule.one_eq_range] at hx
  obtain ⟨z, rfl⟩ := hx
  simp

private lemma evenOdd_zero_le_sup_exteriorPowerGe_two (K : ℕ) :
    grassmannGrading K 0 ≤ ⋀[ℂ]^0 (Fin K ⊕ Fin K → ℂ) ⊔ exteriorPowerGe K 2 := by
  intro s hs
  have h2 : ∀ (m₁ m₂ : Fin K ⊕ Fin K → ℂ) (y : ComplexGrassmannAlgebra K),
      y ∈ ⋀[ℂ]^0 (Fin K ⊕ Fin K → ℂ) ⊔ exteriorPowerGe K 2 →
      ExteriorAlgebra.ι ℂ m₁ * ExteriorAlgebra.ι ℂ m₂ * y ∈
        ⋀[ℂ]^0 (Fin K ⊕ Fin K → ℂ) ⊔ exteriorPowerGe K 2 := by
    intro m₁ m₂ y hy
    have hm12 : ExteriorAlgebra.ι ℂ m₁ * ExteriorAlgebra.ι ℂ m₂ ∈ exteriorPowerGe K 2 :=
      Submodule.mem_iSup_of_mem 2 (Submodule.mem_iSup_of_mem le_rfl
        (SetLike.mul_mem_graded (ι_mem_exteriorPower_one K m₁) (ι_mem_exteriorPower_one K m₂)))
    rcases Submodule.mem_sup.mp hy with ⟨y₀, hy₀, y₂, hy₂, rfl⟩
    rw [mul_add]
    refine Submodule.mem_sup_right (add_mem ?_ ?_)
    · have hy₀' : y₀ ∈ exteriorPowerGe K 0 :=
        Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem le_rfl hy₀)
      simpa only [add_zero] using mul_mem_exteriorPowerGe hm12 hy₀'
    · have hmul := mul_mem_exteriorPowerGe hm12 hy₂
      exact (iSup₂_le fun d hd ↦ le_iSup₂_of_le d (by omega) le_rfl :
        exteriorPowerGe K (2 + 2) ≤ exteriorPowerGe K 2) hmul
  induction s, hs using CliffordAlgebra.evenOdd_induction with
  | range_ι_pow v hv =>
    change v ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ 0 at hv
    exact Submodule.mem_sup_left hv
  | add x y _ _ ihx ihy => exact add_mem ihx ihy
  | ι_mul_ι_mul m₁ m₂ x _ ih => exact h2 m₁ m₂ x ih

private lemma mem_exteriorPowerGe_two_of_mem_zero_of_body_eq_zero {K : ℕ}
    {s : ComplexGrassmannAlgebra K} (hs : s ∈ grassmannGrading K 0)
    (hb : grassmannBody K s = 0) : s ∈ exteriorPowerGe K 2 := by
  rcases Submodule.mem_sup.mp (evenOdd_zero_le_sup_exteriorPowerGe_two K hs) with
    ⟨s₀, hs₀, s₂, hs₂, rfl⟩
  have hs₂_aug : grassmannBody K s₂ = 0 := by
    have hle : exteriorPowerGe K 2 ≤ LinearMap.ker (grassmannBody K).toLinearMap :=
      iSup₂_le fun d hd _ hx ↦ grassmannBody_eq_zero_of_mem_exteriorPower_pos (by omega) hx
    exact hle hs₂
  have hs₀_aug : grassmannBody K s₀ = 0 := by
    rw [map_add, hs₂_aug, add_zero] at hb; exact hb
  have hs₀_zero : s₀ = 0 := by
    rw [eq_algebraMap_body_of_mem_exteriorPower_zero hs₀, hs₀_aug, map_zero]
  rwa [hs₀_zero, zero_add]

private lemma pow_mul_pow_eq_zero_of_add_gt {K i j : ℕ} {x y : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) (hbx : grassmannBody K x = 0)
    (hy : y ∈ grassmannGrading K 0) (hby : grassmannBody K y = 0)
    (hij : K < i + j) : x ^ i * y ^ j = 0 := by
  have hmem := mul_mem_exteriorPowerGe
    (pow_mem_exteriorPowerGe (mem_exteriorPowerGe_two_of_mem_zero_of_body_eq_zero hx hbx) i)
    (pow_mem_exteriorPowerGe (mem_exteriorPowerGe_two_of_mem_zero_of_body_eq_zero hy hby) j)
  have hbot : exteriorPowerGe K (i * 2 + j * 2) = ⊥ := by
    rw [exteriorPowerGe, eq_bot_iff]
    exact iSup₂_le fun d hd ↦ (exteriorPower_eq_bot_of_lt K (by omega)).le
  rwa [hbot, Submodule.mem_bot] at hmem

theorem pow_succ_eq_zero_of_mem_zero_of_body_eq_zero {K : ℕ}
    {s : ComplexGrassmannAlgebra K} (hs : s ∈ grassmannGrading K 0)
    (hb : grassmannBody K s = 0) : s ^ (K + 1) = 0 := by
  simpa using pow_mul_pow_eq_zero_of_add_gt (i := K + 1) (j := 0) hs hb hs hb (by omega)

theorem grassmannSoul_pow_succ_eq_zero {K : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) : (grassmannSoul K x) ^ (K + 1) = 0 :=
  pow_succ_eq_zero_of_mem_zero_of_body_eq_zero
    (grassmannSoul_mem_zero hx) (grassmannBody_soul K x)

/-- Finite truncated exponential `∑_{k=0}^K (k!)⁻¹ • x^k` on `ComplexGrassmannAlgebra K`. -/
noncomputable def grassmannExp (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    ComplexGrassmannAlgebra K :=
  ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) • x ^ k

theorem grassmannExp_def (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    grassmannExp K x = ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) • x ^ k := by
  rw [grassmannExp]

@[simp]
theorem grassmannExp_zero (K : ℕ) : grassmannExp K 0 = 1 := by
  rw [grassmannExp_def, Finset.sum_eq_single 0] <;> simp +contextual [zero_pow]

theorem grassmannExp_mem_zero {K : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) : grassmannExp K x ∈ grassmannGrading K 0 := by
  have hpow : ∀ n : ℕ, x ^ n ∈ grassmannGrading K 0 := by
    intro n; induction n with
    | zero => simpa using SetLike.one_mem_graded (grassmannGrading K)
    | succ n ih => rw [pow_succ]; exact (by simpa using SetLike.mul_mem_graded ih hx : _)
  rw [grassmannExp_def]
  exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (hpow n)

/-- Full even exponential `Complex.exp (body x) • grassmannExp K (soul x)`. -/
noncomputable def grassmannEvenExp (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    ComplexGrassmannAlgebra K :=
  Complex.exp (grassmannBody K x) • grassmannExp K (grassmannSoul K x)

theorem grassmannEvenExp_def (K : ℕ) (x : ComplexGrassmannAlgebra K) :
    grassmannEvenExp K x =
      Complex.exp (grassmannBody K x) • grassmannExp K (grassmannSoul K x) := by
  rw [grassmannEvenExp]

@[simp]
theorem grassmannEvenExp_zero (K : ℕ) : grassmannEvenExp K 0 = 1 := by
  simp [grassmannEvenExp_def]

theorem grassmannEvenExp_mem_zero {K : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) : grassmannEvenExp K x ∈ grassmannGrading K 0 :=
  Submodule.smul_mem _ _ (grassmannExp_mem_zero (grassmannSoul_mem_zero hx))

private lemma cauchy_trunc_mul {R : Type*} [Ring R] (K : ℕ) (f g : ℕ → R)
    (hvan : ∀ i j, K < i + j → f i * g j = 0) :
    (∑ i ∈ Finset.range (K + 1), f i) * (∑ j ∈ Finset.range (K + 1), g j) =
      ∑ n ∈ Finset.range (K + 1), ∑ i ∈ Finset.range (n + 1), f i * g (n - i) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product',
    show ∑ p ∈ Finset.range (K + 1) ×ˢ Finset.range (K + 1), f p.1 * g p.2 =
      ∑ p ∈ (Finset.range (K + 1) ×ˢ Finset.range (K + 1)).filter (fun p ↦ p.1 + p.2 ≤ K),
        f p.1 * g p.2 from (Finset.sum_filter_of_ne fun p _ hne ↦ by
      by_contra hlt; exact hne (hvan p.1 p.2 (Nat.lt_of_not_ge hlt))).symm, Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ (⟨p.1 + p.2, p.1⟩ : Σ _ : ℕ, ℕ)) (fun q ↦ (q.2, q.1 - q.2))
    (fun _ hp ↦ by simp at hp ⊢; omega) (fun _ hq ↦ by simp at hq ⊢; omega)
    (fun _ _ ↦ by simp) (fun _ hq ↦ by
      simp at hq; exact Sigma.ext (by dsimp; omega) (heq_of_eq rfl)) (fun _ _ ↦ by simp)

private lemma inv_factorial_mul_choose (n i : ℕ) (hi : i ≤ n) :
    ((n.factorial : ℂ)⁻¹) * (n.choose i : ℂ) =
      ((i.factorial : ℂ)⁻¹) * (((n - i).factorial : ℂ)⁻¹) := by
  have hcast : (n.choose i : ℂ) * ((i.factorial : ℂ) * ((n - i).factorial : ℂ)) =
      (n.factorial : ℂ) := by
    exact_mod_cast (by
      rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hi :
      n.choose i * (i.factorial * (n - i).factorial) = n.factorial)
  field_simp [show (n.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero n,
    show (i.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero i,
    show ((n - i).factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero (n - i)]
  linear_combination hcast

theorem commute_of_mem_zero {K : ℕ} {x : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) (y : ComplexGrassmannAlgebra K) : Commute x y := by
  classical
  change x * y = y * x
  have hsplit : y = (DirectSum.decompose (grassmannGrading K) y 0 : ComplexGrassmannAlgebra K) +
      (DirectSum.decompose (grassmannGrading K) y 1 : ComplexGrassmannAlgebra K) := by
    have hsum : y = ∑ i ∈ (DirectSum.decompose (grassmannGrading K) y).support,
        (DirectSum.decompose (grassmannGrading K) y i : ComplexGrassmannAlgebra K) :=
      (DirectSum.sum_support_decompose (grassmannGrading K) y).symm
    have hsum_univ : ∑ i ∈ (DirectSum.decompose (grassmannGrading K) y).support,
        (DirectSum.decompose (grassmannGrading K) y i : ComplexGrassmannAlgebra K) =
        ∑ i : ZMod 2, (DirectSum.decompose (grassmannGrading K) y i : ComplexGrassmannAlgebra K) :=
      Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        simp [DFinsupp.notMem_support_iff.mp hi]
    have hfin : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    calc y = ∑ i ∈ (DirectSum.decompose (grassmannGrading K) y).support,
          (DirectSum.decompose (grassmannGrading K) y i : ComplexGrassmannAlgebra K) := hsum
      _ = ∑ i : ZMod 2,
          (DirectSum.decompose (grassmannGrading K) y i : ComplexGrassmannAlgebra K) := hsum_univ
      _ = _ := by rw [hfin, Finset.sum_insert (by decide), Finset.sum_singleton]
  rw [hsplit, mul_add, add_mul]
  have h0 := IsSuperCommutative.mul_comm_koszul (𝒜 := grassmannGrading K) hx
    (DirectSum.decompose (grassmannGrading K) y 0).2
  have h1 := IsSuperCommutative.mul_comm_koszul (𝒜 := grassmannGrading K) hx
    (DirectSum.decompose (grassmannGrading K) y 1).2
  simp only [koszulSign_zero_left, one_smul] at h0 h1
  rw [h0, h1]

theorem grassmannExp_add {K : ℕ} {x y : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) (hbx : grassmannBody K x = 0)
    (hy : y ∈ grassmannGrading K 0) (hby : grassmannBody K y = 0) :
    grassmannExp K (x + y) = grassmannExp K x * grassmannExp K y := by
  rw [grassmannExp_def, grassmannExp_def, grassmannExp_def, cauchy_trunc_mul K]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [(commute_of_mem_zero hx y).add_pow, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show x ^ i * y ^ (n - i) * (n.choose i : ComplexGrassmannAlgebra K) =
        (n.choose i : ℂ) • (x ^ i * y ^ (n - i)) by
      rw [← map_natCast (algebraMap ℂ (ComplexGrassmannAlgebra K)), ← Algebra.commutes,
        ← Algebra.smul_def], smul_smul, inv_factorial_mul_choose n i hin, smul_mul_smul_comm]
  · intro i j hij
    rw [smul_mul_smul_comm, pow_mul_pow_eq_zero_of_add_gt hx hbx hy hby hij, smul_zero]

theorem grassmannEvenExp_add {K : ℕ} {x y : ComplexGrassmannAlgebra K}
    (hx : x ∈ grassmannGrading K 0) (hy : y ∈ grassmannGrading K 0) :
    grassmannEvenExp K (x + y) = grassmannEvenExp K x * grassmannEvenExp K y := by
  rw [grassmannEvenExp_def, grassmannEvenExp_def, grassmannEvenExp_def, map_add, Complex.exp_add,
    grassmannSoul_add, grassmannExp_add (grassmannSoul_mem_zero hx) (grassmannBody_soul K x)
      (grassmannSoul_mem_zero hy) (grassmannBody_soul K y), smul_mul_smul_comm]

theorem grassmannEvenExp_algebraMap_add {K : ℕ} (z : ℂ) {s : ComplexGrassmannAlgebra K}
    (hbs : grassmannBody K s = 0) :
    grassmannEvenExp K (algebraMap ℂ (ComplexGrassmannAlgebra K) z + s) =
      Complex.exp z • grassmannExp K s := by
  rw [grassmannEvenExp_def, map_add, AlgHom.commutes, hbs, add_zero, grassmannSoul_add,
    grassmannSoul_algebraMap, zero_add]
  have hsub : grassmannSoul K s = s := by rw [grassmannSoul, hbs, map_zero, sub_zero]
  rw [hsub]; rfl

/-- Canonical interleaving equivalence `Fin (2 * K) ≃ Fin K ⊕ Fin K`. -/
def grassmannBasisEquiv (K : ℕ) : Fin (2 * K) ≃ Fin K ⊕ Fin K where
  toFun i := if i.val % 2 = 0 then Sum.inr ⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
    else Sum.inl ⟨i.val / 2, Nat.div_lt_of_lt_mul (by omega)⟩
  invFun | Sum.inr p => ⟨2 * p.val, by omega⟩ | Sum.inl p => ⟨2 * p.val + 1, by omega⟩
  left_inv i := by ext; dsimp; split_ifs <;> dsimp <;> omega
  right_inv
  | Sum.inl p => by
    simp only [show (2 * p.val + 1) % 2 ≠ 0 by omega, ↓reduceIte]
    congr 1; ext; dsimp; omega
  | Sum.inr p => by
    simp only [show (2 * p.val) % 2 = 0 by omega, ↓reduceIte]
    congr 1; ext; dsimp; omega

/-- Canonical ordered basis `(θ_0^*, θ_0, …, θ_{K-1}^*, θ_{K-1})` of `Fin K ⊕ Fin K → ℂ`. -/
noncomputable def grassmannBasis (K : ℕ) : Module.Basis (Fin (2 * K)) ℂ (Fin K ⊕ Fin K → ℂ) :=
  (Pi.basisFun ℂ (Fin K ⊕ Fin K)).reindex (grassmannBasisEquiv K).symm

@[simp]
theorem ι_grassmannBasis_even (K : ℕ) (p : Fin K) :
    ExteriorAlgebra.ι ℂ (grassmannBasis K ⟨2 * p.val, by omega⟩) = grassmannConjGen K p := by
  rw [grassmannBasis, Module.Basis.reindex_apply, Equiv.symm_symm, grassmannConjGen,
    show grassmannBasisEquiv K ⟨2 * p.val, by omega⟩ = Sum.inr p by
      simp only [grassmannBasisEquiv, Equiv.coe_fn_mk, show (2 * p.val) % 2 = 0 by omega,
        ↓reduceIte]; congr 1; ext; dsimp; omega, Pi.basisFun_apply]

@[simp]
theorem ι_grassmannBasis_odd (K : ℕ) (p : Fin K) :
    ExteriorAlgebra.ι ℂ (grassmannBasis K ⟨2 * p.val + 1, by omega⟩) = grassmannGen K p := by
  rw [grassmannBasis, Module.Basis.reindex_apply, Equiv.symm_symm, grassmannGen,
    show grassmannBasisEquiv K ⟨2 * p.val + 1, by omega⟩ = Sum.inl p by
      simp only [grassmannBasisEquiv, Equiv.coe_fn_mk,
        show (2 * p.val + 1) % 2 ≠ 0 by omega, ↓reduceIte]; congr 1; ext; dsimp; omega,
    Pi.basisFun_apply]

/-- Canonical `ℂ`-linear Berezin integral `ComplexGrassmannAlgebra K →ₗ[ℂ] ℂ`. -/
noncomputable def berezinIntegral (K : ℕ) : ComplexGrassmannAlgebra K →ₗ[ℂ] ℂ :=
  (grassmannBasis K).ExteriorAlgebra.coord Finset.univ

theorem berezinIntegral_def (K : ℕ) :
    berezinIntegral K = (grassmannBasis K).ExteriorAlgebra.coord Finset.univ := by
  rw [berezinIntegral]

theorem berezinIntegral_apply (K : ℕ) (ω : ComplexGrassmannAlgebra K) :
    berezinIntegral K ω = (grassmannBasis K).ExteriorAlgebra.repr ω Finset.univ := by
  rw [berezinIntegral_def, Module.Basis.coord_apply]

@[simp]
theorem berezinIntegral_basis_univ (K : ℕ) :
    berezinIntegral K ((grassmannBasis K).ExteriorAlgebra Finset.univ) = 1 := by
  rw [berezinIntegral_def]; simp

@[simp]
theorem berezinIntegral_basis_of_ne {K : ℕ} {S : Finset (Fin (2 * K))} (hS : S ≠ Finset.univ) :
    berezinIntegral K ((grassmannBasis K).ExteriorAlgebra S) = 0 := by
  rw [berezinIntegral_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hS.symm]

theorem berezinIntegral_eq_zero_of_mem_exteriorPower_ne {K d : ℕ} {ω : ComplexGrassmannAlgebra K}
    (hω : ω ∈ ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ)) (hd : d ≠ 2 * K) :
    berezinIntegral K ω = 0 := by
  have hmem : (⟨ω, hω⟩ : ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ)) ∈
      Submodule.span ℂ (Set.range ((grassmannBasis K).exteriorPower d)) := by
    rw [((grassmannBasis K).exteriorPower d).span_eq]; trivial
  suffices ∀ x : ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ),
      x ∈ Submodule.span ℂ (Set.range ((grassmannBasis K).exteriorPower d)) →
      berezinIntegral K (x : ComplexGrassmannAlgebra K) = 0 from this ⟨ω, hω⟩ hmem
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨s, rfl⟩ := hy
    rw [← ExteriorAlgebra.basis_eq_coe_basis (grassmannBasis K) s]
    exact berezinIntegral_basis_of_ne fun huniv ↦ hd (by simpa [huniv] using s.prop.symm)
  | zero => simp
  | add u v _ _ ihu ihv => simp [ihu, ihv]
  | smul r u _ ihu => simp [ihu]

theorem berezinIntegral_eq_zero_of_mem_grassmannDegLe {K m : ℕ}
    {ω : ComplexGrassmannAlgebra K} (hω : ω ∈ grassmannDegLe K m) (hm : m < 2 * K) :
    berezinIntegral K ω = 0 :=
  (by rw [grassmannDegLe]; exact iSup₂_le fun d hd _ hx ↦
      berezinIntegral_eq_zero_of_mem_exteriorPower_ne hx (by omega) :
    grassmannDegLe K m ≤ LinearMap.ker (berezinIntegral K)) hω

private lemma list_ofFn_two_mul_prod {M : Type*} [Monoid M] :
    ∀ (n : ℕ) (f : Fin (2 * n) → M), (List.ofFn f).prod =
      (List.ofFn fun p : Fin n ↦ f ⟨2 * p.val, by omega⟩ * f ⟨2 * p.val + 1, by omega⟩).prod
  | 0, _ => by simp
  | n + 1, f => by
    have ha : (List.ofFn f).prod =
        (List.ofFn fun i : Fin (2 * n + 1) ↦ f i.castSucc).prod * f (Fin.last _) := by
      rw [List.ofFn_succ', List.prod_concat]; rfl
    rw [ha, show (List.ofFn fun i : Fin (2 * n + 1) ↦ f i.castSucc).prod =
        (List.ofFn fun i : Fin (2 * n) ↦ f i.castSucc.castSucc).prod *
          f (Fin.last (2 * n)).castSucc by rw [List.ofFn_succ', List.prod_concat],
      mul_assoc, list_ofFn_two_mul_prod n _, List.ofFn_succ', List.prod_concat]; rfl

private lemma fin_orderEmb_univ_eq {n : ℕ} (e : Fin n ↪o Fin n) (i : Fin n) : e i = i := by
  have hle : ∀ j : Fin n, j.val ≤ (e j).val := fun j ↦ e.strictMono.id_le j
  have hge : ∀ k : ℕ, ∀ j : Fin n, n - 1 - j.val = k → (e j).val ≤ j.val := by
    intro k; induction k with
    | zero => intro j hj; omega
    | succ k ih =>
      intro j hj
      have hj1 : j.val + 1 < n := by omega
      have hlt : (e j).val < (e ⟨j.val + 1, hj1⟩).val :=
        e.strictMono (show j < ⟨j.val + 1, hj1⟩ from Nat.lt_succ_self j.val)
      have hnext : (e ⟨j.val + 1, hj1⟩).val ≤ j.val + 1 := ih ⟨j.val + 1, hj1⟩ (by dsimp; omega)
      omega
  exact Fin.ext (le_antisymm (hge (n - 1 - i.val) i rfl) (hle i))

private lemma grassmannBasis_top_eq_ιMulti (K : ℕ) :
    (grassmannBasis K).ExteriorAlgebra Finset.univ =
      ExteriorAlgebra.ιMulti ℂ (2 * K) (grassmannBasis K) := by
  rw [ExteriorAlgebra.basis_apply]
  dsimp only [ExteriorAlgebra.ιMulti_family]
  rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply]
  have hcard : (Finset.univ : Finset (Fin (2 * K))).card = 2 * K := by simp
  let emb := Set.powersetCard.ofFinEmbEquiv.symm
    (Set.powersetCard.prodEquiv.symm (Finset.univ : Finset (Fin (2 * K)))).snd
  let e : Fin (2 * K) ↪o Fin (2 * K) := (Fin.castOrderIso hcard.symm).toOrderEmbedding.trans emb
  congr 1; apply List.ext_getElem (by simp [hcard])
  intro n h1 h2
  simp only [List.getElem_ofFn, Function.comp_apply]
  congr 2
  exact fin_orderEmb_univ_eq e ⟨n, by simpa using h2⟩

private lemma grassmannBasis_top_eq_prod (K : ℕ) :
    (grassmannBasis K).ExteriorAlgebra Finset.univ =
      (List.ofFn fun p : Fin K ↦ grassmannConjGen K p * grassmannGen K p).prod := by
  rw [grassmannBasis_top_eq_ιMulti, ExteriorAlgebra.ιMulti_apply, list_ofFn_two_mul_prod K]
  congr 1; refine List.ofFn_inj.mpr (funext fun p ↦ ?_)
  rw [ι_grassmannBasis_even, ι_grassmannBasis_odd]

@[simp]
theorem berezinIntegral_prod_conjGen_mul_gen (K : ℕ) :
    berezinIntegral K (List.ofFn fun p : Fin K ↦ grassmannConjGen K p * grassmannGen K p).prod =
      1 := by
  rw [← grassmannBasis_top_eq_prod K, berezinIntegral_basis_univ]

private lemma exteriorAlgebra_map_mem_exteriorPower {K d : ℕ}
    (f : Module.End ℂ (Fin K ⊕ Fin K → ℂ)) {ω : ComplexGrassmannAlgebra K}
    (hω : ω ∈ ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ)) :
    ExteriorAlgebra.map f ω ∈ ⋀[ℂ]^d (Fin K ⊕ Fin K → ℂ) := by
  change ω ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ d at hω
  change ExteriorAlgebra.map f ω ∈ (LinearMap.range (ExteriorAlgebra.ι ℂ : _ →ₗ[ℂ] _)) ^ d
  induction d generalizing ω with
  | zero =>
    rw [pow_zero, Submodule.one_eq_range] at hω ⊢
    obtain ⟨r, rfl⟩ := hω
    exact ⟨r, by simp⟩
  | succ d ih =>
    rw [pow_succ] at hω ⊢
    refine Submodule.mul_induction_on hω (fun a ha b hb ↦ ?_) (fun x y hx hy ↦ ?_)
    · rw [map_mul]
      obtain ⟨v, rfl⟩ := hb
      exact Submodule.mul_mem_mul (ih ha) ⟨f v, by simp⟩
    · rw [map_add]; exact add_mem hx hy

/-- **Determinant change of variables for Berezin integration**. -/
@[simp]
theorem berezinIntegral_map (K : ℕ) (f : Module.End ℂ (Fin K ⊕ Fin K → ℂ))
    (ω : ComplexGrassmannAlgebra K) :
    berezinIntegral K (ExteriorAlgebra.map f ω) = LinearMap.det f * berezinIntegral K ω := by
  change (berezinIntegral K ∘ₗ (ExteriorAlgebra.map f).toLinearMap) ω =
    (LinearMap.det f • berezinIntegral K) ω
  refine LinearMap.congr_fun ((grassmannBasis K).ExteriorAlgebra.ext fun S ↦ ?_) ω
  simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.smul_apply, smul_eq_mul]
  by_cases hS : S = Finset.univ
  · subst hS
    rw [berezinIntegral_basis_univ, mul_one, grassmannBasis_top_eq_ιMulti]
    have hmap : ExteriorAlgebra.map f (ExteriorAlgebra.ιMulti ℂ (2 * K) (grassmannBasis K)) =
        ExteriorAlgebra.ιMulti ℂ (2 * K) (fun i ↦ f (grassmannBasis K i)) := by
      rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod]
      congr 1; simp [List.map_ofFn, Function.comp_def]
    rw [hmap]
    let alt : (Fin K ⊕ Fin K → ℂ) [⋀^Fin (2 * K)]→ₗ[ℂ] ℂ :=
      (berezinIntegral K).compAlternatingMap (ExteriorAlgebra.ιMulti ℂ (2 * K))
    change alt (fun i ↦ f (grassmannBasis K i)) = LinearMap.det f
    have halt1 : alt (grassmannBasis K) = 1 := by
      change berezinIntegral K (ExteriorAlgebra.ιMulti ℂ (2 * K) (grassmannBasis K)) = 1
      rw [← grassmannBasis_top_eq_ιMulti, berezinIntegral_basis_univ]
    rw [alt.eq_smul_basis_det (grassmannBasis K), smul_apply, smul_eq_mul,
      halt1, one_mul, Module.Basis.det_apply, ← LinearMap.det_toMatrix (grassmannBasis K)]
    congr 1; ext i j
    simp [Module.Basis.toMatrix_apply, LinearMap.toMatrix_apply]
  · have hmem : (grassmannBasis K).ExteriorAlgebra S ∈ ⋀[ℂ]^S.card (Fin K ⊕ Fin K → ℂ) := by
      let s : Set.powersetCard (Fin (2 * K)) S.card := Set.powersetCard.ofCard rfl
      have hs : (s : Finset (Fin (2 * K))) = S := rfl
      rw [← hs, ExteriorAlgebra.basis_eq_coe_basis]
      exact ((grassmannBasis K).exteriorPower S.card s).prop
    have hcard : S.card ≠ 2 * K := fun h ↦ hS (Finset.eq_univ_of_card S (by simpa using h))
    rw [berezinIntegral_eq_zero_of_mem_exteriorPower_ne
        (exteriorAlgebra_map_mem_exteriorPower f hmem) hcard,
      berezinIntegral_basis_of_ne hS, mul_zero]

/-- **Vanishing of total Berezin derivatives**: `∫ ∂_φ ω = 0`. -/
@[simp]
theorem berezinIntegral_contractLeft_eq_zero (K : ℕ)
    (φ : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ)) (ω : ComplexGrassmannAlgebra K) :
    berezinIntegral K (CliffordAlgebra.contractLeft (Q := 0) φ ω) = 0 := by
  classical
  let d := DirectSum.decompose (fun n : ℕ ↦ ⋀[ℂ]^n (Fin K ⊕ Fin K → ℂ)) ω
  have hsum : ω = ∑ n ∈ d.support, (d n : ComplexGrassmannAlgebra K) :=
    (DirectSum.sum_support_decompose _ ω).symm
  rw [hsum, map_sum, map_sum]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  cases n with
  | zero =>
    rw [TauCeti.ExteriorAlgebra.contractLeft_eq_zero_of_mem_exteriorPower_zero φ (d 0).2,
      map_zero]
  | succ m =>
    by_cases hm : m < 2 * K
    · exact berezinIntegral_eq_zero_of_mem_exteriorPower_ne
        (TauCeti.ExteriorAlgebra.contractLeft_mem_exteriorPower φ (d (m + 1)).2) (by omega)
    · rw [show (d (m + 1) : ComplexGrassmannAlgebra K) = 0 from (Submodule.mem_bot ℂ).mp
          (exteriorPower_eq_bot_of_lt K (d := m + 1) (by omega) ▸ (d (m + 1)).2),
        map_zero, map_zero]

private lemma sum_sq_zero_comm_pow_succ_eq_zero {R : Type*} [Ring R] {ι : Type*}
    (u : ι → R) (hcomm : ∀ i j, Commute (u i) (u j)) (hsq : ∀ i, u i ^ 2 = 0) :
    ∀ s : Finset ι, (∑ i ∈ s, u i) ^ (s.card + 1) = 0 := by
  classical intro s; induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
      (Commute.sum_right _ _ _ fun i _ ↦ hcomm a i).add_pow]
    refine Finset.sum_eq_zero fun k _ ↦ ?_; rcases k with _ | _ | k
    · simp [pow_succ, ih]
    · simp [ih]
    · rw [show k + 1 + 1 = 2 + k by omega, pow_add, hsq a, zero_mul, zero_mul, zero_mul]

private lemma sum_sq_zero_comm_pow_list {R : Type*} [Ring R] :
    ∀ (n : ℕ) (u : Fin n → R), (∀ i j, Commute (u i) (u j)) → (∀ i, u i ^ 2 = 0) →
      (∑ p : Fin n, u p) ^ n = (n.factorial : ℕ) • (List.ofFn u).prod
  | 0, _, _, _ => by simp
  | n + 1, u, hcomm, hsq => by
    rw [Fin.sum_univ_castSucc, List.ofFn_succ', List.prod_concat]
    have ih := sum_sq_zero_comm_pow_list n (fun p ↦ u p.castSucc) (fun _ _ ↦ hcomm _ _)
      (fun _ ↦ hsq _)
    rw [(Commute.sum_left _ _ _ fun _ _ ↦ hcomm _ _).add_pow, Finset.sum_eq_single n]
    · simp only [Nat.add_sub_cancel_left, pow_one, Nat.choose_succ_self_right, ih,
        Nat.factorial_succ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      simpa [mul_assoc] using (Nat.cast_commute (n + 1) ((n.factorial : R) *
        (List.ofFn fun p : Fin n ↦ u p.castSucc).prod * u (Fin.last n))).eq.symm
    · intro k hk _; by_cases hkn1 : k = n + 1
      · subst hkn1; have h0 := sum_sq_zero_comm_pow_succ_eq_zero (fun p : Fin n ↦ u p.castSucc)
          (fun _ _ ↦ hcomm _ _) (fun _ ↦ hsq _) Finset.univ
        simp only [Finset.card_univ, Fintype.card_fin] at h0; rw [h0, zero_mul, zero_mul]
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' (by
          have := Finset.mem_range.mp hk; omega : 2 ≤ n + 1 - k)
        rw [hr, pow_add, hsq (Fin.last n), mul_zero, mul_zero, zero_mul]
    · simp

private lemma oddPair_mem_zero (K : ℕ) (p : Fin K) :
    grassmannConjGen K p * grassmannGen K p ∈ grassmannGrading K 0 := by
  simpa [show (1 : ZMod 2) + 1 = 0 by decide] using
    SetLike.mul_mem_graded (grassmannConjGen_mem_one K p) (grassmannGen_mem_one K p)

private lemma oddPair_sq (K : ℕ) (p : Fin K) :
    (grassmannConjGen K p * grassmannGen K p) ^ 2 = 0 := by
  rw [sq, mul_assoc, ← mul_assoc (grassmannGen K p), grassmannGen_mul_grassmannConjGen K p p,
    neg_mul, mul_neg, mul_assoc, ← sq, grassmannGen_sq, mul_zero, mul_zero, neg_zero]

theorem berezinIntegral_exp_oddPairs (K : ℕ) :
    berezinIntegral K
        (grassmannExp K (∑ p : Fin K, grassmannConjGen K p * grassmannGen K p)) = 1 := by
  rw [grassmannExp_def, map_sum, Finset.sum_eq_single K]
  · have hpow : (∑ p : Fin K, grassmannConjGen K p * grassmannGen K p) ^ K = (K.factorial : ℂ) •
        (List.ofFn fun p : Fin K ↦ grassmannConjGen K p * grassmannGen K p).prod := by
      simpa [← Nat.cast_smul_eq_nsmul ℂ] using sum_sq_zero_comm_pow_list K
        (fun p ↦ grassmannConjGen K p * grassmannGen K p)
        (fun i _ ↦ commute_of_mem_zero (oddPair_mem_zero K i) _) (oddPair_sq K)
    rw [map_smul, hpow, map_smul, berezinIntegral_prod_conjGen_mul_gen, smul_eq_mul, smul_eq_mul,
      mul_one, inv_mul_cancel₀ (by exact_mod_cast Nat.factorial_ne_zero K)]
  · intro k hk _; have := Finset.mem_range.mp hk
    have hmem : (∑ p : Fin K, grassmannConjGen K p * grassmannGen K p) ^ k ∈
        grassmannDegLe K (k * 2) := pow_mem_grassmannDegLe (Submodule.sum_mem _ fun p _ ↦
      mem_grassmannDegLe (by
        rw [grassmannConjGen, grassmannGen]
        simpa using SetLike.mul_mem_graded (ι_mem_exteriorPower_one K _)
          (ι_mem_exteriorPower_one K _)) (le_refl 2)) k
    rw [map_smul, berezinIntegral_eq_zero_of_mem_grassmannDegLe hmem (by omega), smul_zero]
  · simp

private noncomputable def grassmannQuadMap (K : ℕ) (A : Matrix (Fin K) (Fin K) ℂ) :
    Module.End ℂ (Fin K ⊕ Fin K → ℂ) :=
  (LinearMap.toMatrix (Pi.basisFun ℂ (Fin K ⊕ Fin K)) (Pi.basisFun ℂ (Fin K ⊕ Fin K))).symm
    (Matrix.fromBlocks Aᵀ 0 0 1)

/-- **Gaussian Berezin integral**: `∫ exp(∑ p q, A p q • θ_p^* θ_q) = det A`. -/
theorem berezinIntegral_exp_quadratic (K : ℕ) (A : Matrix (Fin K) (Fin K) ℂ) :
    berezinIntegral K (grassmannExp K
        (∑ p : Fin K, ∑ q : Fin K, A p q • (grassmannConjGen K p * grassmannGen K q))) =
      A.det := by
  have hinl (p : Fin K) : grassmannQuadMap K A (Pi.single (Sum.inl p) (1 : ℂ)) =
      ∑ q : Fin K, A p q • Pi.single (Sum.inl q) (1 : ℂ) := by
    rw [← Pi.basisFun_apply ℂ _ (Sum.inl p), grassmannQuadMap, LinearMap.toMatrix_symm,
      Matrix.toLin_self]; simp [Fintype.sum_sum_type, Pi.basisFun_apply]
  have hinr (p : Fin K) : grassmannQuadMap K A (Pi.single (Sum.inr p) (1 : ℂ)) =
      Pi.single (Sum.inr p) (1 : ℂ) := by
    rw [← Pi.basisFun_apply ℂ _ (Sum.inr p), grassmannQuadMap, LinearMap.toMatrix_symm,
      Matrix.toLin_self]; simp [Fintype.sum_sum_type, Pi.basisFun_apply, Matrix.one_apply]
  have hdet : LinearMap.det (grassmannQuadMap K A) = A.det := by
    rw [← LinearMap.det_toMatrix (Pi.basisFun ℂ _), grassmannQuadMap,
      LinearEquiv.apply_symm_apply, Matrix.det_fromBlocks_zero₁₂, Matrix.det_transpose,
      Matrix.det_one, mul_one]
  have hmap : ExteriorAlgebra.map (grassmannQuadMap K A)
      (∑ p : Fin K, grassmannConjGen K p * grassmannGen K p) =
      ∑ p : Fin K, ∑ q : Fin K, A p q • (grassmannConjGen K p * grassmannGen K q) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_mul, grassmannConjGen, grassmannGen, ExteriorAlgebra.map_apply_ι,
      ExteriorAlgebra.map_apply_ι, hinr, hinl, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ ↦ by rw [map_smul, mul_smul_comm]; rfl
  have hexp : ExteriorAlgebra.map (grassmannQuadMap K A)
      (grassmannExp K (∑ p : Fin K, grassmannConjGen K p * grassmannGen K p)) = grassmannExp K
        (∑ p : Fin K, ∑ q : Fin K, A p q • (grassmannConjGen K p * grassmannGen K q)) := by
    rw [grassmannExp_def, grassmannExp_def, map_sum, ← hmap]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_smul, map_pow]
  rw [← hexp, berezinIntegral_map, hdet, berezinIntegral_exp_oddPairs, mul_one]

private lemma det_add_single_sub_det {K : ℕ} (A : Matrix (Fin K) (Fin K) ℂ) (a b : Fin K) :
    (A + Matrix.single a b (1 : ℂ)).det - A.det = A.adjugate b a := by
  have hrow : A + Matrix.single a b (1 : ℂ) =
      A.updateRow a (A a + Pi.single b (1 : ℂ)) := by
    ext i j
    by_cases hi : i = a
    · subst hi; simp [Matrix.updateRow_self, Matrix.single_apply, Pi.single_apply, eq_comm]
    · simp [Matrix.updateRow_apply, hi, Ne.symm hi]
  rw [hrow, Matrix.det_updateRow_add, Matrix.updateRow_eq_self, add_sub_cancel_left,
    ← Matrix.adjugate_apply]

/-- **Two-point Gaussian Berezin Wick / cofactor theorem**:
`∫ θ_a^* θ_b exp(∑ p q, A p q • θ_p^* θ_q) = (adjugate A) b a`. -/
theorem berezinIntegral_conjGen_mul_gen_exp_quadratic (K : ℕ)
    (A : Matrix (Fin K) (Fin K) ℂ) (a b : Fin K) :
    berezinIntegral K ((grassmannConjGen K a * grassmannGen K b) *
        grassmannExp K (∑ p : Fin K, ∑ q : Fin K,
          A p q • (grassmannConjGen K p * grassmannGen K q))) =
      A.adjugate b a := by
  let Q : ComplexGrassmannAlgebra K :=
    ∑ p : Fin K, ∑ q : Fin K, A p q • (grassmannConjGen K p * grassmannGen K q)
  let e : ComplexGrassmannAlgebra K := grassmannConjGen K a * grassmannGen K b
  have he_mem : e ∈ grassmannGrading K 0 := by
    simpa [e, show (1 : ZMod 2) + 1 = 0 by decide] using
      SetLike.mul_mem_graded (grassmannConjGen_mem_one K a) (grassmannGen_mem_one K b)
  have he_sq : e ^ 2 = 0 := by
    rw [sq]; dsimp [e]
    rw [mul_assoc, ← mul_assoc (grassmannGen K b), grassmannGen_mul_grassmannConjGen K b a,
      neg_mul, mul_neg, mul_assoc, ← sq, grassmannGen_sq, mul_zero, mul_zero, neg_zero]
  have hQ_mem : Q ∈ grassmannGrading K 0 := Submodule.sum_mem _ fun p _ ↦
    Submodule.sum_mem _ fun q _ ↦ Submodule.smul_mem _ _ (by
      simpa [show (1 : ZMod 2) + 1 = 0 by decide] using
        SetLike.mul_mem_graded (grassmannConjGen_mem_one K p) (grassmannGen_mem_one K q))
  have hQ_body : grassmannBody K Q = 0 := by simp [Q]
  have he_body : grassmannBody K e = 0 := by simp [e]
  have hexp_e : grassmannExp K e = 1 + e := by
    rw [grassmannExp_def, ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.zero_lt_succ K))]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]
    by_cases hK : K = 0
    · exact Fin.elim0 (hK ▸ a)
    · have h1mem : 1 ∈ (Finset.range (K + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_range.mpr (by omega)⟩
      rw [Finset.sum_eq_single 1]
      · simp
      · intro k hk hk1
        have hk0 : k ≠ 0 := (Finset.mem_erase.mp hk).1
        obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
        rw [pow_add, he_sq, mul_zero, smul_zero]
      · exact fun h ↦ absurd h1mem h
  have hsum_eq : Q + e = ∑ p : Fin K, ∑ q : Fin K,
      (A + Matrix.single a b (1 : ℂ)) p q • (grassmannConjGen K p * grassmannGen K q) := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
    congr 1
    dsimp [e]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro q _ hqb; simp [hqb.symm]
      · intro hb; exact absurd (Finset.mem_univ b) hb
    · intro p _ hpa
      refine Finset.sum_eq_zero fun q _ ↦ ?_
      simp [hpa.symm]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hmul : grassmannExp K (Q + e) = grassmannExp K Q + e * grassmannExp K Q := by
    rw [grassmannExp_add hQ_mem hQ_body he_mem he_body, hexp_e, mul_add, mul_one,
      (commute_of_mem_zero (grassmannExp_mem_zero hQ_mem) e).eq]
  have hi1 := berezinIntegral_exp_quadratic K (A + Matrix.single a b (1 : ℂ))
  have hi0 := berezinIntegral_exp_quadratic K A
  rw [← hsum_eq, hmul, map_add] at hi1
  change berezinIntegral K (grassmannExp K Q) + berezinIntegral K (e * grassmannExp K Q) =
    (A + Matrix.single a b 1).det at hi1
  rw [hi0] at hi1
  have hsub := congrArg (· - A.det) hi1
  simpa only [add_sub_cancel_left, det_add_single_sub_det] using hsub

/-- Causal vanishing of the two-point Berezin expectation whenever `(A⁻¹) b a = 0`. -/
theorem berezinIntegral_conjGen_mul_gen_exp_quadratic_eq_zero_of_inv_eq_zero (K : ℕ)
    {A : Matrix (Fin K) (Fin K) ℂ} (hdet : A.det ≠ 0) {a b : Fin K} (hinv : A⁻¹ b a = 0) :
    berezinIntegral K ((grassmannConjGen K a * grassmannGen K b) *
        grassmannExp K (∑ p : Fin K, ∑ q : Fin K,
          A p q • (grassmannConjGen K p * grassmannGen K q))) = 0 := by
  rw [berezinIntegral_conjGen_mul_gen_exp_quadratic]
  have h : A.adjugate = A.det • A⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv', mul_inv_cancel₀ hdet, one_smul]
  rw [h, Matrix.smul_apply, hinv, smul_zero]

theorem berezinIntegral_gen_mul_conjGen_exp_quadratic (K : ℕ)
    (A : Matrix (Fin K) (Fin K) ℂ) (a b : Fin K) :
    berezinIntegral K ((grassmannGen K a * grassmannConjGen K b) *
        grassmannExp K (∑ p : Fin K, ∑ q : Fin K,
          A p q • (grassmannConjGen K p * grassmannGen K q))) =
      -A.adjugate a b := by
  rw [grassmannGen_mul_grassmannConjGen, neg_mul, map_neg,
    berezinIntegral_conjGen_mul_gen_exp_quadratic]

end BerezinAlgebra

/-! ### 2. Coordinate super-derivatives and iterated Berezin–Lebesgue integrals -/

section SuperDerivatives

/-- `ComplexGrassmannAlgebra K`-valued superfields on `(h, k) ∈ (Fin K → ℝ) × (Fin K → ℝ)`. -/
abbrev Superfield (K : ℕ) : Type := (Fin K → ℝ) → (Fin K → ℝ) → ComplexGrassmannAlgebra K

/-- Coordinate Fréchet derivative of a `ComplexGrassmannAlgebra K`-valued function along basis
direction `p`. -/
noncomputable def coordPartialAlg (K : ℕ) (p : Fin K)
    (f : (Fin K → ℝ) → ComplexGrassmannAlgebra K) (x : Fin K → ℝ) : ComplexGrassmannAlgebra K :=
  ∑ S : Finset (Fin (2 * K)),
    (fderiv ℝ (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (f u) S) x (Pi.single p 1)) •
      (grassmannBasis K).ExteriorAlgebra S

/-- Differentiability of all Grassmann-basis coordinates of `f` at `x`. -/
def AlgDiffAt (K : ℕ) (f : (Fin K → ℝ) → ComplexGrassmannAlgebra K) (x : Fin K → ℝ) : Prop :=
  ∀ S : Finset (Fin (2 * K)),
    DifferentiableAt ℝ (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (f u) S) x

theorem algDiffAt_const (K : ℕ) (c : ComplexGrassmannAlgebra K) (x : Fin K → ℝ) :
    AlgDiffAt K (fun _ ↦ c) x := fun _ ↦ differentiableAt_const _

theorem algDiffAt_algebraMap {K : ℕ} {z : (Fin K → ℝ) → ℂ} {x : Fin K → ℝ}
    (hz : DifferentiableAt ℝ z x) :
    AlgDiffAt K (fun u ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (z u)) x := by
  intro S
  have heq : (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr
      (algebraMap ℂ (ComplexGrassmannAlgebra K) (z u)) S) =
      fun u ↦ z u * (grassmannBasis K).ExteriorAlgebra.repr 1 S := by
    ext u; rw [Algebra.algebraMap_eq_smul_one, map_smul, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul]
  rw [heq]; exact hz.mul_const _

theorem algDiffAt_smul_const {K : ℕ} {c : (Fin K → ℝ) → ℂ} {x : Fin K → ℝ}
    (hc : DifferentiableAt ℝ c x) (ω : ComplexGrassmannAlgebra K) :
    AlgDiffAt K (fun u ↦ c u • ω) x := by
  intro S
  have heq : (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (c u • ω) S) =
      fun u ↦ c u * (grassmannBasis K).ExteriorAlgebra.repr ω S := by
    ext u; rw [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [heq]; exact hc.mul_const _

theorem algDiffAt_add {K : ℕ} {f g : (Fin K → ℝ) → ComplexGrassmannAlgebra K} {x : Fin K → ℝ}
    (hf : AlgDiffAt K f x) (hg : AlgDiffAt K g x) : AlgDiffAt K (fun u ↦ f u + g u) x := by
  intro S
  have heq : (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (f u + g u) S) =
      fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (f u) S +
        (grassmannBasis K).ExteriorAlgebra.repr (g u) S := by ext u; simp
  rw [heq]; exact (hf S).add (hg S)

theorem algDiffAt_neg {K : ℕ} {f : (Fin K → ℝ) → ComplexGrassmannAlgebra K} {x : Fin K → ℝ}
    (hf : AlgDiffAt K f x) : AlgDiffAt K (fun u ↦ -f u) x := by
  intro S
  have heq : (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (-f u) S) =
      fun u ↦ -((grassmannBasis K).ExteriorAlgebra.repr (f u) S) := by ext u; simp
  rw [heq]; exact (hf S).neg

theorem algDiffAt_sub {K : ℕ} {f g : (Fin K → ℝ) → ComplexGrassmannAlgebra K} {x : Fin K → ℝ}
    (hf : AlgDiffAt K f x) (hg : AlgDiffAt K g x) : AlgDiffAt K (fun u ↦ f u - g u) x := by
  simpa only [sub_eq_add_neg] using algDiffAt_add hf (algDiffAt_neg hg)

theorem algDiffAt_sum {K : ℕ} {α : Type*} (s : Finset α)
    {f : α → (Fin K → ℝ) → ComplexGrassmannAlgebra K} {x : Fin K → ℝ}
    (hf : ∀ a ∈ s, AlgDiffAt K (f a) x) : AlgDiffAt K (fun u ↦ ∑ a ∈ s, f a u) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using algDiffAt_const K 0 x
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact algDiffAt_add (hf a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))

private lemma repr_mul {K : ℕ} (a b : ComplexGrassmannAlgebra K) (S : Finset (Fin (2 * K))) :
    (grassmannBasis K).ExteriorAlgebra.repr (a * b) S =
      ∑ S₁ : Finset (Fin (2 * K)), ∑ S₂ : Finset (Fin (2 * K)),
        ((grassmannBasis K).ExteriorAlgebra.repr a S₁ *
          (grassmannBasis K).ExteriorAlgebra.repr b S₂) *
          (grassmannBasis K).ExteriorAlgebra.repr
            ((grassmannBasis K).ExteriorAlgebra S₁ * (grassmannBasis K).ExteriorAlgebra S₂) S := by
  change (grassmannBasis K).ExteriorAlgebra.coord S (a * b) = _
  conv_lhs =>
    rw [← (grassmannBasis K).ExteriorAlgebra.sum_repr a,
      ← (grassmannBasis K).ExteriorAlgebra.sum_repr b, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, map_sum,
    map_smul, smul_eq_mul, Module.Basis.coord_apply]

private lemma fderiv_fun_mul_const {K : ℕ} {f : (Fin K → ℝ) → ℂ} {x v : Fin K → ℝ}
    (hf : DifferentiableAt ℝ f x) (c : ℂ) :
    fderiv ℝ (fun u ↦ f u * c) x v = fderiv ℝ f x v * c := by
  have hc0 : fderiv ℝ (fun _ : Fin K → ℝ ↦ c) x = 0 := by simp
  rw [fderiv_fun_mul hf (differentiableAt_const c), add_apply, smul_apply, smul_apply, hc0,
    zero_apply, smul_zero, zero_add, smul_eq_mul, mul_comm]

theorem algDiffAt_mul {K : ℕ} {f g : (Fin K → ℝ) → ComplexGrassmannAlgebra K} {x : Fin K → ℝ}
    (hf : AlgDiffAt K f x) (hg : AlgDiffAt K g x) : AlgDiffAt K (fun u ↦ f u * g u) x := by
  intro S
  have heq : (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (f u * g u) S) =
      fun u ↦ ∑ S₁ : Finset (Fin (2 * K)), ∑ S₂ : Finset (Fin (2 * K)),
        ((grassmannBasis K).ExteriorAlgebra.repr (f u) S₁ *
          (grassmannBasis K).ExteriorAlgebra.repr (g u) S₂) *
          (grassmannBasis K).ExteriorAlgebra.repr
            ((grassmannBasis K).ExteriorAlgebra S₁ * (grassmannBasis K).ExteriorAlgebra S₂) S :=
    funext fun u ↦ repr_mul (f u) (g u) S
  rw [heq]
  exact DifferentiableAt.fun_sum fun S₁ _ ↦ DifferentiableAt.fun_sum fun S₂ _ ↦
    ((hf S₁).mul (hg S₂)).mul_const _

theorem algDiffAt_pow {K : ℕ} {f : (Fin K → ℝ) → ComplexGrassmannAlgebra K} {x : Fin K → ℝ}
    (hf : AlgDiffAt K f x) (n : ℕ) : AlgDiffAt K (fun u ↦ f u ^ n) x := by
  induction n with
  | zero => simpa using algDiffAt_const K 1 x
  | succ n ih => simpa only [pow_succ] using algDiffAt_mul ih hf

theorem algDiffAt_const_smul {K : ℕ} (c : ℂ) {f : (Fin K → ℝ) → ComplexGrassmannAlgebra K}
    {x : Fin K → ℝ} (hf : AlgDiffAt K f x) : AlgDiffAt K (fun u ↦ c • f u) x := by
  intro S
  have heq : (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (c • f u) S) =
      fun u ↦ c * (grassmannBasis K).ExteriorAlgebra.repr (f u) S := by
    ext u; simp [map_smul, smul_eq_mul]
  rw [heq]; exact (hf S).const_mul c

private lemma repr_coordPartialAlg {K : ℕ} (p : Fin K)
    (f : (Fin K → ℝ) → ComplexGrassmannAlgebra K) (x : Fin K → ℝ)
    (S : Finset (Fin (2 * K))) :
    (grassmannBasis K).ExteriorAlgebra.repr (coordPartialAlg K p f x) S =
      fderiv ℝ (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (f u) S) x (Pi.single p 1) := by
  change (grassmannBasis K).ExteriorAlgebra.coord S (coordPartialAlg K p f x) = _
  simp [coordPartialAlg, map_sum, map_smul, Module.Basis.coord_apply, Finsupp.single_apply]

theorem berezinIntegral_coordPartialAlg (K : ℕ) (p : Fin K)
    (f : (Fin K → ℝ) → ComplexGrassmannAlgebra K) (x : Fin K → ℝ) :
    berezinIntegral K (coordPartialAlg K p f x) =
      fderiv ℝ (fun u ↦ berezinIntegral K (f u)) x (Pi.single p 1) := by
  simp only [coordPartialAlg, berezinIntegral_apply, map_sum, map_smul, smul_eq_mul,
    Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem coordPartialAlg_linearMap (K : ℕ) (p : Fin K)
    (L : ComplexGrassmannAlgebra K →ₗ[ℂ] ComplexGrassmannAlgebra K)
    {f : (Fin K → ℝ) → ComplexGrassmannAlgebra K} {x : Fin K → ℝ} (hf : AlgDiffAt K f x) :
    coordPartialAlg K p (fun u ↦ L (f u)) x = L (coordPartialAlg K p f x) := by
  rw [coordPartialAlg, coordPartialAlg, map_sum]
  let M : Finset (Fin (2 * K)) → Finset (Fin (2 * K)) → ℂ := fun S₁ S ↦
    (grassmannBasis K).ExteriorAlgebra.repr (L ((grassmannBasis K).ExteriorAlgebra S₁)) S
  have hL : ∀ ω, (grassmannBasis K).ExteriorAlgebra.repr (L ω) =
      ∑ S₁ : Finset (Fin (2 * K)), (grassmannBasis K).ExteriorAlgebra.repr ω S₁ •
        (grassmannBasis K).ExteriorAlgebra.repr (L ((grassmannBasis K).ExteriorAlgebra S₁)) := by
    intro ω
    conv_lhs => rw [← (grassmannBasis K).ExteriorAlgebra.sum_repr ω, map_sum, map_sum]
    simp_rw [map_smul]
  have hfd (S : Finset (Fin (2 * K))) :
      fderiv ℝ (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (L (f u)) S) x (Pi.single p 1) =
        ∑ S₁ : Finset (Fin (2 * K)),
          fderiv ℝ (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (f u) S₁) x (Pi.single p 1) *
            M S₁ S := by
    have heq : (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (L (f u)) S) =
        fun u ↦ ∑ S₁ : Finset (Fin (2 * K)),
          (grassmannBasis K).ExteriorAlgebra.repr (f u) S₁ * M S₁ S := by
      ext u; simp [hL (f u), M]
    rw [heq]
    have hsum := fderiv_fun_sum (u := Finset.univ)
      (fun S₁ _ ↦ (hf S₁).mul_const (M S₁ S)) (x := x)
    rw [hsum, sum_apply]
    exact Finset.sum_congr rfl fun S₁ _ ↦ fderiv_fun_mul_const (hf S₁) (M S₁ S)
  simp_rw [hfd, Finset.sum_smul, ← smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
  rw [map_smul, ← Finset.smul_sum, ← (grassmannBasis K).ExteriorAlgebra.sum_repr
    (L ((grassmannBasis K).ExteriorAlgebra S₁))]

theorem coordPartialAlg_const (K : ℕ) (p : Fin K) (c : ComplexGrassmannAlgebra K)
    (x : Fin K → ℝ) : coordPartialAlg K p (fun _ ↦ c) x = 0 := by
  simp [coordPartialAlg]

theorem coordPartialAlg_add {K : ℕ} (p : Fin K)
    {f g : (Fin K → ℝ) → ComplexGrassmannAlgebra K} {x : Fin K → ℝ}
    (hf : AlgDiffAt K f x) (hg : AlgDiffAt K g x) :
    coordPartialAlg K p (fun u ↦ f u + g u) x =
      coordPartialAlg K p f x + coordPartialAlg K p g x := by
  simp only [coordPartialAlg, ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  have heq : (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (f u + g u) S) =
      fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (f u) S +
        (grassmannBasis K).ExteriorAlgebra.repr (g u) S := by ext u; simp
  rw [heq, fderiv_fun_add (hf S) (hg S), add_apply]

theorem coordPartialAlg_neg {K : ℕ} (p : Fin K)
    {f : (Fin K → ℝ) → ComplexGrassmannAlgebra K} (x : Fin K → ℝ) :
    coordPartialAlg K p (fun u ↦ -f u) x = -coordPartialAlg K p f x := by
  simp only [coordPartialAlg, ← Finset.sum_neg_distrib, ← neg_smul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  congr 1
  have heq : (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (-f u) S) =
      fun u ↦ -((grassmannBasis K).ExteriorAlgebra.repr (f u) S) := by ext u; simp
  rw [heq, fderiv_fun_neg, neg_apply]

theorem coordPartialAlg_sub {K : ℕ} (p : Fin K)
    {f g : (Fin K → ℝ) → ComplexGrassmannAlgebra K} {x : Fin K → ℝ}
    (hf : AlgDiffAt K f x) (hg : AlgDiffAt K g x) :
    coordPartialAlg K p (fun u ↦ f u - g u) x =
      coordPartialAlg K p f x - coordPartialAlg K p g x := by
  simpa only [sub_eq_add_neg] using
    (coordPartialAlg_add p hf (algDiffAt_neg hg)).trans (by rw [coordPartialAlg_neg])

theorem coordPartialAlg_smul_const {K : ℕ} (p : Fin K) {c : (Fin K → ℝ) → ℂ} {x : Fin K → ℝ}
    (hc : DifferentiableAt ℝ c x) (ω : ComplexGrassmannAlgebra K) :
    coordPartialAlg K p (fun u ↦ c u • ω) x = (fderiv ℝ c x (Pi.single p 1)) • ω := by
  simp only [coordPartialAlg]
  have hfd (S : Finset (Fin (2 * K))) :
      fderiv ℝ (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (c u • ω) S) x (Pi.single p 1) =
        fderiv ℝ c x (Pi.single p 1) * (grassmannBasis K).ExteriorAlgebra.repr ω S := by
    have heq : (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (c u • ω) S) =
        fun u ↦ c u * (grassmannBasis K).ExteriorAlgebra.repr ω S := by
      ext u; simp [map_smul, smul_eq_mul]
    rw [heq]; exact fderiv_fun_mul_const hc _
  simp_rw [hfd, mul_smul]
  rw [← Finset.smul_sum, (grassmannBasis K).ExteriorAlgebra.sum_repr ω]

theorem coordPartialAlg_const_smul {K : ℕ} (p : Fin K) (c : ℂ)
    {f : (Fin K → ℝ) → ComplexGrassmannAlgebra K} {x : Fin K → ℝ} (hf : AlgDiffAt K f x) :
    coordPartialAlg K p (fun u ↦ c • f u) x = c • coordPartialAlg K p f x := by
  apply (grassmannBasis K).ExteriorAlgebra.repr.injective
  ext S
  rw [repr_coordPartialAlg, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
    repr_coordPartialAlg]
  have heq : (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (c • f u) S) =
      fun u ↦ c * (grassmannBasis K).ExteriorAlgebra.repr (f u) S := by
    ext u; simp [map_smul, smul_eq_mul]
  rw [heq, fderiv_const_mul (hf S), smul_apply, smul_eq_mul]

theorem coordPartialAlg_algebraMap {K : ℕ} (p : Fin K) {z : (Fin K → ℝ) → ℂ} {x : Fin K → ℝ}
    (hz : DifferentiableAt ℝ z x) :
    coordPartialAlg K p (fun u ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (z u)) x =
      algebraMap ℂ (ComplexGrassmannAlgebra K) (fderiv ℝ z x (Pi.single p 1)) := by
  have heq : (fun u ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (z u)) =
      fun u ↦ z u • (1 : ComplexGrassmannAlgebra K) := by
    ext u; rw [Algebra.algebraMap_eq_smul_one]
  rw [heq, coordPartialAlg_smul_const p hz 1, Algebra.algebraMap_eq_smul_one]

private lemma fderiv_sum_sum_mul_const {K : ℕ} {α β : Type*} [Fintype α] [Fintype β]
    (a : α → (Fin K → ℝ) → ℂ) (b : β → (Fin K → ℝ) → ℂ) (c : α → β → ℂ)
    {x : Fin K → ℝ} (v : Fin K → ℝ)
    (ha : ∀ i, DifferentiableAt ℝ (a i) x) (hb : ∀ j, DifferentiableAt ℝ (b j) x) :
    fderiv ℝ (fun u ↦ ∑ i : α, ∑ j : β, (a i u * b j u) * c i j) x v =
      ∑ i : α, ∑ j : β, (fderiv ℝ (a i) x v * b j x) * c i j +
        ∑ i : α, ∑ j : β, (a i x * fderiv ℝ (b j) x v) * c i j := by
  have hmul (i : α) (j : β) : DifferentiableAt ℝ (fun u ↦ a i u * b j u) x :=
    (ha i).fun_mul (hb j)
  have hd1 := fderiv_fun_sum (u := Finset.univ)
    (A := fun i u ↦ ∑ j : β, (a i u * b j u) * c i j)
    (fun i _ ↦ DifferentiableAt.fun_sum (u := Finset.univ)
      (A := fun j u ↦ (a i u * b j u) * c i j)
      fun j _ ↦ (hmul i j).mul_const (c i j)) (x := x)
  rw [hd1, sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd2 := fderiv_fun_sum (u := Finset.univ)
    (A := fun j u ↦ (a i u * b j u) * c i j)
    (fun j _ ↦ (hmul i j).mul_const (c i j)) (x := x)
  rw [hd2, sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fderiv_fun_mul_const (hmul i j) (c i j), fderiv_fun_mul (ha i) (hb j),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

theorem coordPartialAlg_mul {K : ℕ} (p : Fin K)
    {f g : (Fin K → ℝ) → ComplexGrassmannAlgebra K} {x : Fin K → ℝ}
    (hf : AlgDiffAt K f x) (hg : AlgDiffAt K g x) :
    coordPartialAlg K p (fun u ↦ f u * g u) x =
      coordPartialAlg K p f x * g x + f x * coordPartialAlg K p g x := by
  apply (grassmannBasis K).ExteriorAlgebra.repr.injective
  ext S
  rw [map_add, Finsupp.coe_add, Pi.add_apply, repr_coordPartialAlg]
  have hr1 := repr_mul (coordPartialAlg K p f x) (g x) S
  have hr2 := repr_mul (f x) (coordPartialAlg K p g x) S
  have heq : (fun u ↦ (grassmannBasis K).ExteriorAlgebra.repr (f u * g u) S) =
      fun u ↦ ∑ S₁ : Finset (Fin (2 * K)), ∑ S₂ : Finset (Fin (2 * K)),
        ((grassmannBasis K).ExteriorAlgebra.repr (f u) S₁ *
          (grassmannBasis K).ExteriorAlgebra.repr (g u) S₂) *
          (grassmannBasis K).ExteriorAlgebra.repr
            ((grassmannBasis K).ExteriorAlgebra S₁ * (grassmannBasis K).ExteriorAlgebra S₂) S :=
    funext fun u ↦ repr_mul (f u) (g u) S
  rw [heq, fderiv_sum_sum_mul_const _ _ _ (Pi.single p 1) hf hg, hr1, hr2]
  simp_rw [repr_coordPartialAlg]

theorem coordPartialAlg_sum {K : ℕ} (p : Fin K) {α : Type*} (s : Finset α)
    {f : α → (Fin K → ℝ) → ComplexGrassmannAlgebra K} {x : Fin K → ℝ}
    (hf : ∀ a ∈ s, AlgDiffAt K (f a) x) :
    coordPartialAlg K p (fun u ↦ ∑ a ∈ s, f a u) x =
      ∑ a ∈ s, coordPartialAlg K p (f a) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using coordPartialAlg_const K p 0 x
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (coordPartialAlg_add p (hf a (Finset.mem_insert_self a s))
      (algDiffAt_sum s fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))).trans
      (by rw [ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)])

/-- Bosonic `h`-coordinate derivative `∂_{h_p} F(h, k)`. -/
noncomputable def dH (K : ℕ) (p : Fin K) (F : Superfield K) (h k : Fin K → ℝ) :
    ComplexGrassmannAlgebra K :=
  coordPartialAlg K p (fun u ↦ F u k) h

/-- Bosonic `k`-coordinate derivative `∂_{k_p} F(h, k)`. -/
noncomputable def dK (K : ℕ) (p : Fin K) (F : Superfield K) (h k : Fin K → ℝ) :
    ComplexGrassmannAlgebra K :=
  coordPartialAlg K p (fun v ↦ F h v) k

/-- Grassmann `Ψ_p` left contraction derivative. -/
noncomputable def dPsi (K : ℕ) (p : Fin K) (ω : ComplexGrassmannAlgebra K) :
    ComplexGrassmannAlgebra K :=
  CliffordAlgebra.contractLeft (Q := 0) (grassmannGenDual K p) ω

/-- Grassmann `barΨ_p` left contraction derivative. -/
noncomputable def dPsiBar (K : ℕ) (p : Fin K) (ω : ComplexGrassmannAlgebra K) :
    ComplexGrassmannAlgebra K :=
  CliffordAlgebra.contractLeft (Q := 0) (grassmannConjGenDual K p) ω

theorem dH_def (K : ℕ) (p : Fin K) (F : Superfield K) (h k : Fin K → ℝ) :
    dH K p F h k = coordPartialAlg K p (fun u ↦ F u k) h := by rw [dH]
theorem dK_def (K : ℕ) (p : Fin K) (F : Superfield K) (h k : Fin K → ℝ) :
    dK K p F h k = coordPartialAlg K p (fun v ↦ F h v) k := by rw [dK]
theorem dPsi_eq_contractLeft (K : ℕ) (p : Fin K) (ω : ComplexGrassmannAlgebra K) :
    dPsi K p ω = CliffordAlgebra.contractLeft (Q := 0) (grassmannGenDual K p) ω := by rw [dPsi]
theorem dPsiBar_eq_contractLeft (K : ℕ) (p : Fin K) (ω : ComplexGrassmannAlgebra K) :
    dPsiBar K p ω = CliffordAlgebra.contractLeft (Q := 0) (grassmannConjGenDual K p) ω := by
  rw [dPsiBar]
@[simp] theorem dPsi_gen (K : ℕ) (p q : Fin K) :
    dPsi K p (grassmannGen K q) = if p = q then 1 else 0 := contractLeft_genDual_gen K p q
@[simp] theorem dPsi_conjGen (K : ℕ) (p q : Fin K) :
    dPsi K p (grassmannConjGen K q) = 0 := contractLeft_genDual_conjGen K p q
@[simp] theorem dPsiBar_conjGen (K : ℕ) (p q : Fin K) :
    dPsiBar K p (grassmannConjGen K q) = if p = q then 1 else 0 :=
  contractLeft_conjGenDual_conjGen K p q
@[simp] theorem dPsiBar_gen (K : ℕ) (p q : Fin K) :
    dPsiBar K p (grassmannGen K q) = 0 := contractLeft_conjGenDual_gen K p q

private lemma contractLeft_mul_graded {K : ℕ} (φ : Module.Dual ℂ (Fin K ⊕ Fin K → ℂ))
    (x y : ComplexGrassmannAlgebra K) :
    CliffordAlgebra.contractLeft (Q := 0) φ (x * y) =
      CliffordAlgebra.contractLeft (Q := 0) φ x * y +
        CliffordAlgebra.involute (Q := 0) x * CliffordAlgebra.contractLeft (Q := 0) φ y := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp [CliffordAlgebra.contractLeft_algebraMap_mul, CliffordAlgebra.contractLeft_algebraMap]
  | add a b iha ihb =>
    simp only [add_mul, map_add]; rw [iha, ihb]; abel
  | ι_mul v a ih =>
    rw [mul_assoc, CliffordAlgebra.contractLeft_ι_mul, ih, CliffordAlgebra.contractLeft_ι_mul,
      map_mul, CliffordAlgebra.involute_ι]
    simp only [add_mul, mul_add, smul_mul_assoc, neg_mul, mul_assoc, sub_eq_add_neg,
      neg_add, add_assoc]

theorem dPsi_mul (K : ℕ) (p : Fin K) (x y : ComplexGrassmannAlgebra K) :
    dPsi K p (x * y) = dPsi K p x * y + CliffordAlgebra.involute (Q := 0) x * dPsi K p y :=
  contractLeft_mul_graded _ x y

theorem dPsiBar_mul (K : ℕ) (p : Fin K) (x y : ComplexGrassmannAlgebra K) :
    dPsiBar K p (x * y) =
      dPsiBar K p x * y + CliffordAlgebra.involute (Q := 0) x * dPsiBar K p y :=
  contractLeft_mul_graded _ x y

theorem dPsi_algebraMap (K : ℕ) (p : Fin K) (z : ℂ) :
    dPsi K p (algebraMap ℂ (ComplexGrassmannAlgebra K) z) = 0 := by
  simp [dPsi]

theorem dPsiBar_algebraMap (K : ℕ) (p : Fin K) (z : ℂ) :
    dPsiBar K p (algebraMap ℂ (ComplexGrassmannAlgebra K) z) = 0 := by
  simp [dPsiBar]

private lemma coordPartialAlg_grassmannExp_aux {K : ℕ} (r : Fin K)
    {Q : (Fin K → ℝ) → ComplexGrassmannAlgebra K} {x : Fin K → ℝ}
    (hQ_mem : ∀ u, Q u ∈ grassmannGrading K 0)
    (hQ_deg : Q x ∈ ⋀[ℂ]^2 (Fin K ⊕ Fin K → ℂ))
    (hQ_diff : AlgDiffAt K Q x)
    (hdQ_deg : coordPartialAlg K r Q x ∈ ⋀[ℂ]^2 (Fin K ⊕ Fin K → ℂ))
    (hdQ_mem : coordPartialAlg K r Q x ∈ grassmannGrading K 0) :
    coordPartialAlg K r (fun u ↦ grassmannExp K (Q u)) x =
      coordPartialAlg K r Q x * grassmannExp K (Q x) := by
  have hcomm_dQ : Commute (coordPartialAlg K r Q x) (Q x) := commute_of_mem_zero hdQ_mem (Q x)
  have hpow_diff : ∀ n : ℕ,
      coordPartialAlg K r (fun u ↦ Q u ^ n) x =
        n • (Q x ^ (n - 1) * coordPartialAlg K r Q x) := by
    intro n; induction n with
    | zero => simp [coordPartialAlg_const]
    | succ n ih =>
      simp_rw [pow_succ]
      rw [coordPartialAlg_mul r (algDiffAt_pow hQ_diff n) hQ_diff, ih]
      rcases n with _ | m
      · simp
      · rw [Nat.succ_sub_one, ← Nat.cast_smul_eq_nsmul ℂ (m + 1), smul_mul_assoc,
          mul_assoc (Q x ^ m), hcomm_dQ.eq, ← mul_assoc, ← pow_succ,
          Nat.cast_smul_eq_nsmul ℂ (m + 1), show m + 1 + 1 - 1 = m + 1 by omega]
        conv_rhs => rw [add_nsmul, one_nsmul]
  change coordPartialAlg K r (fun u ↦ ∑ k ∈ Finset.range (K + 1),
    ((k.factorial : ℂ)⁻¹) • Q u ^ k) x = _
  rw [coordPartialAlg_sum r _ (fun k _ ↦ algDiffAt_const_smul _ (algDiffAt_pow hQ_diff k))]
  simp_rw [fun k ↦ coordPartialAlg_const_smul r ((k.factorial : ℂ)⁻¹) (algDiffAt_pow hQ_diff k),
    hpow_diff, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_smul, add_zero, Nat.add_sub_cancel]
  have hkill : ((K.factorial : ℂ)⁻¹) • (Q x ^ K * coordPartialAlg K r Q x) = 0 := by
    have hpow_deg : ∀ n : ℕ, Q x ^ n ∈ ⋀[ℂ]^(n * 2) (Fin K ⊕ Fin K → ℂ) := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, Nat.succ_mul]
        exact SetLike.mul_mem_graded ih hQ_deg
    have hmem : Q x ^ K * coordPartialAlg K r Q x ∈ ⋀[ℂ]^(K * 2 + 2) (Fin K ⊕ Fin K → ℂ) :=
      SetLike.mul_mem_graded (hpow_deg K) hdQ_deg
    rw [exteriorPower_eq_bot_of_lt K (d := K * 2 + 2) (by omega)] at hmem
    rw [(Submodule.mem_bot ℂ).mp hmem, smul_zero]
  have hsum_eq : (∑ i ∈ Finset.range K, (((i + 1).factorial : ℂ)⁻¹ * ((i + 1 : ℕ) : ℂ)) •
      (Q x ^ i * coordPartialAlg K r Q x)) =
      (∑ i ∈ Finset.range (K + 1), ((i.factorial : ℂ)⁻¹) •
        (Q x ^ i * coordPartialAlg K r Q x)) := by
    rw [Finset.sum_range_succ, hkill, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp [show (i.factorial : ℂ) ≠ 0 by exact_mod_cast Nat.factorial_ne_zero i,
      show (i : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero i]
  rw [hsum_eq]
  simp_rw [← smul_mul_assoc]
  rw [← Finset.sum_mul, ← grassmannExp_def,
    (commute_of_mem_zero (grassmannExp_mem_zero (hQ_mem x)) (coordPartialAlg K r Q x)).eq]

private lemma coordPartialAlg_grassmannEvenExp_neg_aux {K : ℕ} (r : Fin K)
    {z : (Fin K → ℝ) → ℂ} {Q : (Fin K → ℝ) → ComplexGrassmannAlgebra K} {x : Fin K → ℝ}
    (hz : DifferentiableAt ℝ z x)
    (hQ_mem : ∀ u, Q u ∈ grassmannGrading K 0)
    (hQ_body : ∀ u, grassmannBody K (Q u) = 0)
    (hQ_deg : Q x ∈ ⋀[ℂ]^2 (Fin K ⊕ Fin K → ℂ))
    (hQ_diff : AlgDiffAt K Q x)
    (hdQ_deg : coordPartialAlg K r Q x ∈ ⋀[ℂ]^2 (Fin K ⊕ Fin K → ℂ))
    (hdQ_mem : coordPartialAlg K r Q x ∈ grassmannGrading K 0) :
    coordPartialAlg K r (fun u ↦ grassmannEvenExp K
      (-(algebraMap ℂ (ComplexGrassmannAlgebra K) (z u) - Q u))) x =
      -(coordPartialAlg K r (fun u ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (z u) - Q u) x) *
        grassmannEvenExp K (-(algebraMap ℂ (ComplexGrassmannAlgebra K) (z x) - Q x)) := by
  have hexp_eq : (fun u ↦ grassmannEvenExp K
      (-(algebraMap ℂ (ComplexGrassmannAlgebra K) (z u) - Q u))) =
      fun u ↦ Complex.exp (-z u) • grassmannExp K (Q u) := by
    ext u
    rw [neg_sub, sub_eq_add_neg, ← map_neg, add_comm]
    exact grassmannEvenExp_algebraMap_add (-z u) (hQ_body u)
  have hexp_eq' : (fun u ↦ grassmannEvenExp K
      (-(algebraMap ℂ (ComplexGrassmannAlgebra K) (z u) - Q u))) =
      fun u ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.exp (-z u)) *
        grassmannExp K (Q u) := by
    ext u; rw [congrFun hexp_eq u, Algebra.smul_def]
  have hexp_Q_diff : AlgDiffAt K (fun u ↦ grassmannExp K (Q u)) x := by
    change AlgDiffAt K (fun u ↦ ∑ k ∈ Finset.range (K + 1), ((k.factorial : ℂ)⁻¹) • Q u ^ k) x
    exact algDiffAt_sum (Finset.range (K + 1)) fun k _ ↦
      algDiffAt_const_smul _ (algDiffAt_pow hQ_diff k)
  have hcexp_diff : DifferentiableAt ℝ (fun u ↦ Complex.exp (-z u)) x :=
    ((Complex.hasDerivAt_exp (-z x)).differentiableAt.restrictScalars ℝ).comp x hz.neg
  have hexp_Q_deriv := coordPartialAlg_grassmannExp_aux r hQ_mem hQ_deg hQ_diff hdQ_deg hdQ_mem
  have hS_deriv : coordPartialAlg K r (fun u ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (z u) -
      Q u) x = algebraMap ℂ (ComplexGrassmannAlgebra K) (fderiv ℝ z x (Pi.single r 1)) -
        coordPartialAlg K r Q x := by
    rw [coordPartialAlg_sub r (algDiffAt_algebraMap hz) hQ_diff, coordPartialAlg_algebraMap r hz]
  have hcexp_fd : fderiv ℝ (fun u ↦ Complex.exp (-z u)) x (Pi.single r 1) =
      -(fderiv ℝ z x (Pi.single r 1)) * Complex.exp (-z x) := by
    have hf :=
      ((Complex.hasDerivAt_exp (-z x)).hasFDerivAt.restrictScalars ℝ).comp x hz.hasFDerivAt.neg
    change HasFDerivAt (fun u ↦ Complex.exp (-z u)) _ x at hf
    rw [hf.fderiv]
    simp [smul_eq_mul, mul_comm]
  conv_lhs => rw [hexp_eq']
  rw [coordPartialAlg_mul r (algDiffAt_algebraMap hcexp_diff) hexp_Q_diff,
    coordPartialAlg_algebraMap r hcexp_diff, hcexp_fd, hexp_Q_deriv, hS_deriv,
    congrFun hexp_eq' x]
  rw [map_mul, map_neg, neg_sub, sub_mul]
  simp only [neg_mul, mul_assoc]
  rw [Algebra.commutes (Complex.exp (-z x)) (grassmannExp K (Q x)), add_comm, ← sub_eq_add_neg]
  congr 1
  rw [Algebra.commutes (Complex.exp (-z x)), mul_assoc]

private noncomputable def quadGrassmannNeg (K : ℕ) (A : Fin K → Fin K → ℂ) :
    ComplexGrassmannAlgebra K :=
  -(∑ p : Fin K, ∑ q : Fin K, A p q • (grassmannConjGen K p * grassmannGen K q))

private lemma quadGrassmannNeg_mem_zero {K : ℕ} (A : Fin K → Fin K → ℂ) :
    quadGrassmannNeg K A ∈ grassmannGrading K 0 :=
  Submodule.neg_mem _ (Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun q _ ↦
    Submodule.smul_mem _ _ (by
      simpa [show (1 : ZMod 2) + 1 = 0 by decide] using
        SetLike.mul_mem_graded (grassmannConjGen_mem_one K p) (grassmannGen_mem_one K q)))

private lemma quadGrassmannNeg_mem_two {K : ℕ} (A : Fin K → Fin K → ℂ) :
    quadGrassmannNeg K A ∈ ⋀[ℂ]^2 (Fin K ⊕ Fin K → ℂ) :=
  Submodule.neg_mem _ (Submodule.sum_mem _ fun p _ ↦ Submodule.sum_mem _ fun q _ ↦
    Submodule.smul_mem _ _ (by
      rw [grassmannConjGen, grassmannGen]
      simpa using SetLike.mul_mem_graded (ι_mem_exteriorPower_one K _)
        (ι_mem_exteriorPower_one K _)))

private lemma quadGrassmannNeg_body {K : ℕ} (A : Fin K → Fin K → ℂ) :
    grassmannBody K (quadGrassmannNeg K A) = 0 := by
  simp [quadGrassmannNeg]

private lemma quadGrassmannNeg_algDiffAt {K : ℕ} (A : Fin K → Fin K → (Fin K → ℝ) → ℂ)
    {x : Fin K → ℝ} (hA : ∀ p q, DifferentiableAt ℝ (A p q) x) :
    AlgDiffAt K (fun u ↦ quadGrassmannNeg K (A · · u)) x :=
  algDiffAt_neg (algDiffAt_sum Finset.univ fun p _ ↦
    algDiffAt_sum Finset.univ fun q _ ↦ algDiffAt_smul_const (hA p q) _)

private lemma quadGrassmannNeg_coordPartialAlg {K : ℕ} (r : Fin K)
    (A : Fin K → Fin K → (Fin K → ℝ) → ℂ) {x : Fin K → ℝ}
    (hA : ∀ p q, DifferentiableAt ℝ (A p q) x) :
    coordPartialAlg K r (fun u ↦ quadGrassmannNeg K (A · · u)) x =
      quadGrassmannNeg K (fun p q ↦ fderiv ℝ (A p q) x (Pi.single r 1)) := by
  dsimp [quadGrassmannNeg]
  rw [coordPartialAlg_neg, coordPartialAlg_sum _ _ (fun p _ ↦ algDiffAt_sum _ fun q _ ↦
    algDiffAt_smul_const (hA p q) _)]
  congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [coordPartialAlg_sum _ _ (fun q _ ↦ algDiffAt_smul_const (hA p q) _)]
  exact Finset.sum_congr rfl fun q _ ↦ coordPartialAlg_smul_const r (hA p q) _

/-- Exponential derivative rule for actions of the form `algebraMap z + ∑ A_{pq} barΨ_p Ψ_q`. -/
theorem coordPartialAlg_grassmannEvenExp_neg {K : ℕ} (r : Fin K)
    {z : (Fin K → ℝ) → ℂ} {A : Fin K → Fin K → (Fin K → ℝ) → ℂ} {x : Fin K → ℝ}
    (hz : DifferentiableAt ℝ z x) (hA : ∀ p q, DifferentiableAt ℝ (A p q) x) :
    coordPartialAlg K r (fun u ↦ grassmannEvenExp K (-(algebraMap ℂ (ComplexGrassmannAlgebra K)
      (z u) + ∑ p : Fin K, ∑ q : Fin K, A p q u • (grassmannConjGen K p * grassmannGen K q)))) x =
      -(coordPartialAlg K r (fun u ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (z u) +
        ∑ p : Fin K, ∑ q : Fin K, A p q u • (grassmannConjGen K p * grassmannGen K q)) x) *
        grassmannEvenExp K (-(algebraMap ℂ (ComplexGrassmannAlgebra K) (z x) +
          ∑ p : Fin K, ∑ q : Fin K, A p q x • (grassmannConjGen K p * grassmannGen K q))) := by
  have hsub (u : Fin K → ℝ) :
      algebraMap ℂ (ComplexGrassmannAlgebra K) (z u) + ∑ p : Fin K, ∑ q : Fin K,
        A p q u • (grassmannConjGen K p * grassmannGen K q) =
      algebraMap ℂ (ComplexGrassmannAlgebra K) (z u) - quadGrassmannNeg K (A · · u) := by
    dsimp [quadGrassmannNeg]; rw [sub_neg_eq_add]
  have hdQ_eq := quadGrassmannNeg_coordPartialAlg r A hA
  have hdQ_deg : coordPartialAlg K r (fun u ↦ quadGrassmannNeg K (A · · u)) x ∈
      ⋀[ℂ]^2 (Fin K ⊕ Fin K → ℂ) := by
    rw [hdQ_eq]; exact quadGrassmannNeg_mem_two _
  have hdQ_mem : coordPartialAlg K r (fun u ↦ quadGrassmannNeg K (A · · u)) x ∈
      grassmannGrading K 0 := by
    rw [hdQ_eq]; exact quadGrassmannNeg_mem_zero _
  simp_rw [hsub]
  exact coordPartialAlg_grassmannEvenExp_neg_aux r hz (fun u ↦ quadGrassmannNeg_mem_zero _)
    (fun u ↦ quadGrassmannNeg_body _) (quadGrassmannNeg_mem_two _)
    (quadGrassmannNeg_algDiffAt A hA) hdQ_deg hdQ_mem

theorem algDiffAt_grassmannEvenExp_neg {K : ℕ}
    {z : (Fin K → ℝ) → ℂ} {A : Fin K → Fin K → (Fin K → ℝ) → ℂ} {x : Fin K → ℝ}
    (hz : DifferentiableAt ℝ z x) (hA : ∀ p q, DifferentiableAt ℝ (A p q) x) :
    AlgDiffAt K (fun u ↦ grassmannEvenExp K (-(algebraMap ℂ (ComplexGrassmannAlgebra K) (z u) +
      ∑ p : Fin K, ∑ q : Fin K, A p q u • (grassmannConjGen K p * grassmannGen K q)))) x := by
  have hexp_eq : (fun u ↦ grassmannEvenExp K (-(algebraMap ℂ (ComplexGrassmannAlgebra K) (z u) +
      ∑ p : Fin K, ∑ q : Fin K, A p q u • (grassmannConjGen K p * grassmannGen K q)))) =
      fun u ↦ algebraMap ℂ (ComplexGrassmannAlgebra K) (Complex.exp (-z u)) *
        grassmannExp K (quadGrassmannNeg K (A · · u)) := by
    ext u
    have hsplit : -(algebraMap ℂ (ComplexGrassmannAlgebra K) (z u) + ∑ p : Fin K, ∑ q : Fin K,
        A p q u • (grassmannConjGen K p * grassmannGen K q)) =
        algebraMap ℂ (ComplexGrassmannAlgebra K) (-z u) + quadGrassmannNeg K (A · · u) := by
      dsimp [quadGrassmannNeg]; rw [neg_add, map_neg]
    rw [hsplit, grassmannEvenExp_algebraMap_add (-z u) (quadGrassmannNeg_body _), Algebra.smul_def]
  rw [hexp_eq]
  refine algDiffAt_mul (algDiffAt_algebraMap
    (((Complex.hasDerivAt_exp (-z x)).differentiableAt.restrictScalars ℝ).comp x hz.neg)) ?_
  change AlgDiffAt K (fun u ↦ ∑ k ∈ Finset.range (K + 1),
    ((k.factorial : ℂ)⁻¹) • quadGrassmannNeg K (A · · u) ^ k) x
  exact algDiffAt_sum (Finset.range (K + 1)) fun k _ ↦
    algDiffAt_const_smul _ (algDiffAt_pow (quadGrassmannNeg_algDiffAt A hA) k)

theorem exteriorAlgebra_ι_mul_eq_involute_mul_ι (K : ℕ) (v : Fin K ⊕ Fin K → ℂ)
    (y : ComplexGrassmannAlgebra K) :
    ExteriorAlgebra.ι ℂ v * y = CliffordAlgebra.involute (Q := 0) y * ExteriorAlgebra.ι ℂ v := by
  induction y using ExteriorAlgebra.induction with
  | algebraMap r => simp [Algebra.commutes]
  | ι w =>
    have hsq := ExteriorAlgebra.ι_sq_zero (R := ℂ) (v + w)
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero,
      ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at hsq
    rw [CliffordAlgebra.involute_ι, neg_mul, eq_neg_iff_add_eq_zero]
    exact hsq
  | add a b iha ihb => rw [mul_add, iha, ihb, map_add, add_mul]
  | mul a b iha ihb => rw [← mul_assoc, iha, mul_assoc, ihb, ← mul_assoc, map_mul]

end SuperDerivatives

end Papers.arxiv_2101_08766
