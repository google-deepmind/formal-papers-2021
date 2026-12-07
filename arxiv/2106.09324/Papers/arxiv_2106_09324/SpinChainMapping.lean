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

public import Papers.arxiv_2106_09324.BoseHubbardHamiltonian
public import Papers.arxiv_2106_09324.KastrupModel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Holstein-Primakoff Spin Representation and Anisotropic Spin Chain Mapping

Formalizes Section 5 (`sec-physical`, lines 511–612) of A. P. Sowa and J. Fransson, *Solving the
Bose-Hubbard model in new ways* (`arXiv:2106.09324v3`), under standard Lean axioms: single-mode
Spin-$S$ ($2S = M \in \mathbb{N}_+$) HP representation on `hpPhysicalSubspace M` with
$\mathfrak{su}(2)$ brackets and Casimir identity; comparison with Kastrup's $\mathfrak{su}(1,1)$
model and inverse HP bridge; periodic and open $L$-site spin chains mapped to Bose-Hubbard
($U = -2(J + D)$, $\mu = -(2S - 1)(J + D)$, $t = S J$); and the line-575 anisotropy erratum.
-/

public section

namespace Papers.arxiv_2106_09324

open Complex
open scoped BigOperators InnerProductSpace

section SharedHelpers

private lemma hardy_lhom_ext {f g : HardyCore →ₗ[ℂ] HardyCore}
    (h : ∀ n : ℕ, f (Finsupp.single n 1) = g (Finsupp.single n 1)) : f = g :=
  (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).ext fun n ↦ by
    simpa [Finsupp.coe_basisSingleOne] using h n
private lemma hardy_diag_apply (w : ℕ → ℂ) (f : HardyCore) (m : ℕ) :
    ((Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ
      fun n ↦ w n • Finsupp.single n (1 : ℂ)) f m = w m * f m := by
  classical
  induction f using Finsupp.induction with
  | zero => simp
  | single_add n c f' _ _ ih =>
      rw [map_add, Finsupp.add_apply, ih, show Finsupp.single n c = c • Finsupp.single n 1 by simp,
        map_smul]
      change (c • (((Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ
        fun k ↦ w k • Finsupp.single k (1 : ℂ)) (Finsupp.basisSingleOne n))) m + w m * f' m = _
      rw [Module.Basis.constr_basis]
      simp only [Finsupp.coe_smul, Finsupp.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      split_ifs with h <;> simp [h]; ring
private lemma hardyCore_adjoint_of_single {A B : HardyCore →ₗ[ℂ] HardyCore}
    (h : ∀ n g, ⟪hardyCoreToSpace (A (Finsupp.single n 1)), hardyCoreToSpace g⟫_ℂ = B g n)
    (f g : HardyCore) :
    ⟪hardyCoreToSpace (A f), hardyCoreToSpace g⟫_ℂ =
      ⟪hardyCoreToSpace f, hardyCoreToSpace (B g)⟫_ℂ := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add m a f' _ _ ih =>
      rw [map_add, map_add, inner_add_left, map_add, inner_add_left, ih]; congr 1
      rw [show Finsupp.single m a = a • Finsupp.single m (1 : ℂ) by simp]; simp_rw [map_smul]
      simp only [Submodule.coe_inner, inner_smul_left]
      rw [← Submodule.coe_inner, ← Submodule.coe_inner, h m g, hardyCoreToSpace_single_one,
        ← HilbertBasis.repr_apply_apply, hardyBasis_repr_hardyCoreToSpace]
private lemma su2_symm {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ι : V →ₗ[ℂ] H) {Sp Sm : V →ₗ[ℂ] V}
    (hpm : ∀ f g, ⟪ι (Sp f), ι g⟫_ℂ = ⟪ι f, ι (Sm g)⟫_ℂ) :
    (∀ f g, ⟪ι (((1 / 2 : ℂ) • (Sp + Sm)) f), ι g⟫_ℂ =
      ⟪ι f, ι (((1 / 2 : ℂ) • (Sp + Sm)) g)⟫_ℂ) ∧
    (∀ f g, ⟪ι (((1 / (2 * Complex.I)) • (Sp - Sm)) f), ι g⟫_ℂ =
      ⟪ι f, ι (((1 / (2 * Complex.I)) • (Sp - Sm)) g)⟫_ℂ) := by
  have hmp : ∀ u v, ⟪ι (Sm u), ι v⟫_ℂ = ⟪ι u, ι (Sp v)⟫_ℂ := fun u v ↦ by
    rw [← inner_conj_symm (ι (Sm u)) (ι v), ← hpm v u, inner_conj_symm]
  have hc1 : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  have hc2 : starRingEnd ℂ (1 / (2 * Complex.I)) = -(1 / (2 * Complex.I)) := by
    rw [map_div₀, map_one, map_mul, Complex.conj_I,
      show starRingEnd ℂ (2 : ℂ) = 2 by rw [← Complex.ofReal_ofNat 2, Complex.conj_ofReal]]; ring
  refine ⟨fun f g ↦ ?_, fun f g ↦ ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, inner_smul_left,
      inner_smul_right, inner_add_left, inner_add_right, hc1, hpm, hmp, add_comm]
  · simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, inner_smul_left,
      inner_smul_right, inner_sub_left, inner_sub_right, hc2, hpm, hmp]; ring
private lemma mul_sqrt_nat_add_one (k : ℕ) :
    (Real.sqrt ((k : ℝ) + 1) : ℂ) * (Real.sqrt ((k : ℝ) + 1) : ℂ) = (k : ℂ) + 1 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl
private lemma mul_sqrt_sub_nat {M m : ℕ} (hm : m ≤ M) :
    (Real.sqrt ((M : ℝ) - m) : ℂ) * (Real.sqrt ((M : ℝ) - m) : ℂ) = (M : ℂ) - m := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.mpr (Nat.cast_le.mpr hm))]; push_cast
  rfl
private lemma casimir_xy_eq {V : Type*} [AddCommGroup V] [Module ℂ V] (Sp Sm : V →ₗ[ℂ] V) :
    ((1 / 2 : ℂ) • (Sp + Sm)) ∘ₗ ((1 / 2 : ℂ) • (Sp + Sm)) +
      ((1 / (2 * Complex.I)) • (Sp - Sm)) ∘ₗ ((1 / (2 * Complex.I)) • (Sp - Sm)) =
      (1 / 2 : ℂ) • (Sp ∘ₗ Sm + Sm ∘ₗ Sp) := by
  simp only [LinearMap.comp_smul, LinearMap.smul_comp, LinearMap.add_comp, LinearMap.comp_add,
    LinearMap.sub_comp, LinearMap.comp_sub, smul_add, smul_sub, smul_smul]
  rw [show (1 / (2 * Complex.I)) * (1 / (2 * Complex.I)) = -(1 / 4 : ℂ) by
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring]; module
private lemma su2_comm_relations_on {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Sz Sp Sm : V →ₗ[ℂ] V} (hzp : Sz ∘ₗ Sp - Sp ∘ₗ Sz = Sp) (hzm : Sz ∘ₗ Sm - Sm ∘ₗ Sz = -Sm)
    {f : V} (hpm : (Sp ∘ₗ Sm - Sm ∘ₗ Sp) f = (2 : ℂ) • Sz f) :
    let Sx : V →ₗ[ℂ] V := (1 / 2 : ℂ) • (Sp + Sm)
    let Sy : V →ₗ[ℂ] V := (1 / (2 * Complex.I)) • (Sp - Sm)
    ((Sx ∘ₗ Sy - Sy ∘ₗ Sx) f = Complex.I • Sz f) ∧ ((Sy ∘ₗ Sz - Sz ∘ₗ Sy) f = Complex.I • Sx f) ∧
      ((Sz ∘ₗ Sx - Sx ∘ₗ Sz) f = Complex.I • Sy f) := by
  intro Sx Sy; refine ⟨?_, ?_, ?_⟩
  · have h1 : (Sx ∘ₗ Sy - Sy ∘ₗ Sx) f = (-1 / (2 * Complex.I)) • (Sp ∘ₗ Sm - Sm ∘ₗ Sp) f := by
      simp only [Sx, Sy, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.add_apply, map_smul, map_add, map_sub]; module
    rw [h1, hpm, smul_smul]; congr 1; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]
  · have h2 : (Sy ∘ₗ Sz - Sz ∘ₗ Sy) f =
        (-(1 / (2 * Complex.I))) • ((Sz ∘ₗ Sp - Sp ∘ₗ Sz) f - (Sz ∘ₗ Sm - Sm ∘ₗ Sz) f) := by
      simp only [Sy, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        map_smul, map_sub]; module
    rw [h2, LinearMap.congr_fun hzp f, LinearMap.congr_fun hzm f, LinearMap.neg_apply,
      sub_neg_eq_add]; dsimp only [Sx]; simp only [LinearMap.smul_apply, LinearMap.add_apply]
    rw [smul_smul]; congr 1; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]
  · have h3 : (Sz ∘ₗ Sx - Sx ∘ₗ Sz) f =
        (1 / 2 : ℂ) • ((Sz ∘ₗ Sp - Sp ∘ₗ Sz) f + (Sz ∘ₗ Sm - Sm ∘ₗ Sz) f) := by
      simp only [Sx, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        LinearMap.add_apply, map_smul, map_add]; module
    rw [h3, LinearMap.congr_fun hzp f, LinearMap.congr_fun hzm f, LinearMap.neg_apply,
      ← sub_eq_add_neg]; dsimp only [Sy]; simp only [LinearMap.smul_apply, LinearMap.sub_apply]
    rw [smul_smul]; congr 1; field_simp [Complex.I_ne_zero]
private lemma end_sq_eq_comp {V : Type*} [AddCommGroup V] [Module ℂ V] (T : V →ₗ[ℂ] V) :
    T ^ 2 = T ∘ₗ T := by rw [sq, Module.End.mul_eq_comp]

end SharedHelpers

/-! ### 1. Single-Mode Holstein-Primakoff Representation -/

section SingleModeHolsteinPrimakoff

/-- The $(M + 1)$-dimensional physical spin-$S$ ($2S = M$) magnon subspace inside `HardyCore`. -/
def hpPhysicalSubspace (M : ℕ) : Submodule ℂ HardyCore where
  carrier := {f : HardyCore | ∀ n, M < n → f n = 0}
  add_mem' ha hb n hn := by simp [ha n hn, hb n hn]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hx n hn := by simp [hx n hn]
@[simp] theorem mem_hpPhysicalSubspace_iff (M : ℕ) (f : HardyCore) :
    f ∈ hpPhysicalSubspace M ↔ ∀ n, M < n → f n = 0 := by rfl
theorem single_mem_hpPhysicalSubspace_iff (M n : ℕ) :
    Finsupp.single n (1 : ℂ) ∈ hpPhysicalSubspace M ↔ n ≤ M := by
  rw [mem_hpPhysicalSubspace_iff]
  exact ⟨fun h ↦ not_lt.mp fun hlt ↦ by simpa using h n hlt,
    fun hn m hm ↦ by simp [show n ≠ m by omega]⟩
private lemma hpPhysicalSubspace_eq_on {M : ℕ} {A B : HardyCore →ₗ[ℂ] HardyCore}
    (h : ∀ n ≤ M, A (Finsupp.single n 1) = B (Finsupp.single n 1))
    {f : HardyCore} (hf : f ∈ hpPhysicalSubspace M) : A f = B f := by
  have hsum : f = ∑ n ∈ Finset.range (M + 1), f n • Finsupp.single n 1 := by
    rw [mem_hpPhysicalSubspace_iff] at hf; ext m
    simp only [Finset.sum_apply', Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
      Finsupp.single_apply]
    by_cases hm : m ≤ M
    · rw [Finset.sum_eq_single m (fun b _ hbm ↦ by simp [hbm])
        (fun hm' ↦ False.elim (hm' (Finset.mem_range.mpr (by omega))))]; simp
    · rw [hf m (not_le.mp hm)]; refine (Finset.sum_eq_zero fun b hb ↦ ?_).symm
      have := Finset.mem_range.mp hb; simp [show b ≠ m by omega]
  conv_lhs => rw [hsum]
  conv_rhs => rw [hsum]
  simp only [map_sum, map_smul]
  exact Finset.sum_congr rfl fun n hn ↦ by rw [h n (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]

/-- The single-mode bosonic number operator $\hat{N}$ on `HardyCore`. -/
noncomputable def hpNumOp : HardyCore →ₗ[ℂ] HardyCore :=
  (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ fun n ↦ (n : ℂ) • Finsupp.single n (1 : ℂ)
theorem hpNumOp_def : hpNumOp = (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ fun n ↦
    (n : ℂ) • Finsupp.single n (1 : ℂ) := by rfl
@[simp] theorem hpNumOp_single (n : ℕ) :
    hpNumOp (Finsupp.single n 1) = (n : ℂ) • Finsupp.single n 1 := by
  change hpNumOp (Finsupp.basisSingleOne n) = _; rw [hpNumOp_def, Module.Basis.constr_basis]
@[simp] theorem hpNumOp_apply (f : HardyCore) (m : ℕ) : hpNumOp f m = (m : ℂ) * f m :=
  hardy_diag_apply (fun n : ℕ ↦ (n : ℂ)) f m
/-- Identification $\hat{N} = \hat{a}^\dagger \hat{a}$ on `HardyCore`. -/
theorem hpNumOp_eq_hardyCreate_comp_hardyAnnihil : hpNumOp = hardyCreate ∘ₗ hardyAnnihil := by
  refine hardy_lhom_ext fun n ↦ ?_; cases n with
  | zero => simp
  | succ k => simp only [hpNumOp_single, LinearMap.comp_apply, hardyAnnihil_single_succ,
      map_smul, hardyCreate_single, smul_smul, mul_sqrt_nat_add_one]; push_cast; rfl

/-- The diagonal Holstein-Primakoff square-root weight operator $\sqrt{M - \hat{N}}$. -/
noncomputable def hpSqrtOp (M : ℕ+) : HardyCore →ₗ[ℂ] HardyCore :=
  (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ fun n ↦
    (Real.sqrt ((M : ℝ) - n) : ℂ) • Finsupp.single n (1 : ℂ)
theorem hpSqrtOp_def (M : ℕ+) : hpSqrtOp M =
    (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ fun n ↦
      (Real.sqrt ((M : ℝ) - n) : ℂ) • Finsupp.single n (1 : ℂ) := by rfl
@[simp] theorem hpSqrtOp_single (M : ℕ+) (n : ℕ) :
    hpSqrtOp M (Finsupp.single n 1) = (Real.sqrt ((M : ℝ) - n) : ℂ) • Finsupp.single n 1 := by
  change hpSqrtOp M (Finsupp.basisSingleOne n) = _; rw [hpSqrtOp_def, Module.Basis.constr_basis]
@[simp] theorem hpSqrtOp_apply (M : ℕ+) (f : HardyCore) (m : ℕ) :
    hpSqrtOp M f m = (Real.sqrt ((M : ℝ) - m) : ℂ) * f m :=
  hardy_diag_apply (fun n : ℕ ↦ (Real.sqrt ((M : ℝ) - n) : ℂ)) f m
/-- Exact scalar square-root identity $\sqrt{2S(1 - n/(2S))} = \sqrt{M - n}$ ($S = M/2$). -/
theorem hp_sqrt_formula (M : ℕ+) (n : ℕ) :
    Real.sqrt (2 * ((M : ℝ) / 2) * (1 - (n : ℝ) / (2 * ((M : ℝ) / 2)))) =
      Real.sqrt ((M : ℝ) - n) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.ne_zero; congr 1; field_simp

/-- Spin-$S$ ($S = M/2$) Holstein-Primakoff longitudinal operator $S^z = S I - \hat{N}$. -/
noncomputable def hpSz (M : ℕ+) : HardyCore →ₗ[ℂ] HardyCore :=
  ((M : ℝ) / 2 : ℂ) • LinearMap.id - hpNumOp
/-- Spin-$S$ ($S = M/2$) HP raising operator $S^+ = \sqrt{M - \hat{N}}\,\hat{a}$. -/
noncomputable def hpSPlus (M : ℕ+) : HardyCore →ₗ[ℂ] HardyCore := hpSqrtOp M ∘ₗ hardyAnnihil
/-- Spin-$S$ ($S = M/2$) HP lowering operator $S^- = \hat{a}^\dagger \sqrt{M - \hat{N}}$. -/
noncomputable def hpSMinus (M : ℕ+) : HardyCore →ₗ[ℂ] HardyCore := hardyCreate ∘ₗ hpSqrtOp M
/-- Spin-$S$ ($S = M/2$) HP transverse operator $S_x = \frac{1}{2}(S^+ + S^-)$. -/
noncomputable def hpSx (M : ℕ+) : HardyCore →ₗ[ℂ] HardyCore :=
  (1 / 2 : ℂ) • (hpSPlus M + hpSMinus M)
/-- Spin-$S$ ($S = M/2$) HP transverse operator $S_y = \frac{1}{2i}(S^+ - S^-)$. -/
noncomputable def hpSy (M : ℕ+) : HardyCore →ₗ[ℂ] HardyCore :=
  (1 / (2 * Complex.I)) • (hpSPlus M - hpSMinus M)
theorem hpSz_def (M : ℕ+) : hpSz M = ((M : ℝ) / 2 : ℂ) • LinearMap.id - hpNumOp := by rfl
theorem hpSPlus_def (M : ℕ+) : hpSPlus M = hpSqrtOp M ∘ₗ hardyAnnihil := by rfl
theorem hpSMinus_def (M : ℕ+) : hpSMinus M = hardyCreate ∘ₗ hpSqrtOp M := by rfl
theorem hpSx_def (M : ℕ+) : hpSx M = (1 / 2 : ℂ) • (hpSPlus M + hpSMinus M) := by rfl
theorem hpSy_def (M : ℕ+) : hpSy M = (1 / (2 * Complex.I)) • (hpSPlus M - hpSMinus M) := by rfl

@[simp] theorem hpSz_single (M : ℕ+) (n : ℕ) :
    hpSz M (Finsupp.single n 1) = (((M : ℝ) / 2 - (n : ℝ) : ℝ) : ℂ) • Finsupp.single n 1 := by
  rw [hpSz_def]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    hpNumOp_single, ← sub_smul]; congr 1; push_cast; rfl
@[simp] theorem hpSz_apply (M : ℕ+) (f : HardyCore) (m : ℕ) :
    hpSz M f m = (((M : ℝ) / 2 - (m : ℝ) : ℝ) : ℂ) * f m := by
  rw [hpSz_def]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hpNumOp_apply]
  push_cast; ring
@[simp] theorem hpSPlus_single_zero (M : ℕ+) : hpSPlus M (Finsupp.single 0 1) = 0 := by
  rw [hpSPlus_def, LinearMap.comp_apply, hardyAnnihil_single_zero, map_zero]
@[simp] theorem hpSPlus_single_succ (M : ℕ+) (k : ℕ) :
    hpSPlus M (Finsupp.single (k + 1) 1) =
      ((Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((M : ℝ) - k) : ℝ) : ℂ) • Finsupp.single k 1 := by
  rw [hpSPlus_def, LinearMap.comp_apply, hardyAnnihil_single_succ, map_smul, hpSqrtOp_single,
    smul_smul]; congr 1; push_cast; ring
@[simp] theorem hpSPlus_apply (M : ℕ+) (f : HardyCore) (m : ℕ) :
    hpSPlus M f m =
      (Real.sqrt ((M : ℝ) - m) : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ) * f (m + 1) := by
  rw [hpSPlus_def, LinearMap.comp_apply, hpSqrtOp_apply, hardyAnnihil_apply]; ring
@[simp] theorem hpSMinus_single (M : ℕ+) (n : ℕ) :
    hpSMinus M (Finsupp.single n 1) = ((Real.sqrt ((M : ℝ) - n) *
      Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • Finsupp.single (n + 1) 1 := by
  rw [hpSMinus_def, LinearMap.comp_apply, hpSqrtOp_single, map_smul, hardyCreate_single, smul_smul]
  congr 1; push_cast; ring
theorem hpSMinus_single_top (M : ℕ+) : hpSMinus M (Finsupp.single (M : ℕ) 1) = 0 := by simp
@[simp] theorem hpSMinus_apply (M : ℕ+) (f : HardyCore) (m : ℕ) :
    hpSMinus M f m = if 0 < m then (Real.sqrt (m : ℝ) : ℂ) *
      (Real.sqrt ((M : ℝ) - ((m - 1 : ℕ) : ℝ)) : ℂ) * f (m - 1) else 0 := by
  rw [hpSMinus_def, LinearMap.comp_apply, hardyCreate_apply]
  split_ifs with hm
  · rw [hpSqrtOp_apply]; ring
  · rfl

theorem hpSz_mem_hpPhysicalSubspace (M : ℕ+) {f : HardyCore} (hf : f ∈ hpPhysicalSubspace M) :
    hpSz M f ∈ hpPhysicalSubspace M := by
  rw [mem_hpPhysicalSubspace_iff] at hf ⊢; exact fun n hn ↦ by simp [hf n hn]
theorem hpSPlus_mem_hpPhysicalSubspace (M : ℕ+) {f : HardyCore}
    (hf : f ∈ hpPhysicalSubspace M) : hpSPlus M f ∈ hpPhysicalSubspace M := by
  rw [mem_hpPhysicalSubspace_iff] at hf ⊢; exact fun n hn ↦ by simp [hf (n + 1) (by omega)]
theorem hpSMinus_mem_hpPhysicalSubspace (M : ℕ+) {f : HardyCore}
    (hf : f ∈ hpPhysicalSubspace M) : hpSMinus M f ∈ hpPhysicalSubspace M := by
  rw [mem_hpPhysicalSubspace_iff] at hf ⊢; intro n hn; rw [hpSMinus_apply]
  split_ifs with h0
  · by_cases hlt : (M : ℕ) < n - 1
    · rw [hf (n - 1) hlt, mul_zero]
    · rw [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr (by omega)))]; simp
  · rfl
theorem hpSx_mem_hpPhysicalSubspace (M : ℕ+) {f : HardyCore} (hf : f ∈ hpPhysicalSubspace M) :
    hpSx M f ∈ hpPhysicalSubspace M := by
  rw [hpSx_def]; exact Submodule.smul_mem _ _ (Submodule.add_mem _
    (hpSPlus_mem_hpPhysicalSubspace M hf) (hpSMinus_mem_hpPhysicalSubspace M hf))
theorem hpSy_mem_hpPhysicalSubspace (M : ℕ+) {f : HardyCore} (hf : f ∈ hpPhysicalSubspace M) :
    hpSy M f ∈ hpPhysicalSubspace M := by
  rw [hpSy_def]; exact Submodule.smul_mem _ _ (Submodule.sub_mem _
    (hpSPlus_mem_hpPhysicalSubspace M hf) (hpSMinus_mem_hpPhysicalSubspace M hf))

/-- Formal adjoint relation $(S^+)^\dagger = S^-$ and symmetry of $S^z, S_x, S_y$. -/
theorem inner_hardyCore_hpSPlus_eq_hpSMinus (M : ℕ+) (f g : HardyCore) :
    ⟪hardyCoreToSpace (hpSPlus M f), hardyCoreToSpace g⟫_ℂ =
      ⟪hardyCoreToSpace f, hardyCoreToSpace (hpSMinus M g)⟫_ℂ := by
  refine hardyCore_adjoint_of_single (fun n g ↦ ?_) f g; cases n with
  | zero => simp
  | succ k =>
      rw [hpSPlus_single_succ, map_smul, Submodule.coe_inner, Submodule.coe_smul, inner_smul_left,
        ← Submodule.coe_inner, hardyCoreToSpace_single_one, ← HilbertBasis.repr_apply_apply,
        hardyBasis_repr_hardyCoreToSpace, hpSMinus_apply, Complex.conj_ofReal]
      simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
theorem inner_hardyCore_hpSz (M : ℕ+) (f g : HardyCore) :
    ⟪hardyCoreToSpace (hpSz M f), hardyCoreToSpace g⟫_ℂ =
      ⟪hardyCoreToSpace f, hardyCoreToSpace (hpSz M g)⟫_ℂ :=
  hardyCore_adjoint_of_single (fun n g ↦ by
    rw [hpSz_single, map_smul, Submodule.coe_inner, Submodule.coe_smul, inner_smul_left,
      ← Submodule.coe_inner, hardyCoreToSpace_single_one, ← HilbertBasis.repr_apply_apply,
      hardyBasis_repr_hardyCoreToSpace, hpSz_apply, Complex.conj_ofReal]) f g
theorem inner_hardyCore_hpSx (M : ℕ+) (f g : HardyCore) :
    ⟪hardyCoreToSpace (hpSx M f), hardyCoreToSpace g⟫_ℂ =
      ⟪hardyCoreToSpace f, hardyCoreToSpace (hpSx M g)⟫_ℂ := by
  rw [hpSx_def]; exact (su2_symm hardyCoreToSpace (inner_hardyCore_hpSPlus_eq_hpSMinus M)).1 f g
theorem inner_hardyCore_hpSy (M : ℕ+) (f g : HardyCore) :
    ⟪hardyCoreToSpace (hpSy M f), hardyCoreToSpace g⟫_ℂ =
      ⟪hardyCoreToSpace f, hardyCoreToSpace (hpSy M g)⟫_ℂ := by
  rw [hpSy_def]; exact (su2_symm hardyCoreToSpace (inner_hardyCore_hpSPlus_eq_hpSMinus M)).2 f g

/-- Commutation relations $[S^z, S^+] = S^+$ and $[S^z, S^-] = -S^-$ on `HardyCore`. -/
theorem hpSz_hpSPlus_comm (M : ℕ+) : hpSz M ∘ₗ hpSPlus M - hpSPlus M ∘ₗ hpSz M = hpSPlus M := by
  refine hardy_lhom_ext fun n ↦ ?_; cases n with
  | zero => simp only [LinearMap.sub_apply, LinearMap.comp_apply, hpSPlus_single_zero, map_zero,
      hpSz_single, map_smul, smul_zero, sub_self]
  | succ k => simp only [LinearMap.sub_apply, LinearMap.comp_apply, hpSPlus_single_succ, map_smul,
      hpSz_single, smul_smul, ← sub_smul]; congr 1; push_cast; ring
theorem hpSz_hpSMinus_comm (M : ℕ+) :
    hpSz M ∘ₗ hpSMinus M - hpSMinus M ∘ₗ hpSz M = -hpSMinus M := by
  refine hardy_lhom_ext fun n ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply, hpSMinus_single,
    map_smul, hpSz_single, smul_smul, ← sub_smul, ← neg_smul]; congr 1; push_cast; ring
private lemma hpSPlus_comp_hpSMinus_single (M : ℕ+) {n : ℕ} (hn : n ≤ M) :
    (hpSPlus M ∘ₗ hpSMinus M) (Finsupp.single n 1) =
      (((M : ℝ) - n) * ((n : ℝ) + 1) : ℂ) • Finsupp.single n 1 := by
  simp only [LinearMap.comp_apply, hpSMinus_single, map_smul, hpSPlus_single_succ, smul_smul]
  congr 1; push_cast; rw [mul_comm (Real.sqrt ((n : ℝ) + 1) : ℂ), mul_mul_mul_comm,
    mul_sqrt_sub_nat hn, mul_sqrt_nat_add_one n]
private lemma hpSMinus_comp_hpSPlus_single (M : ℕ+) {n : ℕ} (hn : n ≤ M) :
    (hpSMinus M ∘ₗ hpSPlus M) (Finsupp.single n 1) =
      ((n : ℂ) * ((M : ℂ) - n + 1)) • Finsupp.single n 1 := by
  cases n with
  | zero => simp
  | succ k =>
      simp only [LinearMap.comp_apply, hpSPlus_single_succ, map_smul, hpSMinus_single, smul_smul]
      congr 1; push_cast; rw [mul_comm (Real.sqrt ((M : ℝ) - k) : ℂ), mul_mul_mul_comm,
        mul_sqrt_nat_add_one k, mul_sqrt_sub_nat (by omega : k ≤ M)]; ring

/-- Commutation relation $[S^+, S^-] = 2 S^z$ on `hpPhysicalSubspace M`. -/
theorem hpSPlus_hpSMinus_comm_on (M : ℕ+) {f : HardyCore} (hf : f ∈ hpPhysicalSubspace M) :
    (hpSPlus M ∘ₗ hpSMinus M - hpSMinus M ∘ₗ hpSPlus M) f = (2 : ℂ) • hpSz M f := by
  change (hpSPlus M ∘ₗ hpSMinus M - hpSMinus M ∘ₗ hpSPlus M) f = ((2 : ℂ) • hpSz M) f
  refine hpPhysicalSubspace_eq_on (fun n hn ↦ ?_) hf
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, hpSPlus_comp_hpSMinus_single M hn,
    hpSMinus_comp_hpSPlus_single M hn, hpSz_single, smul_smul, ← sub_smul]
  congr 1; push_cast; ring

/-- $\mathfrak{su}(2)$ commutation relations $[S_i, S_j] = i \varepsilon_{ijk} S_k$ on
`hpPhysicalSubspace M`. -/
theorem hpSx_hpSy_comm_on (M : ℕ+) {f : HardyCore} (hf : f ∈ hpPhysicalSubspace M) :
    (hpSx M ∘ₗ hpSy M - hpSy M ∘ₗ hpSx M) f = Complex.I • hpSz M f := by
  rw [hpSx_def, hpSy_def]; exact (su2_comm_relations_on (hpSz_hpSPlus_comm M)
    (hpSz_hpSMinus_comm M) (hpSPlus_hpSMinus_comm_on M hf)).1
theorem hpSy_hpSz_comm_on (M : ℕ+) {f : HardyCore} (hf : f ∈ hpPhysicalSubspace M) :
    (hpSy M ∘ₗ hpSz M - hpSz M ∘ₗ hpSy M) f = Complex.I • hpSx M f := by
  rw [hpSx_def, hpSy_def]; exact (su2_comm_relations_on (hpSz_hpSPlus_comm M)
    (hpSz_hpSMinus_comm M) (hpSPlus_hpSMinus_comm_on M hf)).2.1
theorem hpSz_hpSx_comm_on (M : ℕ+) {f : HardyCore} (hf : f ∈ hpPhysicalSubspace M) :
    (hpSz M ∘ₗ hpSx M - hpSx M ∘ₗ hpSz M) f = Complex.I • hpSy M f := by
  rw [hpSx_def, hpSy_def]; exact (su2_comm_relations_on (hpSz_hpSPlus_comm M)
    (hpSz_hpSMinus_comm M) (hpSPlus_hpSMinus_comm_on M hf)).2.2

/-- Casimir identity $S_x^2 + S_y^2 + S_z^2 = S(S + 1) I$ ($S = M/2$) on `hpPhysicalSubspace M`.
-/
theorem hpCasimir_on (M : ℕ+) {f : HardyCore} (hf : f ∈ hpPhysicalSubspace M) :
    (hpSx M ∘ₗ hpSx M + hpSy M ∘ₗ hpSy M + hpSz M ∘ₗ hpSz M) f =
      (((M : ℝ) / 2 * ((M : ℝ) / 2 + 1) : ℝ) : ℂ) • f := by
  rw [hpSx_def, hpSy_def, casimir_xy_eq (hpSPlus M) (hpSMinus M)]
  change ((1 / 2 : ℂ) • (hpSPlus M ∘ₗ hpSMinus M + hpSMinus M ∘ₗ hpSPlus M) + hpSz M ∘ₗ hpSz M) f =
    ((((M : ℝ) / 2 * ((M : ℝ) / 2 + 1) : ℝ) : ℂ) •
      (LinearMap.id : HardyCore →ₗ[ℂ] HardyCore)) f
  refine hpPhysicalSubspace_eq_on (fun n hn ↦ ?_) hf
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
    hpSPlus_comp_hpSMinus_single M hn, hpSMinus_comp_hpSPlus_single M hn, hpSz_single, map_smul,
    smul_smul, ← add_smul]; congr 1; push_cast; ring

/-- Kastrup $\mathfrak{su}(1,1)$ Casimir identity $K_0^2 - K_1^2 - K_2^2 = -\frac{1}{4} I$. -/
theorem kastrup_casimir :
    kastrupK0 ∘ₗ kastrupK0 - kastrupK1 ∘ₗ kastrupK1 - kastrupK2 ∘ₗ kastrupK2 =
      ((-1 / 4 : ℝ) : ℂ) • LinearMap.id := by
  have hp : kastrupK1 = (1 / 2 : ℂ) • (kastrupPlus + kastrupMinus) := by
    rw [kastrupPlus_def, kastrupMinus_def]; module
  have hm : kastrupK2 = (1 / (2 * Complex.I)) • (kastrupPlus - kastrupMinus) := by
    rw [kastrupPlus_def, kastrupMinus_def, show kastrupK1 + Complex.I • kastrupK2 -
      (kastrupK1 - Complex.I • kastrupK2) = (2 * Complex.I) • kastrupK2 by module, smul_smul,
      one_div_mul_cancel (mul_ne_zero two_ne_zero Complex.I_ne_zero), one_smul]
  rw [show kastrupK0 ∘ₗ kastrupK0 - kastrupK1 ∘ₗ kastrupK1 - kastrupK2 ∘ₗ kastrupK2 =
    kastrupK0 ∘ₗ kastrupK0 - (kastrupK1 ∘ₗ kastrupK1 + kastrupK2 ∘ₗ kastrupK2) by abel,
    hp, hm, casimir_xy_eq kastrupPlus kastrupMinus]
  refine hardy_lhom_ext fun n ↦ ?_
  rw [LinearMap.sub_apply, LinearMap.comp_apply, kastrupK0_single, map_smul, kastrupK0_single,
    smul_smul, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
    LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply]
  cases n with
  | zero => simp only [kastrupMinus_single_zero, map_zero, kastrupPlus_single, map_smul,
      kastrupMinus_single_succ, smul_smul, Nat.cast_zero, zero_add, mul_one, ← sub_smul]
            congr 1; push_cast; ring
  | succ k => simp only [kastrupMinus_single_succ, map_smul, kastrupPlus_single, smul_smul,
      ← add_smul, ← sub_smul]; congr 1; push_cast; ring

/-- Comparison between compact $\mathfrak{su}(2)$ on `hpPhysicalSubspace M` and Kastrup's
non-compact $\mathfrak{su}(1,1)$ (`[K_1, K_2] = -i K_0`). -/
theorem hp_su2_vs_kastrup_su11 (M : ℕ+) {f : HardyCore} (hf : f ∈ hpPhysicalSubspace M) :
    (hpSx M ∘ₗ hpSy M - hpSy M ∘ₗ hpSx M) f = Complex.I • hpSz M f ∧
      (kastrupK1 ∘ₗ kastrupK2 - kastrupK2 ∘ₗ kastrupK1) f = -Complex.I • kastrupK0 f :=
  ⟨hpSx_hpSy_comm_on M hf, LinearMap.congr_fun kastrupK1_kastrupK2_comm f⟩

/-- Inverse Holstein-Primakoff bridge on `HardyCore` and `ArithmeticCore`. -/
theorem hp_vs_kastrup_inverse_bridge (p : Nat.Primes) :
    (kastrupMinus = kastrupDiagSqrt ∘ₗ hardyAnnihil ∧
      kastrupPlus = hardyCreate ∘ₗ kastrupDiagSqrt) ∧
    (kastrupMinusCore p = kastrupDiagSqrtCore p ∘ₗ annihilCore p ∧
      kastrupPlusCore p = createCore p ∘ₗ kastrupDiagSqrtCore p) :=
  ⟨⟨kastrupMinus_eq_diagSqrt_comp_hardyAnnihil, kastrupPlus_eq_hardyCreate_comp_diagSqrt⟩,
    ⟨kastrupMinusCore_eq_numberSqrt_comp_annihil p, kastrupPlusCore_eq_create_comp_numberSqrt p⟩⟩

end SingleModeHolsteinPrimakoff

/-! ### 2. Multi-Site Spin Chain and Bose-Hubbard Mapping -/

section MultiSiteSpinChain

/-- Zero-indexed site prime $m \mapsto p_{m+1}$ (`0 ↦ 2`, `1 ↦ 3`, ...). -/
noncomputable def sitePrime (m : ℕ) : Nat.Primes := nthPrime ⟨m + 1, Nat.succ_pos m⟩
theorem sitePrime_def (m : ℕ) : sitePrime m = nthPrime ⟨m + 1, Nat.succ_pos m⟩ := by rfl
@[simp] theorem sitePrime_zero : (sitePrime 0 : ℕ) = 2 := by rw [sitePrime_def]; exact nthPrime_one
@[simp] theorem sitePrime_one : (sitePrime 1 : ℕ) = 3 := by rw [sitePrime_def]; exact nthPrime_two
theorem sitePrime_injective : Function.Injective sitePrime := fun _ _ h ↦
  Nat.succ.inj (congr_arg PNat.val (nthPrime_inj h))
theorem sitePrime_fin_ne_succ {L : ℕ} [NeZero L] (hL : 2 ≤ L) (m : Fin L) :
    sitePrime m.1 ≠ sitePrime (m + 1).1 := by
  intro h; have h1 : (1 : Fin L) = 0 := by
    simpa using congrArg (· - m) (Fin.ext (sitePrime_injective h)).symm
  have hmod : 1 % L = 0 := by simpa using congrArg Fin.val h1
  rw [Nat.mod_eq_of_lt (by omega)] at hmod; omega

/-- Spin-$S$ longitudinal operator $S_p^z = S I - \hat{N}_p$ at prime mode `p`. -/
noncomputable def spinSzCore (S : ℝ) (p : Nat.Primes) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  (S : ℂ) • LinearMap.id - numberCore p
theorem spinSzCore_def (S : ℝ) (p : Nat.Primes) :
    spinSzCore S p = (S : ℂ) • LinearMap.id - numberCore p := by rfl
@[simp] theorem spinSzCore_single (S : ℝ) (p : Nat.Primes) (n : ℕ+) :
    spinSzCore S p (Finsupp.single n 1) =
      ((S - (primeMult p n : ℝ) : ℝ) : ℂ) • Finsupp.single n 1 := by
  rw [spinSzCore_def]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    numberCore_single, ← sub_smul]; congr 1; push_cast; rfl
@[simp] theorem spinSzCore_apply (S : ℝ) (p : Nat.Primes) (f : ArithmeticCore) (n : ℕ+) :
    spinSzCore S p f n = ((S - (primeMult p n : ℝ) : ℝ) : ℂ) * f n := by
  rw [spinSzCore_def]; simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, numberCore_apply]
  push_cast; ring

private lemma fin_sum_shift {V : Type*} [AddCommGroup V] (L : ℕ) [NeZero L] (g : Fin L → V) :
    ∑ m : Fin L, g (m + 1) = ∑ m : Fin L, g m := by
  simpa using Equiv.sum_comp (Equiv.addRight (1 : Fin L)) g
private lemma range_sum_adj_add (k : ℕ) (g : ℕ → ℂ) :
    (∑ m ∈ Finset.range k, (g m + g (m + 1))) + (g 0 + g k) =
      2 * ∑ m ∈ Finset.range (k + 1), g m := by
  induction k with
  | zero => simp; ring
  | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ (n := k + 1)]; linear_combination ih
private lemma pnat_coe_prod {ι : Type*} (s : Finset ι) (f : ι → ℕ+) :
    ((∏ i ∈ s, f i : ℕ+) : ℕ) = ∏ i ∈ s, (f i : ℕ) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, PNat.mul_coe, ih]
private lemma spin_sz_prod_eval (S a b c : ℂ) :
    (S - a) * ((S - b) * c) = S ^ 2 * c - S * (a * c + b * c) + b * (a * c) := by ring
private lemma sq_mul_eval (a c : ℂ) : a * (a * c) = a ^ 2 * c := by ring
private lemma spin_grad_eval (a b c : ℂ) :
    a * (a * c - b * c) - b * (a * c - b * c) = a ^ 2 * c + b ^ 2 * c - 2 * (b * (a * c)) := by
  ring
private lemma bh_order_eval (S J D a c : ℂ) :
    ((-2 * (J + D)) / 2 * a ^ 2 - ((-2 * (J + D)) / 2 + -(2 * S - 1) * (J + D)) * a) * c =
      2 * S * (J + D) * (a * c) - (J + D) * (a ^ 2 * c) := by ring

/-- Periodic $L$-site quartic Holstein-Primakoff Heisenberg + anisotropy spin chain Hamiltonian.
-/
noncomputable def spinQuarticPeriodicCore (L : ℕ) [NeZero L] (S J D : ℝ) :
    ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  ∑ m : Fin L, ((-J : ℂ) • (spinSzCore S (sitePrime m.1) ∘ₗ spinSzCore S (sitePrime (m + 1).1) +
      (S : ℂ) • (createCore (sitePrime m.1) ∘ₗ annihilCore (sitePrime (m + 1).1) +
        createCore (sitePrime (m + 1).1) ∘ₗ annihilCore (sitePrime m.1))) -
    (D : ℂ) • (spinSzCore S (sitePrime m.1) ^ 2))
theorem spinQuarticPeriodicCore_def (L : ℕ) [NeZero L] (S J D : ℝ) :
    spinQuarticPeriodicCore L S J D = ∑ m : Fin L, ((-J : ℂ) • (spinSzCore S (sitePrime m.1) ∘ₗ
        spinSzCore S (sitePrime (m + 1).1) + (S : ℂ) • (createCore (sitePrime m.1) ∘ₗ
          annihilCore (sitePrime (m + 1).1) + createCore (sitePrime (m + 1).1) ∘ₗ
          annihilCore (sitePrime m.1))) - (D : ℂ) • (spinSzCore S (sitePrime m.1) ^ 2)) := by rfl

/-- Periodic $L$-site Bose-Hubbard Hamiltonian on `ArithmeticCore` matching Eq. (`BH`). -/
noncomputable def bhPeriodicCore (L : ℕ) [NeZero L] (U μ t : ℝ) :
    ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  ∑ m : Fin L, (orderModeCore U μ (sitePrime m.1) - (t : ℂ) •
    (createCore (sitePrime m.1) ∘ₗ annihilCore (sitePrime (m + 1).1) +
      createCore (sitePrime (m + 1).1) ∘ₗ annihilCore (sitePrime m.1)))
theorem bhPeriodicCore_def (L : ℕ) [NeZero L] (U μ t : ℝ) :
    bhPeriodicCore L U μ t = ∑ m : Fin L, (orderModeCore U μ (sitePrime m.1) - (t : ℂ) •
      (createCore (sitePrime m.1) ∘ₗ annihilCore (sitePrime (m + 1).1) +
        createCore (sitePrime (m + 1).1) ∘ₗ annihilCore (sitePrime m.1))) := by rfl

/-- Unconditional expanded algebraic reduction of `spinQuarticPeriodicCore`. -/
theorem spinQuarticPeriodicCore_eq_expanded (L : ℕ) [NeZero L] (S J D : ℝ) :
    spinQuarticPeriodicCore L S J D =
      (-((L : ℝ) * S ^ 2 * (J + D) : ℝ) : ℂ) • LinearMap.id +
        ∑ m : Fin L, (((2 * S * (J + D) : ℝ) : ℂ) • numberCore (sitePrime m.1) -
          (((D : ℂ) • numberCore (sitePrime m.1) +
            (J : ℂ) • numberCore (sitePrime (m + 1).1)) ∘ₗ numberCore (sitePrime m.1)) -
          ((S * J : ℝ) : ℂ) • (createCore (sitePrime m.1) ∘ₗ annihilCore (sitePrime (m + 1).1) +
            createCore (sitePrime (m + 1).1) ∘ₗ annihilCore (sitePrime m.1))) := by
  refine LinearMap.ext fun f ↦ Finsupp.ext fun n ↦ ?_
  have hshift := fin_sum_shift L (fun m : Fin L ↦ (primeMult (sitePrime m.1) n : ℂ) * f n)
  rw [spinQuarticPeriodicCore_def]
  simp only [end_sq_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.sum_apply, LinearMap.comp_apply, Finsupp.coe_add,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply', smul_eq_mul, spinSzCore_apply, numberCore_apply]
  push_cast; simp only [spin_sz_prod_eval]
  simp only [sq_mul_eval, mul_add, mul_sub, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hshift]
  ring

/-- Exact algebraic reduction of `spinQuarticPeriodicCore` matching line 584 for $S \ne 0$. -/
theorem spinQuarticPeriodicCore_eq_line584 {L : ℕ} [NeZero L] {S : ℝ} (hS : S ≠ 0) (J D : ℝ) :
    spinQuarticPeriodicCore L S J D =
      (-((L : ℝ) * S ^ 2 * (J + D) : ℝ) : ℂ) • LinearMap.id +
        (S : ℂ) • ∑ m : Fin L, (((2 * (J + D) : ℝ) : ℂ) • numberCore (sitePrime m.1) -
          ((1 / S : ℝ) : ℂ) • (((D : ℂ) • numberCore (sitePrime m.1) +
            (J : ℂ) • numberCore (sitePrime (m + 1).1)) ∘ₗ numberCore (sitePrime m.1)) -
          (J : ℂ) • (createCore (sitePrime m.1) ∘ₗ annihilCore (sitePrime (m + 1).1) +
            createCore (sitePrime (m + 1).1) ∘ₗ annihilCore (sitePrime m.1))) := by
  rw [spinQuarticPeriodicCore_eq_expanded]; congr 1
  refine LinearMap.ext fun f ↦ Finsupp.ext fun n ↦ ?_
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    Finsupp.coe_smul, Finsupp.coe_sub, Pi.smul_apply, Pi.sub_apply, Finset.sum_apply', smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  push_cast; have hS' : (S : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS; field_simp [hS']

/-- Exact Bose-Hubbard mapping with gradient residual (lines 599–612) for the periodic $L$-site
spin chain, with $U = -2(J + D)$, $\mu = -(2S - 1)(J + D)$, and $t = S J$. -/
theorem spinQuarticPeriodicCore_eq_bhPeriodicCore (L : ℕ) [NeZero L] (S J D : ℝ) :
    spinQuarticPeriodicCore L S J D =
      (-((L : ℝ) * S ^ 2 * (J + D) : ℝ) : ℂ) • LinearMap.id +
        bhPeriodicCore L (-2 * (J + D)) (-(2 * S - 1) * (J + D)) (S * J) +
        (J / 2 : ℂ) • ∑ m : Fin L,
          (numberCore (sitePrime m.1) - numberCore (sitePrime (m + 1).1)) ^ 2 := by
  refine LinearMap.ext fun f ↦ Finsupp.ext fun n ↦ ?_
  have hshift2 := fin_sum_shift L (fun m : Fin L ↦ (primeMult (sitePrime m.1) n : ℂ) ^ 2 * f n)
  rw [spinQuarticPeriodicCore_eq_expanded, bhPeriodicCore_def]
  simp only [end_sq_eq_comp, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.id_apply, LinearMap.sum_apply, LinearMap.comp_apply, Finsupp.coe_add,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    Finset.sum_apply', smul_eq_mul, orderModeCore_apply, numberCore_apply]
  push_cast; simp only [spin_grad_eval, bh_order_eval, sq_mul_eval, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hshift2]; ring

/-- Specialization to site-uniform states annihilated by every occupation gradient. -/
theorem spinQuarticPeriodicCore_apply_of_uniform (L : ℕ) [NeZero L] (S J D : ℝ)
    {f : ArithmeticCore}
    (hf : ∀ m : Fin L, (numberCore (sitePrime m.1) - numberCore (sitePrime (m + 1).1)) f = 0) :
    spinQuarticPeriodicCore L S J D f =
      (-((L : ℝ) * S ^ 2 * (J + D) : ℝ) : ℂ) • f +
        bhPeriodicCore L (-2 * (J + D)) (-(2 * S - 1) * (J + D)) (S * J) f := by
  rw [spinQuarticPeriodicCore_eq_bhPeriodicCore]
  have hzero : (∑ m : Fin L,
      (numberCore (sitePrime m.1) - numberCore (sitePrime (m + 1).1)) ^ 2) f = 0 := by
    rw [LinearMap.sum_apply]; refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [end_sq_eq_comp, LinearMap.comp_apply, hf m, map_zero]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, hzero, smul_zero,
    add_zero]

/-- Non-vacuity witness: the uniform $k$-boson-per-site Mott state is site-uniform. -/
theorem mottState_is_uniform (L k : ℕ) [NeZero L] :
    let n : ℕ+ := ∏ m : Fin L, (sitePrime m.1 : ℕ+) ^ k
    ∀ m : Fin L,
      (numberCore (sitePrime m.1) - numberCore (sitePrime (m + 1).1)) (Finsupp.single n 1) =
        0 := by
  intro n m
  have hmult : ∀ j : Fin L, primeMult (sitePrime j.1) n = k := fun j ↦ by
    have hprod : (n : ℕ) = ∏ i : Fin L, (sitePrime i.1 : ℕ) ^ k := by
      change ((∏ i : Fin L, (sitePrime i.1 : ℕ+) ^ k : ℕ+) : ℕ) = _
      rw [pnat_coe_prod]; simp [PNat.pow_coe, Nat.Primes.coe_pnat_nat]
    rw [primeMult_def, hprod, Nat.factorization_prod (fun i _ ↦ pow_ne_zero _
      (sitePrime i.1).prop.ne_zero)]
    simp only [Finset.sum_apply', Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by
      have hne : (sitePrime j.1 : ℕ) ≠ (sitePrime i.1 : ℕ) :=
        fun h ↦ hij (Fin.ext (sitePrime_injective (Nat.Primes.coe_nat_injective h)).symm)
      rw [Nat.Prime.factorization (sitePrime i.1).prop, Finsupp.single_apply,
        ite_eq_right_iff.mpr fun h ↦ False.elim (hne.symm h), mul_zero])
      (fun hj ↦ False.elim (hj (Finset.mem_univ j))),
      Nat.Prime.factorization_self (sitePrime j.1).prop, mul_one]
  simp [LinearMap.sub_apply, numberCore_single, hmult m, hmult (m + 1)]

/-- Open-chain $L$-site Bose-Hubbard Hamiltonian on `ArithmeticCore`. -/
noncomputable def bhOpenCore (L : ℕ) (U μ t : ℝ) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  (∑ m ∈ Finset.range L, orderModeCore U μ (sitePrime m)) - (t : ℂ) • ∑ m ∈ Finset.range (L - 1),
    (createCore (sitePrime m) ∘ₗ annihilCore (sitePrime (m + 1)) +
      createCore (sitePrime (m + 1)) ∘ₗ annihilCore (sitePrime m))
theorem bhOpenCore_def (L : ℕ) (U μ t : ℝ) :
    bhOpenCore L U μ t = (∑ m ∈ Finset.range L, orderModeCore U μ (sitePrime m)) -
      (t : ℂ) • ∑ m ∈ Finset.range (L - 1), (createCore (sitePrime m) ∘ₗ
        annihilCore (sitePrime (m + 1)) + createCore (sitePrime (m + 1)) ∘ₗ
        annihilCore (sitePrime m)) := by rfl

/-- Open-chain $L$-site quartic spin Hamiltonian over bonds $0 \le m < L - 1$ and all sites. -/
noncomputable def spinQuarticOpenCore (L : ℕ) (S J D : ℝ) :
    ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  (∑ m ∈ Finset.range (L - 1), (-J : ℂ) •
      (spinSzCore S (sitePrime m) ∘ₗ spinSzCore S (sitePrime (m + 1)) +
        (S : ℂ) • (createCore (sitePrime m) ∘ₗ annihilCore (sitePrime (m + 1)) +
          createCore (sitePrime (m + 1)) ∘ₗ annihilCore (sitePrime m)))) +
    ∑ m ∈ Finset.range L, (-D : ℂ) • (spinSzCore S (sitePrime m) ^ 2)
theorem spinQuarticOpenCore_def (L : ℕ) (S J D : ℝ) :
    spinQuarticOpenCore L S J D = (∑ m ∈ Finset.range (L - 1), (-J : ℂ) •
        (spinSzCore S (sitePrime m) ∘ₗ spinSzCore S (sitePrime (m + 1)) +
          (S : ℂ) • (createCore (sitePrime m) ∘ₗ annihilCore (sitePrime (m + 1)) +
            createCore (sitePrime (m + 1)) ∘ₗ annihilCore (sitePrime m)))) +
      ∑ m ∈ Finset.range L, (-D : ℂ) • (spinSzCore S (sitePrime m) ^ 2) := by rfl

/-- Exact open-chain Bose-Hubbard mapping with edge boundary corrections at $p_1$ (`sitePrime 0`)
and $p_L$ (`sitePrime (L - 1)`), retaining $-S J (\hat{N}_{p_1} + \hat{N}_{p_L})$ together with
$+\frac{J}{2}(\hat{N}_{p_1}^2 + \hat{N}_{p_L}^2)$ and the interior gradient residual. -/
theorem spinQuarticOpenCore_boundary_correction {L : ℕ} (hL : 0 < L) (S J D : ℝ) :
    spinQuarticOpenCore L S J D =
      (-((((L - 1 : ℕ) : ℝ) * J + (L : ℝ) * D) * S ^ 2 : ℝ) : ℂ) • LinearMap.id +
        bhOpenCore L (-2 * (J + D)) (-(2 * S - 1) * (J + D)) (S * J) -
        (S * J : ℂ) • (numberCore (sitePrime 0) + numberCore (sitePrime (L - 1))) +
        (J / 2 : ℂ) • (numberCore (sitePrime 0) ^ 2 + numberCore (sitePrime (L - 1)) ^ 2) +
        (J / 2 : ℂ) • ∑ m ∈ Finset.range (L - 1),
          (numberCore (sitePrime m) - numberCore (sitePrime (m + 1))) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  refine LinearMap.ext fun f ↦ Finsupp.ext fun n ↦ ?_
  rw [spinQuarticOpenCore_def, bhOpenCore_def]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, end_sq_eq_comp, LinearMap.add_apply,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, Finsupp.coe_add, Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply,
    Pi.sub_apply, Pi.smul_apply, Finset.sum_apply', smul_eq_mul, spinSzCore_apply,
    orderModeCore_apply, numberCore_apply]
  push_cast
  have hlin := range_sum_adj_add k (fun m ↦ (primeMult (sitePrime m) n : ℂ) * f n)
  have hsq := range_sum_adj_add k (fun m ↦ (primeMult (sitePrime m) n : ℂ) ^ 2 * f n)
  simp only [spin_sz_prod_eval, spin_grad_eval, bh_order_eval]
  simp only [sq_mul_eval, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib] at hlin hsq
  push_cast; linear_combination (S * J : ℂ) * hlin - (J / 2 : ℂ) * hsq

/-- Line-575 anisotropy coefficient erratum: $(D(S - n)^2 - D S^2)/(-S) = 2Dn - D n^2 / S$
differs from the printed factor $2D(n - n^2/S)$ at $n = 1$ whenever $S \ne 0$ and $D \ne 0$. -/
theorem spin_anisotropy_line575_erratum {S D : ℝ} (hS : S ≠ 0) (hD : D ≠ 0) :
    (∀ n : ℝ, (D * (S - n) ^ 2 - D * S ^ 2) / (-S) = 2 * D * n - D * n ^ 2 / S) ∧
      (D * (S - 1) ^ 2 - D * S ^ 2) / (-S) ≠ 2 * D * (1 - 1 ^ 2 / S) := by
  refine ⟨fun n ↦ ?_, fun h ↦ ?_⟩
  · field_simp [hS]; ring
  · rw [show (D * (S - 1) ^ 2 - D * S ^ 2) / (-S) = 2 * D - D / S by field_simp [hS]; ring] at h
    exact div_ne_zero hD hS (by linear_combination h)

/-- Operator counterexample on `ArithmeticCore` for the line-575 anisotropy erratum at $\delta_p$.
-/
theorem spin_anisotropy_line575_operator_erratum (p : Nat.Primes) {S D : ℝ}
    (hS : S ≠ 0) (hD : D ≠ 0) :
    ((-D : ℂ) • (spinSzCore S p ^ 2) +
        ((D * S ^ 2 : ℝ) : ℂ) • (LinearMap.id : ArithmeticCore →ₗ[ℂ] ArithmeticCore))
        (Finsupp.single (p : ℕ+) 1) ≠
      ((S : ℂ) • ((2 * D : ℝ) : ℂ) •
        (numberCore p - ((1 / S : ℝ) : ℂ) • (numberCore p ^ 2)))
        (Finsupp.single (p : ℕ+) 1) := by
  intro h; have h1 := congr_arg (fun f : ArithmeticCore ↦ f (p : ℕ+)) h
  rw [end_sq_eq_comp, end_sq_eq_comp] at h1
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.comp_apply, map_smul, spinSzCore_single, numberCore_single, Finsupp.coe_add,
    Finsupp.coe_sub, Finsupp.coe_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Finsupp.single_eq_same, mul_one, primeMult_prime_self, Nat.cast_one] at h1
  push_cast at h1
  have hre : ((-(D : ℝ) * (S - 1) ^ 2 + D * S ^ 2 : ℝ) : ℂ) =
      ((S * (2 * D) * (1 - 1 / S) : ℝ) : ℂ) := by push_cast; linear_combination h1
  have hre' := Complex.ofReal_injective hre
  rw [show S * (2 * D) * (1 - 1 / S) = 2 * S * D - 2 * D by field_simp [hS]] at hre'
  exact hD (by linarith)

end MultiSiteSpinChain

end Papers.arxiv_2106_09324
