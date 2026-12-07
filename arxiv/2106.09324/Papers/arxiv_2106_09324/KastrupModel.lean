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

public import Papers.arxiv_2106_09324.FockSpace
public import Papers.arxiv_2106_09324.PositiveRationalsFourier
public import TauCeti.Analysis.Fourier.Hardy.Toeplitz
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The Kastrup Model and Hecke Subspace Equivalence

This module formalizes Subsection 4.2 (`diagram`, `circ_observ`, `Ks_coord`, `commutation`,
`pmcoord`, `creat-annihil`, and `on_sum_Z`, lines 418–491) of A. P. Sowa and J. Fransson,
*Solving the Bose-Hubbard model in new ways* (`arXiv:2106.09324v3`), under standard Lean axioms.

## Formalization Notes

In Equation (`on_sum_Z`, lines 485–486), the function-action prefactors for $K_{+,p}[f](w)$ and
$K_{-,p}[f](w)$ are printed swapped as $(a_p(w) + 1) f(w/p)$ and $a_p(w) f(wp)$. From the basis
actions $K_{+,p} \delta_n = (a_p(n) + 1) \delta_{np}$ and $K_{-,p} \delta_n = a_p(n) \delta_{n/p}$,
the exact actions are $a_p(w) f(w/p)$ (`kastrupPlusCore_apply`) and $(a_p(w) + 1) f(wp)$
(`kastrupMinusCore_apply`), with counterexamples `kastrupPlusCore_single_one_apply_prime` and
`kastrupMinusCore_single_prime_apply_one`.
-/

public section

namespace Papers.arxiv_2106_09324

open Complex MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

section SharedHelpers

private lemma finsupp_lhom_ext {ι : Type*} {f g : (ι →₀ ℂ) →ₗ[ℂ] (ι →₀ ℂ)}
    (h : ∀ n : ι, f (Finsupp.single n 1) = g (Finsupp.single n 1)) : f = g :=
  (Finsupp.basisSingleOne (ι := ι) (R := ℂ)).ext fun n ↦ by
    simpa [Finsupp.coe_basisSingleOne] using h n

private lemma su11_comm_relations {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K0 Kp Km : V →ₗ[ℂ] V} (h0p : K0 ∘ₗ Kp - Kp ∘ₗ K0 = Kp)
    (h0m : K0 ∘ₗ Km - Km ∘ₗ K0 = -Km) (hpm : Kp ∘ₗ Km - Km ∘ₗ Kp = (-2 : ℂ) • K0) :
    let K1 : V →ₗ[ℂ] V := (1 / 2 : ℂ) • (Kp + Km)
    let K2 : V →ₗ[ℂ] V := (-(Complex.I / 2)) • (Kp - Km)
    (K0 ∘ₗ K1 - K1 ∘ₗ K0 = Complex.I • K2) ∧ (K0 ∘ₗ K2 - K2 ∘ₗ K0 = -Complex.I • K1) ∧
      (K1 ∘ₗ K2 - K2 ∘ₗ K1 = -Complex.I • K0) := by
  intro K1 K2
  have hI2 : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
    linear_combination -(1 / 2 : ℂ) * Complex.I_mul_I
  refine ⟨?_, ?_, ?_⟩
  · have h1 : K0 ∘ₗ K1 - K1 ∘ₗ K0 =
        (1 / 2 : ℂ) • ((K0 ∘ₗ Kp - Kp ∘ₗ K0) + (K0 ∘ₗ Km - Km ∘ₗ K0)) := by
      simp only [K1, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul,
        LinearMap.smul_comp]; module
    rw [h1, h0p, h0m, ← sub_eq_add_neg]; dsimp only [K2]; rw [smul_smul, hI2]
  · have h1 : K0 ∘ₗ K2 - K2 ∘ₗ K0 =
        (-(Complex.I / 2)) • ((K0 ∘ₗ Kp - Kp ∘ₗ K0) - (K0 ∘ₗ Km - Km ∘ₗ K0)) := by
      simp only [K2, LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_smul,
        LinearMap.smul_comp]; module
    rw [h1, h0p, h0m, sub_neg_eq_add]; dsimp only [K1]; rw [smul_smul]; congr 1; ring
  · have h1 : K1 ∘ₗ K2 - K2 ∘ₗ K1 = (Complex.I / 2) • (Kp ∘ₗ Km - Km ∘ₗ Kp) := by
      simp only [K1, K2, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_sub,
        LinearMap.sub_comp, LinearMap.comp_smul, LinearMap.smul_comp]; module
    rw [h1, hpm, smul_smul]; congr 1; ring

private lemma su11_symm {V H : Type*} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (ι : V →ₗ[ℂ] H) {Kp Km : V →ₗ[ℂ] V}
    (hpm : ∀ f g, ⟪ι (Kp f), ι g⟫_ℂ = ⟪ι f, ι (Km g)⟫_ℂ) :
    let K1 : V →ₗ[ℂ] V := (1 / 2 : ℂ) • (Kp + Km)
    let K2 : V →ₗ[ℂ] V := (-(Complex.I / 2)) • (Kp - Km)
    (∀ f g, ⟪ι (K1 f), ι g⟫_ℂ = ⟪ι f, ι (K1 g)⟫_ℂ) ∧
      (∀ f g, ⟪ι (K2 f), ι g⟫_ℂ = ⟪ι f, ι (K2 g)⟫_ℂ) := by
  have hmp : ∀ f g, ⟪ι (Km f), ι g⟫_ℂ = ⟪ι f, ι (Kp g)⟫_ℂ := fun f g ↦ by
    rw [← inner_conj_symm (ι (Km f)) (ι g), ← hpm g f, inner_conj_symm]
  have hc1 : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]
  have hc2 : starRingEnd ℂ (-(Complex.I / 2)) = Complex.I / 2 := by
    rw [show -(Complex.I / 2) = Complex.I * ((-1 / 2 : ℝ) : ℂ) by push_cast; ring, map_mul,
      Complex.conj_I, Complex.conj_ofReal]; push_cast; ring
  refine ⟨fun f g ↦ ?_, fun f g ↦ ?_⟩
  · simp only [LinearMap.smul_apply, LinearMap.add_apply, map_smul, map_add, inner_smul_left,
      inner_smul_right, inner_add_left, inner_add_right, hpm, hmp, hc1]; rw [add_comm]
  · simp only [LinearMap.smul_apply, LinearMap.sub_apply, map_smul, map_sub, inner_smul_left,
      inner_smul_right, inner_sub_left, inner_sub_right, hpm, hmp, hc2]; ring

private lemma constr_diag_apply {ι : Type*} (w : ι → ℂ) (f : ι →₀ ℂ) (m : ι) :
    ((Finsupp.basisSingleOne (ι := ι) (R := ℂ)).constr ℂ
      fun n ↦ w n • Finsupp.single n (1 : ℂ)) f m = w m * f m := by
  classical
  induction f using Finsupp.induction with
  | zero => simp
  | single_add n c f' _ _ ih =>
      have hc : Finsupp.single n c = c • Finsupp.single n (1 : ℂ) := by simp
      rw [map_add, Finsupp.add_apply, ih, hc, map_smul]
      change (c • (((Finsupp.basisSingleOne (ι := ι) (R := ℂ)).constr ℂ
        fun k ↦ w k • Finsupp.single k (1 : ℂ)) (Finsupp.basisSingleOne n))) m + w m * f' m = _
      rw [Module.Basis.constr_basis]
      simp only [Finsupp.coe_smul, Finsupp.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      split_ifs with h <;> simp [h]; ring

private lemma mul_inv_sqrt_of_pos (x : ℝ) (hx : 0 < x) :
    (x : ℂ) * ((Real.sqrt x)⁻¹ : ℂ) = (Real.sqrt x : ℂ) := by
  have hne : (Real.sqrt x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'
  rw [show (x : ℂ) = (Real.sqrt x : ℂ) * (Real.sqrt x : ℂ) by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hx.le], mul_assoc, mul_inv_cancel₀ hne, mul_one]

private lemma mul_sqrt_succ_self (k : ℕ) :
    (Real.sqrt ((k : ℝ) + 1) : ℂ) * (Real.sqrt ((k : ℝ) + 1) : ℂ) = (k : ℂ) + 1 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl

end SharedHelpers

/-! ### 1. Hecke / Hardy Subspace Diagram (`diagram`) -/

section HeckeHardyDiagram

private lemma extend_posRatOfPNat_memℓp (f : ArithmeticHilbert) :
    Memℓp (Function.extend posRatOfPNat f (0 : PosRat → ℂ)) 2 := by
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hzero : ∀ w ∉ Set.range posRatOfPNat,
      ‖Function.extend posRatOfPNat f (0 : PosRat → ℂ) w‖ ^ (2 : ℝ≥0∞).toReal = 0 := fun w hw ↦ by
    rw [Function.extend_apply' _ _ _ hw, Pi.zero_apply, norm_zero, Real.zero_rpow hpos.ne']
  have hcomp : Summable ((fun w : PosRat ↦
      ‖Function.extend posRatOfPNat f (0 : PosRat → ℂ) w‖ ^ (2 : ℝ≥0∞).toReal) ∘
      posRatOfPNat) := by
    simpa [Function.comp_def, posRatOfPNat_injective.extend_apply] using (lp.memℓp f).summable hpos
  exact memℓp_gen ((posRatOfPNat_injective.summable_iff hzero).mp hcomp)

/-- Canonical isometric embedding $\ell_2(\mathbb{N}_+) \hookrightarrow \ell_2(\mathbb{Q}_+)$
extending $\delta_n \mapsto \delta_{n \in \mathbb{Q}_+}$ by zero outside $\mathbb{N}_+$. -/
noncomputable def arithToPosRat : ArithmeticHilbert →ₗᵢ[ℂ] l2PosRat where
  toFun f := ⟨Function.extend posRatOfPNat f (0 : PosRat → ℂ), extend_posRatOfPNat_memℓp f⟩
  map_add' f g := by
    ext w; change Function.extend posRatOfPNat (⇑(f + g)) (0 : PosRat → ℂ) w =
      Function.extend posRatOfPNat (⇑f) 0 w + Function.extend posRatOfPNat (⇑g) 0 w
    by_cases hw : w ∈ Set.range posRatOfPNat
    · obtain ⟨n, rfl⟩ := hw
      rw [lp.coeFn_add, posRatOfPNat_injective.extend_apply, posRatOfPNat_injective.extend_apply,
        posRatOfPNat_injective.extend_apply, Pi.add_apply]
    · rw [Function.extend_apply' _ _ _ hw, Function.extend_apply' _ _ _ hw,
        Function.extend_apply' _ _ _ hw]; simp
  map_smul' c f := by
    ext w; change Function.extend posRatOfPNat (⇑(c • f)) (0 : PosRat → ℂ) w =
      c * Function.extend posRatOfPNat (⇑f) 0 w
    by_cases hw : w ∈ Set.range posRatOfPNat
    · obtain ⟨n, rfl⟩ := hw; simp [posRatOfPNat_injective.extend_apply, lp.coeFn_smul]
    · simp [Function.extend_apply' _ _ _ hw]
  norm_map' f := by
    have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
    refine Real.rpow_left_injOn hpos.ne' (norm_nonneg _) (norm_nonneg _) ?_
    change ‖(⟨Function.extend posRatOfPNat f 0, extend_posRatOfPNat_memℓp f⟩ : l2PosRat)‖ ^
      (2 : ℝ≥0∞).toReal = ‖f‖ ^ (2 : ℝ≥0∞).toReal
    rw [lp.norm_rpow_eq_tsum hpos, lp.norm_rpow_eq_tsum hpos]
    have hsupp : Function.support (fun w : PosRat ↦
        ‖(⟨Function.extend posRatOfPNat f 0, extend_posRatOfPNat_memℓp f⟩ : l2PosRat) w‖ ^
          (2 : ℝ≥0∞).toReal) ⊆ Set.range posRatOfPNat := fun w hw ↦ by
      by_contra hnw; apply hw
      change ‖Function.extend posRatOfPNat f (0 : PosRat → ℂ) w‖ ^ (2 : ℝ≥0∞).toReal = 0
      rw [Function.extend_apply' _ _ _ hnw, Pi.zero_apply, norm_zero, Real.zero_rpow hpos.ne']
    rw [← posRatOfPNat_injective.tsum_eq hsupp]; refine tsum_congr fun n ↦ ?_
    change ‖Function.extend posRatOfPNat f (0 : PosRat → ℂ) (posRatOfPNat n)‖ ^
      (2 : ℝ≥0∞).toReal = ‖f n‖ ^ (2 : ℝ≥0∞).toReal
    rw [posRatOfPNat_injective.extend_apply]

theorem arithToPosRat_def (f : ArithmeticHilbert) (w : PosRat) :
    arithToPosRat f w = Function.extend posRatOfPNat f (0 : PosRat → ℂ) w := by rfl

@[simp] theorem arithToPosRat_apply_posRatOfPNat (f : ArithmeticHilbert) (n : ℕ+) :
    arithToPosRat f (posRatOfPNat n) = f n := by
  rw [arithToPosRat_def, posRatOfPNat_injective.extend_apply]

theorem arithToPosRat_apply_of_notMem_range (f : ArithmeticHilbert) {w : PosRat}
    (hw : w ∉ Set.range posRatOfPNat) : arithToPosRat f w = 0 := by
  rw [arithToPosRat_def, Function.extend_apply' _ _ _ hw, Pi.zero_apply]

@[simp] theorem arithToPosRat_delta (n : ℕ+) :
    arithToPosRat (delta n) = deltaPosRat (posRatOfPNat n) := by
  ext w; by_cases hw : w ∈ Set.range posRatOfPNat
  · obtain ⟨m, rfl⟩ := hw; simp [delta_apply, deltaPosRat_apply, posRatOfPNat_injective.eq_iff]
  · rw [arithToPosRat_apply_of_notMem_range _ hw, deltaPosRat_apply]
    simp [show w ≠ posRatOfPNat n from fun h ↦ hw ⟨n, h.symm⟩]

/-- An element of $\ell_2(\mathbb{Q}_+)$ lies in the image of $\ell_2(\mathbb{N}_+)$ iff it
vanishes outside `Set.range posRatOfPNat`. -/
theorem mem_range_arithToPosRat_iff (g : l2PosRat) :
    g ∈ LinearMap.range arithToPosRat.toLinearMap ↔
      ∀ w : PosRat, w ∉ Set.range posRatOfPNat → g w = 0 := by
  refine ⟨fun ⟨f, hf⟩ w hw ↦ hf ▸ arithToPosRat_apply_of_notMem_range f hw, fun hg ↦ ?_⟩
  have hpos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have hmem : Memℓp (fun n : ℕ+ ↦ g (posRatOfPNat n)) 2 :=
    memℓp_gen (((lp.memℓp g).summable hpos).comp_injective posRatOfPNat_injective)
  refine ⟨⟨fun n ↦ g (posRatOfPNat n), hmem⟩, ?_⟩
  ext w; change arithToPosRat ⟨fun n ↦ g (posRatOfPNat n), hmem⟩ w = g w
  by_cases hw : w ∈ Set.range posRatOfPNat
  · obtain ⟨n, rfl⟩ := hw; exact arithToPosRat_apply_posRatOfPNat _ n
  · rw [arithToPosRat_apply_of_notMem_range _ hw, hg w hw]

/-- The Hecke product subspace $\bigotimes_{p \in \mathcal{P}} H_2(U(1)) \subset
L_2(\widehat{\mathbb{Q}}_+, d\vec{\mu})$, the closed span of $\chi(n)$ ($n \in \mathbb{N}_+$).
-/
noncomputable def heckeProductSubspace : Submodule ℂ L2DualTorus :=
  (Submodule.span ℂ (Set.range (fun n : ℕ+ ↦ torusCharBasis (posRatOfPNat n)))).topologicalClosure

theorem heckeProductSubspace_def :
    heckeProductSubspace =
      (Submodule.span ℂ
        (Set.range (fun n : ℕ+ ↦ torusCharBasis (posRatOfPNat n)))).topologicalClosure := by
  rfl

theorem isClosed_heckeProductSubspace : IsClosed (heckeProductSubspace : Set L2DualTorus) :=
  Submodule.isClosed_topologicalClosure _

theorem torusCharBasis_posRatOfPNat_mem_heckeProductSubspace (n : ℕ+) :
    torusCharBasis (posRatOfPNat n) ∈ heckeProductSubspace :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨n, rfl⟩)

/-- Membership in `heckeProductSubspace` is characterized by vanishing Fourier coefficients outside
$\mathbb{N}_+$. -/
theorem mem_heckeProductSubspace_iff (F : L2DualTorus) :
    F ∈ heckeProductSubspace ↔
      ∀ w : PosRat, w ∉ Set.range posRatOfPNat → torusCharBasis.repr F w = 0 := by
  constructor
  · intro hF w hw
    let L : L2DualTorus →L[ℂ] ℂ := innerSL ℂ (torusCharBasis w)
    have hle : heckeProductSubspace ≤ LinearMap.ker L.toLinearMap := by
      refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_) L.isClosed_ker
      rintro _ ⟨n, rfl⟩
      have hne : w ≠ posRatOfPNat n := fun h ↦ hw ⟨n, h.symm⟩
      change ⟪torusCharBasis w, torusCharBasis (posRatOfPNat n)⟫_ℂ = 0
      exact (orthonormal_iff_ite.mp torusCharBasis.orthonormal w (posRatOfPNat n)).trans
        (ite_eq_right_iff.mpr fun h ↦ False.elim (hne h))
    simpa only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, L, innerSL_apply_apply,
      ← HilbertBasis.repr_apply_apply] using hle hF
  · intro hF
    obtain ⟨f, hf⟩ := (mem_range_arithToPosRat_iff (fourierPosRatEquiv.symm F)).mpr
      fun w hw ↦ by simpa [fourierPosRatEquiv_def] using hF w hw
    change arithToPosRat f = fourierPosRatEquiv.symm F at hf
    let T : ArithmeticHilbert →L[ℂ] L2DualTorus :=
      fourierPosRatEquiv.toLinearIsometry.toContinuousLinearMap.comp
        arithToPosRat.toContinuousLinearMap
    have hsum : HasSum (fun n : ℕ+ ↦ f n • torusCharBasis (posRatOfPNat n)) F := by
      have h0 := (hasSum_delta_repr f).map T T.continuous
      rw [show T f = F by
        change fourierPosRatEquiv (arithToPosRat f) = F
        rw [hf, fourierPosRatEquiv.apply_symm_apply]] at h0
      refine h0.congr_fun fun n ↦ ?_
      dsimp only [Function.comp_def]
      change f n • torusCharBasis (posRatOfPNat n) = T (f n • delta n); simp [T]
    refine isClosed_heckeProductSubspace.mem_of_tendsto hsum
      (Filter.Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun n _ ↦
        Submodule.smul_mem _ (f n) (torusCharBasis_posRatOfPNat_mem_heckeProductSubspace n))

/-- The Fourier transform maps `LinearMap.range arithToPosRat.toLinearMap` onto
`heckeProductSubspace`. -/
theorem map_arithToPosRat_fourierPosRatEquiv :
    Submodule.map fourierPosRatEquiv.toLinearMap (LinearMap.range arithToPosRat.toLinearMap) =
      heckeProductSubspace := by
  ext F; rw [Submodule.mem_map, mem_heckeProductSubspace_iff]
  refine ⟨fun ⟨g, hg, hgf⟩ w hw ↦ ?_, fun hF ↦ ⟨fourierPosRatEquiv.symm F, ?_,
    fourierPosRatEquiv.apply_symm_apply F⟩⟩
  · rw [mem_range_arithToPosRat_iff] at hg; rw [← hgf]
    change torusCharBasis.repr (fourierPosRatEquiv g) w = 0
    rw [fourierPosRatEquiv_def, torusCharBasis.repr.apply_symm_apply]; exact hg w hw
  · rw [mem_range_arithToPosRat_iff]; intro w hw; simpa [fourierPosRatEquiv_def] using hF w hw

private lemma hecke_pnat_memℓp (F : L2DualTorus) :
    Memℓp (fun n : ℕ+ ↦ (fourierPosRatEquiv.symm F) (posRatOfPNat n)) 2 :=
  memℓp_gen (((lp.memℓp (fourierPosRatEquiv.symm F)).summable (by norm_num)).comp_injective
    posRatOfPNat_injective)

/-- Unitary equivalence `ArithmeticHilbert ≃ₗᵢ[ℂ] heckeProductSubspace` implementing the left
column of the diagram (`diagram`). -/
noncomputable def heckeSubspaceEquivArithmetic :
    ArithmeticHilbert ≃ₗᵢ[ℂ] heckeProductSubspace where
  toFun f := ⟨fourierPosRatEquiv (arithToPosRat f), by
    rw [← map_arithToPosRat_fourierPosRatEquiv]
    exact Submodule.mem_map_of_mem (LinearMap.mem_range_self _ f)⟩
  invFun F := ⟨fun n ↦ (fourierPosRatEquiv.symm (F : L2DualTorus)) (posRatOfPNat n),
    hecke_pnat_memℓp (F : L2DualTorus)⟩
  left_inv f := by
    ext n; change (fourierPosRatEquiv.symm (fourierPosRatEquiv (arithToPosRat f)))
      (posRatOfPNat n) = f n
    rw [fourierPosRatEquiv.symm_apply_apply, arithToPosRat_apply_posRatOfPNat]
  right_inv F := by
    apply Subtype.ext
    obtain ⟨f, hf⟩ := (mem_range_arithToPosRat_iff (fourierPosRatEquiv.symm (F : L2DualTorus))).mpr
      fun w hw ↦ by
        simpa [fourierPosRatEquiv_def] using
          (mem_heckeProductSubspace_iff (F : L2DualTorus)).mp F.2 w hw
    change arithToPosRat f = fourierPosRatEquiv.symm (F : L2DualTorus) at hf
    have hf_eq : (⟨fun n ↦ (fourierPosRatEquiv.symm (F : L2DualTorus)) (posRatOfPNat n),
        hecke_pnat_memℓp (F : L2DualTorus)⟩ : ArithmeticHilbert) = f := by
      ext n; change (fourierPosRatEquiv.symm (F : L2DualTorus)) (posRatOfPNat n) = f n
      rw [← hf, arithToPosRat_apply_posRatOfPNat]
    dsimp only; rw [hf_eq, hf, fourierPosRatEquiv.apply_symm_apply]
  map_add' _ _ := Subtype.ext (by simp)
  map_smul' _ _ := Subtype.ext (by simp)
  norm_map' f := by
    change ‖fourierPosRatEquiv (arithToPosRat f)‖ = ‖f‖
    rw [fourierPosRatEquiv.norm_map, arithToPosRat.norm_map]

@[simp] theorem coe_heckeSubspaceEquivArithmetic_apply (f : ArithmeticHilbert) :
    (heckeSubspaceEquivArithmetic f : L2DualTorus) =
      fourierPosRatEquiv (arithToPosRat f) := by rfl

theorem coe_heckeSubspaceEquivArithmetic_delta (n : ℕ+) :
    (heckeSubspaceEquivArithmetic (delta n) : L2DualTorus) =
      torusCharBasis (posRatOfPNat n) := by simp

@[simp] theorem heckeSubspaceEquivArithmetic_symm_apply (F : heckeProductSubspace) (n : ℕ+) :
    heckeSubspaceEquivArithmetic.symm F n =
      (fourierPosRatEquiv.symm (F : L2DualTorus)) (posRatOfPNat n) := by rfl

private noncomputable def projAddCircle (p : Nat.Primes) (χ : DualTorus) : AddCircle (1 : ℝ) :=
  Multiplicative.toAdd (PontryaginDual.circleAddEquiv.symm (χ p))

private lemma measurePreserving_projAddCircle (p : Nat.Primes) :
    MeasurePreserving (projAddCircle p) dVecMu (AddCircle.haarAddCircle (T := 1)) := by
  have hcont : Continuous fun z : Circle ↦
      Multiplicative.toAdd (PontryaginDual.circleAddEquiv.symm z) := by
    simpa only [PontryaginDual.circleAddEquiv_symm_apply, toAdd_ofAdd] using
      (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm.continuous
  exact (⟨hcont.measurable, PontryaginDual.map_toCircle_symm_haarProb⟩ :
    MeasurePreserving _ (TauCeti.haarProb Circle) (AddCircle.haarAddCircle (T := 1))).comp
      (PontryaginDual.measurePreserving_eval_haarProb_pi (ι := Nat.Primes) p)

private noncomputable def coordLiftLp (p : Nat.Primes) :
    Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) →ₗᵢ[ℂ] L2DualTorus :=
  MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ (projAddCircle p) (measurePreserving_projAddCircle p)

private lemma coordLiftLp_hardyBasis (p : Nat.Primes) (n : ℕ) :
    coordLiftLp p (TauCeti.hardyBasis n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) =
      torusCharBasis (posRatOfPNat ⟨(p : ℕ) ^ n, pow_pos p.prop.pos n⟩) := by
  refine Lp.ext ?_; let N : ℕ+ := ⟨(p : ℕ) ^ n, pow_pos p.prop.pos n⟩
  have hae1 : ((coordLiftLp p (TauCeti.hardyBasis n :
      Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) : DualTorus → ℂ) =ᵐ[dVecMu]
      fun χ ↦ ((TauCeti.hardyBasis n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
        AddCircle (1 : ℝ) → ℂ) (projAddCircle p χ) := by
    change ((MeasureTheory.Lp.compMeasurePreservingₗᵢ ℂ (projAddCircle p)
      (measurePreserving_projAddCircle p)
      (TauCeti.hardyBasis n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)))) :
      DualTorus → ℂ) =ᵐ[dVecMu] _
    exact MeasureTheory.Lp.coeFn_compMeasurePreserving _ (measurePreserving_projAddCircle p)
  have hae2 : ((TauCeti.hardyBasis n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
        AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
      ⇑(fourier (T := 1) (n : ℤ)) := by
    rw [TauCeti.coe_hardyBasis, coe_fourierBasis]; exact coeFn_fourierLp 2 (n : ℤ)
  filter_upwards [hae1, (measurePreserving_projAddCircle p).quasiMeasurePreserving.ae_eq_comp
    hae2, coeFn_torusCharBasis (posRatOfPNat N)] with χ h1 h2 h3
  have h2' : ((TauCeti.hardyBasis n : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) :
      AddCircle (1 : ℝ) → ℂ) (projAddCircle p χ) = fourier (T := 1) (n : ℤ) (projAddCircle p χ) :=
    h2
  rw [h1, h2', h3, fourier_apply, AddCircle.toCircle_zsmul, projAddCircle,
    PontryaginDual.toCircle_circleAddEquiv_symm]
  have hp_pow : posRatOfPNat N = posRatOfPrime p ^ n := by
    apply posRatVal_injective
    rw [posRatVal_posRatOfPNat, posRatVal_pow, posRatVal_posRatOfPrime]; simp [N]
  rw [hp_pow, map_pow, posRatChar_posRatOfPrime]; simp

private lemma coordLiftLp_mem_heckeProductSubspace (p : Nat.Primes) (f : TauCeti.HardySpace) :
    coordLiftLp p (f : Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))) ∈ heckeProductSubspace := by
  let T : TauCeti.HardySpace →L[ℂ] L2DualTorus :=
    (coordLiftLp p).toContinuousLinearMap.comp TauCeti.hardySubmodule.subtypeL
  have hsum : HasSum (fun n : ℕ ↦ TauCeti.hardyBasis.repr f n •
      torusCharBasis (posRatOfPNat ⟨(p : ℕ) ^ n, pow_pos p.prop.pos n⟩))
      (coordLiftLp p (f : Lp ℂ 2 _)) := by
    refine ((TauCeti.hardyBasis.hasSum_repr f).map T T.continuous).congr_fun fun n ↦ ?_
    dsimp only [Function.comp_def]
    have hT : T (TauCeti.hardyBasis.repr f n • TauCeti.hardyBasis n) =
        TauCeti.hardyBasis.repr f n • coordLiftLp p (TauCeti.hardyBasis n : Lp ℂ 2 _) := by
      simp [T]
    exact (hT.trans (congrArg (TauCeti.hardyBasis.repr f n • ·) (coordLiftLp_hardyBasis p n))).symm
  refine isClosed_heckeProductSubspace.mem_of_tendsto hsum
    (Filter.Eventually.of_forall fun _ ↦ Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ (TauCeti.hardyBasis.repr f n)
        (torusCharBasis_posRatOfPNat_mem_heckeProductSubspace _))

/-- Single-mode isometric embedding $H_2(U(1)) \hookrightarrow \mathrm{Hecke}$ along prime `p`. -/
noncomputable def singlePrimeHardyEmbed (p : Nat.Primes) :
    TauCeti.HardySpace →ₗᵢ[ℂ] heckeProductSubspace where
  toFun f := ⟨coordLiftLp p f.1, coordLiftLp_mem_heckeProductSubspace p f⟩
  map_add' f g := Subtype.ext (map_add (coordLiftLp p) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smul (coordLiftLp p) c f.1)
  norm_map' f := (coordLiftLp p).norm_map f.1

@[simp] theorem singlePrimeHardyEmbed_hardyBasis (p : Nat.Primes) (n : ℕ) :
    singlePrimeHardyEmbed p (TauCeti.hardyBasis n) =
      ⟨torusCharBasis (posRatOfPNat ⟨(p : ℕ) ^ n, pow_pos p.prop.pos n⟩),
        torusCharBasis_posRatOfPNat_mem_heckeProductSubspace _⟩ :=
  Subtype.ext (coordLiftLp_hardyBasis p n)

theorem coeFn_singlePrimeHardyEmbed (p : Nat.Primes) (f : TauCeti.HardySpace) :
    ((singlePrimeHardyEmbed p f : L2DualTorus) : DualTorus → ℂ) =ᵐ[dVecMu]
      fun χ ↦ (f : AddCircle (1 : ℝ) → ℂ)
        (Multiplicative.toAdd (PontryaginDual.circleAddEquiv.symm (χ p))) :=
  MeasureTheory.Lp.coeFn_compMeasurePreserving f.1 (measurePreserving_projAddCircle p)

theorem heckeSubspaceEquivArithmetic_symm_singlePrimeHardyEmbed_hardyBasis
    (p : Nat.Primes) (n : ℕ) :
    heckeSubspaceEquivArithmetic.symm (singlePrimeHardyEmbed p (TauCeti.hardyBasis n)) =
      delta ⟨(p : ℕ) ^ n, pow_pos p.prop.pos n⟩ := by
  apply heckeSubspaceEquivArithmetic.injective; apply Subtype.ext
  rw [heckeSubspaceEquivArithmetic.apply_symm_apply, singlePrimeHardyEmbed_hardyBasis]
  exact (coe_heckeSubspaceEquivArithmetic_delta ⟨(p : ℕ) ^ n, pow_pos p.prop.pos n⟩).symm

/-- Multiplication by $e^{2\pi i \mu}$ on `TauCeti.HardySpace` sends `hardyBasis n` to
`hardyBasis (n + 1)`. -/
theorem hardyShift_hardyBasis (n : ℕ) :
    TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) (TauCeti.hardyBasis n) = TauCeti.hardyBasis (n + 1) :=
  TauCeti.toeplitz_fourierLp_one_hardyBasis n

theorem hardyBasis_repr_toeplitz_fourierLp_one_zero (f : TauCeti.HardySpace) :
    TauCeti.hardyBasis.repr (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) f) 0 = 0 := by
  rw [TauCeti.hardyBasis_repr, TauCeti.coe_toeplitz_fourierLp_one_apply,
    TauCeti.fourierCoeff_fourierLp_smul]
  exact TauCeti.HardySpace.fourierCoeff_eq_zero f (by norm_num)

theorem hardyBasis_repr_toeplitz_fourierLp_one_succ (f : TauCeti.HardySpace) (n : ℕ) :
    TauCeti.hardyBasis.repr (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1) f) (n + 1) =
      TauCeti.hardyBasis.repr f n := by
  rw [TauCeti.hardyBasis_repr, TauCeti.coe_toeplitz_fourierLp_one_apply,
    TauCeti.fourierCoeff_fourierLp_smul, TauCeti.hardyBasis_repr]; congr 1; omega

theorem hardyBasis_repr_adjoint_toeplitz_fourierLp_one (f : TauCeti.HardySpace) (n : ℕ) :
    TauCeti.hardyBasis.repr
        (ContinuousLinearMap.adjoint (TauCeti.toeplitz (fourierLp (T := 1) ∞ 1)) f) n =
      TauCeti.hardyBasis.repr f (n + 1) := by
  rw [HilbertBasis.repr_apply_apply, ContinuousLinearMap.adjoint_inner_right,
    TauCeti.toeplitz_fourierLp_one_hardyBasis, ← HilbertBasis.repr_apply_apply]

end HeckeHardyDiagram

/-! ### 2. Kastrup Operators on `HardyCore` and `TauCeti.HardySpace` -/

section KastrupHardyOperators

/-- The dense core of trigonometric polynomials in `TauCeti.HardySpace`. -/
abbrev HardyCore : Type := ℕ →₀ ℂ

/-- Canonical embedding of `HardyCore` into `TauCeti.HardySpace` via `TauCeti.hardyBasis`. -/
noncomputable def hardyCoreToSpace : HardyCore →ₗ[ℂ] TauCeti.HardySpace :=
  (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ TauCeti.hardyBasis

theorem hardyCoreToSpace_def :
    hardyCoreToSpace =
      (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ TauCeti.hardyBasis := by rfl

@[simp] theorem hardyCoreToSpace_single (n : ℕ) (c : ℂ) :
    hardyCoreToSpace (Finsupp.single n c) = c • TauCeti.hardyBasis n := by
  rw [hardyCoreToSpace_def, show Finsupp.single n c = c • Finsupp.basisSingleOne n by simp,
    map_smul, Module.Basis.constr_basis]

theorem hardyCoreToSpace_single_one (n : ℕ) :
    hardyCoreToSpace (Finsupp.single n 1) = TauCeti.hardyBasis n := by simp

@[simp] theorem hardyBasis_repr_hardyCoreToSpace (f : HardyCore) (n : ℕ) :
    TauCeti.hardyBasis.repr (hardyCoreToSpace f) n = f n := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add m a f' _ _ ih =>
      simp only [map_add, hardyCoreToSpace_single, map_smul, HilbertBasis.repr_self,
        Finsupp.add_apply, Finsupp.single_apply, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, ih]
      by_cases hmn : m = n <;> simp [hmn, Ne.symm]

/-- Inner product on `HardyCore` pulled back from `TauCeti.HardySpace`. -/
theorem inner_hardyCoreToSpace (f g : HardyCore) :
    ⟪hardyCoreToSpace f, hardyCoreToSpace g⟫_ℂ = f.sum fun n c ↦ starRingEnd ℂ c * g n := by
  rw [← TauCeti.hardyBasis.repr.inner_map_map, lp.inner_eq_tsum,
    tsum_eq_sum (s := f.support) (fun n hn ↦ by
      simp [show f n = 0 by simpa [Finsupp.mem_support_iff] using hn]), Finsupp.sum]
  exact Finset.sum_congr rfl fun n _ ↦ by simp [mul_comm]

theorem hardyCoreToSpace_injective : Function.Injective hardyCoreToSpace := fun f g h ↦ by
  ext n; simpa using congrArg (fun v : TauCeti.HardySpace ↦ TauCeti.hardyBasis.repr v n) h

theorem topologicalClosure_range_hardyCoreToSpace :
    (LinearMap.range hardyCoreToSpace).topologicalClosure = ⊤ := by
  rw [eq_top_iff]
  refine TauCeti.hardyBasis.dense_span.ge.trans
    (Submodule.topologicalClosure_mono (Submodule.span_le.mpr ?_))
  rintro _ ⟨n, rfl⟩; exact ⟨Finsupp.single n 1, by simp⟩

/-- Boundary circle evaluation $f(\mu) = \sum_n f_n e^{2\pi i n \mu}$ for `f : HardyCore`. -/
noncomputable def hardyEval (f : HardyCore) (μ : ℝ) : ℂ :=
  ∑ n ∈ f.support, f n * Complex.exp (2 * Real.pi * Complex.I * n * μ)

theorem hardyEval_def (f : HardyCore) (μ : ℝ) :
    hardyEval f μ = ∑ n ∈ f.support, f n * Complex.exp (2 * Real.pi * Complex.I * n * μ) := by rfl

@[simp] theorem hardyEval_zero (μ : ℝ) : hardyEval 0 μ = 0 := by simp [hardyEval_def]

@[simp] theorem hardyEval_single (n : ℕ) (c : ℂ) (μ : ℝ) :
    hardyEval (Finsupp.single n c) μ = c * Complex.exp (2 * Real.pi * Complex.I * n * μ) := by
  by_cases hc : c = 0 <;> simp [hardyEval_def, Finsupp.support_single, hc]

@[simp] theorem hardyEval_add (f g : HardyCore) (μ : ℝ) :
    hardyEval (f + g) μ = hardyEval f μ + hardyEval g μ := by
  have heq : ∀ h : HardyCore, hardyEval h μ =
      h.sum fun n c ↦ c * Complex.exp (2 * Real.pi * Complex.I * n * μ) := fun _ ↦ rfl
  rw [heq, heq, heq]; exact Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by ring)

@[simp] theorem hardyEval_smul (c : ℂ) (f : HardyCore) (μ : ℝ) :
    hardyEval (c • f) μ = c * hardyEval f μ := by
  have heq : ∀ h : HardyCore, hardyEval h μ =
      h.sum fun n a ↦ a * Complex.exp (2 * Real.pi * Complex.I * n * μ) := fun _ ↦ rfl
  rw [heq, heq, Finsupp.sum_smul_index' (fun _ ↦ by simp), Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem hasDerivAt_hardyEval (f : HardyCore) (μ : ℝ) :
    HasDerivAt (hardyEval f) (∑ n ∈ f.support,
      f n * (2 * Real.pi * Complex.I * n) * Complex.exp (2 * Real.pi * Complex.I * n * μ)) μ := by
  rw [show hardyEval f = fun t : ℝ ↦
      ∑ n ∈ f.support, f n * Complex.exp (2 * Real.pi * Complex.I * n * t) from funext fun _ ↦ rfl]
  refine HasDerivAt.fun_sum fun n _ ↦ ?_
  have hlin : HasDerivAt (fun t : ℝ ↦ (2 * Real.pi * Complex.I * n) * (t : ℂ))
      (2 * Real.pi * Complex.I * n) μ := by
    simpa using Complex.ofRealCLM.hasDerivAt.const_mul (2 * Real.pi * Complex.I * (n : ℂ))
  simpa only [mul_assoc, mul_comm (Complex.exp _)] using hlin.cexp.const_mul (f n)

theorem deriv_hardyEval (f : HardyCore) (μ : ℝ) :
    deriv (hardyEval f) μ = ∑ n ∈ f.support,
      f n * (2 * Real.pi * Complex.I * n) * Complex.exp (2 * Real.pi * Complex.I * n * μ) :=
  (hasDerivAt_hardyEval f μ).deriv

private lemma hardy_shiftUp_apply {T : HardyCore →ₗ[ℂ] HardyCore} (c : ℕ → ℂ)
    (hT : ∀ n, T (Finsupp.single n 1) = c n • Finsupp.single (n + 1) 1)
    (f : HardyCore) (m : ℕ) : T f m = if 0 < m then c (m - 1) * f (m - 1) else 0 := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add n a f' _ _ ih =>
      have ha : Finsupp.single n a = a • Finsupp.single n (1 : ℂ) := by simp
      rw [map_add, Finsupp.add_apply, ih, ha, map_smul, hT]
      simp only [Finsupp.coe_smul, Finsupp.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      cases m with
      | zero => simp
      | succ m' =>
          simp only [Nat.succ_pos, ↓reduceIte, Nat.add_sub_cancel, Nat.succ.injEq]
          by_cases h : n = m' <;> simp [h]; ring

private lemma hardy_shiftDown_apply {T : HardyCore →ₗ[ℂ] HardyCore} (d : ℕ → ℂ)
    (h0 : T (Finsupp.single 0 1) = 0)
    (hS : ∀ k, T (Finsupp.single (k + 1) 1) = d k • Finsupp.single k 1)
    (f : HardyCore) (m : ℕ) : T f m = d m * f (m + 1) := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add n a f' _ _ ih =>
      have ha : Finsupp.single n a = a • Finsupp.single n (1 : ℂ) := by simp
      rw [map_add, Finsupp.add_apply, ih, ha, map_smul]
      simp only [Finsupp.coe_smul, Finsupp.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      cases n with
      | zero => simp [h0]
      | succ k =>
          rw [hS]; simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
            Finsupp.single_apply, Nat.succ.injEq]; by_cases h : k = m <;> simp [h]; ring

private lemma hardyCore_adjoint_of_single {A B : HardyCore →ₗ[ℂ] HardyCore}
    (h : ∀ n g, ⟪hardyCoreToSpace (A (Finsupp.single n 1)), hardyCoreToSpace g⟫_ℂ = B g n)
    (f g : HardyCore) :
    ⟪hardyCoreToSpace (A f), hardyCoreToSpace g⟫_ℂ =
      ⟪hardyCoreToSpace f, hardyCoreToSpace (B g)⟫_ℂ := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add m a f' _ _ ih =>
      have ha : Finsupp.single m a = a • Finsupp.single m (1 : ℂ) := by simp
      rw [map_add, map_add, inner_add_left, map_add, inner_add_left, ih]; congr 1
      rw [ha]
      simp_rw [map_smul]
      simp only [Submodule.coe_inner, inner_smul_left]
      rw [← Submodule.coe_inner, ← Submodule.coe_inner, h m g, hardyCoreToSpace_single_one,
        ← HilbertBasis.repr_apply_apply, hardyBasis_repr_hardyCoreToSpace]

/-- Kastrup observable $K_0$ on `HardyCore`: $K_0 e_n = (n + 1/2) e_n$. -/
noncomputable def kastrupK0 : HardyCore →ₗ[ℂ] HardyCore :=
  (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ fun n ↦
    ((n : ℂ) + 1 / 2) • Finsupp.single n (1 : ℂ)

/-- Kastrup observable $K_1$ on `HardyCore`, matching Eq. (`Ks_coord`). -/
noncomputable def kastrupK1 : HardyCore →ₗ[ℂ] HardyCore :=
  (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ fun n ↦
    (if n = 0 then (0 : HardyCore) else ((n : ℂ) / 2) • Finsupp.single (n - 1) (1 : ℂ)) +
      (((n : ℂ) + 1) / 2) • Finsupp.single (n + 1) (1 : ℂ)

/-- Kastrup observable $K_2$ on `HardyCore`, matching Eq. (`Ks_coord`). -/
noncomputable def kastrupK2 : HardyCore →ₗ[ℂ] HardyCore :=
  (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ fun n ↦
    (1 / Complex.I) •
      ((if n = 0 then (0 : HardyCore) else (-((n : ℂ) / 2)) • Finsupp.single (n - 1) (1 : ℂ)) +
        (((n : ℂ) + 1) / 2) • Finsupp.single (n + 1) (1 : ℂ))

/-- Raising Kastrup operator $K_+ = K_1 + i K_2$ on `HardyCore`. -/
noncomputable def kastrupPlus : HardyCore →ₗ[ℂ] HardyCore := kastrupK1 + Complex.I • kastrupK2

/-- Lowering Kastrup operator $K_- = K_1 - i K_2$ on `HardyCore`. -/
noncomputable def kastrupMinus : HardyCore →ₗ[ℂ] HardyCore := kastrupK1 - Complex.I • kastrupK2

theorem kastrupPlus_def : kastrupPlus = kastrupK1 + Complex.I • kastrupK2 := by rfl
theorem kastrupMinus_def : kastrupMinus = kastrupK1 - Complex.I • kastrupK2 := by rfl

@[simp] theorem kastrupK0_single (n : ℕ) :
    kastrupK0 (Finsupp.single n 1) = ((n : ℂ) + 1 / 2) • Finsupp.single n 1 := by
  change kastrupK0 (Finsupp.basisSingleOne n) = _; rw [kastrupK0, Module.Basis.constr_basis]

@[simp] theorem kastrupK1_single_zero :
    kastrupK1 (Finsupp.single 0 1) = (1 / 2 : ℂ) • Finsupp.single 1 1 := by
  change kastrupK1 (Finsupp.basisSingleOne 0) = _; rw [kastrupK1, Module.Basis.constr_basis]; simp

@[simp] theorem kastrupK1_single_succ (k : ℕ) :
    kastrupK1 (Finsupp.single (k + 1) 1) =
      (((k : ℂ) + 1) / 2) • Finsupp.single k 1 +
        (((k : ℂ) + 2) / 2) • Finsupp.single (k + 2) 1 := by
  change kastrupK1 (Finsupp.basisSingleOne (k + 1)) = _
  rw [kastrupK1, Module.Basis.constr_basis]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one]
  rw [show (k : ℂ) + 1 + 1 = (k : ℂ) + 2 by ring, show k + 1 + 1 = k + 2 from rfl]

@[simp] theorem kastrupK2_single_zero :
    kastrupK2 (Finsupp.single 0 1) = (1 / (2 * Complex.I)) • Finsupp.single 1 1 := by
  change kastrupK2 (Finsupp.basisSingleOne 0) = _; rw [kastrupK2, Module.Basis.constr_basis]
  simp only [↓reduceIte, zero_add, Nat.cast_zero, smul_smul]; congr 1; ring

@[simp] theorem kastrupK2_single_succ (k : ℕ) :
    kastrupK2 (Finsupp.single (k + 1) 1) =
      (1 / Complex.I) • ((-(((k : ℂ) + 1) / 2)) • Finsupp.single k 1 +
        (((k : ℂ) + 2) / 2) • Finsupp.single (k + 2) 1) := by
  change kastrupK2 (Finsupp.basisSingleOne (k + 1)) = _
  rw [kastrupK2, Module.Basis.constr_basis]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one]
  rw [show (k : ℂ) + 1 + 1 = (k : ℂ) + 2 by ring, show k + 1 + 1 = k + 2 from rfl]

@[simp] theorem kastrupPlus_single (n : ℕ) :
    kastrupPlus (Finsupp.single n 1) = ((n : ℂ) + 1) • Finsupp.single (n + 1) 1 := by
  rw [kastrupPlus_def, LinearMap.add_apply, LinearMap.smul_apply]
  have hI : Complex.I * (1 / Complex.I) = 1 := mul_one_div_cancel Complex.I_ne_zero
  cases n with
  | zero =>
      rw [kastrupK1_single_zero, kastrupK2_single_zero, smul_smul, ← add_smul,
        show (1 / 2 : ℂ) + Complex.I * (1 / (2 * Complex.I)) = 1 by
          field_simp [Complex.I_ne_zero]; ring, Nat.cast_zero, zero_add, one_smul]
  | succ k =>
      rw [kastrupK1_single_succ, kastrupK2_single_succ]
      simp only [smul_add, smul_smul, ← mul_assoc, hI, one_mul]; ext m
      simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply,
        show k + 1 + 1 = k + 2 from rfl]
      split_ifs <;> push_cast <;> ring

theorem kastrupMinus_single (n : ℕ) :
    kastrupMinus (Finsupp.single n 1) =
      match n with | 0 => 0 | k + 1 => ((k : ℂ) + 1) • Finsupp.single k 1 := by
  rw [kastrupMinus_def, LinearMap.sub_apply, LinearMap.smul_apply]
  have hI : Complex.I * (1 / Complex.I) = 1 := mul_one_div_cancel Complex.I_ne_zero
  cases n with
  | zero =>
      rw [kastrupK1_single_zero, kastrupK2_single_zero, smul_smul, ← sub_smul,
        show (1 / 2 : ℂ) - Complex.I * (1 / (2 * Complex.I)) = 0 by
          field_simp [Complex.I_ne_zero]; ring, zero_smul]
  | succ k =>
      rw [kastrupK1_single_succ, kastrupK2_single_succ]
      simp only [smul_add, smul_smul, ← mul_assoc, hI, one_mul]; ext m
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      split_ifs <;> ring

@[simp] theorem kastrupMinus_single_zero : kastrupMinus (Finsupp.single 0 1) = 0 := by
  simp [kastrupMinus_single]

@[simp] theorem kastrupMinus_single_succ (k : ℕ) :
    kastrupMinus (Finsupp.single (k + 1) 1) = ((k : ℂ) + 1) • Finsupp.single k 1 := by
  simp [kastrupMinus_single]

private lemma kastrupK1_eq_half_add : kastrupK1 = (1 / 2 : ℂ) • (kastrupPlus + kastrupMinus) := by
  rw [kastrupPlus_def, kastrupMinus_def]; module

private lemma kastrupK2_eq_neg_I_half_sub :
    kastrupK2 = (-(Complex.I / 2)) • (kastrupPlus - kastrupMinus) := by
  rw [kastrupPlus_def, kastrupMinus_def]
  rw [show kastrupK1 + Complex.I • kastrupK2 - (kastrupK1 - Complex.I • kastrupK2) =
      (2 * Complex.I) • kastrupK2 by module, smul_smul,
    show -(Complex.I / 2) * (2 * Complex.I) = 1 by linear_combination -Complex.I_mul_I, one_smul]

@[simp] theorem kastrupK0_apply (f : HardyCore) (m : ℕ) :
    kastrupK0 f m = ((m : ℂ) + 1 / 2) * f m := constr_diag_apply _ f m

@[simp] theorem kastrupPlus_apply (f : HardyCore) (m : ℕ) :
    kastrupPlus f m = if 0 < m then (m : ℂ) * f (m - 1) else 0 := by
  rw [hardy_shiftUp_apply (fun n ↦ (n : ℂ) + 1) kastrupPlus_single f m]; cases m <;> simp

@[simp] theorem kastrupMinus_apply (f : HardyCore) (m : ℕ) :
    kastrupMinus f m = ((m : ℂ) + 1) * f (m + 1) :=
  hardy_shiftDown_apply (fun k ↦ (k : ℂ) + 1) kastrupMinus_single_zero kastrupMinus_single_succ f m

@[simp] theorem kastrupK1_apply (f : HardyCore) (m : ℕ) :
    kastrupK1 f m =
      (if 0 < m then ((m : ℂ) / 2) * f (m - 1) else 0) +
        (((m : ℂ) + 1) / 2) * f (m + 1) := by
  rw [kastrupK1_eq_half_add, LinearMap.smul_apply, LinearMap.add_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finsupp.add_apply, kastrupPlus_apply, kastrupMinus_apply]
  split_ifs <;> ring

@[simp] theorem kastrupK2_apply (f : HardyCore) (m : ℕ) :
    kastrupK2 f m =
      (1 / Complex.I) * ((if 0 < m then ((m : ℂ) / 2) * f (m - 1) else 0) -
        (((m : ℂ) + 1) / 2) * f (m + 1)) := by
  rw [kastrupK2_eq_neg_I_half_sub, LinearMap.smul_apply, LinearMap.sub_apply, Finsupp.coe_smul,
    Pi.smul_apply, smul_eq_mul, Finsupp.sub_apply, kastrupPlus_apply, kastrupMinus_apply,
    show -(Complex.I / 2) = 1 / (2 * Complex.I) by
      rw [eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
      linear_combination -Complex.I_mul_I]
  split_ifs <;> ring

private lemma hardyEval_op_formula (T : HardyCore →ₗ[ℂ] HardyCore) (μ : ℝ) (a b : ℂ)
    (h : ∀ n : ℕ, hardyEval (T (Finsupp.single n 1)) μ =
      (a * (n : ℂ) + b) * Complex.exp (2 * Real.pi * Complex.I * n * μ)) (f : HardyCore) :
    hardyEval (T f) μ =
      a * ((1 / (2 * Real.pi * Complex.I)) * deriv (hardyEval f) μ) + b * hardyEval f μ := by
  induction f using Finsupp.induction with
  | zero =>
      rw [show hardyEval 0 = fun _ : ℝ ↦ (0 : ℂ) from funext hardyEval_zero, deriv_const]; simp
  | single_add n c f' _ _ ih =>
      have hc : Finsupp.single n c = c • Finsupp.single n (1 : ℂ) := by simp
      have hadd : deriv (hardyEval (Finsupp.single n c + f')) μ =
          deriv (hardyEval (Finsupp.single n c)) μ + deriv (hardyEval f') μ := by
        rw [show hardyEval (Finsupp.single n c + f') =
          hardyEval (Finsupp.single n c) + hardyEval f' from funext fun t ↦ hardyEval_add _ _ t]
        exact deriv_add (hasDerivAt_hardyEval _ μ).differentiableAt
          (hasDerivAt_hardyEval _ μ).differentiableAt
      have hsmul : deriv (hardyEval (c • Finsupp.single n (1 : ℂ))) μ =
          c * deriv (hardyEval (Finsupp.single n 1)) μ := by
        rw [show hardyEval (c • Finsupp.single n (1 : ℂ)) =
          fun t ↦ c * hardyEval (Finsupp.single n 1) t from funext fun t ↦ hardyEval_smul _ _ t]
        exact deriv_const_mul c (hasDerivAt_hardyEval _ μ).differentiableAt
      have h1 : (1 / (2 * Real.pi * Complex.I)) * deriv (hardyEval (Finsupp.single n 1)) μ =
          (n : ℂ) * Complex.exp (2 * Real.pi * Complex.I * n * μ) := by
        rw [deriv_hardyEval, Finsupp.support_single n one_ne_zero, Finset.sum_singleton]
        have hne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero
        simp only [Finsupp.single_eq_same, one_mul]; field_simp [hne]
      rw [map_add, hardyEval_add, ih, hadd, hardyEval_add, hc, map_smul, hardyEval_smul, hsmul,
        hardyEval_smul, h n, mul_add (1 / (2 * (Real.pi : ℂ) * Complex.I)),
        show (1 / (2 * (Real.pi : ℂ) * Complex.I)) *
            (c * deriv (hardyEval (Finsupp.single n 1)) μ) =
            c * ((1 / (2 * (Real.pi : ℂ) * Complex.I)) *
              deriv (hardyEval (Finsupp.single n 1)) μ) by ring, h1]
      simp only [hardyEval_single]; ring

/-- Differential operator identity for $K_0$ (Eq. `circ_observ`). -/
theorem hardyEval_kastrupK0 (f : HardyCore) (μ : ℝ) :
    hardyEval (kastrupK0 f) μ =
      (1 / (2 * Real.pi * Complex.I)) * deriv (hardyEval f) μ + (1 / 2 : ℂ) * hardyEval f μ := by
  simpa using hardyEval_op_formula kastrupK0 μ 1 (1 / 2) (fun n ↦ by
    rw [kastrupK0_single, hardyEval_smul, hardyEval_single]; ring) f

/-- Differential operator identity for $K_+$ (line 455). -/
theorem hardyEval_kastrupPlus (f : HardyCore) (μ : ℝ) :
    hardyEval (kastrupPlus f) μ =
      Complex.exp (2 * Real.pi * Complex.I * μ) *
        ((1 / (2 * Real.pi * Complex.I)) * deriv (hardyEval f) μ + hardyEval f μ) := by
  rw [hardyEval_op_formula kastrupPlus μ (Complex.exp (2 * Real.pi * Complex.I * μ))
    (Complex.exp (2 * Real.pi * Complex.I * μ)) (fun n ↦ by
      rw [kastrupPlus_single, hardyEval_smul, hardyEval_single, show
        Complex.exp (2 * Real.pi * Complex.I * ↑(n + 1) * μ) =
          Complex.exp (2 * Real.pi * Complex.I * μ) *
            Complex.exp (2 * Real.pi * Complex.I * n * μ) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring) f]; ring

/-- Differential operator identity for $K_-$ (line 456). -/
theorem hardyEval_kastrupMinus (f : HardyCore) (μ : ℝ) :
    hardyEval (kastrupMinus f) μ =
      Complex.exp (-(2 * Real.pi * Complex.I * μ)) *
        ((1 / (2 * Real.pi * Complex.I)) * deriv (hardyEval f) μ) := by
  simpa using hardyEval_op_formula kastrupMinus μ (Complex.exp (-(2 * Real.pi * Complex.I * μ))) 0
    (fun n ↦ by
      cases n with
      | zero => simp
      | succ k =>
          rw [kastrupMinus_single_succ, hardyEval_smul, hardyEval_single, show
            Complex.exp (2 * Real.pi * Complex.I * k * μ) =
              Complex.exp (-(2 * Real.pi * Complex.I * μ)) *
                Complex.exp (2 * Real.pi * Complex.I * ↑(k + 1) * μ) by
              rw [← Complex.exp_add]; congr 1; push_cast; ring]; push_cast; ring) f

private lemma ofReal_cos_two_pi (μ : ℝ) :
    (Real.cos (2 * Real.pi * μ) : ℂ) =
      (Complex.exp (2 * Real.pi * Complex.I * μ) +
        Complex.exp (-(2 * Real.pi * Complex.I * μ))) / 2 := by
  rw [Complex.ofReal_cos]; have h := Complex.two_cos ((2 * Real.pi * μ : ℝ) : ℂ)
  push_cast at h ⊢
  have h1 : (2 * (Real.pi : ℂ) * (μ : ℂ) * Complex.I) =
      2 * (Real.pi : ℂ) * Complex.I * (μ : ℂ) := by ring
  have h2 : -(2 * (Real.pi : ℂ) * (μ : ℂ)) * Complex.I =
      -(2 * (Real.pi : ℂ) * Complex.I * (μ : ℂ)) := by ring
  rw [h1, h2] at h
  linear_combination h / 2

private lemma ofReal_sin_two_pi (μ : ℝ) :
    (Real.sin (2 * Real.pi * μ) : ℂ) =
      (Complex.exp (2 * Real.pi * Complex.I * μ) -
        Complex.exp (-(2 * Real.pi * Complex.I * μ))) / (2 * Complex.I) := by
  rw [Complex.ofReal_sin]; have h := Complex.two_sin ((2 * Real.pi * μ : ℝ) : ℂ)
  push_cast at h ⊢
  have hsin : Complex.sin (2 * (Real.pi : ℂ) * (μ : ℂ)) =
      (Complex.exp (-(2 * (Real.pi : ℂ) * (μ : ℂ)) * Complex.I) -
        Complex.exp (2 * (Real.pi : ℂ) * (μ : ℂ) * Complex.I)) * Complex.I / 2 := by
    linear_combination h / 2
  rw [hsin]; field_simp [Complex.I_ne_zero]; ring_nf; simp

/-- Differential operator identity for $K_1$ (Eq. `circ_observ`). -/
theorem hardyEval_kastrupK1 (f : HardyCore) (μ : ℝ) :
    hardyEval (kastrupK1 f) μ =
      (Real.cos (2 * Real.pi * μ) : ℂ) * ((1 / (2 * Real.pi * Complex.I)) * deriv (hardyEval f) μ) +
        (1 / 2 : ℂ) * Complex.exp (2 * Real.pi * Complex.I * μ) * hardyEval f μ := by
  rw [kastrupK1_eq_half_add, LinearMap.smul_apply, LinearMap.add_apply, hardyEval_smul,
    hardyEval_add, hardyEval_kastrupPlus, hardyEval_kastrupMinus, ofReal_cos_two_pi]; ring

/-- Differential operator identity for $K_2$ (Eq. `circ_observ`). -/
theorem hardyEval_kastrupK2 (f : HardyCore) (μ : ℝ) :
    hardyEval (kastrupK2 f) μ =
      (Real.sin (2 * Real.pi * μ) : ℂ) * ((1 / (2 * Real.pi * Complex.I)) * deriv (hardyEval f) μ) +
        (1 / (2 * Complex.I)) * Complex.exp (2 * Real.pi * Complex.I * μ) * hardyEval f μ := by
  rw [kastrupK2_eq_neg_I_half_sub, LinearMap.smul_apply, LinearMap.sub_apply, sub_eq_add_neg,
    ← neg_one_smul ℂ (kastrupMinus f), hardyEval_smul, hardyEval_add, hardyEval_smul,
    hardyEval_kastrupPlus, hardyEval_kastrupMinus, ofReal_sin_two_pi,
    show -(Complex.I / 2) = 1 / (2 * Complex.I) by
      rw [eq_div_iff (mul_ne_zero two_ne_zero Complex.I_ne_zero)]
      linear_combination -Complex.I_mul_I]; ring

/-- Formal adjoint relation $K_+^\dagger = K_-$ on `HardyCore` wrt `TauCeti.HardySpace`. -/
theorem inner_hardyCore_kastrupPlus_eq_kastrupMinus (f g : HardyCore) :
    ⟪hardyCoreToSpace (kastrupPlus f), hardyCoreToSpace g⟫_ℂ =
      ⟪hardyCoreToSpace f, hardyCoreToSpace (kastrupMinus g)⟫_ℂ :=
  hardyCore_adjoint_of_single (fun n g ↦ by
    rw [kastrupPlus_single, map_smul, Submodule.coe_inner, Submodule.coe_smul, inner_smul_left,
      ← Submodule.coe_inner, hardyCoreToSpace_single_one, ← HilbertBasis.repr_apply_apply,
      hardyBasis_repr_hardyCoreToSpace, kastrupMinus_apply,
      show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]) f g

/-- Formal symmetry of $K_0$, $K_1$, and $K_2$ on `HardyCore`. -/
theorem inner_hardyCore_kastrupK0 (f g : HardyCore) :
    ⟪hardyCoreToSpace (kastrupK0 f), hardyCoreToSpace g⟫_ℂ =
      ⟪hardyCoreToSpace f, hardyCoreToSpace (kastrupK0 g)⟫_ℂ :=
  hardyCore_adjoint_of_single (fun n g ↦ by
    rw [kastrupK0_single, map_smul, Submodule.coe_inner, Submodule.coe_smul, inner_smul_left,
      ← Submodule.coe_inner, hardyCoreToSpace_single_one, ← HilbertBasis.repr_apply_apply,
      hardyBasis_repr_hardyCoreToSpace, kastrupK0_apply,
      show ((n : ℂ) + 1 / 2) = (((n : ℝ) + 1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      Complex.conj_ofReal]) f g

theorem inner_hardyCore_kastrupK1 (f g : HardyCore) :
    ⟪hardyCoreToSpace (kastrupK1 f), hardyCoreToSpace g⟫_ℂ =
      ⟪hardyCoreToSpace f, hardyCoreToSpace (kastrupK1 g)⟫_ℂ := by
  rw [kastrupK1_eq_half_add]
  exact (su11_symm hardyCoreToSpace inner_hardyCore_kastrupPlus_eq_kastrupMinus).1 f g

theorem inner_hardyCore_kastrupK2 (f g : HardyCore) :
    ⟪hardyCoreToSpace (kastrupK2 f), hardyCoreToSpace g⟫_ℂ =
      ⟪hardyCoreToSpace f, hardyCoreToSpace (kastrupK2 g)⟫_ℂ := by
  rw [kastrupK2_eq_neg_I_half_sub]
  exact (su11_symm hardyCoreToSpace inner_hardyCore_kastrupPlus_eq_kastrupMinus).2 f g

private lemma kastrupK0_kastrupPlus_comm :
    kastrupK0 ∘ₗ kastrupPlus - kastrupPlus ∘ₗ kastrupK0 = kastrupPlus := by
  refine finsupp_lhom_ext fun n ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, kastrupPlus_single, map_smul,
    kastrupK0_single, smul_smul, ← sub_smul]; congr 1; push_cast; ring

private lemma kastrupK0_kastrupMinus_comm :
    kastrupK0 ∘ₗ kastrupMinus - kastrupMinus ∘ₗ kastrupK0 = -kastrupMinus := by
  refine finsupp_lhom_ext fun n ↦ ?_; cases n with
  | zero =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
        kastrupMinus_single_zero, map_zero, kastrupK0_single, map_smul, smul_zero, sub_self,
        neg_zero]
  | succ k =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
        kastrupMinus_single_succ, map_smul, kastrupK0_single, smul_smul, ← sub_smul, ← neg_smul]
      congr 1; push_cast; ring

private lemma kastrupPlus_kastrupMinus_comm :
    kastrupPlus ∘ₗ kastrupMinus - kastrupMinus ∘ₗ kastrupPlus = (-2 : ℂ) • kastrupK0 := by
  refine finsupp_lhom_ext fun n ↦ ?_; cases n with
  | zero =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        kastrupMinus_single_zero, map_zero, kastrupPlus_single, map_smul, kastrupMinus_single_succ,
        kastrupK0_single, smul_smul, Nat.cast_zero, zero_add, mul_one, zero_sub]; norm_num
  | succ k =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        kastrupMinus_single_succ, map_smul, kastrupPlus_single, kastrupK0_single, smul_smul,
        ← sub_smul]; congr 1; push_cast; ring

/-- $\mathfrak{su}(1,1)$ commutation relation $[K_0, K_1] = i K_2$ (Eq. `commutation`). -/
theorem kastrupK0_kastrupK1_comm :
    kastrupK0 ∘ₗ kastrupK1 - kastrupK1 ∘ₗ kastrupK0 = Complex.I • kastrupK2 := by
  rw [kastrupK1_eq_half_add, kastrupK2_eq_neg_I_half_sub]
  exact (su11_comm_relations kastrupK0_kastrupPlus_comm kastrupK0_kastrupMinus_comm
    kastrupPlus_kastrupMinus_comm).1

/-- $\mathfrak{su}(1,1)$ commutation relation $[K_0, K_2] = -i K_1$ (Eq. `commutation`). -/
theorem kastrupK0_kastrupK2_comm :
    kastrupK0 ∘ₗ kastrupK2 - kastrupK2 ∘ₗ kastrupK0 = -Complex.I • kastrupK1 := by
  rw [kastrupK1_eq_half_add, kastrupK2_eq_neg_I_half_sub]
  exact (su11_comm_relations kastrupK0_kastrupPlus_comm kastrupK0_kastrupMinus_comm
    kastrupPlus_kastrupMinus_comm).2.1

/-- $\mathfrak{su}(1,1)$ commutation relation $[K_1, K_2] = -i K_0$ (Eq. `commutation`). -/
theorem kastrupK1_kastrupK2_comm :
    kastrupK1 ∘ₗ kastrupK2 - kastrupK2 ∘ₗ kastrupK1 = -Complex.I • kastrupK0 := by
  rw [kastrupK1_eq_half_add, kastrupK2_eq_neg_I_half_sub]
  exact (su11_comm_relations kastrupK0_kastrupPlus_comm kastrupK0_kastrupMinus_comm
    kastrupPlus_kastrupMinus_comm).2.2

/-- The diagonal operator $(K_0 + 1/2)^{-1/2} = (N + 1)^{-1/2}$ on `HardyCore`. -/
noncomputable def kastrupDiagInvSqrt : HardyCore →ₗ[ℂ] HardyCore :=
  (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ fun n ↦
    ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℂ) • Finsupp.single n (1 : ℂ)

/-- The diagonal operator $(N + 1)^{1/2} = (K_0 + 1/2)^{1/2}$ on `HardyCore`. -/
noncomputable def kastrupDiagSqrt : HardyCore →ₗ[ℂ] HardyCore :=
  (Finsupp.basisSingleOne (ι := ℕ) (R := ℂ)).constr ℂ fun n ↦
    (Real.sqrt ((n : ℝ) + 1) : ℂ) • Finsupp.single n (1 : ℂ)

@[simp] theorem kastrupDiagInvSqrt_single (n : ℕ) :
    kastrupDiagInvSqrt (Finsupp.single n 1) =
      ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℂ) • Finsupp.single n 1 := by
  change kastrupDiagInvSqrt (Finsupp.basisSingleOne n) = _
  rw [kastrupDiagInvSqrt, Module.Basis.constr_basis]

@[simp] theorem kastrupDiagSqrt_single (n : ℕ) :
    kastrupDiagSqrt (Finsupp.single n 1) =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) • Finsupp.single n 1 := by
  change kastrupDiagSqrt (Finsupp.basisSingleOne n) = _
  rw [kastrupDiagSqrt, Module.Basis.constr_basis]

@[simp] theorem kastrupDiagInvSqrt_apply (f : HardyCore) (m : ℕ) :
    kastrupDiagInvSqrt f m = ((Real.sqrt ((m : ℝ) + 1))⁻¹ : ℂ) * f m := constr_diag_apply _ f m

@[simp] theorem kastrupDiagSqrt_apply (f : HardyCore) (m : ℕ) :
    kastrupDiagSqrt f m = (Real.sqrt ((m : ℝ) + 1) : ℂ) * f m := constr_diag_apply _ f m

/-- Reconstructed annihilation operator $\hat{a} = (K_0 + 1/2)^{-1/2} K_-$ (Eq. `creat-annihil`).
-/
noncomputable def hardyAnnihil : HardyCore →ₗ[ℂ] HardyCore := kastrupDiagInvSqrt ∘ₗ kastrupMinus

/-- Reconstructed creation operator $\hat{a}^\dagger = K_+ (K_0 + 1/2)^{-1/2}$
(Eq. `creat-annihil`). -/
noncomputable def hardyCreate : HardyCore →ₗ[ℂ] HardyCore := kastrupPlus ∘ₗ kastrupDiagInvSqrt

theorem hardyAnnihil_single (n : ℕ) :
    hardyAnnihil (Finsupp.single n 1) =
      match n with | 0 => 0 | k + 1 => (Real.sqrt ((k : ℝ) + 1) : ℂ) • Finsupp.single k 1 := by
  cases n with
  | zero => simp [hardyAnnihil]
  | succ k =>
      simp only [hardyAnnihil, LinearMap.comp_apply, kastrupMinus_single_succ, map_smul,
        kastrupDiagInvSqrt_single, smul_smul]
      rw [show ((k : ℂ) + 1) * ((Real.sqrt ((k : ℝ) + 1))⁻¹ : ℂ) =
        (((k : ℝ) + 1 : ℝ) : ℂ) * ((Real.sqrt ((k : ℝ) + 1))⁻¹ : ℂ) by push_cast; rfl,
        mul_inv_sqrt_of_pos _ (by positivity)]

@[simp] theorem hardyAnnihil_single_zero : hardyAnnihil (Finsupp.single 0 1) = 0 := by
  simp [hardyAnnihil_single]

@[simp] theorem hardyAnnihil_single_succ (k : ℕ) :
    hardyAnnihil (Finsupp.single (k + 1) 1) =
      (Real.sqrt ((k : ℝ) + 1) : ℂ) • Finsupp.single k 1 := by simp [hardyAnnihil_single]

@[simp] theorem hardyCreate_single (n : ℕ) :
    hardyCreate (Finsupp.single n 1) =
      (Real.sqrt ((n : ℝ) + 1) : ℂ) • Finsupp.single (n + 1) 1 := by
  simp only [hardyCreate, LinearMap.comp_apply, kastrupDiagInvSqrt_single, map_smul,
    kastrupPlus_single, smul_smul]
  rw [mul_comm, show ((n : ℂ) + 1) * ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℂ) =
    (((n : ℝ) + 1 : ℝ) : ℂ) * ((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℂ) by push_cast; rfl,
    mul_inv_sqrt_of_pos _ (by positivity)]

@[simp] theorem hardyAnnihil_apply (f : HardyCore) (m : ℕ) :
    hardyAnnihil f m = (Real.sqrt ((m : ℝ) + 1) : ℂ) * f (m + 1) :=
  hardy_shiftDown_apply (fun k ↦ (Real.sqrt ((k : ℝ) + 1) : ℂ)) hardyAnnihil_single_zero
    hardyAnnihil_single_succ f m

@[simp] theorem hardyCreate_apply (f : HardyCore) (m : ℕ) :
    hardyCreate f m = if 0 < m then (Real.sqrt (m : ℝ) : ℂ) * f (m - 1) else 0 := by
  rw [hardy_shiftUp_apply (fun n ↦ (Real.sqrt ((n : ℝ) + 1) : ℂ)) hardyCreate_single f m]
  cases m <;> simp

/-- Bosonic canonical commutation relation $[\hat{a}, \hat{a}^\dagger] = I$ on `HardyCore`. -/
theorem hardyAnnihil_hardyCreate_comm :
    hardyAnnihil ∘ₗ hardyCreate - hardyCreate ∘ₗ hardyAnnihil = LinearMap.id := by
  refine finsupp_lhom_ext fun n ↦ ?_; cases n with
  | zero => simp
  | succ k =>
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, hardyCreate_single,
        map_smul, hardyAnnihil_single_succ, smul_smul, mul_sqrt_succ_self (k + 1),
        mul_sqrt_succ_self k, ← sub_smul]; push_cast; simp

/-- Inverse Holstein-Primakoff identity $K_- = (N + 1)^{1/2} \hat{a}$ on `HardyCore`. -/
theorem kastrupMinus_eq_diagSqrt_comp_hardyAnnihil :
    kastrupMinus = kastrupDiagSqrt ∘ₗ hardyAnnihil := by
  refine finsupp_lhom_ext fun n ↦ ?_; cases n with
  | zero => simp
  | succ k =>
      simp only [LinearMap.comp_apply, kastrupMinus_single_succ, hardyAnnihil_single_succ,
        map_smul, kastrupDiagSqrt_single, smul_smul, mul_sqrt_succ_self]

/-- Inverse Holstein-Primakoff identity $K_+ = \hat{a}^\dagger (N + 1)^{1/2}$ on `HardyCore`. -/
theorem kastrupPlus_eq_hardyCreate_comp_diagSqrt :
    kastrupPlus = hardyCreate ∘ₗ kastrupDiagSqrt := by
  refine finsupp_lhom_ext fun n ↦ ?_
  simp only [LinearMap.comp_apply, kastrupPlus_single, kastrupDiagSqrt_single, map_smul,
    hardyCreate_single, smul_smul, mul_sqrt_succ_self]

end KastrupHardyOperators

/-! ### 3. Mode-Wise Kastrup Operators on `ArithmeticCore` (`on_sum_Z`) -/

section ArithmeticKastrupOperators

private lemma pnat_mul_right_cancel' {a b c : ℕ+} (h : a * c = b * c) : a = b :=
  PNat.coe_injective (Nat.eq_of_mul_eq_mul_right c.pos (congrArg PNat.val h))

private lemma primeMult_divPrime' {n : ℕ+} {p : Nat.Primes} (h : (p : ℕ) ∣ (n : ℕ)) :
    primeMult p (divPrime n p h) + 1 = primeMult p n := by
  have hmul := congrArg (primeMult p) (divPrime_mul h)
  rw [primeMult_mul, primeMult_prime_self] at hmul; exact hmul

private lemma core_adjoint_of_single {A B : ArithmeticCore →ₗ[ℂ] ArithmeticCore}
    (h : ∀ n g, ⟪coreToHilbert (A (Finsupp.single n 1)), coreToHilbert g⟫_ℂ = B g n)
    (f g : ArithmeticCore) :
    ⟪coreToHilbert (A f), coreToHilbert g⟫_ℂ = ⟪coreToHilbert f, coreToHilbert (B g)⟫_ℂ := by
  induction f using Finsupp.induction with
  | zero => simp
  | single_add m a f' _ _ ih =>
      have ha : Finsupp.single m a = a • Finsupp.single m (1 : ℂ) := by simp
      rw [map_add, map_add, inner_add_left, map_add, inner_add_left, ih]; congr 1
      rw [ha, map_smul, map_smul, inner_smul_left, map_smul, inner_smul_left, h m g,
        coreToHilbert_single_one, inner_delta_left, coreToHilbert_apply]

/-- Mode-wise Kastrup Cartan operator $K_{0,p} \delta_n = (a_p(n) + 1/2) \delta_n$. -/
noncomputable def kastrupZeroCore (p : Nat.Primes) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)).constr ℂ fun n ↦
    ((primeMult p n : ℂ) + 1 / 2) • Finsupp.single n (1 : ℂ)

/-- Mode-wise Kastrup raising operator $K_{+,p} \delta_n = (a_p(n) + 1) \delta_{np}$. -/
noncomputable def kastrupPlusCore (p : Nat.Primes) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)).constr ℂ fun n ↦
    ((primeMult p n : ℂ) + 1) • Finsupp.single (n * (p : ℕ+)) (1 : ℂ)

/-- Mode-wise Kastrup lowering operator $K_{-,p} \delta_n = a_p(n) \delta_{n/p}$ (zero if
$p \nmid n$). -/
noncomputable def kastrupMinusCore (p : Nat.Primes) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)).constr ℂ fun n ↦
    if h : (p : ℕ) ∣ (n : ℕ) then
      (primeMult p n : ℂ) • Finsupp.single (divPrime n p h) (1 : ℂ)
    else 0

/-- Mode-wise Kastrup observable $K_{1,p} = \frac{1}{2}(K_{+,p} + K_{-,p})$. -/
noncomputable def kastrupOneCore (p : Nat.Primes) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  (1 / 2 : ℂ) • (kastrupPlusCore p + kastrupMinusCore p)

/-- Mode-wise Kastrup observable $K_{2,p} = -\frac{i}{2}(K_{+,p} - K_{-,p})$. -/
noncomputable def kastrupTwoCore (p : Nat.Primes) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  (-(Complex.I / 2)) • (kastrupPlusCore p - kastrupMinusCore p)

theorem kastrupOneCore_def (p : Nat.Primes) :
    kastrupOneCore p = (1 / 2 : ℂ) • (kastrupPlusCore p + kastrupMinusCore p) := by rfl

theorem kastrupTwoCore_def (p : Nat.Primes) :
    kastrupTwoCore p = (-(Complex.I / 2)) • (kastrupPlusCore p - kastrupMinusCore p) := by rfl

@[simp] theorem kastrupZeroCore_single (p : Nat.Primes) (n : ℕ+) :
    kastrupZeroCore p (Finsupp.single n 1) =
      ((primeMult p n : ℂ) + 1 / 2) • Finsupp.single n 1 := by
  change kastrupZeroCore p (Finsupp.basisSingleOne n) = _
  rw [kastrupZeroCore, Module.Basis.constr_basis]

@[simp] theorem kastrupPlusCore_single (p : Nat.Primes) (n : ℕ+) :
    kastrupPlusCore p (Finsupp.single n 1) =
      ((primeMult p n : ℂ) + 1) • Finsupp.single (n * (p : ℕ+)) 1 := by
  change kastrupPlusCore p (Finsupp.basisSingleOne n) = _
  rw [kastrupPlusCore, Module.Basis.constr_basis]

@[simp] theorem kastrupMinusCore_single_of_dvd (p : Nat.Primes) {n : ℕ+} (h : (p : ℕ) ∣ (n : ℕ)) :
    kastrupMinusCore p (Finsupp.single n 1) =
      (primeMult p n : ℂ) • Finsupp.single (divPrime n p h) 1 := by
  change kastrupMinusCore p (Finsupp.basisSingleOne n) = _
  rw [kastrupMinusCore, Module.Basis.constr_basis]; split_ifs; rfl

@[simp] theorem kastrupMinusCore_single_of_not_dvd (p : Nat.Primes) {n : ℕ+}
    (h : ¬ (p : ℕ) ∣ (n : ℕ)) : kastrupMinusCore p (Finsupp.single n 1) = 0 := by
  change kastrupMinusCore p (Finsupp.basisSingleOne n) = _
  rw [kastrupMinusCore, Module.Basis.constr_basis]; split_ifs; rfl

@[simp] theorem kastrupMinusCore_single_mul (p : Nat.Primes) (m : ℕ+) :
    kastrupMinusCore p (Finsupp.single (m * (p : ℕ+)) 1) =
      ((primeMult p m : ℂ) + 1) • Finsupp.single m 1 := by
  have h : (p : ℕ) ∣ ((m * (p : ℕ+) : ℕ+) : ℕ) := by
    rw [PNat.mul_coe, Nat.Primes.coe_pnat_nat]; exact dvd_mul_left _ _
  rw [kastrupMinusCore_single_of_dvd p h, primeMult_mul, primeMult_prime_self,
    pnat_mul_right_cancel' (divPrime_mul h)]; push_cast; rfl

theorem kastrupPlusCore_eq_kastrupOneCore_add_I_smul (p : Nat.Primes) :
    kastrupPlusCore p = kastrupOneCore p + Complex.I • kastrupTwoCore p := by
  rw [kastrupOneCore_def, kastrupTwoCore_def, smul_smul,
    show Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) by
      linear_combination -(1 / 2 : ℂ) * Complex.I_mul_I]; module

theorem kastrupMinusCore_eq_kastrupOneCore_sub_I_smul (p : Nat.Primes) :
    kastrupMinusCore p = kastrupOneCore p - Complex.I • kastrupTwoCore p := by
  rw [kastrupOneCore_def, kastrupTwoCore_def, smul_smul,
    show Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) by
      linear_combination -(1 / 2 : ℂ) * Complex.I_mul_I]; module

/-- Function action of $K_{0,p}$ on `ArithmeticCore` (Eq. `on_sum_Z`). -/
@[simp] theorem kastrupZeroCore_apply (p : Nat.Primes) (f : ArithmeticCore) (m : ℕ+) :
    kastrupZeroCore p f m = ((primeMult p m : ℂ) + 1 / 2) * f m := constr_diag_apply _ f m

/-- Exact function action of $K_{+,p}$ on `ArithmeticCore`: $K_{+,p}[f](m) = a_p(m) f(m/p)$
(zero when $p \nmid m$), correcting the swapped prefactor in Eq. (`on_sum_Z`, line 485). -/
@[simp] theorem kastrupPlusCore_apply (p : Nat.Primes) (f : ArithmeticCore) (m : ℕ+) :
    kastrupPlusCore p f m =
      if h : (p : ℕ) ∣ (m : ℕ) then (primeMult p m : ℂ) * f (divPrime m p h) else 0 := by
  classical
  induction f using Finsupp.induction with
  | zero => simp
  | single_add n c f' _ _ ih =>
      have hc : Finsupp.single n c = c • Finsupp.single n (1 : ℂ) := by simp
      rw [map_add, Finsupp.add_apply, ih, hc, map_smul, kastrupPlusCore_single]
      simp only [Finsupp.coe_smul, Finsupp.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      by_cases hm : (p : ℕ) ∣ (m : ℕ)
      · simp only [hm, ↓reduceDIte]
        by_cases hn : n = divPrime m p hm
        · subst hn
          have heq : divPrime m p hm * (p : ℕ+) = m := divPrime_mul hm
          have hpm : (primeMult p (divPrime m p hm) : ℂ) + 1 = primeMult p m := by
            exact_mod_cast primeMult_divPrime' hm
          rw [ite_eq_left heq, ite_eq_left rfl]
          linear_combination c * hpm
        · have hne : n * (p : ℕ+) ≠ m := fun h ↦
            hn (pnat_mul_right_cancel' (h.trans (divPrime_mul hm).symm))
          rw [ite_eq_right hne, ite_eq_right hn]
          ring
      · simp only [hm, ↓reduceDIte]
        have hne : n * (p : ℕ+) ≠ m := fun h ↦ hm (by
          rw [← h, PNat.mul_coe, Nat.Primes.coe_pnat_nat]; exact dvd_mul_left _ _)
        rw [ite_eq_right hne]
        ring

/-- Exact function action of $K_{-,p}$ on `ArithmeticCore`:
$K_{-,p}[f](m) = (a_p(m) + 1) f(mp)$, correcting the swapped prefactor in Eq. (`on_sum_Z`,
line 486). -/
@[simp] theorem kastrupMinusCore_apply (p : Nat.Primes) (f : ArithmeticCore) (m : ℕ+) :
    kastrupMinusCore p f m = ((primeMult p m : ℂ) + 1) * f (m * (p : ℕ+)) := by
  classical
  induction f using Finsupp.induction with
  | zero => simp
  | single_add n c f' _ _ ih =>
      have hc : Finsupp.single n c = c • Finsupp.single n (1 : ℂ) := by simp
      rw [map_add, Finsupp.add_apply, ih, hc, map_smul]
      simp only [Finsupp.coe_smul, Finsupp.add_apply, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply]
      by_cases hn : (p : ℕ) ∣ (n : ℕ)
      · rw [kastrupMinusCore_single_of_dvd p hn]
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.single_apply]
        by_cases hm : n = m * (p : ℕ+)
        · subst hm; have hdiv : divPrime (m * (p : ℕ+)) p hn = m :=
            pnat_mul_right_cancel' (divPrime_mul hn)
          rw [ite_eq_left hdiv, ite_eq_left rfl, primeMult_mul, primeMult_prime_self]
          push_cast; ring
        · have hne : m ≠ divPrime n p hn := fun h ↦ hm (by rw [h, divPrime_mul hn])
          rw [ite_eq_right hne.symm, ite_eq_right hm]
          ring
      · rw [kastrupMinusCore_single_of_not_dvd p hn]
        have hne : m * (p : ℕ+) ≠ n := fun h ↦ hn (by
          rw [← h, PNat.mul_coe, Nat.Primes.coe_pnat_nat]; exact dvd_mul_left _ _)
        rw [ite_eq_right hne.symm]
        simp only [Finsupp.coe_zero, Pi.zero_apply, mul_zero, zero_add]

/-- Counterexample showing the printed Eq. (`on_sum_Z`, line 485) prefactor $a_p(p)+1 = 2$ differs
from $K_{+,p}[\delta_1](p) = 1$. -/
theorem kastrupPlusCore_single_one_apply_prime (p : Nat.Primes) :
    kastrupPlusCore p (Finsupp.single 1 1) (p : ℕ+) = 1 ∧
      (1 : ℂ) ≠ ((primeMult p (p : ℕ+) : ℂ) + 1) * (Finsupp.single (1 : ℕ+) 1) 1 :=
  ⟨by simp [kastrupPlusCore_single], by simp⟩

/-- Counterexample showing the printed Eq. (`on_sum_Z`, line 486) prefactor $a_p(1) = 0$ differs
from $K_{-,p}[\delta_p](1) = 1$. -/
theorem kastrupMinusCore_single_prime_apply_one (p : Nat.Primes) :
    kastrupMinusCore p (Finsupp.single (p : ℕ+) 1) 1 = 1 ∧
      (1 : ℂ) ≠ (primeMult p 1 : ℂ) * (Finsupp.single (p : ℕ+) 1) (1 * (p : ℕ+)) := by
  refine ⟨?_, by simp⟩; rw [← one_mul (p : ℕ+), kastrupMinusCore_single_mul]; simp

/-- Formal adjoint relation $K_{+,p}^\dagger = K_{-,p}$ on `ArithmeticCore`. -/
theorem inner_coreToHilbert_kastrupPlusCore_eq_kastrupMinusCore
    (p : Nat.Primes) (f g : ArithmeticCore) :
    ⟪coreToHilbert (kastrupPlusCore p f), coreToHilbert g⟫_ℂ =
      ⟪coreToHilbert f, coreToHilbert (kastrupMinusCore p g)⟫_ℂ :=
  core_adjoint_of_single (fun n g ↦ by
    rw [kastrupPlusCore_single, map_smul, coreToHilbert_single_one, inner_smul_left,
      inner_delta_left, coreToHilbert_apply, kastrupMinusCore_apply,
      show ((primeMult p n : ℂ) + 1) = (((primeMult p n : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
      Complex.conj_ofReal]) f g

/-- Formal symmetry of $K_{0,p}$, $K_{1,p}$, and $K_{2,p}$ on `ArithmeticCore`. -/
theorem inner_coreToHilbert_kastrupZeroCore (p : Nat.Primes) (f g : ArithmeticCore) :
    ⟪coreToHilbert (kastrupZeroCore p f), coreToHilbert g⟫_ℂ =
      ⟪coreToHilbert f, coreToHilbert (kastrupZeroCore p g)⟫_ℂ :=
  core_adjoint_of_single (fun n g ↦ by
    rw [kastrupZeroCore_single, map_smul, coreToHilbert_single_one, inner_smul_left,
      inner_delta_left, coreToHilbert_apply, kastrupZeroCore_apply,
      show ((primeMult p n : ℂ) + 1 / 2) = (((primeMult p n : ℝ) + 1 / 2 : ℝ) : ℂ) by
        push_cast; rfl, Complex.conj_ofReal]) f g

theorem inner_coreToHilbert_kastrupOneCore (p : Nat.Primes) (f g : ArithmeticCore) :
    ⟪coreToHilbert (kastrupOneCore p f), coreToHilbert g⟫_ℂ =
      ⟪coreToHilbert f, coreToHilbert (kastrupOneCore p g)⟫_ℂ := by
  rw [kastrupOneCore_def]
  exact (su11_symm coreToHilbert (inner_coreToHilbert_kastrupPlusCore_eq_kastrupMinusCore p)).1 f g

theorem inner_coreToHilbert_kastrupTwoCore (p : Nat.Primes) (f g : ArithmeticCore) :
    ⟪coreToHilbert (kastrupTwoCore p f), coreToHilbert g⟫_ℂ =
      ⟪coreToHilbert f, coreToHilbert (kastrupTwoCore p g)⟫_ℂ := by
  rw [kastrupTwoCore_def]
  exact (su11_symm coreToHilbert (inner_coreToHilbert_kastrupPlusCore_eq_kastrupMinusCore p)).2 f g

private lemma kastrupZeroCore_kastrupPlusCore_comm (p : Nat.Primes) :
    kastrupZeroCore p ∘ₗ kastrupPlusCore p - kastrupPlusCore p ∘ₗ kastrupZeroCore p =
      kastrupPlusCore p := by
  refine finsupp_lhom_ext fun n ↦ ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, kastrupPlusCore_single, map_smul,
    kastrupZeroCore_single, smul_smul, primeMult_mul, primeMult_prime_self, ← sub_smul]
  congr 1; push_cast; ring

private lemma kastrupZeroCore_kastrupMinusCore_comm (p : Nat.Primes) :
    kastrupZeroCore p ∘ₗ kastrupMinusCore p - kastrupMinusCore p ∘ₗ kastrupZeroCore p =
      -kastrupMinusCore p := by
  refine finsupp_lhom_ext fun n ↦ ?_; by_cases h : (p : ℕ) ∣ (n : ℕ)
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      kastrupMinusCore_single_of_dvd p h, map_smul, kastrupZeroCore_single, smul_smul,
      ← sub_smul, ← neg_smul]; congr 1
    have hpm : (primeMult p (divPrime n p h) : ℂ) + 1 = primeMult p n := by
      exact_mod_cast primeMult_divPrime' h
    linear_combination (primeMult p n : ℂ) * hpm
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.neg_apply,
      kastrupMinusCore_single_of_not_dvd p h, map_zero, kastrupZeroCore_single, map_smul,
      smul_zero, sub_self, neg_zero]

private lemma kastrupPlusCore_kastrupMinusCore_comm (p : Nat.Primes) :
    kastrupPlusCore p ∘ₗ kastrupMinusCore p - kastrupMinusCore p ∘ₗ kastrupPlusCore p =
      (-2 : ℂ) • kastrupZeroCore p := by
  refine finsupp_lhom_ext fun n ↦ ?_; by_cases h : (p : ℕ) ∣ (n : ℕ)
  · simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      kastrupMinusCore_single_of_dvd p h, map_smul, kastrupPlusCore_single, divPrime_mul h,
      kastrupMinusCore_single_mul, kastrupZeroCore_single, smul_smul, ← sub_smul]; congr 1
    have hpm : (primeMult p (divPrime n p h) : ℂ) + 1 = primeMult p n := by
      exact_mod_cast primeMult_divPrime' h
    linear_combination (primeMult p n : ℂ) * hpm
  · simp [kastrupMinusCore_single_of_not_dvd p h, primeMult_eq_zero_of_not_dvd h]

/-- Mode-wise $\mathfrak{su}(1,1)$ commutator $[K_{0,p}, K_{1,p}] = i K_{2,p}$. -/
theorem kastrupZeroCore_kastrupOneCore_comm (p : Nat.Primes) :
    kastrupZeroCore p ∘ₗ kastrupOneCore p - kastrupOneCore p ∘ₗ kastrupZeroCore p =
      Complex.I • kastrupTwoCore p := by
  rw [kastrupOneCore_def, kastrupTwoCore_def]
  exact (su11_comm_relations (kastrupZeroCore_kastrupPlusCore_comm p)
    (kastrupZeroCore_kastrupMinusCore_comm p) (kastrupPlusCore_kastrupMinusCore_comm p)).1

/-- Mode-wise $\mathfrak{su}(1,1)$ commutator $[K_{0,p}, K_{2,p}] = -i K_{1,p}$. -/
theorem kastrupZeroCore_kastrupTwoCore_comm (p : Nat.Primes) :
    kastrupZeroCore p ∘ₗ kastrupTwoCore p - kastrupTwoCore p ∘ₗ kastrupZeroCore p =
      -Complex.I • kastrupOneCore p := by
  rw [kastrupOneCore_def, kastrupTwoCore_def]
  exact (su11_comm_relations (kastrupZeroCore_kastrupPlusCore_comm p)
    (kastrupZeroCore_kastrupMinusCore_comm p) (kastrupPlusCore_kastrupMinusCore_comm p)).2.1

/-- Mode-wise $\mathfrak{su}(1,1)$ commutator $[K_{1,p}, K_{2,p}] = -i K_{0,p}$. -/
theorem kastrupOneCore_kastrupTwoCore_comm (p : Nat.Primes) :
    kastrupOneCore p ∘ₗ kastrupTwoCore p - kastrupTwoCore p ∘ₗ kastrupOneCore p =
      -Complex.I • kastrupZeroCore p := by
  rw [kastrupOneCore_def, kastrupTwoCore_def]
  exact (su11_comm_relations (kastrupZeroCore_kastrupPlusCore_comm p)
    (kastrupZeroCore_kastrupMinusCore_comm p) (kastrupPlusCore_kastrupMinusCore_comm p)).2.2

/-- Mode-wise diagonal operator $(K_{0,p} + 1/2)^{-1/2} = (\hat{N}_p + 1)^{-1/2}$. -/
noncomputable def kastrupDiagInvSqrtCore (p : Nat.Primes) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)).constr ℂ fun n ↦
    ((Real.sqrt ((primeMult p n : ℝ) + 1))⁻¹ : ℂ) • Finsupp.single n (1 : ℂ)

/-- Mode-wise diagonal operator $(\hat{N}_p + 1)^{1/2} = (K_{0,p} + 1/2)^{1/2}$. -/
noncomputable def kastrupDiagSqrtCore (p : Nat.Primes) : ArithmeticCore →ₗ[ℂ] ArithmeticCore :=
  (Finsupp.basisSingleOne (ι := ℕ+) (R := ℂ)).constr ℂ fun n ↦
    (Real.sqrt ((primeMult p n : ℝ) + 1) : ℂ) • Finsupp.single n (1 : ℂ)

@[simp] theorem kastrupDiagInvSqrtCore_single (p : Nat.Primes) (n : ℕ+) :
    kastrupDiagInvSqrtCore p (Finsupp.single n 1) =
      ((Real.sqrt ((primeMult p n : ℝ) + 1))⁻¹ : ℂ) • Finsupp.single n 1 := by
  change kastrupDiagInvSqrtCore p (Finsupp.basisSingleOne n) = _
  rw [kastrupDiagInvSqrtCore, Module.Basis.constr_basis]

@[simp] theorem kastrupDiagSqrtCore_single (p : Nat.Primes) (n : ℕ+) :
    kastrupDiagSqrtCore p (Finsupp.single n 1) =
      (Real.sqrt ((primeMult p n : ℝ) + 1) : ℂ) • Finsupp.single n 1 := by
  change kastrupDiagSqrtCore p (Finsupp.basisSingleOne n) = _
  rw [kastrupDiagSqrtCore, Module.Basis.constr_basis]

@[simp] theorem kastrupDiagInvSqrtCore_apply (p : Nat.Primes) (f : ArithmeticCore) (m : ℕ+) :
    kastrupDiagInvSqrtCore p f m = ((Real.sqrt ((primeMult p m : ℝ) + 1))⁻¹ : ℂ) * f m :=
  constr_diag_apply _ f m

@[simp] theorem kastrupDiagSqrtCore_apply (p : Nat.Primes) (f : ArithmeticCore) (m : ℕ+) :
    kastrupDiagSqrtCore p f m = (Real.sqrt ((primeMult p m : ℝ) + 1) : ℂ) * f m :=
  constr_diag_apply _ f m

/-- Reconstruction of `annihilCore p`: $\hat{a}_p = (K_{0,p} + 1/2)^{-1/2} K_{-,p}$. -/
theorem annihilCore_eq_kastrup (p : Nat.Primes) :
    annihilCore p = kastrupDiagInvSqrtCore p ∘ₗ kastrupMinusCore p := by
  refine finsupp_lhom_ext fun n ↦ ?_; by_cases h : (p : ℕ) ∣ (n : ℕ)
  · simp only [LinearMap.comp_apply, annihilCore_single_of_dvd p h,
      kastrupMinusCore_single_of_dvd p h, map_smul, kastrupDiagInvSqrtCore_single, smul_smul]
    congr 1
    rw [show (primeMult p (divPrime n p h) : ℝ) + 1 = primeMult p n from
      mod_cast primeMult_divPrime' h]
    exact (mul_inv_sqrt_of_pos (primeMult p n : ℝ) (by exact_mod_cast primeMult_pos_of_dvd h)).symm
  · simp [h]

/-- Reconstruction of `createCore p`: $\hat{a}_p^\dagger = K_{+,p} (K_{0,p} + 1/2)^{-1/2}$. -/
theorem createCore_eq_kastrup (p : Nat.Primes) :
    createCore p = kastrupPlusCore p ∘ₗ kastrupDiagInvSqrtCore p := by
  refine finsupp_lhom_ext fun n ↦ ?_
  simp only [LinearMap.comp_apply, createCore_single, kastrupDiagInvSqrtCore_single, map_smul,
    kastrupPlusCore_single, smul_smul]; congr 1
  rw [mul_comm, show ((primeMult p n : ℂ) + 1) *
    ((Real.sqrt ((primeMult p n : ℝ) + 1))⁻¹ : ℂ) =
    (((primeMult p n : ℝ) + 1 : ℝ) : ℂ) * ((Real.sqrt ((primeMult p n : ℝ) + 1))⁻¹ : ℂ) by
      push_cast; rfl]
  exact (mul_inv_sqrt_of_pos _ (by positivity)).symm

/-- Inverse Holstein-Primakoff identity $K_{-,p} = (\hat{N}_p + 1)^{1/2} \hat{a}_p$. -/
theorem kastrupMinusCore_eq_numberSqrt_comp_annihil (p : Nat.Primes) :
    kastrupMinusCore p = kastrupDiagSqrtCore p ∘ₗ annihilCore p := by
  refine finsupp_lhom_ext fun n ↦ ?_; by_cases h : (p : ℕ) ∣ (n : ℕ)
  · simp only [LinearMap.comp_apply, kastrupMinusCore_single_of_dvd p h,
      annihilCore_single_of_dvd p h, map_smul, kastrupDiagSqrtCore_single, smul_smul]
    congr 1
    rw [show (primeMult p (divPrime n p h) : ℝ) + 1 = primeMult p n from
      mod_cast primeMult_divPrime' h, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
    push_cast; rfl
  · simp [h]

/-- Inverse Holstein-Primakoff identity $K_{+,p} = \hat{a}_p^\dagger (\hat{N}_p + 1)^{1/2}$. -/
theorem kastrupPlusCore_eq_create_comp_numberSqrt (p : Nat.Primes) :
    kastrupPlusCore p = createCore p ∘ₗ kastrupDiagSqrtCore p := by
  refine finsupp_lhom_ext fun n ↦ ?_
  simp only [LinearMap.comp_apply, kastrupPlusCore_single, kastrupDiagSqrtCore_single, map_smul,
    createCore_single, smul_smul]
  congr 1; rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]; push_cast; rfl

end ArithmeticKastrupOperators

end Papers.arxiv_2106_09324
