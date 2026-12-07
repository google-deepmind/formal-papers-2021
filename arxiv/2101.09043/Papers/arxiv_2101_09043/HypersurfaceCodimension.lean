module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuping Zhang, Haimei Huo, "Homotopy Methods
   for Eigenvector-Dependent Nonlinear Eigenvalue Problems", arXiv:2101.09043v1,
   https://arxiv.org/abs/2101.09043. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Disc
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.Topology.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Convex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Real Codimension-1 Geometry and Algebra of Polynomial Hypersurfaces

This auxiliary module establishes topological, Hausdorff-dimension, and Krull-dimension
codimension-1 properties for real vanishing loci `{x : σ → ℝ | MvPolynomial.eval x P = 0}` of
nonzero multivariate polynomials `P : MvPolynomial σ ℝ`, supporting Lemma 3.4 and Lemma 3.16
of Xuping Zhang and Haimei Huo, *Homotopy Methods for Eigenvector-Dependent Nonlinear Eigenvalue
Problems* (`arXiv:2101.09043v1`).

## Main declarations

* `Papers.«arxiv-2101.09043».isClosed_mvPolynomial_zeroLocus`,
  `Papers.«arxiv-2101.09043».dimH_mvPolynomial_zeroLocus_le`,
  `Papers.«arxiv-2101.09043».dense_compl_mvPolynomial_zeroLocus`,
  `Papers.«arxiv-2101.09043».interior_mvPolynomial_zeroLocus`,
  `Papers.«arxiv-2101.09043».isNowhereDense_mvPolynomial_zeroLocus`: geometric codimension-1
  bounds showing the real zero locus of a nonzero `P : MvPolynomial σ ℝ` is closed, nowhere
  dense, has dense complement, and has Hausdorff dimension at most `Fintype.card σ - 1`.
* `Papers.«arxiv-2101.09043».ringKrullDim_quotient_mvPolynomial_add_one_le`,
  `Papers.«arxiv-2101.09043».ringKrullDim_quotient_mvPolynomial_add_one_eq`: algebraic Krull
  codimension `1` for `MvPolynomial σ ℝ ⧸ Ideal.span {P}`.
* `Papers.«arxiv-2101.09043».ringHom_map_discr_of_monic`,
  `Papers.«arxiv-2101.09043».discr_charpoly_smul`: functoriality and homogeneity of matrix
  characteristic-polynomial discriminants.
-/

public section

open Matrix Polynomial MeasureTheory
open scoped BigOperators ENNReal

namespace Papers.arxiv_2101_09043

private lemma continuous_mvPolynomial_eval {ι : Type*} (P : MvPolynomial ι ℝ) :
    Continuous (fun x : ι → ℝ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [continuous_const]
  | add P Q hP hQ =>
    simp only [map_add]
    exact hP.add hQ
  | mul_X P i hP =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hP.mul (continuous_apply i)

/-- The real vanishing locus of any multivariate polynomial is closed. -/
theorem isClosed_mvPolynomial_zeroLocus {σ : Type*} (P : MvPolynomial σ ℝ) :
    IsClosed {x : σ → ℝ | MvPolynomial.eval x P = 0} :=
  isClosed_singleton.preimage (continuous_mvPolynomial_eval P)

private lemma contDiff_and_fderiv_single_mvPolynomial_eval {N : ℕ} (i : Fin N)
    (P : MvPolynomial (Fin N) ℝ) :
    ContDiff ℝ 1 (fun x : Fin N → ℝ ↦ MvPolynomial.eval x P) ∧
      ∀ a : Fin N → ℝ, fderiv ℝ (fun x ↦ MvPolynomial.eval x P) a (Pi.single i 1) =
        MvPolynomial.eval a (MvPolynomial.pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨by simpa using contDiff_const, fun a ↦ ?_⟩
    simp
  | add P Q hP hQ =>
    refine ⟨by simpa only [map_add] using hP.1.add hQ.1, fun a ↦ ?_⟩
    have h1 := hP.1.differentiable one_ne_zero a
    have h2 := hQ.1.differentiable one_ne_zero a
    simp only [map_add]
    rw [show (fun x : Fin N → ℝ ↦ MvPolynomial.eval x P + MvPolynomial.eval x Q) =
        (fun x ↦ MvPolynomial.eval x P) + (fun x ↦ MvPolynomial.eval x Q) from rfl,
      fderiv_add h1 h2, add_apply, hP.2 a, hQ.2 a]
  | mul_X P j hP =>
    let πj : (Fin N → ℝ) →L[ℝ] ℝ :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j
    refine ⟨by
      simpa only [map_mul, MvPolynomial.eval_X] using hP.1.mul (by convert πj.contDiff; rfl),
      fun a ↦ ?_⟩
    have hmul := fderiv_mul (hP.1.differentiable one_ne_zero a) (πj.differentiableAt)
    simp only [map_mul, MvPolynomial.eval_X]
    rw [show (fun x : Fin N → ℝ ↦ MvPolynomial.eval x P * x j) =
        (fun x ↦ MvPolynomial.eval x P) * πj from rfl,
      hmul, add_apply, smul_apply, smul_apply, πj.hasFDerivAt.fderiv, smul_eq_mul, smul_eq_mul,
      hP.2 a, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.eval_X]
    by_cases hji : j = i
    · subst hji; simp [πj]; ring
    · simp [πj, hji]; ring

private lemma totalDegree_pderiv_lt {N : ℕ} (i : Fin N) (P : MvPolynomial (Fin N) ℝ)
    (hQ : MvPolynomial.pderiv i P ≠ 0) :
    (MvPolynomial.pderiv i P).totalDegree < P.totalDegree := by
  have hne := MvPolynomial.support_nonempty.mpr hQ
  have hle : ∀ s ∈ (MvPolynomial.pderiv i P).support,
      s.sum (fun _ e ↦ e) + 1 ≤ P.totalDegree := by
    intro s hs
    have hcoeff : P.coeff (s + Finsupp.single i 1) * ((s i : ℝ) + 1) ≠ 0 := by
      simpa [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] using hs
    have hs' := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)
    have hdeg := MvPolynomial.le_totalDegree hs'
    have hsum : (s + Finsupp.single i 1).sum (fun _ e ↦ e) = s.sum (fun _ e ↦ e) + 1 := by
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    linarith
  obtain ⟨s₀, hs₀⟩ := hne
  have hpos : 1 ≤ P.totalDegree := le_trans (Nat.le_add_left 1 _) (hle s₀ hs₀)
  have hsup : (MvPolynomial.pderiv i P).totalDegree ≤ P.totalDegree - 1 :=
    Finset.sup_le fun s hs ↦ Nat.le_sub_one_of_lt (hle s hs)
  omega

private lemma exists_pderiv_ne_zero_of_totalDegree_pos {N : ℕ} (P : MvPolynomial (Fin N) ℝ)
    (hdeg : 0 < P.totalDegree) : ∃ i : Fin N, MvPolynomial.pderiv i P ≠ 0 := by
  have hm : ∃ m ∈ P.support, m ≠ 0 := by
    by_contra h; push Not at h
    have h0 : P.totalDegree = 0 :=
      le_antisymm (Finset.sup_le fun m hm ↦ by simp [h m hm]) (Nat.zero_le _)
    omega
  obtain ⟨m, hm_supp, hm_ne⟩ := hm
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm_ne
  have hi0 : m i ≠ 0 := by simpa using hi
  refine ⟨i, fun hq ↦ ?_⟩
  have hc := congrArg (fun Q : MvPolynomial (Fin N) ℝ ↦ Q.coeff (m - Finsupp.single i 1)) hq
  rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
  have hadd : m - Finsupp.single i 1 + Finsupp.single i 1 = m := by
    ext j; rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    split_ifs with hji
    · subst hji; omega
    · simp
  have hval : ((m - Finsupp.single i 1 : Fin N →₀ ℕ) i : ℝ) + 1 = m i := by
    have hnat : (m - Finsupp.single i 1 : Fin N →₀ ℕ) i + 1 = m i := by
      simp only [Finsupp.tsub_apply, Finsupp.single_apply, ↓reduceIte]; omega
    exact_mod_cast hnat
  rw [hadd, hval] at hc
  exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm_supp) (Nat.cast_ne_zero.mpr hi0) hc

private lemma dimH_hyperplane_coord_zero {N : ℕ} (i : Fin N) :
    dimH {y : Fin N → ℝ | y i = 0} ≤ ((N - 1 : ℕ) : ℝ≥0∞) := by
  let p : (Fin N → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have hset : (LinearMap.ker p : Set (Fin N → ℝ)) = {y : Fin N → ℝ | y i = 0} := rfl
  rw [← hset, Real.Convex.dimH_eq_finrank_vectorSpan (LinearMap.ker p).convex
    ⟨0, (LinearMap.ker p).zero_mem⟩]
  have hvle : vectorSpan ℝ (LinearMap.ker p : Set (Fin N → ℝ)) ≤ LinearMap.ker p := by
    rw [vectorSpan_def]
    refine Submodule.span_le.mpr fun v hv ↦ ?_
    rcases Set.mem_vsub.mp hv with ⟨x, hx, y, hy, rfl⟩
    exact (LinearMap.ker p).sub_mem hx hy
  have hfin1 := Submodule.finrank_mono hvle
  have hfin2 := LinearMap.finrank_range_add_finrank_ker p
  have hrange : LinearMap.range p = ⊤ :=
    LinearMap.range_eq_top.mpr fun r ↦ ⟨fun _ ↦ r, rfl⟩
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_pi, Fintype.card_fin] at hfin2
  have hN : 0 < N := Fin.pos i
  exact Nat.cast_le.mpr (by omega)

private lemma dimH_mvPolynomial_zeroLocus_fin_le (N : ℕ) :
    ∀ (d : ℕ) (P : MvPolynomial (Fin N) ℝ), P.totalDegree ≤ d → P ≠ 0 →
      dimH {x : Fin N → ℝ | MvPolynomial.eval x P = 0} ≤ ((N - 1 : ℕ) : ℝ≥0∞) := by
  rcases Nat.eq_zero_or_pos N with rfl | hNpos
  · intro d P _ hP
    have hP0 : P.coeff 0 ≠ 0 := fun hc ↦ hP (by ext m; rw [Subsingleton.elim m 0, hc]; simp)
    have hempty : {x : Fin 0 → ℝ | MvPolynomial.eval x P = 0} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hP_eq : P = MvPolynomial.C (P.coeff 0) := by
        ext m; rw [Subsingleton.elim m 0]; simp
      rw [hP_eq, MvPolynomial.eval_C]; exact hP0
    simp [hempty]
  · intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro P hP_deg hP_ne
      rcases Nat.eq_zero_or_pos P.totalDegree with hdeg0 | hdegpos
      · have hempty : {x : Fin N → ℝ | MvPolynomial.eval x P = 0} = ∅ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          have hP_eq := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hdeg0
          rw [hP_eq, MvPolynomial.eval_C]
          exact fun hc ↦ hP_ne (by rw [hP_eq, hc, map_zero])
        simp [hempty]
      · obtain ⟨i, hQ_ne⟩ := exists_pderiv_ne_zero_of_totalDegree_pos P hdegpos
        let Q := MvPolynomial.pderiv i P
        have hQ_deg := totalDegree_pderiv_lt i P hQ_ne
        have hdimQ := ih Q.totalDegree (lt_of_lt_of_le hQ_deg hP_deg) Q le_rfl hQ_ne
        let S₀ : Set (Fin N → ℝ) :=
          {x | MvPolynomial.eval x P = 0 ∧ MvPolynomial.eval x Q = 0}
        let S₁ : Set (Fin N → ℝ) :=
          {x | MvPolynomial.eval x P = 0 ∧ MvPolynomial.eval x Q ≠ 0}
        have hsplit : {x : Fin N → ℝ | MvPolynomial.eval x P = 0} = S₀ ∪ S₁ := by
          ext x; simp only [Set.mem_ofPred_eq, Set.mem_union, S₀, S₁]; tauto
        rw [hsplit, dimH_union]
        refine max_le (le_trans (dimH_mono fun x hx ↦ hx.2) hdimQ) ?_
        rw [← bsupr_limsup_dimH S₁]
        refine iSup₂_le fun a ha ↦ ?_
        obtain ⟨hcd, hpd⟩ := contDiff_and_fderiv_single_mvPolynomial_eval i P
        let πj : ∀ j : Fin N, (Fin N → ℝ) →L[ℝ] ℝ := fun j ↦
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) j
        let f' : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := ContinuousLinearMap.pi fun j ↦
          if j = i then fderiv ℝ (fun x ↦ MvPolynomial.eval x P) a else πj j
        have hinj : Function.Injective f'.toLinearMap := by
          rw [injective_iff_map_eq_zero]; intro v hv
          have hv_ne : ∀ j, j ≠ i → v j = 0 := fun j hji ↦ by
            simpa [f', hji, πj] using congrFun hv j
          have hv_eq : v = v i • Pi.single i (1 : ℝ) := by
            ext j; by_cases hji : j = i
            · subst hji; simp
            · simp [hv_ne j hji, hji]
          have hvi : v i = 0 := by
            have h0 : f' v i = 0 := congrFun hv i
            rw [ContinuousLinearMap.pi_apply] at h0
            split_ifs at h0 with h_eq
            · rw [hv_eq, map_smul, smul_eq_mul, hpd a] at h0
              exact (mul_eq_zero.mp h0).resolve_right ha.2
            · exact absurd rfl h_eq
          rw [hv_eq, hvi, zero_smul]
        let L : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) :=
          (f'.toLinearMap.linearEquivOfInjective hinj rfl).toContinuousLinearEquiv
        let Φ : (Fin N → ℝ) → (Fin N → ℝ) := fun x j ↦
          if j = i then MvPolynomial.eval x P else x j
        have hΦ_cd : ContDiff ℝ 1 Φ := contDiff_pi.mpr fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa [Φ] using hcd
          · simpa [Φ, hji] using (by convert (πj j).contDiff; rfl)
        have hΦ_fd : HasFDerivAt Φ (L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) a := by
          have heq : (L : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) = f' := by ext v; rfl
          rw [heq, hasFDerivAt_pi]; intro j
          by_cases hji : j = i
          · subst hji; simpa [Φ, f'] using (hcd.differentiable one_ne_zero a).hasFDerivAt
          · simpa [Φ, f', hji] using (by convert (πj j).hasFDerivAt; rfl)
        have hstrict := hΦ_cd.contDiffAt.hasStrictFDerivAt hΦ_fd one_ne_zero
        obtain ⟨s_a, ha_sa, hs_open, happrox⟩ := hstrict.approximates_deriv_on_open_nhds
        have hc : Subsingleton (Fin N → ℝ) ∨
            ‖(L.symm : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))‖₊⁻¹ / 2 <
              ‖(L.symm : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ))‖₊⁻¹ :=
          L.subsingleton_or_nnNorm_symm_pos.imp id fun hL ↦ NNReal.half_lt_self (inv_pos.2 hL).ne'
        have hanti := happrox.antilipschitzWith hc
        let t : Set (Fin N → ℝ) := S₁ ∩ s_a
        have ht_nhds : t ∈ nhdsWithin a S₁ :=
          inter_mem_nhdsWithin S₁ (hs_open.mem_nhds ha_sa)
        let u : Set s_a := Subtype.val ⁻¹' t
        have hdim_t : dimH t ≤ ((N - 1 : ℕ) : ℝ≥0∞) := by
          have himg_t : (Subtype.val : s_a → Fin N → ℝ) '' u = t := by
            ext x; simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, exists_and_right,
              exists_eq_right, u, t]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2, h⟩⟩
          have hdim_tu : dimH t = dimH u := by
            rw [← himg_t]; exact isometry_subtype_coe.dimH_image u
          have himg_sub : s_a.domRestrict Φ '' u ⊆ {y : Fin N → ℝ | y i = 0} := by
            rintro y ⟨x, hx, rfl⟩
            change Φ x.1 i = 0
            simp [Φ, hx.1.1]
          exact hdim_tu ▸ le_trans (hanti.le_dimH_image u)
            (le_trans (dimH_mono himg_sub) (dimH_hyperplane_coord_zero i))
        exact Filter.limsup_le_of_le (by isBoundedDefault)
          (Filter.eventually_smallSets.mpr ⟨t, ht_nhds, fun w hw ↦
            le_trans (dimH_mono hw) hdim_t⟩)

/-- The real vanishing locus of a nonzero polynomial in `MvPolynomial σ ℝ` has Hausdorff
dimension at most `Fintype.card σ - 1`. -/
theorem dimH_mvPolynomial_zeroLocus_le {σ : Type*} [Fintype σ]
    (P : MvPolynomial σ ℝ) (hP : P ≠ 0) :
    dimH {x : σ → ℝ | MvPolynomial.eval x P = 0} ≤
      ((Fintype.card σ - 1 : ℕ) : ℝ≥0∞) := by
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let iso : (σ → ℝ) ≃ᵢ (Fin (Fintype.card σ) → ℝ) :=
    { toEquiv := Equiv.piCongrLeft' (fun _ ↦ ℝ) e
      isometry_toFun := by
        intro x y
        rw [edist_pi_def, edist_pi_def]
        refine le_antisymm (Finset.sup_le fun j _ ↦ ?_) (Finset.sup_le fun i _ ↦ ?_)
        · exact Finset.le_sup (f := fun i ↦ edist (x i) (y i)) (Finset.mem_univ (e.symm j))
        · have hle := Finset.le_sup (f := fun j ↦
              edist (Equiv.piCongrLeft' (fun _ ↦ ℝ) e x j)
                (Equiv.piCongrLeft' (fun _ ↦ ℝ) e y j))
            (Finset.mem_univ (e i))
          simpa [Equiv.piCongrLeft'_apply] using hle }
  let P' : MvPolynomial (Fin (Fintype.card σ)) ℝ := MvPolynomial.rename e P
  have hP' : P' ≠ 0 := fun h0 ↦ hP (MvPolynomial.rename_injective e e.injective
    (by simpa [P'] using h0))
  have himg : iso '' {x : σ → ℝ | MvPolynomial.eval x P = 0} =
      {y : Fin (Fintype.card σ) → ℝ | MvPolynomial.eval y P' = 0} := by
    ext y
    refine ⟨?_, fun hy ↦ ⟨iso.symm y, ?_, iso.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      change MvPolynomial.eval (fun j ↦ x (e.symm j)) (MvPolynomial.rename e P) = 0
      rw [MvPolynomial.eval_rename]
      simpa [Function.comp_def] using hx
    · rw [Set.mem_ofPred_eq] at hy ⊢
      have hxy : iso.symm y = y ∘ e := by
        ext i; change (Equiv.piCongrLeft' (fun _ ↦ ℝ) e).symm y i = y (e i); simp
      rw [hxy, ← MvPolynomial.eval_rename]
      exact hy
  rw [← iso.dimH_image, himg]
  exact dimH_mvPolynomial_zeroLocus_fin_le (Fintype.card σ) P'.totalDegree P' le_rfl hP'

/-- The complement of the real vanishing locus of a nonzero polynomial is dense. -/
theorem dense_compl_mvPolynomial_zeroLocus {σ : Type*} [Finite σ]
    (P : MvPolynomial σ ℝ) (hP : P ≠ 0) :
    Dense {x : σ → ℝ | MvPolynomial.eval x P = 0}ᶜ := by
  have := Fintype.ofFinite σ
  rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | hpos
  · have : IsEmpty σ := Fintype.card_eq_zero_iff.mp h0
    have hempty : {x : σ → ℝ | MvPolynomial.eval x P = 0} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      have hP_eq : P = MvPolynomial.C (P.coeff 0) := by
        ext m; rw [Subsingleton.elim m 0]; simp
      have hP0 : P.coeff 0 ≠ 0 := fun hc ↦ hP (by rw [hP_eq, hc, map_zero])
      rw [hP_eq, MvPolynomial.eval_C]; exact hP0
    rw [hempty, Set.compl_empty]
    exact dense_univ
  · refine dense_compl_of_dimH_lt_finrank ?_
    rw [Module.finrank_pi]
    have hlt : ((Fintype.card σ - 1 : ℕ) : ℝ≥0∞) < (Fintype.card σ : ℝ≥0∞) :=
      Nat.cast_lt.mpr (by omega)
    exact lt_of_le_of_lt (dimH_mvPolynomial_zeroLocus_le P hP) hlt

/-- The real vanishing locus of a nonzero polynomial has empty interior. -/
theorem interior_mvPolynomial_zeroLocus {σ : Type*} [Finite σ]
    (P : MvPolynomial σ ℝ) (hP : P ≠ 0) :
    interior {x : σ → ℝ | MvPolynomial.eval x P = 0} = ∅ :=
  interior_eq_empty_iff_dense_compl.mpr (dense_compl_mvPolynomial_zeroLocus P hP)

/-- The real vanishing locus of a nonzero polynomial is nowhere dense. -/
theorem isNowhereDense_mvPolynomial_zeroLocus {σ : Type*} [Finite σ]
    (P : MvPolynomial σ ℝ) (hP : P ≠ 0) :
    IsNowhereDense {x : σ → ℝ | MvPolynomial.eval x P = 0} := by
  rw [IsNowhereDense, (isClosed_mvPolynomial_zeroLocus P).closure_eq]
  exact interior_mvPolynomial_zeroLocus P hP

/-- Quotienting `MvPolynomial σ ℝ` by a nonzero principal ideal decreases Krull dimension by at
least `1`. -/
theorem ringKrullDim_quotient_mvPolynomial_add_one_le {σ : Type*}
    (P : MvPolynomial σ ℝ) (hP : P ≠ 0) :
    ringKrullDim (MvPolynomial σ ℝ ⧸ Ideal.span {P}) + 1 ≤
      ringKrullDim (MvPolynomial σ ℝ) :=
  ringKrullDim_quotient_succ_le_of_nonZeroDivisor (mem_nonZeroDivisors_iff_ne_zero.mpr hP)

/-- When `P : MvPolynomial σ ℝ` (`Finite σ`) is nonzero and non-unit, the hypersurface quotient
`MvPolynomial σ ℝ ⧸ Ideal.span {P}` has Krull codimension exactly `1`. -/
theorem ringKrullDim_quotient_mvPolynomial_add_one_eq {σ : Type*} [Finite σ]
    (P : MvPolynomial σ ℝ) (hP : P ≠ 0) (hnu : ¬ IsUnit P) :
    ringKrullDim (MvPolynomial σ ℝ ⧸ Ideal.span {P}) + 1 =
      ringKrullDim (MvPolynomial σ ℝ) := by
  have hne_top : Ideal.span {P} ≠ ⊤ := fun htop ↦
    hnu ((Ideal.span_singleton_eq_top).mp htop)
  obtain ⟨p, hp⟩ := Ideal.nonempty_minimalPrimes hne_top
  have : p.IsPrime := hp.isPrime
  have hPp : P ∈ p := hp.le (Ideal.subset_span (Set.mem_singleton P))
  have hp_ne_bot : p ≠ ⊥ := fun hbot ↦ hP (by rwa [hbot] at hPp)
  have h1_le : 1 ≤ p.height := by
    have hlt : (⊥ : Ideal (MvPolynomial σ ℝ)) < p := bot_lt_iff_ne_bot.mpr hp_ne_bot
    simpa using Ideal.height_add_one_le_of_lt_of_isPrime hlt
  have h_le1 : p.height ≤ 1 :=
    Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes (Ideal.span {P}) p hp
  have hp_ht : p.height = 1 := le_antisymm h_le1 h1_le
  have hdim_eq := Ideal.height_add_ringKrullDim_quotient_of_finiteType ℝ p
  rw [hp_ht] at hdim_eq
  have hle_q : ringKrullDim (MvPolynomial σ ℝ ⧸ p) ≤
      ringKrullDim (MvPolynomial σ ℝ ⧸ Ideal.span {P}) :=
    ringKrullDim_le_of_surjective _ (Ideal.Quotient.factor_surjective hp.le)
  have hlower : ringKrullDim (MvPolynomial σ ℝ) ≤
      ringKrullDim (MvPolynomial σ ℝ ⧸ Ideal.span {P}) + 1 := by
    calc ringKrullDim (MvPolynomial σ ℝ)
        = (1 : WithBot ℕ∞) + ringKrullDim (MvPolynomial σ ℝ ⧸ p) := by
          simpa using hdim_eq.symm
      _ ≤ (1 : WithBot ℕ∞) + ringKrullDim (MvPolynomial σ ℝ ⧸ Ideal.span {P}) :=
          add_le_add_right hle_q 1
      _ = ringKrullDim (MvPolynomial σ ℝ ⧸ Ideal.span {P}) + 1 := add_comm _ _
  exact le_antisymm (ringKrullDim_quotient_mvPolynomial_add_one_le P hP) hlower

/-- Mapping a monic polynomial via a ring homomorphism commutes with the discriminant. -/
theorem ringHom_map_discr_of_monic {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) {f : R[X]} (hf : f.Monic) :
    φ f.discr = (f.map φ).discr := by
  nontriviality S
  have hmf : (f.map φ).Monic := hf.map φ
  have hdeg : (f.map φ).natDegree = f.natDegree := hf.natDegree_map φ
  rcases Nat.eq_zero_or_pos f.natDegree with hdeg0 | hdegpos
  · have hf1 : f = 1 := Polynomial.eq_one_of_monic_natDegree_zero hf hdeg0
    subst hf1
    rw [← Polynomial.C_1, Polynomial.discr_C, map_one, Polynomial.map_C, map_one,
      Polynomial.discr_C]
  · have hdeg_pos : 0 < f.degree := Polynomial.natDegree_pos_iff_degree_pos.mp hdegpos
    have hdeg_pos' : 0 < (f.map φ).degree := by
      rw [Polynomial.natDegree_pos_iff_degree_pos.symm, hdeg]
      exact hdegpos
    have h1 := congrArg φ (Polynomial.resultant_deriv hdeg_pos)
    have h2 := Polynomial.resultant_deriv hdeg_pos'
    rw [hf.leadingCoeff, mul_one, map_mul, map_pow, map_neg, map_one,
      ← Polynomial.resultant_map_map] at h1
    rw [hmf.leadingCoeff, mul_one, Polynomial.derivative_map, hdeg] at h2
    have hsign_eq : (-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2) * φ f.discr =
        (-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2) * (f.map φ).discr := by
      rw [← h1, ← h2]
    have hsq : ((-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2)) *
        ((-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    calc φ f.discr = 1 * φ f.discr := (one_mul _).symm
      _ = ((-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2)) *
          (((-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2)) * φ f.discr) := by
            rw [← mul_assoc, hsq]
      _ = ((-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2)) *
          (((-1 : S) ^ (f.natDegree * (f.natDegree - 1) / 2)) * (f.map φ).discr) := by
            rw [hsign_eq]
      _ = (f.map φ).discr := by rw [← mul_assoc, hsq, one_mul]

private lemma charpoly_smul_eq_scaleRoots {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {t : ℝ} (ht : t ≠ 0) :
    (t • B).charpoly = B.charpoly.scaleRoots t := by
  refine Polynomial.funext fun x ↦ ?_
  have hx : x = t * (t⁻¹ * x) := by field_simp [ht]
  rw [hx, Polynomial.scaleRoots_eval_mul, Matrix.eval_charpoly, Matrix.eval_charpoly]
  have hmat : Matrix.scalar ι (t * (t⁻¹ * x)) - t • B =
      t • (Matrix.scalar ι (t⁻¹ * x) - B) := by
    ext p q
    simp only [Matrix.sub_apply, Matrix.scalar_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      smul_eq_mul]
    split_ifs <;> ring
  rw [hmat, Matrix.det_smul, Matrix.charpoly_natDegree_eq_dim]

private lemma derivative_scaleRoots_monic (p : ℝ[X]) (hp : p.Monic) (hdeg : 1 ≤ p.natDegree)
    (t : ℝ) : (p.scaleRoots t).derivative = p.derivative.scaleRoots t := by
  have hddeg : p.derivative.natDegree = p.natDegree - 1 := by
    have hlt := Polynomial.natDegree_derivative_lt (Nat.ne_of_gt hdeg)
    have hcoeff : p.derivative.coeff (p.natDegree - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hdeg]
      have hlead : p.coeff p.natDegree ≠ 0 := by
        rw [← Polynomial.leadingCoeff, hp.leadingCoeff]; exact one_ne_zero
      exact mul_ne_zero hlead (Nat.cast_add_one_ne_zero (p.natDegree - 1))
    exact le_antisymm (Nat.le_sub_one_of_lt hlt) (Polynomial.le_natDegree_of_ne_zero hcoeff)
  ext k
  rw [Polynomial.coeff_derivative, Polynomial.coeff_scaleRoots, Polynomial.coeff_scaleRoots,
    Polynomial.coeff_derivative, hddeg]
  have hexp : p.natDegree - (k + 1) = p.natDegree - 1 - k := by omega
  rw [hexp]; ring

/-- Homogeneity of the characteristic-polynomial discriminant under nonzero scalar
multiplication. -/
theorem discr_charpoly_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hN : 1 ≤ Fintype.card ι) (B : Matrix ι ι ℝ) {t : ℝ} (ht : t ≠ 0) :
    (t • B).charpoly.discr =
      t ^ (Fintype.card ι * (Fintype.card ι - 1)) * B.charpoly.discr := by
  have hp : B.charpoly.Monic := B.charpoly_monic
  have hdeg : B.charpoly.natDegree = Fintype.card ι := B.charpoly_natDegree_eq_dim
  have hdeg_pos : 0 < B.charpoly.degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (hdeg ▸ hN)
  have htp : (t • B).charpoly.Monic := (t • B).charpoly_monic
  have htdeg : (t • B).charpoly.natDegree = Fintype.card ι := (t • B).charpoly_natDegree_eq_dim
  have htdeg_pos : 0 < (t • B).charpoly.degree :=
    Polynomial.natDegree_pos_iff_degree_pos.mp (htdeg ▸ hN)
  have h1 := Polynomial.resultant_deriv htdeg_pos
  have h2 := Polynomial.resultant_deriv hdeg_pos
  rw [htp.leadingCoeff, mul_one, htdeg] at h1
  rw [hp.leadingCoeff, mul_one, hdeg] at h2
  have hddeg : B.charpoly.derivative.natDegree = Fintype.card ι - 1 := by
    have hlt : B.charpoly.derivative.natDegree < Fintype.card ι :=
      hdeg ▸ Polynomial.natDegree_derivative_lt (hdeg ▸ Nat.ne_of_gt hN)
    have hc : B.charpoly.derivative.coeff (Fintype.card ι - 1) ≠ 0 := by
      rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hN, ← hdeg]
      have hlead : B.charpoly.coeff B.charpoly.natDegree ≠ 0 := by
        rw [← Polynomial.leadingCoeff, hp.leadingCoeff]; exact one_ne_zero
      exact mul_ne_zero hlead (Nat.cast_add_one_ne_zero (B.charpoly.natDegree - 1))
    exact le_antisymm (Nat.le_sub_one_of_lt hlt) (Polynomial.le_natDegree_of_ne_zero hc)
  have hres : (t • B).charpoly.resultant (t • B).charpoly.derivative (Fintype.card ι)
      (Fintype.card ι - 1) =
      t ^ (Fintype.card ι * (Fintype.card ι - 1)) *
        B.charpoly.resultant B.charpoly.derivative (Fintype.card ι) (Fintype.card ι - 1) := by
    rw [charpoly_smul_eq_scaleRoots B ht, derivative_scaleRoots_monic B.charpoly hp (hdeg ▸ hN) t]
    convert Polynomial.resultant_scaleRoots B.charpoly B.charpoly.derivative t using 1 <;>
      simp [Polynomial.natDegree_scaleRoots, hdeg, hddeg]
  rw [h1, h2] at hres
  have hsq : ((-1 : ℝ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2)) *
      ((-1 : ℝ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  calc (t • B).charpoly.discr
      = ((-1 : ℝ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2)) *
          (((-1 : ℝ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2)) *
            (t • B).charpoly.discr) := by
          rw [← mul_assoc, hsq, one_mul]
    _ = ((-1 : ℝ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2)) *
          (t ^ (Fintype.card ι * (Fintype.card ι - 1)) *
            ((-1 : ℝ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2)) * B.charpoly.discr) := by
          rw [hres]; ring
    _ = t ^ (Fintype.card ι * (Fintype.card ι - 1)) * B.charpoly.discr := by
          rw [show (-1 : ℝ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) *
              (t ^ (Fintype.card ι * (Fintype.card ι - 1)) *
                (-1 : ℝ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2) * B.charpoly.discr) =
              t ^ (Fintype.card ι * (Fintype.card ι - 1)) *
                ((((-1 : ℝ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2)) *
                  ((-1 : ℝ) ^ (Fintype.card ι * (Fintype.card ι - 1) / 2))) *
                  B.charpoly.discr) by ring, hsq, one_mul]

end Papers.arxiv_2101_09043
