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

public import PaperLib.Analysis.Toeplitz.TridiagonalOperator
public import PaperLib.NumericalAnalysis.FiniteDifference.CenteredStencil
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.NumberTheory.PrimeCounting
public import Papers.arxiv_2106_09324.BoseHubbardMatrix
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Taylor.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Finite Truncation, Single-Particle Submatrix, Partition Function, and Discrete Laplacian

This module formalizes the finite-dimensional subspace $F_N$, the truncated Bose-Hubbard and
number matrices, the single-particle restriction $F_N \cap \mathbb{H}_{\mathrm{SP}}^{\odot 1}$,
the exact traces, the grand canonical partition function $Z$, its $C^\infty$ smoothness, and the
5-point discrete Laplacian filter convergence from Subsections 2.1, 2.3, and Section 3 of A. P.
Sowa and J. Fransson, *Solving the Bose-Hubbard model in new ways* (`arXiv:2106.09324v3`), under
standard Lean axioms.

## Source correspondence

Corresponds to Subsection 2.1 (line 152), Subsection 2.3 (`subspace_F_N`, lines 193–201),
Section 3 preamble (`Section_numerical`, lines 244–251), Subsection 3.1 (lines 254–266), and
Subsection 3.2 (`Z_grand_canonical`, lines 269–297) of `Bose-Hubbard_NT_Quanta_onecolumn.tex`
(`arXiv:2106.09324v3`).

## Formalization Notes

At line 246, the paper prints $\{\delta_p : p < N\}$ for the basis of
$F_N \cap \mathbb{H}_{\mathrm{SP}}^{\odot 1}$ while stating its dimension is $\pi(N)$ (the
number of primes $\le N$). Whenever $N$ is prime, there are $\pi(N) - 1$ primes $< N$
(`primes_lt_card_lt_finrank_truncOneParticleCore`; at $N = 2$, $0 < 1$). At line 250, the printed
spectral interval $[-\mu - 2t, -\mu + 2t]$ is empty when $t < 0$; the true interval is
$[-\mu - 2|t|, -\mu + 2|t|]$.
-/

public section

namespace Papers.arxiv_2106_09324

open scoped BigOperators InnerProductSpace ENNReal Asymptotics Topology ContDiff

/-! ### Finite-Dimensional Subspace $F_N$ -/

private noncomputable def finsetCoreBasis (S : Finset ℕ+) (M : Submodule ℂ ArithmeticCore)
    (hM : ∀ f, f ∈ M ↔ ∀ n : ℕ+, n ∉ S → f n = 0) : Module.Basis S ℂ M := by
  classical
  let v : S → M := fun x ↦ ⟨Finsupp.single x.1 1, (hM _).mpr fun n hn ↦ by
    have hne : n ≠ x.1 := fun h ↦ hn (h ▸ x.2)
    simp [hne.symm]⟩
  refine Module.Basis.mk (v := v) ?_ ?_
  · rw [Fintype.linearIndependent_iff]; intro g hg x
    have hv := congr_arg (fun w : M ↦ (w : ArithmeticCore) x.1) hg
    simp only [Submodule.coe_sum, Submodule.coe_smul, ZeroMemClass.coe_zero, Finsupp.coe_zero,
      Pi.zero_apply, Finset.sum_apply', Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, v,
      Finsupp.single_apply, mul_ite, mul_one, mul_zero] at hv
    rw [Finset.sum_eq_single x (fun y _ hy ↦ by simp [Subtype.coe_ne_coe.mpr hy])
      (fun h ↦ absurd (Finset.mem_univ _) h)] at hv
    simpa using hv
  · intro f _
    have hsum : f = ∑ x : S, (f : ArithmeticCore) x.1 • v x := by
      apply Subtype.ext; ext n
      simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply', Finsupp.coe_smul,
        Pi.smul_apply, smul_eq_mul, v, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
      by_cases hn : n ∈ S
      · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun y _ hy ↦ by
            simp [show y.1 ≠ n from fun h ↦ hy (Subtype.ext h)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      · rw [(hM f.1).mp f.2 n hn, Finset.sum_eq_zero]
        intro y _; simp [show y.1 ≠ n from fun h ↦ hn (h ▸ y.2)]
    rw [hsum]
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

private noncomputable def finsetHilbertONB (S : Finset ℕ+) (M : Submodule ℂ ArithmeticHilbert)
    (hM : ∀ f, f ∈ M ↔ ∀ n : ℕ+, n ∉ S → f n = 0) : OrthonormalBasis S ℂ M := by
  let v : S → M := fun x ↦ ⟨delta x.1, (hM _).mpr fun n hn ↦ by
    rw [delta_apply]; have hne : n ≠ x.1 := fun h ↦ hn (h ▸ x.2); simp [hne]⟩
  refine OrthonormalBasis.mk (v := v) ?_ ?_
  · rw [orthonormal_iff_ite]; intro x y
    change ⟪delta x.1, delta y.1⟫_ℂ = if x = y then 1 else 0
    rw [inner_delta_left, delta_apply, eq_comm]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Subtype.coe_ne_coe.mpr hxy]
  · intro f _
    have hsum : f = ∑ x : S, (f : ArithmeticHilbert) x.1 • v x := by
      apply Subtype.ext; ext n
      simp only [Submodule.coe_sum, Submodule.coe_smul, lp.coeFn_sum, Finset.sum_apply,
        lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, v, delta_apply, mul_ite, mul_one, mul_zero]
      by_cases hn : n ∈ S
      · rw [Finset.sum_eq_single ⟨n, hn⟩ (fun y _ hy ↦ by
            simp [show n ≠ y.1 from fun h ↦ hy (Subtype.ext h.symm)])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      · rw [(hM f.1).mp f.2 n hn, Finset.sum_eq_zero]
        intro y _; simp [show n ≠ y.1 from fun h ↦ hn (h ▸ y.2)]
    rw [hsum]
    exact Submodule.sum_mem _ fun x _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

private def pnatFinset (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) : Finset ℕ+ :=
  s.attach.image fun n ↦ Nat.toPNat n.1 (hs n.1 n.2)

private lemma mem_pnatFinset_iff {s : Finset ℕ} {hs : ∀ n ∈ s, 0 < n} (n : ℕ+) :
    n ∈ pnatFinset s hs ↔ (n : ℕ) ∈ s := by
  rw [pnatFinset, Finset.mem_image]; constructor
  · rintro ⟨⟨m, hm⟩, _, rfl⟩; exact hm
  · intro hn; exact ⟨⟨n, hn⟩, Finset.mem_attach _ _, PNat.coe_injective rfl⟩

private lemma pnatFinset_card (s : Finset ℕ) (hs : ∀ n ∈ s, 0 < n) :
    (pnatFinset s hs).card = s.card := by
  have hinj : Function.Injective fun n : s ↦ Nat.toPNat n.1 (hs n.1 n.2) :=
    fun _ _ h ↦ Subtype.ext (congr_arg PNat.val h)
  rw [pnatFinset, Finset.card_image_of_injective _ hinj, Finset.card_attach]

private def iccPNat (N : ℕ) : Finset ℕ+ :=
  pnatFinset (Finset.Icc 1 N) fun _ h ↦ (Finset.mem_Icc.mp h).1

private lemma mem_iccPNat_iff (N : ℕ) (n : ℕ+) : n ∈ iccPNat N ↔ (n : ℕ) ≤ N := by
  rw [iccPNat, mem_pnatFinset_iff, Finset.mem_Icc, and_iff_right (Nat.succ_le_of_lt n.pos)]

private lemma iccPNat_card (N : ℕ) : (iccPNat N).card = N := by
  rw [iccPNat, pnatFinset_card, Nat.card_Icc, Nat.add_sub_cancel]

/-- The finite-dimensional subspace $F_N = \mathrm{span}\{\delta_n : n \le N\}$ inside
`ArithmeticCore`. -/
noncomputable def truncCore (N : ℕ) : Submodule ℂ ArithmeticCore where
  carrier := {f : ArithmeticCore | ∀ n : ℕ+, N < (n : ℕ) → f n = 0}
  add_mem' ha hb n hn := by simp [ha n hn, hb n hn]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hx n hn := by simp [hx n hn]

@[simp]
theorem mem_truncCore_iff (N : ℕ) (f : ArithmeticCore) :
    f ∈ truncCore N ↔ ∀ n : ℕ+, N < (n : ℕ) → f n = 0 := by rfl

private lemma single_mem_truncCore {N : ℕ} {n : ℕ+} (hn : (n : ℕ) ≤ N) :
    Finsupp.single n (1 : ℂ) ∈ truncCore N := by
  rw [mem_truncCore_iff]; intro m hm
  have hne : m ≠ n := fun h ↦ by subst h; omega
  simp [hne.symm]

/-- Span characterization of `truncCore N` matching Equation (`subspace_F_N`). -/
theorem truncCore_eq_span (N : ℕ) :
    truncCore N =
      Submodule.span ℂ
        ((fun n : ℕ+ ↦ Finsupp.single n (1 : ℂ)) '' {n : ℕ+ | (n : ℕ) ≤ N}) := by
  apply le_antisymm
  · intro f hf
    have hsum : ∑ x ∈ iccPNat N, f x • Finsupp.single x (1 : ℂ) = f := by
      ext n
      simp only [Finset.sum_apply', Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul,
        Finsupp.single_apply, mul_ite, mul_one, mul_zero]
      by_cases hn : n ∈ iccPNat N
      · rw [Finset.sum_eq_single n (fun y _ hy ↦ by rw [ite_eq_right hy]) (fun h ↦ absurd hn h),
          ite_eq_left rfl]
      · rw [(mem_truncCore_iff N f).mp hf n (by rw [mem_iccPNat_iff] at hn; omega),
          Finset.sum_eq_zero]
        intro y hy; rw [ite_eq_right fun h : y = n ↦ hn (h ▸ hy)]
    rw [← hsum]
    exact Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _
      (Submodule.subset_span ⟨x, (mem_iccPNat_iff N x).mp hx, rfl⟩)
  · refine Submodule.span_le.mpr ?_; rintro _ ⟨n, hn, rfl⟩; exact single_mem_truncCore hn

/-- Exact complex dimension $\dim F_N = N$. -/
theorem finrank_truncCore (N : ℕ) : Module.finrank ℂ (truncCore N) = N := by
  let b := finsetCoreBasis (iccPNat N) (truncCore N) fun g ↦ by
    rw [mem_truncCore_iff]; exact ⟨fun h n hn ↦ h n (by rw [mem_iccPNat_iff] at hn; omega),
      fun h n hn ↦ h n (by rw [mem_iccPNat_iff]; omega)⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_coe, iccPNat_card]

/-- The finite-dimensional subspace $F_N$ inside the Hilbert space `ArithmeticHilbert`. -/
noncomputable def truncSpace (N : ℕ) : Submodule ℂ ArithmeticHilbert where
  carrier := {f : ArithmeticHilbert | ∀ n : ℕ+, N < (n : ℕ) → f n = 0}
  add_mem' ha hb n hn := by simp [ha n hn, hb n hn]
  zero_mem' _ _ := rfl
  smul_mem' _ _ hx n hn := by simp [hx n hn]

@[simp]
theorem mem_truncSpace_iff (N : ℕ) (f : ArithmeticHilbert) :
    f ∈ truncSpace N ↔ ∀ n : ℕ+, N < (n : ℕ) → f n = 0 := by rfl

/-- The finite-dimensional subspace `truncSpace N` is closed in `ArithmeticHilbert`. -/
theorem isClosed_truncSpace (N : ℕ) : IsClosed (truncSpace N : Set ArithmeticHilbert) := by
  have heq : (truncSpace N : Set ArithmeticHilbert) =
      ⋂ n : ℕ+, ⋂ (_ : N < (n : ℕ)),
        (LinearMap.ker (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 n).toLinearMap :
          Set ArithmeticHilbert) := by
    ext f; simp [mem_truncSpace_iff, lp.evalCLM]
  rw [heq]
  exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
    (lp.evalCLM ℂ (fun _ : ℕ+ ↦ ℂ) 2 n).isClosed_ker

private def finEquivIccPNat (N : ℕ) : Fin N ≃ iccPNat N where
  toFun i := ⟨Nat.succPNat i.1, (mem_iccPNat_iff N _).mpr i.isLt⟩
  invFun x := ⟨(x.1 : ℕ) - 1, by
    have h1 := x.1.pos; have h2 := (mem_iccPNat_iff N x.1).mp x.2; omega⟩
  left_inv i := Fin.ext (by simp)
  right_inv x := Subtype.ext (PNat.coe_injective (by
    change (x.1 : ℕ) - 1 + 1 = (x.1 : ℕ); have := x.1.pos; omega))

private noncomputable def truncSpaceONB (N : ℕ) :
    OrthonormalBasis (iccPNat N) ℂ (truncSpace N) :=
  finsetHilbertONB (iccPNat N) (truncSpace N) fun g ↦ by
    rw [mem_truncSpace_iff]; exact ⟨fun h n hn ↦ h n (by rw [mem_iccPNat_iff] at hn; omega),
      fun h n hn ↦ h n (by rw [mem_iccPNat_iff]; omega)⟩

/-- Orthonormal basis $\{\delta_n : 1 \le n \le N\}$ of `truncSpace N`. -/
noncomputable def truncOrthonormalBasis (N : ℕ) : OrthonormalBasis (Fin N) ℂ (truncSpace N) :=
  (truncSpaceONB N).reindex (finEquivIccPNat N).symm

@[simp]
theorem truncOrthonormalBasis_apply (N : ℕ) (i : Fin N) :
    (truncOrthonormalBasis N i : ArithmeticHilbert) = delta (Nat.succPNat i.1) := by
  rw [truncOrthonormalBasis, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
  simp [truncSpaceONB, finsetHilbertONB, OrthonormalBasis.coe_mk, finEquivIccPNat]

/-- Exact complex Hilbert-space dimension $\dim F_N = N$. -/
theorem finrank_truncSpace (N : ℕ) : Module.finrank ℂ (truncSpace N) = N := by
  simpa using Module.finrank_eq_card_basis (truncOrthonormalBasis N).toBasis

/-- Whenever $N < 2^k$, $F_N$ contains no nonzero $k$-particle core states. -/
theorem truncCore_inf_kParticleCore_eq_bot {N k : ℕ} (hNk : N < 2 ^ k) :
    truncCore N ⊓ kParticleCore k = ⊥ := by
  rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_inf] at hf; rw [Submodule.mem_bot]; ext n
  by_cases hn : (n : ℕ) ≤ N
  · have hlt : totalOmega n < k :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        ((two_pow_totalOmega_le n).trans_lt (hn.trans_lt hNk))
    exact (mem_kParticleCore_iff k f).mp hf.2 n hlt.ne
  · exact (mem_truncCore_iff N f).mp hf.1 n (by omega)

/-- Whenever $N < 2^k$, $F_N$ contains no nonzero $k$-particle Hilbert states. -/
theorem truncSpace_inf_kParticleSpace_eq_bot {N k : ℕ} (hNk : N < 2 ^ k) :
    truncSpace N ⊓ kParticleSpace k = ⊥ := by
  rw [eq_bot_iff]; intro f hf; rw [Submodule.mem_inf] at hf; rw [Submodule.mem_bot]; ext n
  by_cases hn : (n : ℕ) ≤ N
  · have hlt : totalOmega n < k :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
        ((two_pow_totalOmega_le n).trans_lt (hn.trans_lt hNk))
    exact (mem_kParticleSpace_iff k f).mp hf.2 n hlt.ne
  · exact (mem_truncSpace_iff N f).mp hf.1 n (by omega)

/-- Every state in $F_{1024}$ has particle number at most $10$ (Subsection 2.1, line 152). -/
theorem truncCore_1024_le_ten {f : ArithmeticCore} (hf : f ∈ truncCore 1024) (n : ℕ+)
    (hn : f n ≠ 0) : totalOmega n ≤ 10 := by
  have hle : (n : ℕ) ≤ 1024 := by
    by_contra hgt; exact hn ((mem_truncCore_iff 1024 f).mp hf n (by omega))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    ((two_pow_totalOmega_le n).trans (hle.trans (by decide : 1024 ≤ 2 ^ 10)))

/-- Witness state $\delta_{210} = \delta_{2\cdot 3\cdot 5\cdot 7}$ supported on four sites inside
$F_{1024} \cap \mathbb{H}_{\mathrm{SP}}^{\odot 4}$ (Subsection 2.1, line 152). -/
theorem four_site_state_mem_truncCore_1024 :
    Finsupp.single (210 : ℕ+) (1 : ℂ) ∈ truncCore 1024 ⊓ kParticleCore 4 := by
  refine Submodule.mem_inf.mpr ⟨single_mem_truncCore (by decide), ?_⟩
  rw [mem_kParticleCore_iff]; intro n hn
  have h210 : totalOmega (210 : ℕ+) = 4 := by
    let p2 : Nat.Primes := ⟨2, by decide⟩; let p3 : Nat.Primes := ⟨3, by decide⟩
    let p5 : Nat.Primes := ⟨5, by decide⟩; let p7 : Nat.Primes := ⟨7, by decide⟩
    have hfac : (210 : ℕ+) = (p2 : ℕ+) * (p3 : ℕ+) * (p5 : ℕ+) * (p7 : ℕ+) :=
      PNat.coe_injective (by decide)
    rw [hfac, totalOmega_mul, totalOmega_mul, totalOmega_mul, totalOmega_prime, totalOmega_prime,
      totalOmega_prime, totalOmega_prime]
  have hne : n ≠ 210 := fun h ↦ hn (h ▸ h210)
  simp [hne.symm]

/-! ### Truncated Bose-Hubbard, Hopping, and Number Matrices -/

/-- The $N \times N$ finite truncation $\mathcal{H}|_{F_N}$ of the Bose-Hubbard matrix. -/
noncomputable def bhTruncMatrix (N : ℕ) (U μ t : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦ bhEntry U μ t (Nat.succPNat i.1) (Nat.succPNat j.1)

theorem bhTruncMatrix_def (N : ℕ) (U μ t : ℝ) :
    bhTruncMatrix N U μ t =
      Matrix.of fun i j : Fin N ↦ bhEntry U μ t (Nat.succPNat i.1) (Nat.succPNat j.1) := by rfl

@[simp]
theorem bhTruncMatrix_apply (N : ℕ) (U μ t : ℝ) (i j : Fin N) :
    bhTruncMatrix N U μ t i j = bhEntry U μ t (Nat.succPNat i.1) (Nat.succPNat j.1) := by rfl

/-- Symmetry of `bhTruncMatrix N U μ t`. -/
theorem isSymm_bhTruncMatrix (N : ℕ) (U μ t : ℝ) : (bhTruncMatrix N U μ t).IsSymm := by
  ext i j; exact bhEntry_symm U μ t (Nat.succPNat j.1) (Nat.succPNat i.1)

/-- Real Hermitian property of `bhTruncMatrix N U μ t`. -/
theorem isHermitian_bhTruncMatrix (N : ℕ) (U μ t : ℝ) : (bhTruncMatrix N U μ t).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    (isSymm_bhTruncMatrix N U μ t).eq]

/-- The diagonal on-site and chemical-potential matrix $\mathcal{H}_{\mathrm{order}}|_{F_N}$. -/
noncomputable def orderTruncMatrix (N : ℕ) (U μ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N ↦
    U / 2 * (sqOmega (Nat.succPNat i.1) : ℝ) -
      (U / 2 + μ) * (totalOmega (Nat.succPNat i.1) : ℝ)

theorem orderTruncMatrix_def (N : ℕ) (U μ : ℝ) :
    orderTruncMatrix N U μ = Matrix.diagonal fun i : Fin N ↦
      U / 2 * (sqOmega (Nat.succPNat i.1) : ℝ) -
        (U / 2 + μ) * (totalOmega (Nat.succPNat i.1) : ℝ) := by rfl

@[simp]
theorem orderTruncMatrix_apply (N : ℕ) (U μ : ℝ) (i j : Fin N) :
    orderTruncMatrix N U μ i j =
      if i = j then
        U / 2 * (sqOmega (Nat.succPNat i.1) : ℝ) -
          (U / 2 + μ) * (totalOmega (Nat.succPNat i.1) : ℝ)
      else 0 := by
  by_cases h : i = j <;> simp [orderTruncMatrix_def, h]

/-- Real Hermitian property of `orderTruncMatrix N U μ`. -/
theorem isHermitian_orderTruncMatrix (N : ℕ) (U μ : ℝ) :
    (orderTruncMatrix N U μ).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, orderTruncMatrix_def,
    Matrix.diagonal_transpose]

/-- The truncated hopping matrix $\mathcal{H}_{\mathrm{hop}}|_{F_N}$. -/
noncomputable def hopTruncMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j : Fin N ↦
    (hopCore (Finsupp.single (Nat.succPNat j.1) 1) (Nat.succPNat i.1)).re

theorem hopTruncMatrix_def (N : ℕ) :
    hopTruncMatrix N = Matrix.of fun i j : Fin N ↦
      (hopCore (Finsupp.single (Nat.succPNat j.1) 1) (Nat.succPNat i.1)).re := by rfl

@[simp]
theorem hopTruncMatrix_apply (N : ℕ) (i j : Fin N) :
    hopTruncMatrix N i j =
      (hopCore (Finsupp.single (Nat.succPNat j.1) 1) (Nat.succPNat i.1)).re := by rfl

/-- Symmetry of `hopTruncMatrix N`. -/
theorem isSymm_hopTruncMatrix (N : ℕ) : (hopTruncMatrix N).IsSymm := by
  ext i j
  have hs := inner_coreToHilbert_hopCore
    (Finsupp.single (Nat.succPNat i.1) (1 : ℂ))
    (Finsupp.single (Nat.succPNat j.1) (1 : ℂ))
  rw [coreToHilbert_single_one, coreToHilbert_single_one, inner_delta_left,
    inner_delta_right, coreToHilbert_apply, coreToHilbert_apply] at hs
  have hre := congr_arg Complex.re hs
  simpa [Complex.conj_re] using hre

/-- Real Hermitian property of `hopTruncMatrix N`. -/
theorem isHermitian_hopTruncMatrix (N : ℕ) : (hopTruncMatrix N).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    (isSymm_hopTruncMatrix N).eq]

/-- Decomposition $\mathcal{H}|_{F_N} = \mathcal{H}_{\mathrm{order}}|_{F_N} -
t\,\mathcal{H}_{\mathrm{hop}}|_{F_N}$. -/
theorem bhTruncMatrix_eq_order_sub_hop (N : ℕ) (U μ t : ℝ) :
    bhTruncMatrix N U μ t = orderTruncMatrix N U μ - t • hopTruncMatrix N := by
  ext i j
  rw [bhTruncMatrix_apply, bhEntry_eq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    orderTruncMatrix_apply, hopTruncMatrix_apply]
  congr 1; by_cases h : i = j
  · subst h; simp
  · have hne : Nat.succPNat i.1 ≠ Nat.succPNat j.1 := fun h' ↦ h (Fin.ext (by
      have := congr_arg PNat.val h'; simp only [Nat.succPNat_coe] at this; omega))
    simp [h, hne]

/-- The truncated total particle number matrix $\hat{N}|_{F_N}$. -/
noncomputable def numberTruncMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N ↦ (totalOmega (Nat.succPNat i.1) : ℝ)

theorem numberTruncMatrix_def (N : ℕ) :
    numberTruncMatrix N =
      Matrix.diagonal fun i : Fin N ↦ (totalOmega (Nat.succPNat i.1) : ℝ) := by rfl

@[simp]
theorem numberTruncMatrix_apply (N : ℕ) (i j : Fin N) :
    numberTruncMatrix N i j =
      if i = j then (totalOmega (Nat.succPNat i.1) : ℝ) else 0 := by
  by_cases h : i = j <;> simp [numberTruncMatrix_def, h]

/-- Real Hermitian property of `numberTruncMatrix N`. -/
theorem isHermitian_numberTruncMatrix (N : ℕ) : (numberTruncMatrix N).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, numberTruncMatrix_def,
    Matrix.diagonal_transpose]

/-- The matrix entries of `bhTruncMatrix N U μ t` equal
$\langle \delta_{i+1} \mid \mathcal{H} \delta_{j+1} \rangle$. -/
theorem inner_delta_bhCore_eq_bhTruncMatrix (N : ℕ) (U μ t : ℝ) (i j : Fin N) :
    ⟪delta (Nat.succPNat i.1),
        coreToHilbert (bhCore U μ t (Finsupp.single (Nat.succPNat j.1) 1))⟫_ℂ =
      (bhTruncMatrix N U μ t i j : ℂ) := by
  rw [bhTruncMatrix_apply]; exact inner_coreToHilbert_bhCore_single U μ t _ _

/-- The vacuum row ($n = 1$, index `0`) of $\mathcal{H}|_{F_N}$ vanishes identically (Subsection 2.3
and Section 3, vacuum kernel property). -/
theorem bhTruncMatrix_zero_row {N : ℕ} (hN : 0 < N) (U μ t : ℝ) (j : Fin N) :
    bhTruncMatrix N U μ t ⟨0, hN⟩ j = 0 := by
  rw [bhTruncMatrix_apply]; exact bhEntry_one_left U μ t _

/-- The vacuum column ($n = 1$, index `0`) of $\mathcal{H}|_{F_N}$ vanishes identically, showing
$\delta_1 \in \ker(\mathcal{H}|_{F_N})$. -/
theorem bhTruncMatrix_zero_col {N : ℕ} (hN : 0 < N) (U μ t : ℝ) (i : Fin N) :
    bhTruncMatrix N U μ t i ⟨0, hN⟩ = 0 := by
  rw [bhTruncMatrix_apply]; exact bhEntry_one_right U μ t _

/-- The number of nonzero entries in `bhTruncMatrix N U μ t` equals `bhTruncNNZ N U μ t`. -/
theorem bhTruncMatrix_nnz_eq_bhTruncNNZ (N : ℕ) (U μ t : ℝ) :
    (Finset.univ.filter fun p : Fin N × Fin N ↦ bhTruncMatrix N U μ t p.1 p.2 ≠ 0).card =
      bhTruncNNZ N U μ t := by
  rw [bhTruncNNZ_def]
  have hprod :
      (Finset.univ.filter fun p : Fin N × Fin N ↦ bhTruncMatrix N U μ t p.1 p.2 ≠ 0).card =
        ∑ i : Fin N, (Finset.univ.filter fun j : Fin N ↦ bhTruncMatrix N U μ t i j ≠ 0).card := by
    rw [show (Finset.univ.filter fun p : Fin N × Fin N ↦ bhTruncMatrix N U μ t p.1 p.2 ≠ 0) =
        (Finset.univ ×ˢ Finset.univ).filter fun p : Fin N × Fin N ↦
          bhTruncMatrix N U μ t p.1 p.2 ≠ 0 by simp]
    simp only [Finset.card_filter, Finset.sum_product]
  rw [hprod]
  refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩)
    (fun a _ b _ hab ↦ Fin.ext (by omega))
    (fun m hm ↦ ⟨⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩, Finset.mem_univ _,
      by dsimp; have := Finset.mem_Icc.mp hm; omega⟩)
    fun i _ ↦ ?_
  rw [dite_eq_left (Nat.succ_pos i.1)]
  refine Finset.card_bij (fun j _ ↦ Nat.succPNat j.1)
    (fun j hj ↦ Finset.mem_filter.mpr ⟨(mem_rowSupport_iff U μ t _ _).mpr
      ((Finset.mem_filter.mp hj).2), by simp only [Nat.succPNat_coe]; exact j.isLt⟩)
    (fun _ _ _ _ hab ↦ Fin.ext (by
      have := congr_arg PNat.val hab; simp only [Nat.succPNat_coe] at this; omega))
    (fun r hr ↦ ?_)
  obtain ⟨hr_sup, hr_le⟩ := Finset.mem_filter.mp hr
  have hpos := r.pos
  refine ⟨⟨(r : ℕ) - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
    PNat.coe_injective (by simp only [Nat.succPNat_coe, Nat.succ_eq_add_one]; omega)⟩
  rw [bhTruncMatrix_apply,
    show Nat.succPNat i.1 = ⟨i.1 + 1, Nat.succ_pos i.1⟩ from rfl,
    show Nat.succPNat ((r : ℕ) - 1) = r from
      PNat.coe_injective (by simp only [Nat.succPNat_coe, Nat.succ_eq_add_one]; omega)]
  exact (mem_rowSupport_iff U μ t _ _).mp hr_sup

/-! ### Single-Particle Restriction $F_N \cap \mathbb{H}_{\mathrm{SP}}^{\odot 1}$ -/

/-- Single-particle truncated core $F_N \cap \mathbb{H}_{\mathrm{SP}}^{\odot 1}$. -/
noncomputable def truncOneParticleCore (N : ℕ) : Submodule ℂ ArithmeticCore :=
  truncCore N ⊓ kParticleCore 1

theorem truncOneParticleCore_def (N : ℕ) :
    truncOneParticleCore N = truncCore N ⊓ kParticleCore 1 := by rfl

@[simp]
theorem mem_truncOneParticleCore_iff (N : ℕ) (f : ArithmeticCore) :
    f ∈ truncOneParticleCore N ↔
      (∀ n : ℕ+, N < (n : ℕ) → f n = 0) ∧ (∀ n : ℕ+, totalOmega n ≠ 1 → f n = 0) := by
  rw [truncOneParticleCore_def, Submodule.mem_inf, mem_truncCore_iff, mem_kParticleCore_iff]

/-- Single-particle truncated Hilbert subspace $F_N \cap \mathbb{H}_{\mathrm{SP}}^{\odot 1}$. -/
noncomputable def truncOneParticleSpace (N : ℕ) : Submodule ℂ ArithmeticHilbert :=
  truncSpace N ⊓ kParticleSpace 1

theorem truncOneParticleSpace_def (N : ℕ) :
    truncOneParticleSpace N = truncSpace N ⊓ kParticleSpace 1 := by rfl

@[simp]
theorem mem_truncOneParticleSpace_iff (N : ℕ) (f : ArithmeticHilbert) :
    f ∈ truncOneParticleSpace N ↔
      (∀ n : ℕ+, N < (n : ℕ) → f n = 0) ∧ (∀ n : ℕ+, totalOmega n ≠ 1 → f n = 0) := by
  rw [truncOneParticleSpace_def, Submodule.mem_inf, mem_truncSpace_iff, mem_kParticleSpace_iff]

private noncomputable def ithPrime (i : ℕ) : ℕ+ :=
  (nthPrime (Nat.succPNat i) : ℕ+)

private lemma ithPrime_inj : Function.Injective ithPrime := fun i j h ↦ by
  have hv := congr_arg PNat.val (nthPrime_inj (Nat.Primes.coe_pnat_injective h))
  simp only [Nat.succPNat_coe] at hv; omega

/-- An enumerated prime $p_{i+1}$ satisfies $p_{i+1} \le N$ if and only if $i < \pi(N)$. -/
theorem lt_primeCounting_iff_nthPrime_le (N i : ℕ) :
    i < Nat.primeCounting N ↔ (nthPrime (Nat.succPNat i) : ℕ) ≤ N := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting',
    Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime, nthPrime_coe_def, Nat.succPNat_coe,
    Nat.succ_sub_one]
  exact Nat.lt_succ_iff

private noncomputable def primesLEPNat (N : ℕ) : Finset ℕ+ :=
  (Finset.range (Nat.primeCounting N)).image ithPrime

private lemma mem_primesLEPNat_iff (N : ℕ) (n : ℕ+) :
    n ∈ primesLEPNat N ↔ (n : ℕ) ≤ N ∧ totalOmega n = 1 := by
  rw [primesLEPNat, Finset.mem_image]; constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨(lt_primeCounting_iff_nthPrime_le N i).mp (Finset.mem_range.mp hi), totalOmega_prime _⟩
  · rintro ⟨hn, h1⟩
    rw [totalOmega_def, ArithmeticFunction.cardFactors_eq_one_iff_prime] at h1
    obtain ⟨k, hk⟩ := nthPrime_surjective ⟨n, h1⟩
    have hkeq : Nat.succPNat ((k : ℕ) - 1) = k :=
      PNat.coe_injective (by
        simp only [Nat.succPNat_coe, Nat.succ_eq_add_one]; have := k.pos; omega)
    refine ⟨(k : ℕ) - 1, Finset.mem_range.mpr
      ((lt_primeCounting_iff_nthPrime_le N ((k : ℕ) - 1)).mpr ?_), ?_⟩
    · rw [hkeq, hk]; exact hn
    · apply PNat.coe_injective
      change (nthPrime (Nat.succPNat ((k : ℕ) - 1)) : ℕ) = (n : ℕ)
      rw [hkeq, hk]

private lemma primesLEPNat_card (N : ℕ) : (primesLEPNat N).card = Nat.primeCounting N := by
  rw [primesLEPNat, Finset.card_image_of_injective _ ithPrime_inj, Finset.card_range]

/-- Dimension of the single-particle truncated core:
$\dim(F_N \cap \mathbb{H}_{\mathrm{SP}}^{\odot 1}) = \pi(N)$. -/
theorem finrank_truncOneParticleCore (N : ℕ) :
    Module.finrank ℂ (truncOneParticleCore N) = Nat.primeCounting N := by
  let b := finsetCoreBasis (primesLEPNat N) (truncOneParticleCore N) fun g ↦ by
    rw [mem_truncOneParticleCore_iff]; constructor
    · intro hg n hn; rw [mem_primesLEPNat_iff, not_and] at hn
      by_cases hle : (n : ℕ) ≤ N
      · exact hg.2 n (hn hle)
      · exact hg.1 n (by omega)
    · intro hg; exact ⟨fun n hn ↦ hg n (fun h ↦ by
          have := (mem_primesLEPNat_iff N n).mp h; omega),
        fun n hn ↦ hg n (fun h ↦ hn ((mem_primesLEPNat_iff N n).mp h).2)⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_coe, primesLEPNat_card]

/-- Hilbert-space dimension of $F_N \cap \mathbb{H}_{\mathrm{SP}}^{\odot 1}$ equals $\pi(N)$. -/
theorem finrank_truncOneParticleSpace (N : ℕ) :
    Module.finrank ℂ (truncOneParticleSpace N) = Nat.primeCounting N := by
  let b := finsetHilbertONB (primesLEPNat N) (truncOneParticleSpace N) fun g ↦ by
    rw [mem_truncOneParticleSpace_iff]; constructor
    · intro hg n hn; rw [mem_primesLEPNat_iff, not_and] at hn
      by_cases hle : (n : ℕ) ≤ N
      · exact hg.2 n (hn hle)
      · exact hg.1 n (by omega)
    · intro hg; exact ⟨fun n hn ↦ hg n (fun h ↦ by
          have := (mem_primesLEPNat_iff N n).mp h; omega),
        fun n hn ↦ hg n (fun h ↦ hn ((mem_primesLEPNat_iff N n).mp h).2)⟩
  rw [Module.finrank_eq_card_basis b.toBasis, Fintype.card_coe, primesLEPNat_card]

/-- Minor erratum witness at prime $N$ (Section 3 preamble, line 246): the printed strict set
$\{p : p < N\}$ has cardinality $\pi(N) - 1 < \dim(F_N \cap \mathbb{H}_{\mathrm{SP}}^{\odot 1})$. -/
theorem primes_lt_card_lt_finrank_truncOneParticleCore {N : ℕ} (hN : N.Prime) :
    (Nat.primesBelow N).card = Nat.primeCounting N - 1 ∧
      (Nat.primesBelow N).card < Module.finrank ℂ (truncOneParticleCore N) := by
  have hle : (Nat.primesLE N).card = Nat.primeCounting N := Nat.primesLE_card_eq_primeCounting N
  have hsucc : Nat.primesLE N = insert N (Nat.primesBelow N) := by
    rw [Nat.primesLE, Nat.primesBelow_succ, ite_eq_left hN]
  have hcard : Nat.primeCounting N = (Nat.primesBelow N).card + 1 := by
    rw [← hle, hsucc, Finset.card_insert_of_notMem (Nat.notMem_primesBelow N)]
  rw [finrank_truncOneParticleCore]
  exact ⟨by omega, by omega⟩

/-- Concrete witness of the line 246 $p < N$ vs $p \le N$ discrepancy at $N = 2$: there are
$0$ primes strictly less than $2$, whereas $\dim(F_2 \cap \mathbb{H}_{\mathrm{SP}}^{\odot 1}) = 1$.
-/
theorem primesBelow_two_card_lt_finrank_truncOneParticleCore :
    (Nat.primesBelow 2).card = 0 ∧ Module.finrank ℂ (truncOneParticleCore 2) = 1 := by
  have h := primes_lt_card_lt_finrank_truncOneParticleCore Nat.prime_two
  have h2 : Nat.primeCounting 2 = 1 := by decide
  rw [h2] at h
  exact ⟨by simp, by rw [finrank_truncOneParticleCore, h2]⟩

/-- The $\pi(N) \times \pi(N)$ single-particle submatrix of $\mathcal{H}|_{F_N}$ in the prime
basis $\{\delta_p : p \le N\}$. -/
noncomputable def piSubMatrix (N : ℕ) (U μ t : ℝ) :
    Matrix (Fin (Nat.primeCounting N)) (Fin (Nat.primeCounting N)) ℝ :=
  Matrix.of fun i j : Fin (Nat.primeCounting N) ↦
    bhEntry U μ t (nthPrime (Nat.succPNat i.1)) (nthPrime (Nat.succPNat j.1))

theorem piSubMatrix_def (N : ℕ) (U μ t : ℝ) :
    piSubMatrix N U μ t = Matrix.of fun i j : Fin (Nat.primeCounting N) ↦
      bhEntry U μ t (nthPrime (Nat.succPNat i.1)) (nthPrime (Nat.succPNat j.1)) := by rfl

@[simp]
theorem piSubMatrix_apply (N : ℕ) (U μ t : ℝ) (i j : Fin (Nat.primeCounting N)) :
    piSubMatrix N U μ t i j =
      bhEntry U μ t (nthPrime (Nat.succPNat i.1)) (nthPrime (Nat.succPNat j.1)) := by rfl

/-- Entrywise agreement of `piSubMatrix` with `bhEntry` on consecutive primes. -/
theorem piSubMatrix_eq_bhEntry (N : ℕ) (U μ t : ℝ) (i j : Fin (Nat.primeCounting N)) :
    piSubMatrix N U μ t i j =
      bhEntry U μ t (nthPrime (Nat.succPNat i.1)) (nthPrime (Nat.succPNat j.1)) := by rfl

/-- Embedding of `piSubMatrix N U μ t` as a principal submatrix of `bhTruncMatrix N U μ t`. -/
theorem piSubMatrix_eq_bhTruncMatrix (N : ℕ) (U μ t : ℝ) (i j : Fin (Nat.primeCounting N)) :
    piSubMatrix N U μ t i j =
      bhTruncMatrix N U μ t
        ⟨(nthPrime (Nat.succPNat i.1) : ℕ) - 1, by
          have hle := (lt_primeCounting_iff_nthPrime_le N i.1).mp i.isLt
          have hpos := (nthPrime (Nat.succPNat i.1)).prop.pos
          omega⟩
        ⟨(nthPrime (Nat.succPNat j.1) : ℕ) - 1, by
          have hle := (lt_primeCounting_iff_nthPrime_le N j.1).mp j.isLt
          have hpos := (nthPrime (Nat.succPNat j.1)).prop.pos
          omega⟩ := by
  rw [piSubMatrix_apply, bhTruncMatrix_apply]
  have hpi := (nthPrime (Nat.succPNat i.1)).prop.pos
  have hpj := (nthPrime (Nat.succPNat j.1)).prop.pos
  congr 1
  · exact PNat.coe_injective <| by
      rw [Nat.Primes.coe_pnat_nat, Nat.succPNat_coe, Nat.succ_eq_add_one]
      dsimp only
      exact (Nat.sub_add_cancel hpi).symm
  · exact PNat.coe_injective <| by
      rw [Nat.Primes.coe_pnat_nat, Nat.succPNat_coe, Nat.succ_eq_add_one]
      dsimp only
      exact (Nat.sub_add_cancel hpj).symm

/-- The single-particle submatrix is the $\pi(N) \times \pi(N)$ tridiagonal Toeplitz matrix with
diagonal $-\mu$ and off-diagonal $-t$ (Section 3 preamble, line 246). -/
theorem piSubMatrix_eq_tridiagToeplitz (N : ℕ) (U μ t : ℝ) :
    piSubMatrix N U μ t = Matrix.tridiagToeplitz (Nat.primeCounting N) (-t) (-μ) (-t) := by
  ext i j
  rw [piSubMatrix_apply, bhEntry_nthPrime]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : Nat.succPNat i.1 ≠ Nat.succPNat j.1 := fun h ↦ hij (Fin.ext (by
      have := congr_arg PNat.val h; simp only [Nat.succPNat_coe] at this; omega))
    rw [ite_eq_right hne]
    by_cases hup : i.1 + 1 = j.1
    · have h1 : (Nat.succPNat i.1 : ℕ) + 1 = (Nat.succPNat j.1 : ℕ) := by
        simp only [Nat.succPNat_coe]; omega
      rw [ite_eq_left (Or.inl h1), Matrix.tridiagToeplitz_apply_upper (-t) (-μ) (-t) hup]
    · by_cases hlo : j.1 + 1 = i.1
      · have h2 : (Nat.succPNat j.1 : ℕ) + 1 = (Nat.succPNat i.1 : ℕ) := by
          simp only [Nat.succPNat_coe]; omega
        rw [ite_eq_left (Or.inr h2), Matrix.tridiagToeplitz_apply_lower (-t) (-μ) (-t) hlo]
      · have hn12 : ¬ ((Nat.succPNat i.1 : ℕ) + 1 = (Nat.succPNat j.1 : ℕ) ∨
            (Nat.succPNat j.1 : ℕ) + 1 = (Nat.succPNat i.1 : ℕ)) := by
          simp only [Nat.succPNat_coe]; omega
        have hgt : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 := by have := Fin.val_ne_of_ne hij; omega
        rw [ite_eq_right hn12, Matrix.tridiagToeplitz_apply_of_dist_gt (-t) (-μ) (-t) hgt]

/-- Real Hermitian property of `piSubMatrix N U μ t`. -/
theorem isHermitian_piSubMatrix (N : ℕ) (U μ t : ℝ) : (piSubMatrix N U μ t).IsHermitian := by
  rw [piSubMatrix_eq_tridiagToeplitz]
  exact Matrix.isHermitian_tridiagToeplitz_symm _ (-t) (-μ)

private lemma cos_rev_eq_neg_cos' (n : ℕ) (j : Fin n) :
    Real.cos ((((Fin.rev j).1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) =
      -Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
  have hjlt : j.1 < n := j.isLt
  have hnum : ((((Fin.rev j).1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) =
      Real.pi - (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 1)) := by
    rw [Fin.val_rev, show n - (j.1 + 1) + 1 = n - j.1 by omega, Nat.cast_sub hjlt.le]
    have hden : (n : ℝ) + 1 ≠ 0 := by positivity
    push_cast; field_simp; ring
  rw [hnum, Real.cos_pi_sub]

/-- Exact characteristic polynomial of `piSubMatrix N U μ t` with eigenvalues
$E_{N, k} = -\mu - 2t \cos\left(\frac{k \pi}{\pi(N) + 1}\right)$ for $1 \le k \le \pi(N)$. -/
theorem charpoly_piSubMatrix (N : ℕ) (U μ t : ℝ) :
    (piSubMatrix N U μ t).charpoly =
      ∏ j : Fin (Nat.primeCounting N),
        (Polynomial.X - Polynomial.C (-μ - 2 * t *
          Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((Nat.primeCounting N : ℝ) + 1)))) := by
  rw [piSubMatrix_eq_tridiagToeplitz, Matrix.charpoly_tridiagToeplitz_symm]
  rcases le_or_gt t 0 with ht | ht
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Matrix.tridiagSymmEig_def, abs_of_nonneg (neg_nonneg.mpr ht)]
    congr 2; ring
  · symm; refine Fintype.prod_equiv Fin.revPerm _ _ fun j ↦ ?_
    change Polynomial.X - Polynomial.C (-μ - 2 * t * Real.cos _) =
      Polynomial.X - Polynomial.C (Matrix.tridiagSymmEig (Nat.primeCounting N) (-t) (-μ)
        (Fin.rev j))
    rw [Matrix.tridiagSymmEig_def, cos_rev_eq_neg_cos', abs_of_neg (neg_lt_zero.mpr ht)]
    congr 2; ring

/-- Sorted eigenvalues of `piSubMatrix N U μ t` match `Matrix.tridiagSymmEig`. -/
theorem eigenvalues₀_piSubMatrix (N : ℕ) (U μ t : ℝ)
    (j : Fin (Fintype.card (Fin (Nat.primeCounting N)))) :
    (isHermitian_piSubMatrix N U μ t).eigenvalues₀ j =
      Matrix.tridiagSymmEig (Nat.primeCounting N) (-t) (-μ)
        (Fin.cast (Fintype.card_fin _) j) := by
  have h := Matrix.eigenvalues₀_tridiagToeplitz_symm (Nat.primeCounting N) (-t) (-μ) j
  simpa only [piSubMatrix_eq_tridiagToeplitz] using h

/-- Exact real spectrum of the $\pi(N) \times \pi(N)$ single-particle submatrix
(Section 3, line 248). -/
theorem spectrum_real_piSubMatrix (N : ℕ) (U μ t : ℝ) :
    spectrum ℝ (piSubMatrix N U μ t) =
      Set.range fun j : Fin (Nat.primeCounting N) ↦
        -μ - 2 * t *
          Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((Nat.primeCounting N : ℝ) + 1)) := by
  have hA : (piSubMatrix N U μ t).IsHermitian := isHermitian_piSubMatrix N U μ t
  rw [hA.spectrum_real_eq_range_eigenvalues]
  ext x
  have hev := congr_arg (Polynomial.eval x)
    (hA.charpoly_eq.symm.trans (charpoly_piSubMatrix N U μ t))
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    RCLike.ofReal_real_eq_id, id_eq] at hev
  have hzero : (∏ j : Fin (Nat.primeCounting N), (x - hA.eigenvalues j)) = 0 ↔
      (∏ j : Fin (Nat.primeCounting N), (x - (-μ - 2 * t *
        Real.cos (((j.1 + 1 : ℕ) : ℝ) * Real.pi / ((Nat.primeCounting N : ℝ) + 1))))) = 0 := by
    rw [hev]
  simp only [Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero] at hzero
  simpa only [Set.mem_range, @eq_comm ℝ _ x] using hzero

/-- As $N \to \infty$, the eigenvalues of `piSubMatrix N U μ t` fill $[-\mu - 2|t|, -\mu + 2|t|]$
densely (Section 3, line 250). -/
theorem dense_piSubMatrix_eigenvalues (U μ t : ℝ) :
    ∀ x ∈ Set.Icc (-μ - 2 * |t|) (-μ + 2 * |t|), ∀ ε > 0,
      ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ eig ∈ spectrum ℝ (piSubMatrix N U μ t), |eig - x| < ε := by
  intro x hx ε hε
  have hx' : x ∈ Set.Icc (-μ - 2 * |-t|) (-μ + 2 * |-t|) := by rwa [abs_neg]
  obtain ⟨M₀, hM₀⟩ := lp.dense_tridiagSymmEig_Icc (-μ) (-t) x hx' ε hε
  obtain ⟨N₀, hN₀⟩ := Filter.tendsto_atTop_atTop.mp Nat.tendsto_primeCounting M₀
  refine ⟨N₀, fun N hN ↦ ?_⟩
  obtain ⟨j, hj⟩ := hM₀ (Nat.primeCounting N) (hN₀ N hN)
  have hA : (piSubMatrix N U μ t).IsHermitian := isHermitian_piSubMatrix N U μ t
  have heig : Matrix.tridiagSymmEig (Nat.primeCounting N) (-t) (-μ) j ∈
      spectrum ℝ (piSubMatrix N U μ t) := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin (Nat.primeCounting N))))
    have hmem := hA.eigenvalues_mem_spectrum_real (e (Fin.cast (Fintype.card_fin _).symm j))
    rwa [hA.eigenvalues_apply_equivOfCardEq, eigenvalues₀_piSubMatrix] at hmem
  exact ⟨_, heig, hj⟩

/-! ### Exact Traces and Grand Canonical Partition Function -/

private lemma sum_fin_succPNat_eq_sum_Icc (N : ℕ) (f : ℕ+ → ℝ) (g : ℕ → ℝ)
    (hfg : ∀ n : ℕ+, f n = g (n : ℕ)) :
    (∑ i : Fin N, f (Nat.succPNat i.1)) = ∑ n ∈ Finset.Icc 1 N, g n := by
  refine Finset.sum_bij (fun i _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos _, i.isLt⟩)
    (fun _ _ _ _ hab ↦ Fin.ext (by omega))
    (fun n hn ↦ ⟨⟨n - 1, by have := Finset.mem_Icc.mp hn; omega⟩, Finset.mem_univ _,
      by dsimp; have := Finset.mem_Icc.mp hn; omega⟩)
    fun i _ ↦ by rw [hfg, Nat.succPNat_coe, Nat.succ_eq_add_one]

/-- The trace of $\mathcal{H}|_{F_N}$ equals the trace of its diagonal order part
$\mathcal{H}_{\mathrm{order}}|_{F_N}$ (Subsection 3.2, line 273). -/
theorem trace_bhTruncMatrix_eq_orderTruncMatrix (N : ℕ) (U μ t : ℝ) :
    (bhTruncMatrix N U μ t).trace = (orderTruncMatrix N U μ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, bhTruncMatrix_apply, orderTruncMatrix_apply,
    ↓reduceIte]
  refine Finset.sum_congr rfl fun i _ ↦ bhEntry_diag U μ t (Nat.succPNat i.1)

/-- Exact linear trace formula for $\mathcal{H}|_{F_N}$ (Subsection 3.2, line 273):
$\mathrm{tr}(\mathcal{H}|_{F_N}) = \frac{U}{2}\sum_{n=1}^N Q(n) -
\left(\frac{U}{2} + \mu\right)\sum_{n=1}^N \Omega(n)$, independent of $t$. -/
theorem trace_bhTruncMatrix (N : ℕ) (U μ t : ℝ) :
    (bhTruncMatrix N U μ t).trace =
      U / 2 * (∑ n ∈ Finset.Icc 1 N, ((∑ p ∈ n.primeFactors, n.factorization p ^ 2 : ℕ) : ℝ)) -
        (U / 2 + μ) * (∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.cardFactors n : ℝ)) := by
  rw [trace_bhTruncMatrix_eq_orderTruncMatrix]
  simp only [Matrix.trace, Matrix.diag_apply, orderTruncMatrix_apply, ↓reduceIte]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  congr 2
  · exact sum_fin_succPNat_eq_sum_Icc N (fun n ↦ (sqOmega n : ℝ)) _ fun n ↦ by
      rw [sqOmega_def]
  · exact sum_fin_succPNat_eq_sum_Icc N (fun n ↦ (totalOmega n : ℝ)) _ fun n ↦ by
      rw [totalOmega_def]

private noncomputable def iccKPNat (N k : ℕ) : Finset ℕ+ :=
  pnatFinset ((Finset.Icc 1 N).filter fun n ↦ ArithmeticFunction.cardFactors n = k)
    fun _ h ↦ (Finset.mem_Icc.mp (Finset.mem_filter.mp h).1).1

private lemma mem_iccKPNat_iff (N k : ℕ) (n : ℕ+) :
    n ∈ iccKPNat N k ↔ (n : ℕ) ≤ N ∧ totalOmega n = k := by
  rw [iccKPNat, mem_pnatFinset_iff, Finset.mem_filter, Finset.mem_Icc, totalOmega_def,
    and_iff_right (Nat.succ_le_of_lt n.pos)]

/-- Dimension of $F_N \cap \mathbb{H}_{\mathrm{SP}}^{\odot k}$ equals the count of integers
$1 \le n \le N$ with $\Omega(n) = k$. -/
theorem finrank_truncCore_inf_kParticleCore (N k : ℕ) :
    Module.finrank ℂ ↥(truncCore N ⊓ kParticleCore k) =
      ((Finset.Icc 1 N).filter fun n ↦ ArithmeticFunction.cardFactors n = k).card := by
  let b := finsetCoreBasis (iccKPNat N k) (truncCore N ⊓ kParticleCore k) fun g ↦ by
    rw [Submodule.mem_inf, mem_truncCore_iff, mem_kParticleCore_iff]; constructor
    · intro hg n hn; rw [mem_iccKPNat_iff, not_and] at hn
      by_cases hle : (n : ℕ) ≤ N
      · exact hg.2 n (hn hle)
      · exact hg.1 n (by omega)
    · intro hg; exact ⟨fun n hn ↦ hg n (fun h ↦ by
          have := (mem_iccKPNat_iff N k n).mp h; omega),
        fun n hn ↦ hg n (fun h ↦ hn ((mem_iccKPNat_iff N k n).mp h).2)⟩
  rw [Module.finrank_eq_card_basis b, Fintype.card_coe, iccKPNat, pnatFinset_card]

/-- Finite sum formula for $\mathrm{tr}(\hat{N}|_{F_N})$ (Subsection 3.2, line 277). -/
theorem trace_numberTruncMatrix_eq_sum (N : ℕ) :
    (numberTruncMatrix N).trace =
      ∑ k ∈ Finset.Icc 1 N, (k : ℝ) * (Module.finrank ℂ ↥(truncCore N ⊓ kParticleCore k) : ℝ) := by
  have htr : (numberTruncMatrix N).trace =
      ∑ n ∈ Finset.Icc 1 N, (ArithmeticFunction.cardFactors n : ℝ) := by
    simp only [Matrix.trace, Matrix.diag_apply, numberTruncMatrix_apply, ↓reduceIte]
    exact sum_fin_succPNat_eq_sum_Icc N (fun n ↦ (totalOmega n : ℝ)) _ fun n ↦ by
      rw [totalOmega_def]
  rw [htr]
  have hpart := Finset.sum_fiberwise_of_maps_to (s := Finset.Icc 1 N)
    (t := Finset.Icc 0 N) (g := ArithmeticFunction.cardFactors)
    (fun n hn ↦ Finset.mem_Icc.mpr ⟨Nat.zero_le _, by
      have h2 := two_pow_totalOmega_le (Nat.toPNat n (Finset.mem_Icc.mp hn).1)
      rw [totalOmega_def] at h2
      exact (Nat.lt_two_pow_self.trans_le h2).le.trans (Finset.mem_Icc.mp hn).2⟩)
    (fun n ↦ (ArithmeticFunction.cardFactors n : ℝ))
  rw [← hpart, show Finset.Icc 0 N = insert 0 (Finset.Icc 1 N) from by
      ext k; simp only [Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp)]
  have hzero : (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ArithmeticFunction.cardFactors n = 0),
      (ArithmeticFunction.cardFactors n : ℝ)) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by simp [(Finset.mem_filter.mp hn).2]
  rw [hzero, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [finrank_truncCore_inf_kParticleCore]
  have hcon : (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ArithmeticFunction.cardFactors n = k),
      (ArithmeticFunction.cardFactors n : ℝ)) =
      ∑ _n ∈ (Finset.Icc 1 N).filter (fun n ↦ ArithmeticFunction.cardFactors n = k), (k : ℝ) :=
    Finset.sum_congr rfl fun n hn ↦ by rw [(Finset.mem_filter.mp hn).2]
  rw [hcon, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Infinite series formula $\mathrm{tr}(\hat{N}|_{F_N}) = \sum_{k=1}^\infty
k \cdot \dim(F_N \cap \mathbb{H}_{\mathrm{SP}}^{\odot k})$ (Subsection 3.2, line 277). -/
theorem trace_numberTruncMatrix_eq_tsum (N : ℕ) :
    (numberTruncMatrix N).trace =
      ∑' k : ℕ+, (k : ℝ) * (Module.finrank ℂ ↥(truncCore N ⊓ kParticleCore k) : ℝ) := by
  rw [trace_numberTruncMatrix_eq_sum]
  symm
  rw [tsum_eq_sum (s := iccPNat N) fun k hk ↦ by
    have hgt : N < (k : ℕ) := by by_contra hle; exact hk ((mem_iccPNat_iff N k).mpr (by omega))
    rw [truncCore_inf_kParticleCore_eq_bot (hgt.trans Nat.lt_two_pow_self), finrank_bot,
      Nat.cast_zero, mul_zero]]
  refine Finset.sum_bij (fun k _ ↦ (k : ℕ))
    (fun k hk ↦ Finset.mem_Icc.mpr ⟨k.pos, (mem_iccPNat_iff N k).mp hk⟩)
    (fun _ _ _ _ h ↦ PNat.coe_injective h)
    (fun k hk ↦ ⟨Nat.toPNat k (Finset.mem_Icc.mp hk).1,
      (mem_iccPNat_iff N _).mpr (Finset.mem_Icc.mp hk).2, rfl⟩)
    fun _ _ ↦ rfl

/-- The grand canonical ensemble partition function
$Z(\mu, t, U, \beta) = \mathrm{tr}\exp[-\beta(\mathcal{H}|_{F_N} - \mu \hat{N}|_{F_N})]$
(Equation `Z_grand_canonical`, line 283). -/
noncomputable def grandCanonicalZ (N : ℕ) (U μ t β : ℝ) : ℝ :=
  (NormedSpace.exp ((-β) • (bhTruncMatrix N U μ t - μ • numberTruncMatrix N))).trace

theorem grandCanonicalZ_def (N : ℕ) (U μ t β : ℝ) :
    grandCanonicalZ N U μ t β =
      (NormedSpace.exp ((-β) • (bhTruncMatrix N U μ t - μ • numberTruncMatrix N))).trace := by rfl

private lemma isHermitian_grandCanonicalArg (N : ℕ) (U μ t β : ℝ) :
    ((-β) • (bhTruncMatrix N U μ t - μ • numberTruncMatrix N)).IsHermitian :=
  ((isHermitian_bhTruncMatrix N U μ t).sub
    ((isHermitian_numberTruncMatrix N).smul (IsSelfAdjoint.all μ))).smul (IsSelfAdjoint.all (-β))

/-- Strict positivity $0 < Z$ for every nonempty truncation $0 < N$. -/
theorem grandCanonicalZ_pos {N : ℕ} (hN : 0 < N) (U μ t β : ℝ) :
    0 < grandCanonicalZ N U μ t β := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [grandCanonicalZ_def]
  exact (isHermitian_grandCanonicalArg N U μ t β).trace_exp_pos

/-- Spectral sum formula $Z = \sum_{j=1}^N \exp(-\beta \lambda_j)$ for the eigenvalues
$\lambda_j$ of $\mathcal{H}|_{F_N} - \mu \hat{N}|_{F_N}$. -/
theorem grandCanonicalZ_eq_sum_exp (N : ℕ) (U μ t β : ℝ) :
    grandCanonicalZ N U μ t β =
      ∑ j : Fin N, Real.exp (-β *
        ((isHermitian_bhTruncMatrix N U μ t).sub
          ((isHermitian_numberTruncMatrix N).smul (IsSelfAdjoint.all μ))).eigenvalues j) := by
  set hK := (isHermitian_bhTruncMatrix N U μ t).sub
    ((isHermitian_numberTruncMatrix N).smul (IsSelfAdjoint.all μ))
  let U₀ : Matrix (Fin N) (Fin N) ℝ := hK.eigenvectorUnitary
  have hU₀_unit : IsUnit U₀ := ⟨⟨U₀, star U₀, hK.eigenvectorUnitary.prop.2,
    hK.eigenvectorUnitary.prop.1⟩, rfl⟩
  have hU₀_inv : U₀⁻¹ = star U₀ := Matrix.inv_eq_right_inv hK.eigenvectorUnitary.prop.2
  have hspec : bhTruncMatrix N U μ t - μ • numberTruncMatrix N =
      U₀ * Matrix.diagonal hK.eigenvalues * U₀⁻¹ := by
    have hs := hK.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simpa [U₀, hU₀_inv, Function.comp_def] using hs
  have hdiag : (-β) • Matrix.diagonal hK.eigenvalues =
      Matrix.diagonal fun j : Fin N ↦ -β * hK.eigenvalues j := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  conv_lhs =>
    rw [grandCanonicalZ_def, hspec, ← Matrix.smul_mul, ← Matrix.mul_smul, hdiag,
      Matrix.exp_conj _ _ hU₀_unit, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU₀_inv,
      hK.eigenvectorUnitary.prop.1, Matrix.one_mul, Matrix.exp_diagonal, Matrix.trace_diagonal]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]

/-- Unitary conjugation invariance of $\mathrm{tr}\exp(A)$ for complex matrices and
`V : Matrix.unitaryGroup (Fin N) ℂ`. -/
theorem trace_exp_unitary_conj_complex {N : ℕ} (V : Matrix.unitaryGroup (Fin N) ℂ)
    (A : Matrix (Fin N) (Fin N) ℂ) :
    (NormedSpace.exp ((V : Matrix (Fin N) (Fin N) ℂ) * A *
        star (V : Matrix (Fin N) (Fin N) ℂ))).trace = (NormedSpace.exp A).trace := by
  let Vm : Matrix (Fin N) (Fin N) ℂ := V
  have hunit : IsUnit Vm := ⟨⟨Vm, star Vm, V.prop.2, V.prop.1⟩, rfl⟩
  have hinv : Vm⁻¹ = star Vm := Matrix.inv_eq_right_inv V.prop.2
  rw [← hinv, Matrix.exp_conj _ _ hunit, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv,
    V.prop.1, Matrix.one_mul]

/-- Unitary (orthogonal) conjugation invariance of the grand canonical partition function. -/
theorem grandCanonicalZ_conj_invariant (N : ℕ) (U μ t β : ℝ)
    (V : Matrix.unitaryGroup (Fin N) ℝ) :
    (NormedSpace.exp ((-β) • ((V : Matrix (Fin N) (Fin N) ℝ) *
        (bhTruncMatrix N U μ t - μ • numberTruncMatrix N) *
        star (V : Matrix (Fin N) (Fin N) ℝ)))).trace =
      grandCanonicalZ N U μ t β := by
  let Vm : Matrix (Fin N) (Fin N) ℝ := V
  have hunit : IsUnit Vm := ⟨⟨Vm, star Vm, V.prop.2, V.prop.1⟩, rfl⟩
  have hinv : Vm⁻¹ = star Vm := Matrix.inv_eq_right_inv V.prop.2
  rw [grandCanonicalZ_def, ← Matrix.smul_mul, ← Matrix.mul_smul, ← hinv,
    Matrix.exp_conj _ _ hunit, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hinv,
    V.prop.1, Matrix.one_mul]

private lemma mapMatrix_ofReal_exp {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    Complex.ofRealHom.mapMatrix (NormedSpace.exp A) =
      NormedSpace.exp (Complex.ofRealHom.mapMatrix A) := by
  let F : Matrix (Fin N) (Fin N) ℝ →+* Matrix (Fin N) (Fin N) ℂ := Complex.ofRealHom.mapMatrix
  let g' : Matrix (Fin N) (Fin N) ℂ → Matrix (Fin N) (Fin N) ℝ := fun M ↦ M.map Complex.re
  have hg : Continuous F := Continuous.matrix_map continuous_id Complex.continuous_ofReal
  have hg' : Continuous g' := Continuous.matrix_map continuous_id Complex.continuous_re
  have hinv : Function.LeftInverse g' F := fun M ↦ by ext i j; simp [F, g']
  rw [NormedSpace.exp_eq_tsum_rat, NormedSpace.exp_eq_tsum_rat]
  change F.toAddMonoidHom (∑' n : ℕ, ((Nat.factorial n : ℚ)⁻¹) • A ^ n) =
    ∑' n : ℕ, ((Nat.factorial n : ℚ)⁻¹) • (F A) ^ n
  rw [Function.LeftInverse.map_tsum (g := F.toAddMonoidHom) _ hg hg' hinv]
  refine tsum_congr fun n ↦ ?_
  have hpow := map_pow F A n
  ext i j
  have hpow_ij := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ ↦ M i j) hpow
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, Matrix.smul_apply,
    Rat.smul_def, F, RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.ofReal_mul, Complex.ofReal_ratCast] at hpow_ij ⊢
  rw [hpow_ij]

/-- Complex unitary conjugation invariance of the grand canonical partition function. -/
theorem grandCanonicalZ_conj_invariant_complex (N : ℕ) (U μ t β : ℝ)
    (V : Matrix.unitaryGroup (Fin N) ℂ) :
    (NormedSpace.exp ((-β : ℂ) • ((V : Matrix (Fin N) (Fin N) ℂ) *
        (Complex.ofRealHom.mapMatrix (bhTruncMatrix N U μ t - μ • numberTruncMatrix N)) *
        star (V : Matrix (Fin N) (Fin N) ℂ)))).trace =
      (grandCanonicalZ N U μ t β : ℂ) := by
  let A : Matrix (Fin N) (Fin N) ℝ := (-β) • (bhTruncMatrix N U μ t - μ • numberTruncMatrix N)
  have harg : (-β : ℂ) • Complex.ofRealHom.mapMatrix
      (bhTruncMatrix N U μ t - μ • numberTruncMatrix N) = Complex.ofRealHom.mapMatrix A := by
    ext i j; simp [A, Complex.ofReal_mul]
  rw [← Matrix.smul_mul, ← Matrix.mul_smul, trace_exp_unitary_conj_complex, harg,
    ← mapMatrix_ofReal_exp A, grandCanonicalZ_def, Matrix.trace, Matrix.trace, Complex.ofReal_sum]
  rfl

/-! ### $C^\infty$ Smoothness of $Z$ and $\log Z$ and Discrete Laplacian Convergence -/

private noncomputable def truncQuadMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal fun i : Fin N ↦
    ((sqOmega (Nat.succPNat i.1) : ℝ) - (totalOmega (Nat.succPNat i.1) : ℝ)) / 2

private lemma grandCanonicalArg_decomp (N : ℕ) (U μ t β : ℝ) :
    (-β) • (bhTruncMatrix N U μ t - μ • numberTruncMatrix N) =
      (-β * U) • truncQuadMatrix N + (-β * (2 * μ)) • (-numberTruncMatrix N) +
        (-β * (-t)) • hopTruncMatrix N := by
  ext i j
  rw [Matrix.smul_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.neg_apply,
    bhTruncMatrix_eq_order_sub_hop, Matrix.sub_apply, Matrix.smul_apply,
    orderTruncMatrix_apply, numberTruncMatrix_apply, truncQuadMatrix]
  by_cases hij : i = j
  · subst hij; simp [Matrix.diagonal_apply_eq]; ring
  · simp [hij]; ring

section Smoothness
open scoped Matrix.Norms.Operator

private lemma contDiff_grandCanonicalZ_aux (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞ω) fun p : ℝ × ℝ × ℝ × ℝ ↦
      grandCanonicalZ N p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  let traceCLM : Matrix (Fin N) (Fin N) ℝ →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin N) ℝ ℝ).toContinuousLinearMap
  have hU : ContDiff ℝ (⊤ : ℕ∞ω) fun p : ℝ × ℝ × ℝ × ℝ ↦ p.1 := contDiff_fst
  have hμ : ContDiff ℝ (⊤ : ℕ∞ω) fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.1 :=
    contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ (⊤ : ℕ∞ω) fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.1 :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hβ : ContDiff ℝ (⊤ : ℕ∞ω) fun p : ℝ × ℝ × ℝ × ℝ ↦ p.2.2.2 :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have harg : ContDiff ℝ (⊤ : ℕ∞ω) fun p : ℝ × ℝ × ℝ × ℝ ↦
      (-p.2.2.2 * p.1) • truncQuadMatrix N +
        (-p.2.2.2 * (2 * p.2.1)) • (-numberTruncMatrix N) +
        (-p.2.2.2 * (-p.2.2.1)) • hopTruncMatrix N :=
    (((hβ.neg.mul hU).smul_const (truncQuadMatrix N)).add
      ((hβ.neg.mul (contDiff_const.mul hμ)).smul_const (-numberTruncMatrix N))).add
      ((hβ.neg.mul ht.neg).smul_const (hopTruncMatrix N))
  have hexp : ContDiff ℝ (⊤ : ℕ∞ω) fun p : ℝ × ℝ × ℝ × ℝ ↦
      NormedSpace.exp ((-p.2.2.2 * p.1) • truncQuadMatrix N +
        (-p.2.2.2 * (2 * p.2.1)) • (-numberTruncMatrix N) +
        (-p.2.2.2 * (-p.2.2.1)) • hopTruncMatrix N) :=
    (NormedSpace.contDiff_exp ℝ (A := Matrix (Fin N) (Fin N) ℝ)).comp harg
  rw [show (fun p : ℝ × ℝ × ℝ × ℝ ↦ grandCanonicalZ N p.1 p.2.1 p.2.2.1 p.2.2.2) =
      traceCLM ∘ fun p : ℝ × ℝ × ℝ × ℝ ↦
        NormedSpace.exp ((-p.2.2.2 * p.1) • truncQuadMatrix N +
          (-p.2.2.2 * (2 * p.2.1)) • (-numberTruncMatrix N) +
          (-p.2.2.2 * (-p.2.2.1)) • hopTruncMatrix N) from funext fun p ↦ by
    dsimp only [traceCLM, Function.comp_def, LinearMap.coe_toContinuousLinearMap']
    rw [Matrix.traceLinearMap_apply, grandCanonicalZ_def, grandCanonicalArg_decomp]]
  exact traceCLM.contDiff.comp hexp

end Smoothness

/-- Joint real-analytic ($C^\infty$) smoothness of `grandCanonicalZ N` in `(U, μ, t, β)`. -/
theorem contDiff_grandCanonicalZ (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞ω) fun p : ℝ × ℝ × ℝ × ℝ ↦
      grandCanonicalZ N p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  contDiff_grandCanonicalZ_aux N

/-- Smoothness of `grandCanonicalZ N U · · β` in the $(\mu, t)$-plane. -/
theorem contDiff_grandCanonicalZ_mu_t (N : ℕ) (U β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) fun p : ℝ × ℝ ↦ grandCanonicalZ N U p.1 p.2 β :=
  (contDiff_grandCanonicalZ N).comp
    (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))

/-- Joint real-analytic ($C^\infty$) smoothness of $\log Z$ for every $0 < N$. -/
theorem contDiff_log_grandCanonicalZ {N : ℕ} (hN : 0 < N) :
    ContDiff ℝ (⊤ : ℕ∞ω) fun p : ℝ × ℝ × ℝ × ℝ ↦
      Real.log (grandCanonicalZ N p.1 p.2.1 p.2.2.1 p.2.2.2) :=
  (contDiff_grandCanonicalZ N).log fun p ↦ (grandCanonicalZ_pos hN p.1 p.2.1 p.2.2.1 p.2.2.2).ne'

/-- Smoothness of $\log Z(\mu, t)$ in the $(\mu, t)$-plane (Subsection 3.2, line 286). -/
theorem contDiff_log_grandCanonicalZ_mu_t {N : ℕ} (hN : 0 < N) (U β : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞ω) fun p : ℝ × ℝ ↦ Real.log (grandCanonicalZ N U p.1 p.2 β) :=
  (contDiff_grandCanonicalZ_mu_t N U β).log fun p ↦ (grandCanonicalZ_pos hN U p.1 p.2 β).ne'

/-- The $3 \times 3$ discrete Laplacian convolution kernel (Subsection 3.2, lines 288–294). -/
def laplacianKernel5 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    match i.1, j.1 with
    | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 1
    | 1, 1 => -4
    | _, _ => 0

@[simp]
theorem laplacianKernel5_apply (i j : Fin 3) :
    laplacianKernel5 i j =
      match i.1, j.1 with
      | 0, 1 | 1, 0 | 1, 2 | 2, 1 => 1
      | 1, 1 => -4
      | _, _ => 0 := by rfl

/-- The 5-point discrete Laplacian filter applied to a function $f : \mathbb{R} \to \mathbb{R} \to
\mathbb{R}$ on a grid of step size $h$ around $(x, y)$. -/
def discreteLaplacian5 (f : ℝ → ℝ → ℝ) (x y h : ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3,
    laplacianKernel5 i j * f (x + ((i : ℝ) - 1) * h) (y + ((j : ℝ) - 1) * h)

theorem discreteLaplacian5_def (f : ℝ → ℝ → ℝ) (x y h : ℝ) :
    discreteLaplacian5 f x y h =
      ∑ i : Fin 3, ∑ j : Fin 3,
        laplacianKernel5 i j * f (x + ((i : ℝ) - 1) * h) (y + ((j : ℝ) - 1) * h) := by rfl

@[simp]
theorem discreteLaplacian5_eq (f : ℝ → ℝ → ℝ) (x y h : ℝ) :
    discreteLaplacian5 f x y h =
      f (x + h) y + f (x - h) y + f x (y + h) + f x (y - h) - 4 * f x y := by
  rw [discreteLaplacian5_def, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, laplacianKernel5_apply]
  ring_nf

/-- Exact identity expressing `discreteLaplacian5 f x y h / h ^ 2` as the sum of centered
second-order differences `NumericalAnalysis.centeredDiffOp 2 1`. -/
theorem discreteLaplacian5_div_sq_eq_centeredDiffOp (f : ℝ → ℝ → ℝ) (x y h : ℝ) :
    discreteLaplacian5 f x y h / h ^ 2 =
      NumericalAnalysis.centeredDiffOp 2 1 h (NumericalAnalysis.gridSample x h (fun u ↦ f u y)) +
        NumericalAnalysis.centeredDiffOp 2 1 h
          (NumericalAnalysis.gridSample y h (fun v ↦ f x v)) := by
  rw [discreteLaplacian5_eq, NumericalAnalysis.centeredDiffOp_two_one,
    NumericalAnalysis.centeredDiffOp_two_one]
  simp only [NumericalAnalysis.gridSample_apply, Int.cast_one, Int.cast_zero, Int.cast_neg,
    one_mul, zero_mul, add_zero, neg_one_mul, ← sub_eq_add_neg, smul_eq_mul]
  ring

private lemma tendsto_centeredDiff_second {u : ℝ → ℝ} {a : ℝ} (hu : ContDiffAt ℝ 2 u a) :
    Filter.Tendsto
      (fun h : ℝ ↦ (u (a + h) - 2 * u a + u (a - h)) / h ^ 2)
      (𝓝[≠] 0) (𝓝 (iteratedDeriv 2 u a)) := by
  have hu' : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) u a := by exact_mod_cast hu
  obtain ⟨U, hU_nhds, hU_cd⟩ := hu'.contDiffOn le_rfl (by simp)
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.mem_nhds_iff.mp hU_nhds
  let d : ℝ := r / 2
  have hd_pos : 0 < d := half_pos hr_pos
  have hd_lt : d < r := half_lt_self hr_pos
  have hsub : Set.Icc (a - d) (a + d) ⊆ Metric.ball a r := fun z hz ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2, hd_lt]
  have hcd : ∀ z ∈ Set.Icc (a - d) (a + d), ContDiffAt ℝ 2 u z := fun z hz ↦ by
    have hcd' : ContDiffAt ℝ ((2 : ℕ) : WithTop ℕ∞) u z :=
      (hU_cd.mono hr_ball).contDiffAt (Metric.isOpen_ball.mem_nhds (hsub hz))
    exact_mod_cast hcd'
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hδ₁_bound⟩ := TauCeti.exists_pos_forall_abs_sub_taylorWithinEval_two_le hcd
    (show 0 < ε / 4 by positivity)
  refine ⟨min d δ₁, lt_min hd_pos hδ₁, fun h hh_ne hh_lt ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hh_lt
  have hh0 : h ≠ 0 := hh_ne
  have hhd : |h| ≤ d := hh_lt.le.trans (min_le_left _ _)
  have hhδ : |h| < δ₁ := hh_lt.trans_le (min_le_right _ _)
  have ha_mem : a ∈ Set.Icc (a - d) (a + d) := ⟨by linarith, by linarith⟩
  have hp_mem : a + h ∈ Set.Icc (a - d) (a + d) := by
    have := abs_le.mp hhd; exact ⟨by linarith, by linarith⟩
  have hm_mem : a - h ∈ Set.Icc (a - d) (a + d) := by
    have := abs_le.mp hhd; exact ⟨by linarith, by linarith⟩
  have hplus := hδ₁_bound a ha_mem (a + h) hp_mem (by simpa [add_sub_cancel_left] using hhδ)
  have hminus := hδ₁_bound a ha_mem (a - h) hm_mem
    (by simpa [sub_sub_cancel_left, abs_neg] using hhδ)
  rw [TauCeti.taylorWithinEval_univ_two] at hplus hminus
  have hid : iteratedDeriv 2 u a = deriv (deriv u) a := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  have herr_id : (u (a + h) - 2 * u a + u (a - h)) - iteratedDeriv 2 u a * h ^ 2 =
      (u (a + h) - (u a + deriv u a * (a + h - a) +
        1 / 2 * deriv (deriv u) a * (a + h - a) ^ 2)) +
      (u (a - h) - (u a + deriv u a * (a - h - a) +
        1 / 2 * deriv (deriv u) a * (a - h - a) ^ 2)) := by
    rw [hid]; ring
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_ne_zero hh0
  rw [Real.dist_eq, show (u (a + h) - 2 * u a + u (a - h)) / h ^ 2 - iteratedDeriv 2 u a =
      ((u (a + h) - 2 * u a + u (a - h)) - iteratedDeriv 2 u a * h ^ 2) / h ^ 2 by
    field_simp [hh0]]
  rw [abs_div, abs_of_pos hh2_pos, div_lt_iff₀ hh2_pos]
  calc |u (a + h) - 2 * u a + u (a - h) - iteratedDeriv 2 u a * h ^ 2|
      ≤ |u (a + h) - (u a + deriv u a * (a + h - a) +
          1 / 2 * deriv (deriv u) a * (a + h - a) ^ 2)| +
        |u (a - h) - (u a + deriv u a * (a - h - a) +
          1 / 2 * deriv (deriv u) a * (a - h - a) ^ 2)| := by rw [herr_id]; exact abs_add_le _ _
    _ ≤ ε / 4 * (a + h - a) ^ 2 + ε / 4 * (a - h - a) ^ 2 := add_le_add hplus hminus
    _ = ε / 2 * h ^ 2 := by ring
    _ < ε * h ^ 2 := by nlinarith

/-- Second-order convergence of the 5-point discrete Laplacian for $C^2$ functions. -/
theorem tendsto_discreteLaplacian5_div_sq {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hx : ContDiffAt ℝ 2 (fun u ↦ f u y) x) (hy : ContDiffAt ℝ 2 (fun v ↦ f x v) y) :
    Filter.Tendsto (fun h : ℝ ↦ discreteLaplacian5 f x y h / h ^ 2) (𝓝[≠] 0)
      (𝓝 (iteratedDeriv 2 (fun u ↦ f u y) x + iteratedDeriv 2 (fun v ↦ f x v) y)) := by
  have hsum := (tendsto_centeredDiff_second hx).add (tendsto_centeredDiff_second hy)
  refine hsum.congr fun h ↦ ?_
  rw [discreteLaplacian5_eq]; ring

/-- Quadratic accuracy $O(h^2)$ of the 5-point discrete Laplacian quotient for $C^4$ functions. -/
theorem isBigO_discreteLaplacian5_div_sq_sub {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hx : ContDiffAt ℝ 4 (fun u ↦ f u y) x) (hy : ContDiffAt ℝ 4 (fun v ↦ f x v) y) :
    (fun h : ℝ ↦ discreteLaplacian5 f x y h / h ^ 2 -
        (iteratedDeriv 2 (fun u ↦ f u y) x + iteratedDeriv 2 (fun v ↦ f x v) y))
      =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 2 := by
  have h1 := NumericalAnalysis.centeredDiffOp_gridSample_sub_isBigO (p := 2) (q := 1)
    (by decide) le_rfl hx
  have h2 := NumericalAnalysis.centeredDiffOp_gridSample_sub_isBigO (p := 2) (q := 1)
    (by decide) le_rfl hy
  refine (h1.add h2).congr' (Filter.Eventually.of_forall fun h ↦ ?_) (Filter.Eventually.of_forall
    fun _ ↦ rfl)
  simp only [discreteLaplacian5_div_sq_eq_centeredDiffOp]; ring

/-- Fourth-order remainder $O(h^4)$ on `𝓝 0` for the unnormalized 5-point discrete Laplacian. -/
theorem isBigO_discreteLaplacian5_sub_sq_mul {f : ℝ → ℝ → ℝ} {x y : ℝ}
    (hx : ContDiffAt ℝ 4 (fun u ↦ f u y) x) (hy : ContDiffAt ℝ 4 (fun v ↦ f x v) y) :
    (fun h : ℝ ↦ discreteLaplacian5 f x y h -
        h ^ 2 * (iteratedDeriv 2 (fun u ↦ f u y) x + iteratedDeriv 2 (fun v ↦ f x v) y))
      =O[𝓝 0] fun h : ℝ ↦ h ^ 4 := by
  obtain ⟨c, hc⟩ := (isBigO_discreteLaplacian5_div_sq_sub hx hy).bound
  rw [Asymptotics.isBigO_iff]; refine ⟨c, ?_⟩
  rw [eventually_nhdsWithin_iff] at hc
  filter_upwards [hc] with h hh
  by_cases h0 : h = 0
  · subst h0; simp [discreteLaplacian5_eq]; ring
  · have hstep := hh h0
    simp only [Real.norm_eq_abs, abs_pow] at hstep ⊢
    have hmul := mul_le_mul_of_nonneg_left hstep (sq_nonneg |h|)
    calc |discreteLaplacian5 f x y h - h ^ 2 * (iteratedDeriv 2 (fun u ↦ f u y) x +
            iteratedDeriv 2 (fun v ↦ f x v) y)|
        = |h| ^ 2 * |discreteLaplacian5 f x y h / h ^ 2 - (iteratedDeriv 2 (fun u ↦ f u y) x +
            iteratedDeriv 2 (fun v ↦ f x v) y)| := by
          rw [← abs_pow, ← abs_mul, mul_sub]; congr 2; field_simp
      _ ≤ |h| ^ 2 * (c * |h| ^ 2) := hmul
      _ = c * |h| ^ 4 := by ring

/-- Consistency of the 5-point discrete Laplacian applied to $\log Z(\mu, t)$ (Subsection 3.2,
line 296). -/
theorem isBigO_discreteLaplacian5_log_grandCanonicalZ {N : ℕ} (hN : 0 < N) (U β μ t : ℝ) :
    (fun h : ℝ ↦ discreteLaplacian5 (fun μ' t' ↦ Real.log (grandCanonicalZ N U μ' t' β)) μ t h /
          h ^ 2 -
        (iteratedDeriv 2 (fun μ' ↦ Real.log (grandCanonicalZ N U μ' t β)) μ +
          iteratedDeriv 2 (fun t' ↦ Real.log (grandCanonicalZ N U μ t' β)) t))
      =O[𝓝[≠] 0] fun h : ℝ ↦ h ^ 2 := by
  have hcd := contDiff_log_grandCanonicalZ_mu_t hN U β
  have hx : ContDiffAt ℝ 4 (fun μ' ↦ Real.log (grandCanonicalZ N U μ' t β)) μ :=
    ((hcd.comp (contDiff_id.prodMk contDiff_const)).of_le le_top).contDiffAt
  have hy : ContDiffAt ℝ 4 (fun t' ↦ Real.log (grandCanonicalZ N U μ t' β)) t :=
    ((hcd.comp (contDiff_const.prodMk contDiff_id)).of_le le_top).contDiffAt
  exact isBigO_discreteLaplacian5_div_sq_sub hx hy

/-- Convergence of the 5-point discrete Laplacian of $\log Z(\mu, t)$ to $\Delta \log Z(\mu, t)$. -/
theorem tendsto_discreteLaplacian5_log_grandCanonicalZ {N : ℕ} (hN : 0 < N) (U β μ t : ℝ) :
    Filter.Tendsto
      (fun h : ℝ ↦ discreteLaplacian5 (fun μ' t' ↦ Real.log (grandCanonicalZ N U μ' t' β)) μ t h /
        h ^ 2)
      (𝓝[≠] 0)
      (𝓝 (iteratedDeriv 2 (fun μ' ↦ Real.log (grandCanonicalZ N U μ' t β)) μ +
        iteratedDeriv 2 (fun t' ↦ Real.log (grandCanonicalZ N U μ t' β)) t)) := by
  have hcd := contDiff_log_grandCanonicalZ_mu_t hN U β
  have hx : ContDiffAt ℝ 2 (fun μ' ↦ Real.log (grandCanonicalZ N U μ' t β)) μ :=
    ((hcd.comp (contDiff_id.prodMk contDiff_const)).of_le le_top).contDiffAt
  have hy : ContDiffAt ℝ 2 (fun t' ↦ Real.log (grandCanonicalZ N U μ t' β)) t :=
    ((hcd.comp (contDiff_const.prodMk contDiff_id)).of_le le_top).contDiffAt
  exact tendsto_discreteLaplacian5_div_sq hx hy

end Papers.arxiv_2106_09324
