module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxime Bombar, Alain Couvreur, "Right-hand
   side decoding of Gabidulin code and applications", arXiv:2112.07322 (v2),
   https://arxiv.org/abs/2112.07322. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.LinearizedGabidulin
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Right-Hand Side Decoding of Gabidulin Codes and Applications: Core Definitions

Core definitions, Welch--Berlekamp linear and nonlinear systems, and interleaved Gabidulin
carriers for Maxime Bombar and Alain Couvreur, *Right-hand side decoding of Gabidulin code and
applications* (`arXiv:2112.07322v2`), formulated directly on canonical `RankMetric` and
`TauCeti` types.
-/

@[expose] public section

noncomputable section

open scoped Matrix
open TauCeti.OreExtension RankMetric

namespace Papers.arxiv_2112_07322

section Interpolation

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]

/-- Predicate stating that a linearized polynomial $P \in \mathcal{L}$ interpolates a vector
$y \in L^n$ at evaluation points $g = (g_1, \dots, g_n) \in L^n$, i.e., $P(g_i) = y_i$ for all
$i$. -/
def IsInterpolator {n : ℕ} (g y : Fin n → L) (P : QPoly K L) : Prop :=
  ∀ i : Fin n, evalQPoly K L P (g i) = y i

/-- Unfolding characterization for `IsInterpolator`. -/
@[simp]
theorem isInterpolator_iff {n : ℕ} {g y : Fin n → L} {P : QPoly K L} :
    IsInterpolator K L g y P ↔ ∀ i : Fin n, evalQPoly K L P (g i) = y i := Iff.rfl

/-- Existence and uniqueness of the lowest-degree interpolator $Y \in \mathcal{L}_{< n}$ for any
vector $y \in L^n$ at $K$-linearly independent evaluation points $g \in L^n$ ($n \le [L:K]$). -/
theorem exists_unique_interpolator_lt [FiniteDimensional K L] {n : ℕ}
    {g : Fin n → L} (hg : LinearIndependent K g) (y : Fin n → L) :
    ∃! Y : QPoly K L, Y ∈ qPolyLT K L n ∧ IsInterpolator K L g y Y := by
  let evLT : qPolyLT K L n →ₗ[L] (Fin n → L) :=
    { toFun := fun P i ↦ evalQPoly K L P.1 (g i)
      map_add' := fun P Q ↦ by ext i; simp
      map_smul' := fun c P ↦ by ext i; simp }
  have hinj : Function.Injective evLT := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro P hP
    rw [LinearMap.mem_ker, funext_iff] at hP
    by_contra hne
    have hn_pos : 0 < n := by
      by_contra hn0
      have hn_eq : n = 0 := by omega
      subst hn_eq
      have hsub : Subsingleton (qPolyLT K L 0) := by
        rw [qPolyLT_zero]
        infer_instance
      exact hne (Subsingleton.elim P 0)
    have hP1_ne : P.1 ≠ 0 := fun h0 ↦ hne (Subtype.ext h0)
    have hdeg : P.1.natDegree < n := (mem_qPolyLT_iff_natDegree_lt K L hn_pos).mp P.2
    have hspan_le : colSupport K L g ≤ LinearMap.ker (evalQPoly K L P.1) := by
      rw [colSupport_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hP i
    have hspan_dim : Module.finrank K (colSupport K L g) = n := by
      rw [colSupport_def, finrank_span_eq_card hg, Fintype.card_fin]
    have hle := LinearMap.finrank_le_finrank_of_injective (Submodule.inclusion_injective hspan_le)
    have hker_le := finrank_ker_evalQPoly_le K L hP1_ne
    omega
  have : FiniteDimensional L (qPolyLT K L n) :=
    LinearEquiv.finiteDimensional (LinearEquiv.ofInjective evLT hinj).symm
  have hfin_dom : Module.finrank L (qPolyLT K L n) = n := finrank_qPolyLT K L n
  have hfin_cod : Module.finrank L (Fin n → L) = n := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hbij : Function.Bijective evLT :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hfin_dom.trans hfin_cod.symm)).mp hinj⟩
  obtain ⟨Y₀, hY₀_eq, hY₀_uniq⟩ := hbij.existsUnique y
  refine ⟨Y₀.1, ⟨Y₀.2, fun i ↦ congrFun hY₀_eq i⟩, ?_⟩
  rintro Y ⟨hY_lt, hY_int⟩
  have hsub : (⟨Y, hY_lt⟩ : qPolyLT K L n) = Y₀ :=
    hY₀_uniq ⟨Y, hY_lt⟩ (funext hY_int)
  exact congrArg Subtype.val hsub

/-- Characterization of $E \circ \Lambda \equiv 0 \pmod{X^{q^m}-X}$ in terms of image and kernel
of the induced $K$-linear maps. -/
theorem evalQPoly_mul_eq_zero_iff (E Λ : QPoly K L) :
    evalQPoly K L (E * Λ) = 0 ↔
      LinearMap.range (evalQPoly K L Λ) ≤ LinearMap.ker (evalQPoly K L E) := by
  rw [map_mul, LinearMap.ext_iff]
  constructor
  · intro h
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker]
    simpa [mul_apply_eq_comp] using h x
  · intro h x
    have hx : evalQPoly K L Λ x ∈ LinearMap.ker (evalQPoly K L E) := h ⟨x, rfl⟩
    rw [LinearMap.mem_ker] at hx
    simpa [mul_apply_eq_comp] using hx

/-- Predicate stating that $\Lambda \in \mathcal{L}$ is a right annihilator of $E$ of $q$-degree
at most $t$: $\Lambda$ is monic (`Λ.leadingCoeff = 1`), $\deg_q(\Lambda) \le t$, and
$E \circ \Lambda \equiv 0 \pmod{X^{q^m}-X}$. -/
def IsRightAnnihilator (E : QPoly K L) (t : ℕ) (Λ : QPoly K L) : Prop :=
  Λ.leadingCoeff = 1 ∧ Λ ∈ qPolyLE K L t ∧ evalQPoly K L (E * Λ) = 0

/-- Unfolding characterization for `IsRightAnnihilator`. -/
@[simp]
theorem isRightAnnihilator_iff {E : QPoly K L} {t : ℕ} {Λ : QPoly K L} :
    IsRightAnnihilator K L E t Λ ↔
      Λ.leadingCoeff = 1 ∧ Λ ∈ qPolyLE K L t ∧ evalQPoly K L (E * Λ) = 0 := Iff.rfl

end Interpolation

section RightWBSystems

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]

/-- Nonlinear right-hand side Welch--Berlekamp system `(1)` (`\eqref{eq:right_wb_nl_system}`):
$(Y \circ \Lambda)(g_i) = (C \circ \Lambda)(g_i)$ for all $i$, $\deg_q \Lambda \le t$, and
$C \in \mathcal{L}_{< k}$ (i.e. $\deg_q C \le k - 1$ for $k \ge 1$). -/
def IsRightWBNLSolution {n : ℕ} (g : Fin n → L) (Y : QPoly K L) (t k : ℕ)
    (Λ C : QPoly K L) : Prop :=
  (∀ i : Fin n, evalQPoly K L (Y * Λ) (g i) = evalQPoly K L (C * Λ) (g i)) ∧
    Λ ∈ qPolyLE K L t ∧ C ∈ qPolyLT K L k

/-- Unfolding characterization for `IsRightWBNLSolution`. -/
@[simp]
theorem isRightWBNLSolution_iff {n : ℕ} {g : Fin n → L} {Y : QPoly K L} {t k : ℕ}
    {Λ C : QPoly K L} :
    IsRightWBNLSolution K L g Y t k Λ C ↔
      (∀ i : Fin n, evalQPoly K L (Y * Λ) (g i) = evalQPoly K L (C * Λ) (g i)) ∧
        Λ ∈ qPolyLE K L t ∧ C ∈ qPolyLT K L k := Iff.rfl

/-- Linearized right-hand side Welch--Berlekamp system `(2)` (`\eqref{eq:right_wb_sl_system}`):
$(Y \circ \Lambda)(g_i) = N(g_i)$ for all $i$, $\deg_q \Lambda \le t$, and
$N \in \mathcal{L}_{< k + t}$ (i.e. $\deg_q N \le k + t - 1$ for $k + t \ge 1$). -/
def IsRightWBSLSolution {n : ℕ} (g : Fin n → L) (Y : QPoly K L) (t k : ℕ)
    (Λ N : QPoly K L) : Prop :=
  (∀ i : Fin n, evalQPoly K L (Y * Λ) (g i) = evalQPoly K L N (g i)) ∧
    Λ ∈ qPolyLE K L t ∧ N ∈ qPolyLT K L (k + t)

/-- Unfolding characterization for `IsRightWBSLSolution`. -/
@[simp]
theorem isRightWBSLSolution_iff {n : ℕ} {g : Fin n → L} {Y : QPoly K L} {t k : ℕ}
    {Λ N : QPoly K L} :
    IsRightWBSLSolution K L g Y t k Λ N ↔
      (∀ i : Fin n, evalQPoly K L (Y * Λ) (g i) = evalQPoly K L N (g i)) ∧
        Λ ∈ qPolyLE K L t ∧ N ∈ qPolyLT K L (k + t) := Iff.rfl

end RightWBSystems

section InterleavedDefs

variable (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]

/-- The $u$-interleaved Gabidulin code
$I\mathscr{G}_{u,k}(\mathbf{g}) \le \mathcal{M}_{u \times n}(L)$
consisting of $u \times n$ matrices over $L$ whose rows belong to $\mathscr{G}_k(\mathbf{g})$. -/
def interleavedGabidulinCode (u : ℕ) {n : ℕ} (g : Fin n → L) (k : ℕ) :
    Submodule L (Matrix (Fin u) (Fin n) L) where
  carrier := {C | ∀ i : Fin u, C i ∈ gabidulinCode K g k}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' := fun h₁ h₂ i ↦ Submodule.add_mem _ (h₁ i) (h₂ i)
  smul_mem' := fun a _ h i ↦ Submodule.smul_mem _ a (h i)

/-- Membership characterization for `interleavedGabidulinCode`. -/
@[simp]
theorem mem_interleavedGabidulinCode_iff {u n : ℕ} {g : Fin n → L} {k : ℕ}
    {C : Matrix (Fin u) (Fin n) L} :
    C ∈ interleavedGabidulinCode K L u g k ↔ ∀ i : Fin u, C i ∈ gabidulinCode K g k :=
  Iff.rfl

/-- Column-vector linearized polynomial evaluation map
$(\mathcal{L}_{< k})^u \to_L \mathcal{M}_{u \times n}(L)$ sending
$\mathbf{\Gamma} = (C^{(1)}, \dots, C^{(u)})^\top$ to
$(\mathbf{\Gamma}(g_1), \dots, \mathbf{\Gamma}(g_n))$. -/
def interleavedGabidulinEvalMap (u : ℕ) {n : ℕ} (g : Fin n → L) (k : ℕ) :
    (Fin u → qPolyLT K L k) →ₗ[L] Matrix (Fin u) (Fin n) L where
  toFun Γ := Matrix.of fun i j ↦ evalQPoly K L (Γ i).1 (g j)
  map_add' Γ₁ Γ₂ := by ext i j; simp
  map_smul' a Γ := by ext i j; simp

/-- Entry evaluation of `interleavedGabidulinEvalMap`. -/
@[simp]
theorem interleavedGabidulinEvalMap_apply {u n : ℕ} (g : Fin n → L) (k : ℕ)
    (Γ : Fin u → qPolyLT K L k) (i : Fin u) (j : Fin n) :
    interleavedGabidulinEvalMap K L u g k Γ i j = evalQPoly K L (Γ i).1 (g j) := rfl

/-- The range of `interleavedGabidulinEvalMap` coincides with `interleavedGabidulinCode`. -/
theorem range_interleavedGabidulinEvalMap (u : ℕ) {n : ℕ} (g : Fin n → L) (k : ℕ) :
    LinearMap.range (interleavedGabidulinEvalMap K L u g k) =
      interleavedGabidulinCode K L u g k := by
  ext C
  simp only [LinearMap.mem_range, mem_interleavedGabidulinCode_iff,
    mem_gabidulinCode_iff_qPolyLT K L]
  constructor
  · rintro ⟨Γ, rfl⟩ i
    exact ⟨(Γ i).1, (Γ i).2, fun j ↦ rfl⟩
  · intro h
    choose P hP_lt hP_eq using h
    refine ⟨fun i ↦ ⟨P i, hP_lt i⟩, ?_⟩
    ext i j
    exact hP_eq i j

/-- For $u = 1$, `interleavedGabidulinCode` recovers `RankMetric.gabidulinCode` via the first
row. -/
theorem mem_interleavedGabidulinCode_one_iff {n : ℕ} {g : Fin n → L} {k : ℕ}
    {C : Matrix (Fin 1) (Fin n) L} :
    C ∈ interleavedGabidulinCode K L 1 g k ↔ C 0 ∈ gabidulinCode K g k := by
  simp [Fin.forall_fin_one]

/-- Row-wise basis extension matrix
$\mathrm{Ext}_{\mathscr{B}}(\mathbf{E}) \in \mathcal{M}_{(u \times \kappa) \times n}(K)$
obtained by extending every row of $\mathbf{E} \in \mathcal{M}_{u \times n}(L)$ in a
$K$-basis $\mathscr{B}$ of $L$. -/
def interleavedExtMatrix {u n : ℕ} {κ : Type*} (B : Module.Basis κ K L)
    (E : Matrix (Fin u) (Fin n) L) : Matrix (Fin u × κ) (Fin n) K :=
  Matrix.of fun p j ↦ extMatrix K L B (E p.1) p.2 j

omit [Fintype K] in
/-- Entry evaluation of `interleavedExtMatrix`. -/
@[simp]
theorem interleavedExtMatrix_apply {u n : ℕ} {κ : Type*} (B : Module.Basis κ K L)
    (E : Matrix (Fin u) (Fin n) L) (i : Fin u) (r : κ) (j : Fin n) :
    interleavedExtMatrix K L B E (i, r) j = B.repr (E i j) r := rfl

/-- Basis-independent $K$-rank weight of a matrix $\mathbf{E} \in \mathcal{M}_{u \times n}(L)$,
defined as the $K$-dimension of the joint row support
$\bigsqcup_{i} \mathrm{RowSupp}_K(\mathbf{e}^{(i)})$. -/
def interleavedRankWeight {u n : ℕ} (E : Matrix (Fin u) (Fin n) L) : ℕ :=
  Module.finrank K (iSup (α := Submodule K (Fin n → K)) fun i : Fin u ↦ rowSupport K L (E i))

omit [Fintype K] in
/-- Definition equation for `interleavedRankWeight`. -/
theorem interleavedRankWeight_def {u n : ℕ} (E : Matrix (Fin u) (Fin n) L) :
    interleavedRankWeight K L E =
      Module.finrank K
        (iSup (α := Submodule K (Fin n → K)) fun i : Fin u ↦ rowSupport K L (E i)) := rfl

/-- Interleaved nonlinear right-hand side Welch--Berlekamp system `(4)`
(`\eqref{eq:interleaved_right_wb_nl_system}`). -/
def IsInterleavedRightWBNLSolution {u n : ℕ} (g : Fin n → L)
    (Y : Fin u → QPoly K L) (t k : ℕ)
    (Λ : QPoly K L) (C : Fin u → QPoly K L) : Prop :=
  (∀ (i : Fin u) (j : Fin n),
    evalQPoly K L ((Y i) * Λ) (g j) = evalQPoly K L ((C i) * Λ) (g j)) ∧
    Λ ∈ qPolyLE K L t ∧ ∀ i : Fin u, C i ∈ qPolyLT K L k

/-- Unfolding characterization for `IsInterleavedRightWBNLSolution`. -/
@[simp]
theorem isInterleavedRightWBNLSolution_iff {u n : ℕ} {g : Fin n → L}
    {Y : Fin u → QPoly K L} {t k : ℕ} {Λ : QPoly K L} {C : Fin u → QPoly K L} :
    IsInterleavedRightWBNLSolution K L g Y t k Λ C ↔
      (∀ (i : Fin u) (j : Fin n),
        evalQPoly K L ((Y i) * Λ) (g j) = evalQPoly K L ((C i) * Λ) (g j)) ∧
        Λ ∈ qPolyLE K L t ∧ ∀ i : Fin u, C i ∈ qPolyLT K L k := Iff.rfl

/-- Interleaved linearized right-hand side Welch--Berlekamp system `(5)`
(`\eqref{eq:interleaved_right_wb_system}`). -/
def IsInterleavedRightWBSLSolution {u n : ℕ} (g : Fin n → L)
    (Y : Fin u → QPoly K L) (t k : ℕ)
    (Λ : QPoly K L) (N : Fin u → QPoly K L) : Prop :=
  (∀ (i : Fin u) (j : Fin n),
    evalQPoly K L ((Y i) * Λ) (g j) = evalQPoly K L (N i) (g j)) ∧
    Λ ∈ qPolyLE K L t ∧ ∀ i : Fin u, N i ∈ qPolyLT K L (k + t)

/-- Unfolding characterization for `IsInterleavedRightWBSLSolution`. -/
@[simp]
theorem isInterleavedRightWBSLSolution_iff {u n : ℕ} {g : Fin n → L}
    {Y : Fin u → QPoly K L} {t k : ℕ} {Λ : QPoly K L} {N : Fin u → QPoly K L} :
    IsInterleavedRightWBSLSolution K L g Y t k Λ N ↔
      (∀ (i : Fin u) (j : Fin n),
        evalQPoly K L ((Y i) * Λ) (g j) = evalQPoly K L (N i) (g j)) ∧
        Λ ∈ qPolyLE K L t ∧ ∀ i : Fin u, N i ∈ qPolyLT K L (k + t) := Iff.rfl

end InterleavedDefs

end Papers.arxiv_2112_07322
