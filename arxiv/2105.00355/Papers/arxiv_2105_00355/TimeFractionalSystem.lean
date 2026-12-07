module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nelson Faustino, "On fractional
   semidiscrete Dirac operators of L\'evy-Leblond type", arXiv:2105.00355,
   https://arxiv.org/abs/2105.00355, DOI: https://doi.org/10.1002/mana.202100234. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_00355.RiemannLiouville
public import Papers.arxiv_2105_00355.TimeFractionalDirac
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Time-Fractional Semidiscrete Dirac Operators and Coupled Systems

Semidiscrete Lévy–Leblond Dirac operator ${}_\theta\mathcal{D}_{h,t}$, time-fractional
regularization ${}_\theta\mathbb{D}_{h,t}^\beta$, heat operators
$e^{-i\theta}\partial_t - \Delta_h$ and $-e^{-i\theta\beta}\mathbb{D}_t^\beta - \Delta_h$,
operator-square factorizations, Fourier multiplier intertwining, and Theorem 3.1 / Remark 3.1
from Sections 3.1–3.2 of Nelson Faustino (`arXiv:2105.00355v2`), under standard Lean axioms.

## Formalization Notes

None (line 456 writes $-e^{-i\theta\beta}\partial_t - \Delta_h$ in prose where line 472 has
$-e^{-i\theta\beta}\mathbb{D}_t^\beta - \Delta_h$).
-/

public section
open scoped ComplexConjugate Topology ENNReal NNReal ContDiff
namespace Papers.arxiv_2105_00355

open MeasureTheory Filter Set

private abbrev Rn (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev Lat (n : ℕ) (h : ℝ) := latticeSubgroup n h
private abbrev ClS (n : ℕ) := ClComplex (n + 1) (n + 1)
private noncomputable abbrev fPhase {n : ℕ} {h : ℝ} (x : Lat n h) (ξ : Rn n) : ℂ :=
  Complex.exp (Complex.I * (@inner ℝ (Rn n) _ (x : Rn n) ξ : ℂ))

/-! ### 1. Semidiscrete and Time-Fractional Operators -/

/-- Semidiscrete Dirac operator ${}_\theta\mathcal{D}_{h,t}\Psi = D_h\Psi +
\mathfrak{f}\partial_t\Psi + \mathfrak{f}^\dagger e^{-i\theta}\Psi$. -/
noncomputable def semidiscreteDirac {n : ℕ} (h θ : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1))
    (x : latticeSubgroup n h) (t : ℝ) : ClComplex (n + 1) (n + 1) :=
  discreteDirac h (fun y ↦ Ψ y t) x + wittF n * deriv (Ψ x) t +
    wittFDag n * (Complex.exp (-Complex.I * θ) • Ψ x t)

theorem semidiscreteDirac_def {n : ℕ} (h θ : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h)
    (t : ℝ) : semidiscreteDirac h θ Ψ x t = discreteDirac h (fun y ↦ Ψ y t) x +
      wittF n * deriv (Ψ x) t + wittFDag n * (Complex.exp (-Complex.I * θ) • Ψ x t) := by rfl

@[simp, grind =] theorem semidiscreteDirac_apply {n : ℕ} (h θ : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h)
    (t : ℝ) : semidiscreteDirac h θ Ψ x t = discreteDirac h (fun y ↦ Ψ y t) x +
      wittF n * deriv (Ψ x) t + wittFDag n * (Complex.exp (-Complex.I * θ) • Ψ x t) := by rfl

/-- Time-fractional semidiscrete Dirac operator ${}_\theta\mathbb{D}_{h,t}^\beta\Psi =
D_h\Psi - \mathfrak{f} e^{i\theta(1-\beta)}\mathbb{D}_t^\beta\Psi +
\mathfrak{f}^\dagger e^{-i\theta}\Psi$. -/
noncomputable def timeFractionalDirac {n : ℕ} (h θ β : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1))
    (x : latticeSubgroup n h) (t : ℝ) : ClComplex (n + 1) (n + 1) :=
  discreteDirac h (fun y ↦ Ψ y t) x -
    wittF n * (Complex.exp (Complex.I * θ * (1 - β)) • riemannLiouvilleRight β (Ψ x) t) +
    wittFDag n * (Complex.exp (-Complex.I * θ) • Ψ x t)

theorem timeFractionalDirac_def {n : ℕ} (h θ β : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h)
    (t : ℝ) : timeFractionalDirac h θ β Ψ x t = discreteDirac h (fun y ↦ Ψ y t) x -
      wittF n * (Complex.exp (Complex.I * θ * (1 - β)) • riemannLiouvilleRight β (Ψ x) t) +
      wittFDag n * (Complex.exp (-Complex.I * θ) • Ψ x t) := by rfl

@[simp, grind =] theorem timeFractionalDirac_apply {n : ℕ} (h θ β : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h)
    (t : ℝ) : timeFractionalDirac h θ β Ψ x t = discreteDirac h (fun y ↦ Ψ y t) x -
      wittF n * (Complex.exp (Complex.I * θ * (1 - β)) • riemannLiouvilleRight β (Ψ x) t) +
      wittFDag n * (Complex.exp (-Complex.I * θ) • Ψ x t) := by rfl

/-- Semidiscrete heat operator $(e^{-i\theta}\partial_t - \Delta_h)\Phi$. -/
noncomputable def semidiscreteHeatOp {n : ℕ} (h θ : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (Φ : latticeSubgroup n h → ℝ → E)
    (x : latticeSubgroup n h) (t : ℝ) : E :=
  Complex.exp (-Complex.I * θ) • deriv (Φ x) t - discreteLaplacian h (fun y ↦ Φ y t) x

theorem semidiscreteHeatOp_def {n : ℕ} (h θ : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (Φ : latticeSubgroup n h → ℝ → E)
    (x : latticeSubgroup n h) (t : ℝ) : semidiscreteHeatOp h θ Φ x t =
      Complex.exp (-Complex.I * θ) • deriv (Φ x) t -
        discreteLaplacian h (fun y ↦ Φ y t) x := by rfl

@[simp, grind =] theorem semidiscreteHeatOp_apply {n : ℕ} (h θ : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (Φ : latticeSubgroup n h → ℝ → E) (x : latticeSubgroup n h) (t : ℝ) :
    semidiscreteHeatOp h θ Φ x t = Complex.exp (-Complex.I * θ) • deriv (Φ x) t -
      discreteLaplacian h (fun y ↦ Φ y t) x := by rfl

/-- Time-fractional heat operator $(-e^{-i\theta\beta}\mathbb{D}_t^\beta - \Delta_h)\Phi$. -/
noncomputable def timeFractionalHeatOp {n : ℕ} (h θ β : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (Φ : latticeSubgroup n h → ℝ → E)
    (x : latticeSubgroup n h) (t : ℝ) : E :=
  -(Complex.exp (-Complex.I * (θ * β)) • riemannLiouvilleRight β (Φ x) t) -
    discreteLaplacian h (fun y ↦ Φ y t) x

theorem timeFractionalHeatOp_def {n : ℕ} (h θ β : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (Φ : latticeSubgroup n h → ℝ → E)
    (x : latticeSubgroup n h) (t : ℝ) : timeFractionalHeatOp h θ β Φ x t =
      -(Complex.exp (-Complex.I * (θ * β)) • riemannLiouvilleRight β (Φ x) t) -
        discreteLaplacian h (fun y ↦ Φ y t) x := by rfl

@[simp, grind =] theorem timeFractionalHeatOp_apply {n : ℕ} (h θ β : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    (Φ : latticeSubgroup n h → ℝ → E) (x : latticeSubgroup n h) (t : ℝ) :
    timeFractionalHeatOp h θ β Φ x t =
      -(Complex.exp (-Complex.I * (θ * β)) • riemannLiouvilleRight β (Φ x) t) -
        discreteLaplacian h (fun y ↦ Φ y t) x := by rfl

/-- Specialization at $\beta = 1$: ${}_\theta\mathbb{D}_{h,t}^1 = {}_\theta\mathcal{D}_{h,t}$ and
$-e^{-i\theta}\mathbb{D}_t^1 - \Delta_h = e^{-i\theta}\partial_t - \Delta_h$. -/
theorem timeFractionalDirac_one {n : ℕ} (h θ : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)) (x : latticeSubgroup n h)
    (t : ℝ) : timeFractionalDirac h θ 1 Ψ x t = semidiscreteDirac h θ Ψ x t := by
  simp [sub_eq_add_neg]

theorem timeFractionalHeatOp_one {n : ℕ} (h θ : ℝ) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] (Φ : latticeSubgroup n h → ℝ → E)
    (x : latticeSubgroup n h) (t : ℝ) :
    timeFractionalHeatOp h θ 1 Φ x t = semidiscreteHeatOp h θ Φ x t := by simp

/-! ### 2. Riemann–Liouville Regularity and Operator Linearization -/

/-- Pointwise regularity at $t$ guaranteeing integer-order differentiability and local
fractional-integral integrability for linearity and continuous linear intertwining of
`riemannLiouvilleRight β`. -/
def IsRiemannLiouvilleRegularAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (f : ℝ → E) (t : ℝ) : Prop :=
  ((Nat.ceil β : ℝ) = β → ContDiffAt ℝ (Nat.ceil β) f t) ∧
  ((Nat.ceil β : ℝ) ≠ β → (∀ᶠ τ in 𝓝 t, IntegrableOn
    (fun s ↦ gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • f s) (Ioi τ)) ∧ ContDiffAt ℝ
    (Nat.ceil β) (fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • f s) t)

theorem isRiemannLiouvilleRegularAt_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℝ} {f : ℝ → E} {t : ℝ} : IsRiemannLiouvilleRegularAt β f t ↔
      (((Nat.ceil β : ℝ) = β → ContDiffAt ℝ (Nat.ceil β) f t) ∧
      ((Nat.ceil β : ℝ) ≠ β → (∀ᶠ τ in 𝓝 t, IntegrableOn
        (fun s ↦ gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • f s) (Ioi τ)) ∧ ContDiffAt ℝ
        (Nat.ceil β)
        (fun τ ↦ ∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • f s) t)) :=
  Iff.rfl

/-- Closure properties of `IsRiemannLiouvilleRegularAt` (zero, sums, CLMs, scalars, sub). -/
theorem isRiemannLiouvilleRegularAt_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (β : ℝ) (t : ℝ) : IsRiemannLiouvilleRegularAt β (fun _ ↦ (0 : E)) t :=
  ⟨fun _ ↦ contDiffAt_const, fun _ ↦ ⟨.of_forall fun _ ↦ by simp, by
    simpa using (contDiffAt_const : ContDiffAt ℝ (Nat.ceil β) (fun _ : ℝ ↦ (0 : E)) t)⟩⟩

theorem IsRiemannLiouvilleRegularAt.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : ℝ} {f g : ℝ → E} {t : ℝ} (hf : IsRiemannLiouvilleRegularAt β f t)
    (hg : IsRiemannLiouvilleRegularAt β g t) :
    IsRiemannLiouvilleRegularAt β (fun s ↦ f s + g s) t :=
  ⟨fun hk ↦ (hf.1 hk).add (hg.1 hk), fun hk ↦ by
    obtain ⟨hfi, hfc⟩ := hf.2 hk; obtain ⟨hgi, hgc⟩ := hg.2 hk
    refine ⟨by
      filter_upwards [hfi, hgi] with τ a b
      exact (a.add b).congr_fun (fun _ _ ↦ (smul_add _ _ _).symm) measurableSet_Ioi,
      (hfc.add hgc).congr_of_eventuallyEq <| by
        filter_upwards [hfi, hgi] with τ a b
        simp_rw [smul_add]; exact integral_add a b⟩⟩

theorem IsRiemannLiouvilleRegularAt.sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {β : ℝ} {F : ι → ℝ → E} {t : ℝ}
    (hF : ∀ i ∈ s, IsRiemannLiouvilleRegularAt β (F i) t) :
    IsRiemannLiouvilleRegularAt β (fun τ ↦ ∑ i ∈ s, F i τ) t := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isRiemannLiouvilleRegularAt_zero β t
  | insert i₀ s hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]; exact (hF i₀ (Finset.mem_insert_self i₀ s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

theorem IsRiemannLiouvilleRegularAt.comp_clm {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
    [CompleteSpace F] (L : E →L[ℂ] F) {β : ℝ} {f : ℝ → E} {t : ℝ}
    (hf : IsRiemannLiouvilleRegularAt β f t) :
    IsRiemannLiouvilleRegularAt β (fun s ↦ L (f s)) t :=
  ⟨fun hk ↦ (L.restrictScalars ℝ).contDiff.comp_contDiffAt t (hf.1 hk), fun hk ↦ by
    obtain ⟨hfi, hfc⟩ := hf.2 hk; let Lℝ : E →L[ℝ] F := L.restrictScalars ℝ
    refine ⟨by
      filter_upwards [hfi] with τ a
      exact IntegrableOn.congr_fun
        (Lℝ.integrable_comp a) (fun _ _ ↦ by simp [Lℝ, map_smul]) measurableSet_Ioi,
      (Lℝ.contDiff.comp_contDiffAt t hfc).congr_of_eventuallyEq <| by
        filter_upwards [hfi] with τ a
        simpa [Lℝ, Function.comp_def] using Lℝ.integral_comp_comm a⟩⟩

theorem IsRiemannLiouvilleRegularAt.const_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace ℂ E] [SMulCommClass ℝ ℂ E] {β : ℝ} (c : ℂ) {f : ℝ → E}
    {t : ℝ} (hf : IsRiemannLiouvilleRegularAt β f t) :
    IsRiemannLiouvilleRegularAt β (fun s ↦ c • f s) t :=
  ⟨fun hk ↦ (hf.1 hk).const_smul c, fun hk ↦ by
    obtain ⟨hfi, hfc⟩ := hf.2 hk
    refine ⟨by
      filter_upwards [hfi] with τ a
      exact IntegrableOn.congr_fun (a.smul c)
        (fun _ _ ↦ smul_comm _ _ _) measurableSet_Ioi,
      (hfc.const_smul c).congr_of_eventuallyEq <| by
        filter_upwards [hfi] with τ _
        simp_rw [smul_comm (gelfandShilov ((Nat.ceil β : ℝ) - β) (_ - τ)) c (f _)]
        exact integral_smul c _⟩⟩

theorem IsRiemannLiouvilleRegularAt.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [SMulCommClass ℝ ℂ E] {β : ℝ} {f : ℝ → E} {t : ℝ}
    (hf : IsRiemannLiouvilleRegularAt β f t) :
    IsRiemannLiouvilleRegularAt β (fun s ↦ -f s) t := by simpa using hf.const_smul (-1 : ℂ)

theorem IsRiemannLiouvilleRegularAt.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [SMulCommClass ℝ ℂ E] {β : ℝ} {f g : ℝ → E} {t : ℝ}
    (hf : IsRiemannLiouvilleRegularAt β f t) (hg : IsRiemannLiouvilleRegularAt β g t) :
    IsRiemannLiouvilleRegularAt β (fun s ↦ f s - g s) t := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- Linearity and CLM intertwining of `riemannLiouvilleRight` under
`IsRiemannLiouvilleRegularAt`. -/
theorem riemannLiouvilleRight_add_of_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {β : ℝ} {f g : ℝ → E} {t : ℝ} (hf : IsRiemannLiouvilleRegularAt β f t)
    (hg : IsRiemannLiouvilleRegularAt β g t) : riemannLiouvilleRight β (fun s ↦ f s + g s) t =
      riemannLiouvilleRight β f t + riemannLiouvilleRight β g t :=
  riemannLiouvilleRight_add hf.1 hg.1 hf.2 hg.2

theorem riemannLiouvilleRight_sub_of_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] [SMulCommClass ℝ ℂ E] {β : ℝ} {f g : ℝ → E} {t : ℝ}
    (hf : IsRiemannLiouvilleRegularAt β f t) (hg : IsRiemannLiouvilleRegularAt β g t) :
    riemannLiouvilleRight β (fun s ↦ f s - g s) t =
      riemannLiouvilleRight β f t - riemannLiouvilleRight β g t := by
  simp_rw [sub_eq_add_neg]; rw [riemannLiouvilleRight_add_of_regular hf hg.neg,
    show (fun s ↦ -g s) = fun s ↦ (-1 : ℂ) • g s from funext fun _ ↦ (neg_one_smul ℂ _).symm,
    riemannLiouvilleRight_const_smul, neg_one_smul]

theorem riemannLiouvilleRight_sum_of_regular {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedSpace ℂ E] {ι : Type*} (s : Finset ι) {β : ℝ} {F : ι → ℝ → E} {t : ℝ}
    (hF : ∀ i ∈ s, IsRiemannLiouvilleRegularAt β (F i) t) :
    riemannLiouvilleRight β (fun τ ↦ ∑ i ∈ s, F i τ) t =
      ∑ i ∈ s, riemannLiouvilleRight β (F i) t := by
  classical
  induction s using Finset.induction with
  | empty => simp [riemannLiouvilleRight_def]
  | insert i₀ s hi₀ ih =>
    simp_rw [Finset.sum_insert hi₀]; rw [riemannLiouvilleRight_add_of_regular
      (hF i₀ (Finset.mem_insert_self i₀ s)) (.sum s fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)]

theorem map_riemannLiouvilleRight_of_regular {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ F] [CompleteSpace F]
    (L : E →L[ℂ] F) {β : ℝ} {f : ℝ → E} {t : ℝ} (hf : IsRiemannLiouvilleRegularAt β f t) :
    L (riemannLiouvilleRight β f t) = riemannLiouvilleRight β (fun s ↦ L (f s)) t :=
  ContinuousLinearMap.map_riemannLiouvilleRight L hf.1 hf.2

/-- Equivalence between `IsRiemannLiouvilleRegularAt` on `Ψ` and on its four Witt components. -/
theorem isRiemannLiouvilleRegularAt_of_wittComp {n : ℕ} {β : ℝ}
    {Ψ : ℝ → ClComplex (n + 1) (n + 1)} {t : ℝ}
    (hcomp : ∀ m : Fin 4, IsRiemannLiouvilleRegularAt β (fun s ↦ wittComp n m (Ψ s)) t) :
    IsRiemannLiouvilleRegularAt β Ψ t := by
  rw [show Ψ = fun s ↦ embedSpatialCLM n (wittComp n 0 (Ψ s)) +
      clMulLeftCLM (wittF n) (embedSpatialCLM n (wittComp n 1 (Ψ s))) +
      clMulLeftCLM (wittFDag n) (embedSpatialCLM n (wittComp n 2 (Ψ s))) +
      clMulLeftCLM (wittF n * wittFDag n) (embedSpatialCLM n (wittComp n 3 (Ψ s))) from
    funext fun s ↦ by simpa [embedSpatialCLM_apply, clMulLeftCLM_apply] using wittAnsatz_eq n (Ψ s)]
  exact (((((hcomp 0).comp_clm _).add (((hcomp 1).comp_clm _).comp_clm _)).add
    (((hcomp 2).comp_clm _).comp_clm _)).add (((hcomp 3).comp_clm _).comp_clm _))

theorem IsRiemannLiouvilleRegularAt.wittComp {n : ℕ} {β : ℝ}
    {Ψ : ℝ → ClComplex (n + 1) (n + 1)} {t : ℝ} (hΨ : IsRiemannLiouvilleRegularAt β Ψ t)
    (m : Fin 4) : IsRiemannLiouvilleRegularAt β (fun s ↦ wittComp n m (Ψ s)) t := by
  simpa [wittCompCLM_apply] using hΨ.comp_clm (wittCompCLM n m)

private lemma hasDerivAt_mul_left {n : ℕ} (a : ClS n) {f : ℝ → ClS n} {f' : ClS n} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s ↦ a * f s) (a * f') t := by
  simpa [Function.comp_def, clMulLeftCLM_apply] using
    ((clMulLeftCLM a).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_discreteDirac {n : ℕ} (h : ℝ) {Ψ : Lat n h → ℝ → ClS n} {x : Lat n h}
    {t : ℝ} (hdiff : DifferentiableAt ℝ (Ψ x) t ∧ ∀ j : Fin n, DifferentiableAt ℝ
      (Ψ (x + latticeStep n h j)) t ∧ DifferentiableAt ℝ (Ψ (x - latticeStep n h j)) t) :
    HasDerivAt (fun s ↦ discreteDirac h (fun y ↦ Ψ y s) x)
      (discreteDirac h (fun y ↦ deriv (Ψ y) t) x) t := by
  have hd_neg (j : Fin n) := hasDerivAt_mul_left (embedSpatial n (eSpatialNeg n j))
    (((hdiff.2 j).1.hasDerivAt.fun_sub (hdiff.2 j).2.hasDerivAt).fun_const_smul (2 * h : ℂ)⁻¹)
  have hd_pos (j : Fin n) := hasDerivAt_mul_left (embedSpatial n (eSpatialPos n j))
    ((((hdiff.1.hasDerivAt.fun_const_smul (2 : ℂ)).fun_sub (hdiff.2 j).1.hasDerivAt).fun_sub
      (hdiff.2 j).2.hasDerivAt).fun_const_smul (2 * h : ℂ)⁻¹)
  rw [show (fun s ↦ discreteDirac h (fun y ↦ Ψ y s) x) = fun s ↦ _ from
      funext fun s ↦ discreteDirac_def h _ x, discreteDirac_def]
  exact (HasDerivAt.fun_sum fun j _ ↦ hd_neg j).fun_add (HasDerivAt.fun_sum fun j _ ↦ hd_pos j)

/-- Commutation of `discreteDirac` with `deriv` and `riemannLiouvilleRight β` on `x`. -/
theorem discreteDirac_deriv {n : ℕ} (h : ℝ)
    {Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)} {x : latticeSubgroup n h} {t : ℝ}
    (hdiff : DifferentiableAt ℝ (Ψ x) t ∧ ∀ j : Fin n, DifferentiableAt ℝ
      (Ψ (x + latticeStep n h j)) t ∧ DifferentiableAt ℝ (Ψ (x - latticeStep n h j)) t) :
    discreteDirac h (fun y ↦ deriv (Ψ y) t) x =
      deriv (fun s ↦ discreteDirac h (fun y ↦ Ψ y s) x) t :=
  (hasDerivAt_discreteDirac h hdiff).deriv.symm

theorem discreteDirac_riemannLiouvilleRight {n : ℕ} (h β : ℝ)
    {Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)} {x : latticeSubgroup n h} {t : ℝ}
    (hreg : IsRiemannLiouvilleRegularAt β (Ψ x) t ∧ ∀ j : Fin n,
      IsRiemannLiouvilleRegularAt β (Ψ (x + latticeStep n h j)) t ∧
      IsRiemannLiouvilleRegularAt β (Ψ (x - latticeStep n h j)) t) :
    discreteDirac h (fun y ↦ riemannLiouvilleRight β (Ψ y) t) x =
      riemannLiouvilleRight β (fun s ↦ discreteDirac h (fun y ↦ Ψ y s) x) t := by
  let LN (j : Fin n) := clMulLeftCLM (embedSpatial n (eSpatialNeg n j))
  let LP (j : Fin n) := clMulLeftCLM (embedSpatial n (eSpatialPos n j))
  have hrn (j : Fin n) := ((hreg.2 j).1.sub (hreg.2 j).2).const_smul (2 * h : ℂ)⁻¹
  have hrp (j : Fin n) :=
    (((hreg.1.const_smul 2).sub (hreg.2 j).1).sub (hreg.2 j).2).const_smul (2 * h : ℂ)⁻¹
  have hcn (j : Fin n) := (hrn j).comp_clm (LN j); have hcp (j : Fin n) := (hrp j).comp_clm (LP j)
  rw [show (fun s ↦ discreteDirac h (fun y ↦ Ψ y s) x) = fun s ↦ (∑ j : Fin n, LN j
      ((2 * h : ℂ)⁻¹ • (Ψ (x + latticeStep n h j) s - Ψ (x - latticeStep n h j) s))) +
      ∑ j : Fin n, LP j ((2 * h : ℂ)⁻¹ • ((2 : ℂ) • Ψ x s - Ψ (x + latticeStep n h j) s -
      Ψ (x - latticeStep n h j) s)) from funext fun s ↦ by
      rw [discreteDirac_def]; simp [LN, LP, clMulLeftCLM_apply],
    riemannLiouvilleRight_add_of_regular (.sum _ fun j _ ↦ hcn j) (.sum _ fun j _ ↦ hcp j),
    riemannLiouvilleRight_sum_of_regular _ (fun j _ ↦ hcn j),
    riemannLiouvilleRight_sum_of_regular _ (fun j _ ↦ hcp j), discreteDirac_def]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ ?_
  · rw [← map_riemannLiouvilleRight_of_regular (LN j) (hrn j), riemannLiouvilleRight_const_smul,
      riemannLiouvilleRight_sub_of_regular (hreg.2 j).1 (hreg.2 j).2, clMulLeftCLM_apply]
  · rw [← map_riemannLiouvilleRight_of_regular (LP j) (hrp j), riemannLiouvilleRight_const_smul,
      riemannLiouvilleRight_sub_of_regular ((hreg.1.const_smul 2).sub (hreg.2 j).1) (hreg.2 j).2,
      riemannLiouvilleRight_sub_of_regular (hreg.1.const_smul 2) (hreg.2 j).1,
      riemannLiouvilleRight_const_smul, clMulLeftCLM_apply]

/-! ### 3. Square Factorizations of ${}_\theta\mathcal{D}_{h,t}$ and
${}_\theta\mathbb{D}_{h,t}^\beta$ -/

private lemma discreteDirac_witt_smul {n : ℕ} (h : ℝ) (w : ClS n)
    (hw : ∀ Φ : Lat n h → ClS n, ∀ x, w * discreteDirac h Φ x =
      -discreteDirac h (fun y ↦ w * Φ y) x) (c : ℂ) (Φ : Lat n h → ClS n) (x : Lat n h) :
    discreteDirac h (fun y ↦ w * (c • Φ y)) x = -(w * (c • discreteDirac h Φ x)) := by
  have h1 := hw (fun y ↦ c • Φ y) x; rw [discreteDirac_smul] at h1
  exact neg_eq_iff_eq_neg.mp h1.symm

private lemma witt_anticomm_smul {n : ℕ} (a : ℂ) (v : ClS n) :
    a • ((wittF n * wittFDag n) * v) + a • ((wittFDag n * wittF n) * v) = a • v := by
  rw [← smul_add, ← add_mul, wittF_mul_wittFDag_add, one_mul]

/-- Algebraic-differential square factorization
$({}_\theta\mathcal{D}_{h,t})^2 \Psi = (e^{-i\theta}\partial_t - \Delta_h) \Psi$. -/
theorem semidiscreteDirac_sq {n : ℕ} (h θ : ℝ)
    {Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)} {x : latticeSubgroup n h} {t : ℝ}
    (hreg : ContDiffAt ℝ 2 (Ψ x) t ∧ ∀ j : Fin n, DifferentiableAt ℝ
      (Ψ (x + latticeStep n h j)) t ∧ DifferentiableAt ℝ (Ψ (x - latticeStep n h j)) t) :
    semidiscreteDirac h θ (semidiscreteDirac h θ Ψ) x t = semidiscreteHeatOp h θ Ψ x t := by
  have hd_x := (hreg.1.differentiableAt (by norm_num)).hasDerivAt
  have hd_dx := ((hreg.1.derivWithin (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasDerivAt
  have hderiv : deriv (semidiscreteDirac h θ Ψ x) t = discreteDirac h (fun y ↦ deriv (Ψ y) t) x +
      wittF n * deriv (deriv (Ψ x)) t + wittFDag n * (Complex.exp (-Complex.I * θ) •
        deriv (Ψ x) t) := (((hasDerivAt_discreteDirac h ⟨hd_x.differentiableAt, hreg.2⟩).fun_add
      (hasDerivAt_mul_left (wittF n) hd_dx)).fun_add (hasDerivAt_mul_left (wittFDag n)
        (hd_x.fun_const_smul (Complex.exp (-Complex.I * θ))))).deriv
  have hdag_term : wittFDag n * (Complex.exp (-Complex.I * θ) • semidiscreteDirac h θ Ψ x t) =
      Complex.exp (-Complex.I * θ) • (wittFDag n * discreteDirac h (fun y ↦ Ψ y t) x) +
        Complex.exp (-Complex.I * θ) • ((wittFDag n * wittF n) * deriv (Ψ x) t) := by
    rw [semidiscreteDirac_def, smul_add, smul_add, mul_add, mul_add,
      show wittFDag n * (Complex.exp (-Complex.I * θ) • (wittFDag n *
        (Complex.exp (-Complex.I * θ) • Ψ x t))) = 0 by
        simp only [mul_smul_comm, ← mul_assoc, wittFDag_sq, zero_mul, smul_zero], add_zero]
    simp only [mul_smul_comm, ← mul_assoc]
  rw [semidiscreteDirac_def, semidiscreteHeatOp_def,
    show discreteDirac h (fun y ↦ semidiscreteDirac h θ Ψ y t) x = discreteDirac h (discreteDirac h
      (fun y ↦ Ψ y t)) x + discreteDirac h (fun y ↦ wittF n * deriv (Ψ y) t) x + discreteDirac h
      (fun y ↦ wittFDag n * (Complex.exp (-Complex.I * θ) • Ψ y t)) x by
      simp_rw [semidiscreteDirac_def]; rw [discreteDirac_add, discreteDirac_add],
    discreteDirac_sq, show discreteDirac h (fun y ↦ wittF n * deriv (Ψ y) t) x =
      -(wittF n * discreteDirac h (fun y ↦ deriv (Ψ y) t) x) by
      simpa using discreteDirac_witt_smul h (wittF n) (wittF_mul_discreteDirac h) 1 _ x,
    discreteDirac_witt_smul h (wittFDag n) (wittFDag_mul_discreteDirac h), hderiv, hdag_term]
  simp only [mul_add, ← mul_assoc, wittF_sq, zero_mul, add_zero, mul_smul_comm]
  rw [show ∀ L A B P Q : ClS n, (-L + -A + -B + (A + P) + (B + Q)) = (P + Q) - L by
      intros; abel, witt_anticomm_smul]

/-- Algebraic-differential square factorization
$({}_\theta\mathbb{D}_{h,t}^\beta)^2 \Psi = (-e^{-i\theta\beta}\mathbb{D}_t^\beta - \Delta_h)\Psi$
showing how $(\mathbb{D}_t^\beta)^2$ cancels via $\mathfrak{f}^2 = 0$. -/
theorem timeFractionalDirac_sq {n : ℕ} (h θ β : ℝ)
    {Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)} {x : latticeSubgroup n h} {t : ℝ}
    (hreg_x : IsRiemannLiouvilleRegularAt β (Ψ x) t)
    (hreg_nb : ∀ j : Fin n, IsRiemannLiouvilleRegularAt β (Ψ (x + latticeStep n h j)) t ∧
      IsRiemannLiouvilleRegularAt β (Ψ (x - latticeStep n h j)) t)
    (hreg_rl : IsRiemannLiouvilleRegularAt β (fun s ↦ riemannLiouvilleRight β (Ψ x) s) t)
    (hreg_dirac : IsRiemannLiouvilleRegularAt β (fun s ↦ discreteDirac h (fun y ↦ Ψ y s) x) t) :
    timeFractionalDirac h θ β (timeFractionalDirac h θ β Ψ) x t =
      timeFractionalHeatOp h θ β Ψ x t := by
  let eRL := Complex.exp (Complex.I * θ * (1 - β)); let eT := Complex.exp (-Complex.I * θ)
  have h1 := (hreg_rl.const_smul eRL).comp_clm (clMulLeftCLM (wittF n))
  have h2 := (hreg_x.const_smul eT).comp_clm (clMulLeftCLM (wittFDag n))
  have hrl_inner : riemannLiouvilleRight β (fun s ↦ timeFractionalDirac h θ β Ψ x s) t =
      riemannLiouvilleRight β (fun s ↦ discreteDirac h (fun y ↦ Ψ y s) x) t - wittF n *
        (eRL • riemannLiouvilleRight β (fun s ↦ riemannLiouvilleRight β (Ψ x) s) t) +
      wittFDag n * (eT • riemannLiouvilleRight β (Ψ x) t) := by
    rw [show (fun s ↦ timeFractionalDirac h θ β Ψ x s) = fun s ↦ (discreteDirac h
          (fun y ↦ Ψ y s) x - clMulLeftCLM (wittF n) (eRL • riemannLiouvilleRight β (Ψ x) s)) +
          clMulLeftCLM (wittFDag n) (eT • Ψ x s) from funext fun _ ↦ by
            rw [timeFractionalDirac_def]; simp [eRL, eT, clMulLeftCLM_apply],
      riemannLiouvilleRight_add_of_regular (hreg_dirac.sub h1) h2,
      riemannLiouvilleRight_sub_of_regular hreg_dirac h1,
      ← map_riemannLiouvilleRight_of_regular (clMulLeftCLM (wittF n)) (hreg_rl.const_smul eRL),
      riemannLiouvilleRight_const_smul, ← map_riemannLiouvilleRight_of_regular
        (clMulLeftCLM (wittFDag n)) (hreg_x.const_smul eT),
      riemannLiouvilleRight_const_smul, clMulLeftCLM_apply, clMulLeftCLM_apply]
  have hexp : eRL * eT = Complex.exp (-Complex.I * (θ * β)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hexp' : eT * Complex.exp (Complex.I * (↑θ * (1 - ↑β))) =
      Complex.exp (-Complex.I * (↑θ * ↑β)) := by dsimp [eT]; rw [← Complex.exp_add]; congr 1; ring
  have hf_exp : wittF n * (eRL • riemannLiouvilleRight β (fun s ↦ timeFractionalDirac h θ β Ψ x s)
      t) = wittF n * (eRL • discreteDirac h (fun y ↦ riemannLiouvilleRight β (Ψ y) t) x) +
      Complex.exp (-Complex.I * (θ * β)) • ((wittF n * wittFDag n) *
        riemannLiouvilleRight β (Ψ x) t) := by
    rw [hrl_inner, ← discreteDirac_riemannLiouvilleRight h β ⟨hreg_x, hreg_nb⟩, smul_add, smul_sub,
      mul_add, mul_sub, show wittF n * (eRL • (wittF n * (eRL • riemannLiouvilleRight β
        (fun s ↦ riemannLiouvilleRight β (Ψ x) s) t))) = 0 by
        simp only [mul_smul_comm, ← mul_assoc, wittF_sq, zero_mul, smul_zero], sub_zero]
    simp only [mul_smul_comm, smul_smul, hexp, ← mul_assoc]
  have hfd_exp : wittFDag n * (eT • timeFractionalDirac h θ β Ψ x t) =
      wittFDag n * (eT • discreteDirac h (fun y ↦ Ψ y t) x) - Complex.exp (-Complex.I * (θ * β)) •
        ((wittFDag n * wittF n) * riemannLiouvilleRight β (Ψ x) t) := by
    rw [timeFractionalDirac_def, smul_add, smul_sub, mul_add, mul_sub, show wittFDag n * (eT •
        (wittFDag n * (eT • Ψ x t))) = 0 by simp only [mul_smul_comm, ← mul_assoc, wittFDag_sq,
          zero_mul, smul_zero], add_zero]
    simp only [mul_smul_comm, smul_smul, mul_assoc, hexp']
  rw [timeFractionalDirac_def, timeFractionalHeatOp_def,
    show discreteDirac h (fun y ↦ timeFractionalDirac h θ β Ψ y t) x =
      discreteDirac h (discreteDirac h (fun y ↦ Ψ y t)) x - discreteDirac h (fun y ↦ wittF n *
        (eRL • riemannLiouvilleRight β (Ψ y) t)) x + discreteDirac h (fun y ↦ wittFDag n *
        (eT • Ψ y t)) x by simp_rw [timeFractionalDirac_def]; rw [discreteDirac_add,
        discreteDirac_sub],
    discreteDirac_sq, discreteDirac_witt_smul h (wittF n) (wittF_mul_discreteDirac h),
    discreteDirac_witt_smul h (wittFDag n) (wittFDag_mul_discreteDirac h), hf_exp, hfd_exp,
    show ∀ L A B P Q : ClS n, (-L - (-A) + (-B) - (A + P) + (B - Q)) = -(P + Q) - L by
      intros; abel, witt_anticomm_smul]

/-! ### 4. Fourier Multiplier Identities for Time-Fractional Operators -/

private lemma discreteFourierPeriodic_smul_const {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (c : ℂ) (Φ : Lat n h → E) (ξ : Rn n) :
    discreteFourierPeriodic h (fun x ↦ c • Φ x) ξ = c • discreteFourierPeriodic h Φ ξ := by
  have hc := tsum_const_smul'' (L := SummationFilter.unconditional _)
    (f := fun x : Lat n h ↦ fPhase x ξ • Φ x) c
  rw [discreteFourierPeriodic_def, discreteFourierPeriodic_def,
    smul_comm c ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ), ← hc]
  exact congrArg _ (tsum_congr fun x ↦ smul_comm _ c (Φ x))

private lemma summable_fourier_mode {n : ℕ} {h : ℝ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {Φ : Lat n h → E} (hΦ : Summable (fun x ↦ ‖Φ x‖))
    (ξ : Rn n) : Summable (fun x : Lat n h ↦ fPhase x ξ • Φ x) :=
  Summable.of_norm_bounded hΦ fun x ↦ by
    rw [norm_smul, fPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma discreteFourierPeriodic_add_of_summable {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Φ₁ Φ₂ : Lat n h → E}
    (h₁ : Summable (fun x ↦ ‖Φ₁ x‖)) (h₂ : Summable (fun x ↦ ‖Φ₂ x‖)) (ξ : Rn n) :
    discreteFourierPeriodic h (fun x ↦ Φ₁ x + Φ₂ x) ξ =
      discreteFourierPeriodic h Φ₁ ξ + discreteFourierPeriodic h Φ₂ ξ := by
  rw [discreteFourierPeriodic_def, discreteFourierPeriodic_def, discreteFourierPeriodic_def,
    ← smul_add, ← (summable_fourier_mode h₁ ξ).tsum_add (summable_fourier_mode h₂ ξ)]
  exact congrArg _ (tsum_congr fun x ↦ smul_add _ _ _)

private lemma discreteFourierPeriodic_sub_of_summable {n : ℕ} {h : ℝ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] {Φ₁ Φ₂ : Lat n h → E}
    (h₁ : Summable (fun x ↦ ‖Φ₁ x‖)) (h₂ : Summable (fun x ↦ ‖Φ₂ x‖)) (ξ : Rn n) :
    discreteFourierPeriodic h (fun x ↦ Φ₁ x - Φ₂ x) ξ =
      discreteFourierPeriodic h Φ₁ ξ - discreteFourierPeriodic h Φ₂ ξ := by
  rw [show (fun x ↦ Φ₁ x - Φ₂ x) = fun x ↦ Φ₁ x + (-1 : ℂ) • Φ₂ x from
      funext fun _ ↦ by simp [sub_eq_add_neg],
    discreteFourierPeriodic_add_of_summable h₁ (by simpa [norm_smul] using h₂),
    discreteFourierPeriodic_smul_const, neg_one_smul, sub_eq_add_neg]

private lemma discreteFourierPeriodic_clMul_smul {n : ℕ} (h : ℝ) (a : ClS n) (c : ℂ)
    {Φ : Lat n h → ClS n} (hΦ : Summable (fun x ↦ ‖Φ x‖)) (ξ : Rn n) :
    discreteFourierPeriodic h (fun x ↦ a * (c • Φ x)) ξ =
      a * (c • discreteFourierPeriodic h Φ ξ) := by
  have hsm : Summable (fun x ↦ ‖c • Φ x‖) := by simpa [norm_smul] using hΦ.mul_left _
  have h1 : discreteFourierPeriodic h (fun x ↦ clMulLeftCLM a (c • Φ x)) ξ =
      clMulLeftCLM a (discreteFourierPeriodic h (fun x ↦ c • Φ x) ξ) := by
    rw [discreteFourierPeriodic_def, discreteFourierPeriodic_def, map_smul,
      (clMulLeftCLM a).map_tsum (summable_fourier_mode hsm ξ)]
    exact congrArg _ (tsum_congr fun _ ↦ (map_smul _ _ _).symm)
  simpa [clMulLeftCLM_apply, discreteFourierPeriodic_smul_const] using h1

private lemma iteratedDeriv_tsum_fourier {n : ℕ} (h : ℝ) (k : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    [SMulCommClass ℝ ℂ E] (Φ : Lat n h → ℝ → E) (ξ : Rn n) (hcd : ∀ x, ContDiff ℝ k (Φ x))
    (hv : ∀ m ≤ k, ∃ u : Lat n h → ℝ, Summable u ∧ ∀ x s, ‖iteratedDeriv m (Φ x) s‖ ≤ u x) :
    ∀ s : ℝ, iteratedDeriv k (fun r ↦ ∑' x : Lat n h, fPhase x ξ • Φ x r) s =
      ∑' x : Lat n h, fPhase x ξ • iteratedDeriv k (Φ x) s := by
  suffices ∀ m ≤ k, ∀ s : ℝ, iteratedDeriv m (fun r ↦ ∑' x : Lat n h, fPhase x ξ • Φ x r) s =
      ∑' x : Lat n h, fPhase x ξ • iteratedDeriv m (Φ x) s from this k le_rfl
  intro m hm; induction m with
  | zero => intro s; simp [iteratedDeriv_zero]
  | succ m ih =>
    intro s; obtain ⟨u0, hu0, hle0⟩ := hv m (Nat.le_of_succ_le hm)
    obtain ⟨u, hu, hle⟩ := hv (m + 1) hm
    have hsm := summable_fourier_mode (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun x ↦ hle0 x s) hu0) ξ
    rw [iteratedDeriv_succ, show iteratedDeriv m (fun r ↦ ∑' x : Lat n h, fPhase x ξ • Φ x r) =
        fun r ↦ ∑' x : Lat n h, fPhase x ξ • iteratedDeriv m (Φ x) r from
      funext (ih (Nat.le_of_succ_le hm))]
    have hdx (x : Lat n h) (r : ℝ) : HasDerivAt (fun y ↦ fPhase x ξ • iteratedDeriv m (Φ x) y)
        (fPhase x ξ • iteratedDeriv (m + 1) (Φ x) r) r := by
      have hm' := ((hcd x).of_le (by exact_mod_cast (by omega : 1 + m ≤ k))).iterate_deriv' 1 m
      rw [← iteratedDeriv_eq_iterate] at hm'
      have hd := (hm'.differentiable (by norm_num) r).hasDerivAt
      rw [← iteratedDeriv_succ] at hd; exact hd.const_smul _
    exact (hasDerivAt_tsum hu hdx (fun x r ↦ by
      rw [norm_smul, fPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
      exact hle x r) hsm s).deriv

/-- Commutation of `discreteFourier` with `riemannLiouvilleRight β` under uniform summable
integer/fractional derivative and Bochner-integral domination bounds. -/
theorem discreteFourier_riemannLiouvilleRight {n : ℕ} (h β : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    [IsScalarTower ℝ ℂ E] [SMulCommClass ℝ ℂ E]
    (Φ : latticeSubgroup n h → ℝ → E) (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (h_int : (Nat.ceil β : ℝ) = β →
      (∀ x, ContDiff ℝ (Nat.ceil β) (Φ x)) ∧ (∀ m ≤ Nat.ceil β,
        ∃ u : latticeSubgroup n h → ℝ, Summable u ∧ ∀ x s, ‖iteratedDeriv m (Φ x) s‖ ≤ u x))
    (h_frac : (Nat.ceil β : ℝ) ≠ β →
      let I : latticeSubgroup n h → ℝ → E := fun x τ ↦
        ∫ s in Ioi τ, gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • Φ x s
      (∀ x, ContDiff ℝ (Nat.ceil β) (I x)) ∧ (∀ m ≤ Nat.ceil β,
        ∃ u : latticeSubgroup n h → ℝ, Summable u ∧ ∀ x τ, ‖iteratedDeriv m (I x) τ‖ ≤ u x) ∧
      (∀ τ x, IntegrableOn
        (fun s ↦ gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • Φ x s) (Ioi τ)) ∧
      (∀ τ, Summable fun x ↦
        ∫ s in Ioi τ, ‖gelfandShilov ((Nat.ceil β : ℝ) - β) (s - τ) • Φ x s‖) ∧
      (∀ s, Summable fun x ↦ ‖Φ x s‖)) :
    discreteFourier h (fun x ↦ riemannLiouvilleRight β (Φ x) t) ξ =
      riemannLiouvilleRight β (fun s ↦ discreteFourier h (fun x ↦ Φ x s) ξ) t := by
  by_cases hξ : ξ ∈ brillouinZone n h
  · rw [discreteFourier_of_mem _ hξ, show (fun s ↦ discreteFourier h (fun x ↦ Φ x s) ξ) =
        fun s ↦ discreteFourierPeriodic h (fun x ↦ Φ x s) ξ from
        funext fun _ ↦ discreteFourier_of_mem _ hξ, riemannLiouvilleRight_def]; dsimp only
    let k : ℕ := Nat.ceil β; let c : ℂ := ((h ^ n / (2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)
    have hcd (Ψ : Lat n h → E) :
        discreteFourierPeriodic h Ψ ξ = c • ∑' x : Lat n h, fPhase x ξ • Ψ x :=
      discreteFourierPeriodic_def h Ψ ξ
    split_ifs with hk
    · obtain ⟨hcd', hv⟩ := h_int hk
      rw [show (fun x ↦ riemannLiouvilleRight β (Φ x) t) =
          fun x ↦ ((-1 : ℂ) ^ k) • iteratedDeriv k (Φ x) t from funext fun _ ↦ by
            rw [riemannLiouvilleRight_def]; exact ite_eq_left_iff.mpr fun hne ↦ absurd hk hne,
        discreteFourierPeriodic_smul_const, hcd, show (fun s ↦ discreteFourierPeriodic h
          (fun x ↦ Φ x s) ξ) = fun s ↦ c • ∑' x : Lat n h, fPhase x ξ • Φ x s from
          funext fun s ↦ hcd _, iteratedDeriv_fun_const_smul_field,
        iteratedDeriv_tsum_fourier h k Φ ξ hcd' hv t, smul_comm ((-1 : ℂ) ^ k) c]
    · obtain ⟨hcd', hv, hint_on, hsum_int, hsum_pt⟩ := h_frac hk
      let ν : ℝ := (k : ℝ) - β
      let I : Lat n h → ℝ → E := fun x τ ↦ ∫ s in Ioi τ, gelfandShilov ν (s - τ) • Φ x s
      have hcomm : (fun τ ↦ ∫ s in Ioi τ, gelfandShilov ν (s - τ) •
            discreteFourierPeriodic h (fun x ↦ Φ x s) ξ) =
          fun τ ↦ c • ∑' x : Lat n h, fPhase x ξ • I x τ := by
        ext τ; let eCLM (x : Lat n h) : E →L[ℝ] E :=
          (fPhase x ξ • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
        let F : Lat n h → ℝ → E := fun x s ↦ eCLM x (gelfandShilov ν (s - τ) • Φ x s)
        have hF_sum : Summable (fun x : Lat n h ↦ ∫ s in Ioi τ, ‖F x s‖) :=
          (hsum_int τ).congr fun x ↦ setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by
            have hn : ‖F x s‖ = ‖gelfandShilov ν (s - τ) • Φ x s‖ := by
              change ‖fPhase x ξ • (gelfandShilov ν (s - τ) • Φ x s)‖ = _
              rw [norm_smul, fPhase, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
            exact hn.symm
        have hpt : (fun s ↦ gelfandShilov ν (s - τ) • discreteFourierPeriodic h (fun x ↦ Φ x s)
            ξ) = fun s ↦ c • ∑' x : Lat n h, F x s := by
          ext s; rw [hcd]; let gL : E →L[ℝ] E := gelfandShilov ν (s - τ) • .id ℝ E
          rw [smul_comm (gelfandShilov ν (s - τ)) c, show gelfandShilov ν (s - τ) •
              ∑' x : Lat n h, fPhase x ξ • Φ x s = gL _ from rfl,
            gL.map_tsum (summable_fourier_mode (hsum_pt s) ξ)]
          exact congrArg _ (tsum_congr fun x ↦ by
            change gelfandShilov ν (s - τ) • (fPhase x ξ • Φ x s) = F x s
            dsimp [F, eCLM]; exact smul_comm _ _ _)
        rw [hpt, integral_smul, ← MeasureTheory.integral_tsum_of_summable_integral_norm
          (fun x ↦ (eCLM x).integrable_comp (hint_on τ x)) hF_sum]
        exact congrArg _ (tsum_congr fun x ↦ (eCLM x).integral_comp_comm (hint_on τ x))
      rw [show (fun x ↦ riemannLiouvilleRight β (Φ x) t) =
          fun x ↦ ((-1 : ℂ) ^ k) • iteratedDeriv k (I x) t from funext fun _ ↦ by
            rw [riemannLiouvilleRight_def]; exact ite_eq_right_iff.mpr fun hEq ↦ absurd hEq hk,
        discreteFourierPeriodic_smul_const, hcd, hcomm, iteratedDeriv_fun_const_smul_field,
        iteratedDeriv_tsum_fourier h k I ξ hcd' hv t, smul_comm ((-1 : ℂ) ^ k) c]
  · rw [discreteFourier_of_notMem _ hξ,
      show (fun s ↦ discreteFourier h (fun x ↦ Φ x s) ξ) = fun _ ↦ (0 : ℂ) • (0 : E) from
        funext fun s ↦ by rw [discreteFourier_of_notMem _ hξ, zero_smul],
      riemannLiouvilleRight_const_smul, zero_smul]

/-- Specialization of `discreteFourier_riemannLiouvilleRight` at integer order `β = k`. -/
theorem discreteFourier_riemannLiouvilleRight_natCast {n : ℕ} (h : ℝ) (k : ℕ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    [IsScalarTower ℝ ℂ E] [SMulCommClass ℝ ℂ E]
    (Φ : latticeSubgroup n h → ℝ → E) (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hcd : ∀ x, ContDiff ℝ k (Φ x)) (hv : ∀ m ≤ k, ∃ u : latticeSubgroup n h → ℝ,
      Summable u ∧ ∀ x s, ‖iteratedDeriv m (Φ x) s‖ ≤ u x) :
    discreteFourier h (fun x ↦ riemannLiouvilleRight (k : ℝ) (Φ x) t) ξ =
      riemannLiouvilleRight (k : ℝ) (fun s ↦ discreteFourier h (fun x ↦ Φ x s) ξ) t :=
  discreteFourier_riemannLiouvilleRight h (k : ℝ) Φ ξ t
    (fun _ ↦ by simpa only [Nat.ceil_natCast] using ⟨hcd, hv⟩) (fun hne ↦ absurd (by simp) hne)

/-- Fourier multiplier identity for the time-fractional heat and Dirac operators
(`LevyLeblond_Preprint.tex:472,474`). -/
theorem discreteFourier_timeFractionalHeatOp {n : ℕ} (h θ β : ℝ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [CompleteSpace E]
    (Φ : latticeSubgroup n h → ℝ → E) (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hsum : Summable (fun x ↦ ‖Φ x t‖))
    (hsum_rl : Summable (fun x ↦ ‖riemannLiouvilleRight β (Φ x) t‖))
    (hcomm : discreteFourier h (fun x ↦ riemannLiouvilleRight β (Φ x) t) ξ =
      riemannLiouvilleRight β (fun s ↦ discreteFourier h (fun x ↦ Φ x s) ξ) t) :
    discreteFourier h (fun x ↦ timeFractionalHeatOp h θ β Φ x t) ξ =
      -(Complex.exp (-Complex.I * (θ * β)) •
        riemannLiouvilleRight β (fun s ↦ discreteFourier h (fun x ↦ Φ x s) ξ) t) +
        ((laplacianSymbol h ξ : ℝ) : ℂ) • discreteFourier h (fun x ↦ Φ x t) ξ := by
  by_cases hξ : ξ ∈ brillouinZone n h
  · have hsum_l : Summable (fun x ↦ ‖(-Complex.exp (-Complex.I * (θ * β))) •
        riemannLiouvilleRight β (Φ x) t‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ by rw [norm_smul])
        (hsum_rl.mul_left _)
    rw [show (fun x ↦ timeFractionalHeatOp h θ β Φ x t) = fun x ↦
          (-Complex.exp (-Complex.I * (θ * β))) • riemannLiouvilleRight β (Φ x) t +
            (-discreteLaplacian h (fun y ↦ Φ y t) x) from
          funext fun x ↦ by rw [timeFractionalHeatOp_def, sub_eq_add_neg, neg_smul],
      discreteFourier_of_mem _ hξ, discreteFourierPeriodic_add_of_summable hsum_l
        (by simpa using summable_discreteLaplacian hsum),
      discreteFourierPeriodic_smul_const, neg_smul, ← discreteFourier_of_mem _ hξ, hcomm,
      discreteFourierPeriodic_neg_discreteLaplacian h hsum ξ, discreteFourier_of_mem _ hξ]
  · simp [discreteFourier_of_notMem _ hξ, riemannLiouvilleRight_def]

theorem discreteFourier_timeFractionalDirac {n : ℕ} (h θ β : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1))
    (ξ : EuclideanSpace ℝ (Fin n)) (t : ℝ) (hsum : Summable (fun x ↦ ‖Ψ x t‖))
    (hsum_rl : Summable (fun x ↦ ‖riemannLiouvilleRight β (Ψ x) t‖))
    (hcomm : discreteFourier h (fun x ↦ riemannLiouvilleRight β (Ψ x) t) ξ =
      riemannLiouvilleRight β (fun s ↦ discreteFourier h (fun x ↦ Ψ x s) ξ) t) :
    discreteFourier h (fun x ↦ timeFractionalDirac h θ β Ψ x t) ξ =
      diracSymbol h ξ * discreteFourier h (fun x ↦ Ψ x t) ξ -
        wittF n * (Complex.exp (Complex.I * θ * (1 - β)) •
          riemannLiouvilleRight β (fun s ↦ discreteFourier h (fun x ↦ Ψ x s) ξ) t) +
        wittFDag n * (Complex.exp (-Complex.I * θ) • discreteFourier h (fun x ↦ Ψ x t) ξ) := by
  by_cases hξ : ξ ∈ brillouinZone n h
  · have hsm {a : ClS n} {c : ℂ} {f : Lat n h → ClS n} (hf : Summable (fun x ↦ ‖f x‖)) :
        Summable (fun x ↦ ‖a * (c • f x)‖) := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun _ ↦ (norm_mul_le _ _).trans (by rw [norm_smul])) ((hf.mul_left _).mul_left _)
    have hsum_d := summable_discreteDirac hsum
    have hsum_sub : Summable (fun x ↦ ‖discreteDirac h (fun y ↦ Ψ y t) x - wittF n *
        (Complex.exp (Complex.I * θ * (1 - β)) • riemannLiouvilleRight β (Ψ x) t)‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_sub_le _ _)
        (hsum_d.add (hsm hsum_rl))
    rw [show (fun x ↦ timeFractionalDirac h θ β Ψ x t) = fun x ↦ (discreteDirac h
          (fun y ↦ Ψ y t) x - wittF n * (Complex.exp (Complex.I * θ * (1 - β)) •
          riemannLiouvilleRight β (Ψ x) t)) + wittFDag n * (Complex.exp (-Complex.I * θ) •
          Ψ x t) from funext fun _ ↦ timeFractionalDirac_def h θ β Ψ _ t,
      discreteFourier_of_mem _ hξ, discreteFourierPeriodic_add_of_summable hsum_sub (hsm hsum),
      discreteFourierPeriodic_sub_of_summable hsum_d (hsm hsum_rl),
      discreteFourierPeriodic_discreteDirac h hsum ξ, discreteFourierPeriodic_clMul_smul h
        (wittF n) _ hsum_rl ξ, discreteFourierPeriodic_clMul_smul h (wittFDag n) _ hsum ξ,
      ← discreteFourier_of_mem _ hξ, ← discreteFourier_of_mem _ hξ, hcomm]
  · simp [discreteFourier_of_notMem _ hξ, riemannLiouvilleRight_def]

/-! ### 5. Coupled System Equivalence (Theorem 3.1 and Remark 3.1) -/

private theorem wittComp_timeFractionalDirac {n : ℕ} (h θ β : ℝ) (Ψ : Lat n h → ℝ → ClS n)
    (x : Lat n h) (t : ℝ)
    (hreg : ∀ m : Fin 4, IsRiemannLiouvilleRegularAt β (fun s ↦ wittComp n m (Ψ x s)) t) :
    (wittComp n 0 (timeFractionalDirac h θ β Ψ x t) =
      discreteDiracSpatial h (fun y ↦ wittComp n 0 (Ψ y t)) x +
        Complex.exp (-Complex.I * θ) • wittComp n 1 (Ψ x t)) ∧
    (wittComp n 1 (timeFractionalDirac h θ β Ψ x t) =
      -discreteDiracSpatial h (fun y ↦ wittComp n 1 (Ψ y t)) x - Complex.exp (Complex.I * θ *
        (1 - β)) • riemannLiouvilleRight β (fun s ↦ wittComp n 0 (Ψ x s)) t) ∧
    (wittComp n 2 (timeFractionalDirac h θ β Ψ x t) =
      -discreteDiracSpatial h (fun y ↦ wittComp n 2 (Ψ y t)) x +
        Complex.exp (-Complex.I * θ) • (wittComp n 0 (Ψ x t) + wittComp n 3 (Ψ x t))) ∧
    (wittComp n 3 (timeFractionalDirac h θ β Ψ x t) =
      discreteDiracSpatial h (fun y ↦ wittComp n 3 (Ψ y t)) x - Complex.exp (Complex.I * θ *
        (1 - β)) • riemannLiouvilleRight β (fun s ↦ wittComp n 2 (Ψ x s)) t -
        Complex.exp (-Complex.I * θ) • wittComp n 1 (Ψ x t)) := by
  let rlC (m : Fin 4) := riemannLiouvilleRight β (fun s ↦ wittComp n m (Ψ x s)) t
  have hc (m : Fin 4) : wittComp n m (riemannLiouvilleRight β (Ψ x) t) = rlC m := by
    simpa [wittCompCLM_apply] using map_riemannLiouvilleRight_of_regular (wittCompCLM n m)
      (isRiemannLiouvilleRegularAt_of_wittComp hreg)
  let eRL := Complex.exp (Complex.I * θ * (1 - β)); let eT := Complex.exp (-Complex.I * θ)
  have hf_term : wittF n * (eRL • riemannLiouvilleRight β (Ψ x) t) =
      wittF n * embedSpatial n (eRL • rlC 0) +
      (wittF n * wittFDag n) * embedSpatial n (eRL • rlC 2) := by
    conv_lhs => rw [wittAnsatz_eq n (riemannLiouvilleRight β (Ψ x) t), hc 0, hc 1, hc 2, hc 3]
    rw [mul_smul_comm, mul_add, mul_add, mul_add, ← mul_assoc (wittF n) (wittF n), wittF_sq,
      zero_mul, add_zero, ← mul_assoc (wittF n) (wittF n * wittFDag n),
      ← mul_assoc (wittF n) (wittF n), wittF_sq, zero_mul, zero_mul, add_zero,
      ← mul_assoc (wittF n) (wittFDag n), smul_add, ← mul_smul_comm eRL, ← mul_smul_comm eRL,
      ← map_smul (embedSpatial n), ← map_smul (embedSpatial n)]
  have hfd_term : wittFDag n * (eT • Ψ x t) = embedSpatial n (eT • wittComp n 1 (Ψ x t)) +
      wittFDag n * embedSpatial n (eT • (wittComp n 0 (Ψ x t) + wittComp n 3 (Ψ x t))) -
      (wittF n * wittFDag n) * embedSpatial n (eT • wittComp n 1 (Ψ x t)) := by
    have hp := congrArg (· * embedSpatial n (wittComp n 1 (Ψ x t))) (wittF_mul_wittFDag_add n)
    rw [add_mul, one_mul, mul_assoc (wittFDag n)] at hp
    have hmul : wittFDag n * Ψ x t = embedSpatial n (wittComp n 1 (Ψ x t)) +
        wittFDag n * embedSpatial n (wittComp n 0 (Ψ x t) + wittComp n 3 (Ψ x t)) -
        (wittF n * wittFDag n) * embedSpatial n (wittComp n 1 (Ψ x t)) := by
      conv_lhs => rw [wittAnsatz_eq n (Ψ x t)]
      rw [mul_add, mul_add, mul_add, ← mul_assoc (wittFDag n) (wittFDag n), wittFDag_sq,
        zero_mul, add_zero, ← mul_assoc (wittFDag n) (wittF n * wittFDag n),
        wittFDag_mul_wittF_mul_wittFDag, eq_sub_of_add_eq' hp, map_add, mul_add]; abel
    rw [mul_smul_comm, hmul, smul_sub, smul_add]; simp only [map_smul, mul_smul_comm]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · rw [timeFractionalDirac_def, map_add, map_sub, hf_term, hfd_term]
      simp only [map_add, map_sub, wittComp_zero_discreteDirac, wittComp_one_discreteDirac,
        wittComp_two_discreteDirac, wittComp_three_discreteDirac, wittComp_embedSpatial,
        wittComp_wittF_mul_embedSpatial, wittComp_wittFDag_mul_embedSpatial,
        wittComp_wittF_mul_wittFDag_mul_embedSpatial, ↓reduceIte, Fin.reduceEq]; abel

/-- Pointwise Witt-component equivalence for null solutions of ${}_\theta\mathbb{D}_{h,t}^\beta$
(`LevyLeblond_Preprint.tex:478-497`), stated without $\mathcal{S}(h\mathbb{Z}^n)$ decay
hypotheses so it applies directly for all $0 < \alpha \le 1$. -/
theorem timeFractionalDirac_eq_zero_iff {n : ℕ} (h θ β : ℝ)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)) (t : ℝ)
    (hreg : ∀ x (m : Fin 4), IsRiemannLiouvilleRegularAt β (fun s ↦ wittComp n m (Ψ x s)) t) :
    (∀ x : latticeSubgroup n h, timeFractionalDirac h θ β Ψ x t = 0) ↔
      (∀ x : latticeSubgroup n h,
        riemannLiouvilleRight β (fun s ↦ wittComp n 0 (Ψ x s)) t =
          -(Complex.exp (Complex.I * (θ * β)) •
            discreteLaplacian h (fun y ↦ wittComp n 0 (Ψ y t)) x) ∧
        riemannLiouvilleRight β (fun s ↦ wittComp n 2 (Ψ x s)) t =
          -(Complex.exp (Complex.I * (θ * β)) •
            discreteLaplacian h (fun y ↦ wittComp n 2 (Ψ y t)) x) ∧
        wittComp n 1 (Ψ x t) =
          -(Complex.exp (Complex.I * θ) •
            discreteDiracSpatial h (fun y ↦ wittComp n 0 (Ψ y t)) x) ∧
        wittComp n 3 (Ψ x t) =
          Complex.exp (Complex.I * θ) •
            discreteDiracSpatial h (fun y ↦ wittComp n 2 (Ψ y t)) x - wittComp n 0 (Ψ x t)) := by
  let eT := Complex.exp (Complex.I * θ); let eTm := Complex.exp (-Complex.I * θ)
  let eRL := Complex.exp (Complex.I * θ * (1 - β))
  let eRLi := Complex.exp (Complex.I * θ * (β - 1)); let eB := Complex.exp (Complex.I * (θ * β))
  have hcomp_iff : (∀ x : Lat n h, timeFractionalDirac h θ β Ψ x t = 0) ↔ (∀ x : Lat n h,
      discreteDiracSpatial h (fun y ↦ wittComp n 0 (Ψ y t)) x + eTm • wittComp n 1 (Ψ x t) = 0 ∧
      -discreteDiracSpatial h (fun y ↦ wittComp n 1 (Ψ y t)) x -
        eRL • riemannLiouvilleRight β (fun s ↦ wittComp n 0 (Ψ x s)) t = 0 ∧
      -discreteDiracSpatial h (fun y ↦ wittComp n 2 (Ψ y t)) x +
        eTm • (wittComp n 0 (Ψ x t) + wittComp n 3 (Ψ x t)) = 0 ∧
      discreteDiracSpatial h (fun y ↦ wittComp n 3 (Ψ y t)) x - eRL • riemannLiouvilleRight β
        (fun s ↦ wittComp n 2 (Ψ x s)) t - eTm • wittComp n 1 (Ψ x t) = 0) := by
    refine forall_congr' fun x ↦ ?_; rw [eq_zero_iff_forall_wittComp_eq_zero]
    simp_rw [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true]
    obtain ⟨h0, h1, h2, h3⟩ := wittComp_timeFractionalDirac h θ β Ψ x t (hreg x)
    exact ⟨fun ⟨a, b, c, d⟩ ↦ ⟨h0 ▸ a, h1 ▸ b, h2 ▸ c, h3 ▸ d⟩,
      fun ⟨a, b, c, d⟩ ↦ ⟨h0.symm ▸ a, h1.symm ▸ b, h2.symm ▸ c, h3.symm ▸ d⟩⟩
  rw [hcomp_iff]
  have he (a b : ℂ) (hz : a + b = 0) : Complex.exp a * Complex.exp b = 1 := by
    rw [← Complex.exp_add, hz, Complex.exp_zero]
  have he1 : eT * eTm = 1 := he _ _ (by ring); have he2 : eTm * eT = 1 := he _ _ (by ring)
  have heRL : eRLi * eRL = 1 := he _ _ (by ring)
  have hep : eRLi * eT = eB := by rw [← Complex.exp_add]; congr 1; ring
  have hep' : eRL * eB = eT := by rw [← Complex.exp_add]; congr 1; ring
  constructor
  · intro hall x
    have h1fn : (fun y ↦ wittComp n 1 (Ψ y t)) = fun y ↦ -(eT •
        discreteDiracSpatial h (fun z ↦ wittComp n 0 (Ψ z t)) y) := funext fun y ↦ by
      have hm := congrArg (eT • ·) (hall y).1
      rw [smul_add, smul_smul, he1, one_smul, smul_zero] at hm
      exact eq_neg_of_add_eq_zero_right hm
    have h3fn : (fun y ↦ wittComp n 3 (Ψ y t)) = fun y ↦ eT •
        discreteDiracSpatial h (fun z ↦ wittComp n 2 (Ψ z t)) y - wittComp n 0 (Ψ y t) :=
      funext fun y ↦ by
        have hm := congrArg (eT • ·) (hall y).2.2.1
        rw [smul_add, smul_neg, smul_smul, he1, one_smul, smul_zero, neg_add_eq_zero] at hm
        exact eq_sub_of_add_eq' hm.symm
    have h0eq : riemannLiouvilleRight β (fun s ↦ wittComp n 0 (Ψ x s)) t =
        -(eB • discreteLaplacian h (fun y ↦ wittComp n 0 (Ψ y t)) x) := by
      have hm := congrArg (eRLi • ·) (hall x).2.1
      rw [h1fn, discreteDiracSpatial_neg, discreteDiracSpatial_smul h eT, neg_neg,
        discreteDiracSpatial_sq, smul_sub, smul_smul, hep, smul_smul, heRL, one_smul, smul_zero,
        sub_eq_zero] at hm
      simpa [smul_neg] using hm.symm
    have h2eq : riemannLiouvilleRight β (fun s ↦ wittComp n 2 (Ψ x s)) t =
        -(eB • discreteLaplacian h (fun y ↦ wittComp n 2 (Ψ y t)) x) := by
      have h3x := (hall x).2.2.2
      rw [h3fn, congrFun h1fn x, discreteDiracSpatial_sub, discreteDiracSpatial_smul h eT,
        discreteDiracSpatial_sq, smul_neg, smul_neg, smul_smul, he2, one_smul] at h3x
      have h3x' : -(eT • discreteLaplacian h (fun y ↦ wittComp n 2 (Ψ y t)) x) =
          eRL • riemannLiouvilleRight β (fun s ↦ wittComp n 2 (Ψ x s)) t :=
        sub_eq_zero.mp (by rw [← h3x]; abel)
      simpa [smul_neg, smul_smul, hep, heRL] using (congrArg (eRLi • ·) h3x').symm
    exact ⟨h0eq, h2eq, congrFun h1fn x, congrFun h3fn x⟩
  · intro hall x
    have h1fn : (fun y ↦ wittComp n 1 (Ψ y t)) = fun y ↦ -(eT •
        discreteDiracSpatial h (fun z ↦ wittComp n 0 (Ψ z t)) y) := funext fun y ↦ (hall y).2.2.1
    have h3fn : (fun y ↦ wittComp n 3 (Ψ y t)) = fun y ↦ eT •
        discreteDiracSpatial h (fun z ↦ wittComp n 2 (Ψ z t)) y - wittComp n 0 (Ψ y t) :=
      funext fun y ↦ (hall y).2.2.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [(hall x).2.2.1, smul_neg, smul_smul, he2, one_smul, add_neg_cancel]
    · rw [h1fn, discreteDiracSpatial_neg, discreteDiracSpatial_smul h eT, neg_neg,
        discreteDiracSpatial_sq, (hall x).1, smul_neg, smul_neg, smul_smul, hep', sub_self]
    · rw [(hall x).2.2.2, add_sub_cancel, smul_smul, he2, one_smul, neg_add_cancel]
    · rw [h3fn, (hall x).2.2.1, (hall x).2.1, discreteDiracSpatial_sub,
        discreteDiracSpatial_smul h eT, discreteDiracSpatial_sq, smul_neg, smul_neg,
        smul_smul, hep', smul_neg, smul_smul, he2, one_smul]; abel

/-- **Theorem 3.1** (`CoupledSystemParabolicDiracRLt`, `LevyLeblond_Preprint.tex:478-497`):
For $\beta \ge 1$ and $t \ge 0$, if $\Psi^{[m]}(\cdot, t), \mathbb{D}_t^\beta\Psi^{[m]}(\cdot, t)
\in \mathcal{S}$ and each component is Riemann–Liouville regular at $t$, then
${}_\theta\mathbb{D}_{h,t}^\beta\Psi = 0$ iff $\mathbb{D}_t^\beta\Psi^{[m]} =
-e^{i\theta\beta}\Delta_h\Psi^{[m]}$ ($m = 0, 2$), $\Psi^{[1]} = -e^{i\theta}D_h\Psi^{[0]}$,
and $\Psi^{[3]} = e^{i\theta}D_h\Psi^{[2]} - \Psi^{[0]}$. -/
theorem coupledSystemParabolicDiracRLt {n : ℕ} (h θ β : ℝ) (_hβ : 1 ≤ β)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)) (t : ℝ) (_ht : 0 ≤ t)
    (_hS : ∀ (m : Fin 4), IsRapidDecayLattice (fun x ↦ wittComp n m (Ψ x t)) ∧
      IsRapidDecayLattice (fun x ↦ riemannLiouvilleRight β (fun s ↦ wittComp n m (Ψ x s)) t))
    (hreg : ∀ x (m : Fin 4), IsRiemannLiouvilleRegularAt β (fun s ↦ wittComp n m (Ψ x s)) t) :
    (∀ x : latticeSubgroup n h, timeFractionalDirac h θ β Ψ x t = 0) ↔
      (∀ x : latticeSubgroup n h,
        riemannLiouvilleRight β (fun s ↦ wittComp n 0 (Ψ x s)) t =
          -(Complex.exp (Complex.I * (θ * β)) •
            discreteLaplacian h (fun y ↦ wittComp n 0 (Ψ y t)) x) ∧
        riemannLiouvilleRight β (fun s ↦ wittComp n 2 (Ψ x s)) t =
          -(Complex.exp (Complex.I * (θ * β)) •
            discreteLaplacian h (fun y ↦ wittComp n 2 (Ψ y t)) x) ∧
        wittComp n 1 (Ψ x t) =
          -(Complex.exp (Complex.I * θ) •
            discreteDiracSpatial h (fun y ↦ wittComp n 0 (Ψ y t)) x) ∧
        wittComp n 3 (Ψ x t) =
          Complex.exp (Complex.I * θ) •
            discreteDiracSpatial h (fun y ↦ wittComp n 2 (Ψ y t)) x - wittComp n 0 (Ψ x t)) :=
  timeFractionalDirac_eq_zero_iff h θ β Ψ t hreg

/-- **Remark 3.1** (`LevyLeblond_Preprint.tex:499-501`): Under the conditions of Theorem 3.1,
null solutions $\Psi$ of ${}_\theta\mathbb{D}_{h,t}^\beta$ have $\Psi^{[0]}, \Psi^{[2]}$ solving
$(-e^{-i\theta\beta}\mathbb{D}_t^\beta - \Delta_h)\Psi^{[m]} = 0$ ($m = 0, 2$). -/
theorem coupledSystemParabolicDiracRLt_remark {n : ℕ} (h θ β : ℝ) (hβ : 1 ≤ β)
    (Ψ : latticeSubgroup n h → ℝ → ClComplex (n + 1) (n + 1)) (t : ℝ) (ht : 0 ≤ t)
    (hS : ∀ (m : Fin 4), IsRapidDecayLattice (fun x ↦ wittComp n m (Ψ x t)) ∧
      IsRapidDecayLattice (fun x ↦ riemannLiouvilleRight β (fun s ↦ wittComp n m (Ψ x s)) t))
    (hreg : ∀ x (m : Fin 4), IsRiemannLiouvilleRegularAt β (fun s ↦ wittComp n m (Ψ x s)) t)
    (hnull : ∀ x : latticeSubgroup n h, timeFractionalDirac h θ β Ψ x t = 0) :
    (∀ x : latticeSubgroup n h,
      timeFractionalHeatOp h θ β (fun y s ↦ wittComp n 0 (Ψ y s)) x t = 0) ∧
    (∀ x : latticeSubgroup n h,
      timeFractionalHeatOp h θ β (fun y s ↦ wittComp n 2 (Ψ y s)) x t = 0) := by
  have hsys := (coupledSystemParabolicDiracRLt h θ β hβ Ψ t ht hS hreg).mp hnull
  have hexp : Complex.exp (-Complex.I * (θ * β)) * Complex.exp (Complex.I * (θ * β)) = 1 := by
    rw [← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩ <;> simp only [timeFractionalHeatOp_def, (hsys x).1,
    (hsys x).2.1, smul_neg, smul_smul, hexp, one_smul, neg_neg, sub_self]

end Papers.arxiv_2105_00355
