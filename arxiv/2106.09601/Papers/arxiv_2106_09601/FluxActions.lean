module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Boffo, P. Schupp, "A gravitational
   action with stringy $Q$ and $R$ fluxes via deformed differential graded Poisson algebras",
   arXiv:2106.09601 (v1), https://arxiv.org/abs/2106.09601, DOI:
   https://doi.org/10.1007/JHEP12(2021)143. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_09601.FrameConnection
public import Papers.arxiv_2106_09601.GeneralizedLie
public import Papers.arxiv_2106_09601.SubbundleConnections
public import TauCeti.Analysis.InnerProductSpace.AlternatingForm
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

import Mathlib.Topology.FiberBundle.Constructions
import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
import TauCeti.Analysis.InnerProductSpace.Nondegenerate
import TauCeti.Geometry.Manifold.DifferentialForm.Regularity
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical

/-!
# Coordinate Cotangent Ricci Contraction and NS-NS Action Components (§4.3 & §5.1)

This module formalizes Section 4.3 (cotangent Riemann and Ricci contraction) and
the core definitions, orthonormal-basis inner-product expansions, and regularity/compact-support
lemmas for the NS-NS gravitational action (Section 5.1 Eq. (5.1)) of
`arXiv:2106.09601v1` (E. Boffo and P. Schupp) under standard Lean axioms. The global pointwise
divergence identity and Riemannian integral follow in `Papers.arxiv_2106_09601.NSNSAction`.

## Main declarations

- `Papers.arxiv_2106_09601.coordFormAnchoredConn`,
  `Papers.arxiv_2106_09601.coordCotangentRicciOfConn`: coordinate anchored connection and
  dual-basis trace of `generalizedRiemann` on coordinate 1-forms.
- `Papers.arxiv_2106_09601.nsFluxOneForm`, `Papers.arxiv_2106_09601.nsFluxVectorField`,
  `Papers.arxiv_2106_09601.nsRicciContraction`: global NS-NS flux 1-form, dual vector field,
  and `(g - B)`-twisted Ricci contraction.
- `Papers.arxiv_2106_09601.contMDiff_nsFluxOneForm`,
  `Papers.arxiv_2106_09601.contMDiff_nsFluxVectorField`,
  `Papers.arxiv_2106_09601.hasCompactSupport_nsFluxVectorField`: smoothness and compact support
  of the boundary-divergence vector field.

## Source correspondence

- `gradedPA_non-geom-fluxes2.tex` (`arXiv:2106.09601v1`):
  Section 4.3 (lines 647–655) and Section 5.1 (Eq. (5.1), lines 657–666).

## Formalization Notes

None in the definitions and regularity statements here; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_09601

open Bundle CovariantDerivative FiberBundle Matrix Riemannian.Tensor TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Matrix RealInnerProductSpace Topology

/-! ### 1. Cotangent generalized Riemann contraction and Eq. (5.2) (§4.3) -/
section CotangentRiemannCoord

variable {d : ℕ}

/-- Smooth Euclidean `Fin d`-valued coordinate anchored covariant derivative
`∇_{r(ζ)} σ` on `EuclideanSpace ℝ (Fin d)` for anchor `A` and connection symbols `Γ`. -/
def coordFormAnchoredConn
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (σ ζ : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (r : Fin d) : ℝ :=
  ∑ i : Fin d, ζ x i * (∑ p : Fin d, A x i p * coordDeriv p (fun y ↦ σ y r) x +
    ∑ k : Fin d, σ x k * Γ x i k r)

/-- Coordinate curvature contraction
`∑_l ⟨([∇_{dx^l}, ∇_{dx^j}] - ∇_{⟦r(dx^l), r(dx^j)⟧}) dx^k, ∂_l⟩` for an anchored
connection on holonomic 1-forms with `⟦r(dx^l), r(dx^j)⟧ = 0`. -/
def coordCotangentRicciOfConn
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) : ℝ :=
  ∑ l : Fin d, (∑ m : Fin d,
      (A x l m * coordDeriv m (fun y ↦ Γ y j k l) x -
        A x j m * coordDeriv m (fun y ↦ Γ y l k l) x) +
    ∑ m : Fin d, (Γ x l m l * Γ x j k m - Γ x j m l * Γ x l k m))

/-- Definitional unfolding of `coordCotangentRicciOfConn`. -/
theorem coordCotangentRicciOfConn_def
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    coordCotangentRicciOfConn A Γ x j k =
      ∑ l : Fin d, (∑ m : Fin d,
          (A x l m * coordDeriv m (fun y ↦ Γ y j k l) x -
            A x j m * coordDeriv m (fun y ↦ Γ y l k l) x) +
        ∑ m : Fin d, (Γ x l m l * Γ x j k m - Γ x j m l * Γ x l k m)) := by rfl

/-- Derivation of `coordCotangentRicciOfConn` from `[∇_{e^l}, ∇_{e^j}] e^k - ∇_{⟦e^l, e^j⟧} e^k`
on constant coordinate basis 1-forms `e^a = fun _ b ↦ if a = b then 1 else 0` with
`⟦r(e^l), r(e^j)⟧ = 0`. -/
theorem coordCotangentRicciOfConn_eq_commutator_trace
    (A : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (Γ : EuclideanSpace ℝ (Fin d) → Fin d → Fin d → Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    let e : Fin d → EuclideanSpace ℝ (Fin d) → Fin d → ℝ :=
      fun a _ b ↦ if a = b then 1 else 0
    coordCotangentRicciOfConn A Γ x j k =
      ∑ l : Fin d,
        (coordFormAnchoredConn A Γ (coordFormAnchoredConn A Γ (e k) (e j)) (e l) x l -
          coordFormAnchoredConn A Γ (coordFormAnchoredConn A Γ (e k) (e l)) (e j) x l -
          coordFormAnchoredConn A Γ (e k)
            (coordGenLieBracket (fun U y m ↦ ∑ a, U y a * A y a m) (e l) (e j)) x l) := by
  intro e
  have hgen0 : ∀ a b,
      coordGenLieBracket (fun U y m ↦ ∑ p, U y p * A y p m) (e a) (e b) = 0 :=
    fun a b ↦ coordGenLieBracket_const _ _ _
  have he_eval (a b : Fin d) (y : EuclideanSpace ℝ (Fin d)) (r : Fin d) :
      coordFormAnchoredConn A Γ (e b) (e a) y r = Γ y a b r := by
    simp [coordFormAnchoredConn, e]
  have hf_rew (a b r : Fin d) :
      (fun y ↦ coordFormAnchoredConn A Γ (e b) (e a) y r) = fun y ↦ Γ y a b r :=
    funext fun y ↦ he_eval a b y r
  have hstep (a b c r : Fin d) :
      coordFormAnchoredConn A Γ (coordFormAnchoredConn A Γ (e c) (e b)) (e a) x r =
        ∑ m : Fin d, A x a m * coordDeriv m (fun y ↦ Γ y b c r) x +
          ∑ m : Fin d, Γ x b c m * Γ x a m r := by
    have h0 : coordFormAnchoredConn A Γ (coordFormAnchoredConn A Γ (e c) (e b)) (e a) x r =
        ∑ i : Fin d, e a x i * (∑ p : Fin d, A x i p *
          coordDeriv p (fun y ↦ coordFormAnchoredConn A Γ (e c) (e b) y r) x +
          ∑ k : Fin d, coordFormAnchoredConn A Γ (e c) (e b) x k * Γ x i k r) := rfl
    rw [h0]
    simp_rw [hf_rew, he_eval]
    dsimp [e]
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [coordCotangentRicciOfConn_def]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have h0 : coordFormAnchoredConn A Γ (e k)
      (coordGenLieBracket (fun U y m ↦ ∑ a, U y a * A y a m) (e l) (e j)) x l = 0 := by
    rw [hgen0]; simp [coordFormAnchoredConn]
  rw [hstep l j k l, hstep j l k l, h0, sub_zero]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  ring

/-- Specialization of `coordCotangentRicciOfConn` to `contravariantConnSymbol` gives
`contravariantRicciCoord` (Eq. (5.2)). -/
theorem coordCotangentRicciOfConn_eq_contravariantRicciCoord
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    coordCotangentRicciOfConn (fun y ↦ Ginv y + Pi y) (contravariantConnSymbol Ginv Pi) x j k =
      contravariantRicciCoord Ginv Pi x j k := by
  rw [coordCotangentRicciOfConn_def, contravariantRicciCoord_def]

/-- Specialization of `coordCotangentRicciOfConn` to `contravariantSymConn` gives
`contravariantSymRicciCoord` (line 682). -/
theorem coordCotangentRicciOfConn_eq_contravariantSymRicciCoord
    (Ginv Pi : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    coordCotangentRicciOfConn (fun y ↦ Ginv y + Pi y) (contravariantSymConn Ginv Pi) x j k =
      contravariantSymRicciCoord Ginv Pi x j k := by
  rw [coordCotangentRicciOfConn_def, contravariantSymRicciCoord_def]

end CotangentRiemannCoord

/-! ### 2. NS-NS gravitational action definitions, ONB norms, and regularity (Eq. 5.1) -/
section NSNSAction

open Module exteriorPower Set

section ManifoldAction

variable {E Hm M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Hm] {I : ModelWithCorners ℝ E Hm} [TopologicalSpace M] [ChartedSpace Hm M]
  [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Pointwise inner-product 1-form `w ↦ ⟨B_x, ι_w dB_x⟩` in `Λ² T*_x M`. -/
def nsFluxOneForm (B : SmoothForm I M ℝ 2) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun w := alternatingFormInner (TangentSpace I x) 2 (B.1 x)
        (((mextDerivₗ I 2 B).1 x).curryLeftTopological w)
      map_add' w₁ w₂ := by
        have hmap : (((mextDerivₗ I 2 B).1 x).curryLeftTopological (w₁ + w₂)) =
            (((mextDerivₗ I 2 B).1 x).curryLeftTopological w₁) +
              (((mextDerivₗ I 2 B).1 x).curryLeftTopological w₂) := by
          ext v; simp [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
        rw [hmap, LinearMap.map_add]
      map_smul' c w := by
        have hmap : (((mextDerivₗ I 2 B).1 x).curryLeftTopological (c • w)) =
            c • (((mextDerivₗ I 2 B).1 x).curryLeftTopological w) := by
          ext v; simp [ContinuousAlternatingMap.curryLeftTopological_apply_apply]
        rw [hmap, LinearMap.map_smul, RingHom.id_apply] }

@[simp]
theorem nsFluxOneForm_apply (B : SmoothForm I M ℝ 2) (x : M) (w : TangentSpace I x) :
    nsFluxOneForm B x w = alternatingFormInner (TangentSpace I x) 2 (B.1 x)
      (((mextDerivₗ I 2 B).1 x).curryLeftTopological w) := by
  simp [nsFluxOneForm]

section BundleMetric

variable [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- Globally smooth vector field `V` dual to `nsFluxOneForm B` under the Riemannian metric `g`,
producing the boundary divergence term in Eq. (5.1). -/
def nsFluxVectorField (B : SmoothForm I M ℝ 2) (x : M) : TangentSpace I x :=
  (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).sharp x (nsFluxOneForm B x)

@[simp]
theorem inner_nsFluxVectorField (B : SmoothForm I M ℝ 2) (x : M) (w : TangentSpace I x) :
    inner ℝ (nsFluxVectorField B x) w = nsFluxOneForm B x w := by
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  rw [← ContMDiffNondegenerateMetric.ofRiemannianBundle_apply (I := I) (M := M) x]
  exact g.apply_sharp_apply x (nsFluxOneForm B x) w

section MetricAction

variable [T2Space M]

/-- Contraction `Tr(g⁻¹ ∘ (g - B) ∘ g⁻¹ ∘ Ric^{∇̃})` of the `H`-twisted tangent Ricci tensor
against `g⁻¹ ∘ (g - B) ∘ g⁻¹` (`H = dB`), Eq. (5.1). -/
def nsRicciContraction (B : SmoothForm I M ℝ 2) (x : M) : ℝ :=
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  let covH := hTwistedConnection g (mextDerivₗ I 2 B)
  LinearMap.trace ℝ (TangentSpace I x)
    (((g x).toBilinForm.metricOp (g.nondegenerate x)
        ((g x).toBilinForm - B.bilinFormAt x)).comp
      ((g x).toBilinForm.metricOp (g.nondegenerate x) (covH.ricciTensor x)))

/-- Definitional unfolding of `nsRicciContraction`. -/
theorem nsRicciContraction_def (B : SmoothForm I M ℝ 2) (x : M) :
    nsRicciContraction B x =
      let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
      let covH := hTwistedConnection g (mextDerivₗ I 2 B)
      LinearMap.trace ℝ (TangentSpace I x)
        (((g x).toBilinForm.metricOp (g.nondegenerate x)
            ((g x).toBilinForm - B.bilinFormAt x)).comp
          ((g x).toBilinForm.metricOp (g.nondegenerate x) (covH.ricciTensor x))) := by rfl

end MetricAction

end BundleMetric

end ManifoldAction

/-- In an arbitrary ordered basis `b` with dual basis `d = dualBasis innerₗ b`,
`alternatingFormInner` at degree 2 expands as `1/2 ∑_{i,j} α(b_i, b_j) β(d_i, d_j)`. -/
theorem alternatingFormInner_two_eq_half_sum_basis {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : Module.Basis ι ℝ V) (α β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    alternatingFormInner V 2 α β = (2⁻¹ : ℝ) * ∑ i : ι, ∑ j : ι,
      α ![b i, b j] *
        β ![LinearMap.BilinForm.dualBasis (innerₗ V) nondegenerate_inner b i,
            LinearMap.BilinForm.dualBasis (innerₗ V) nondegenerate_inner b j] := by
  classical
  let d := LinearMap.BilinForm.dualBasis (innerₗ V) nondegenerate_inner b
  rw [alternatingFormInner_apply, Module.Basis.alternatingFormEquiv_symm_eq_sum b α,
    real_inner_comm, inner_sum]
  simp_rw [inner_smul_right, inner_alternatingFormEquiv_symm_ιMulti]
  have hsymm (i j : ι) : α ![b j, b i] * β ![d j, d i] = α ![b i, b j] * β ![d i, d j] := by
    change α.toAlternatingMap ![b j, b i] * β.toAlternatingMap ![d j, d i] =
      α.toAlternatingMap ![b i, b j] * β.toAlternatingMap ![d i, d j]
    have ha := α.map_swap ![b i, b j] Fin.zero_ne_one
    have hb := β.map_swap ![d i, d j] Fin.zero_ne_one
    have hba : ![b i, b j] ∘ Equiv.swap (0 : Fin 2) 1 = ![b j, b i] := by
      ext r; fin_cases r <;> rfl
    have hbb : ![d i, d j] ∘ Equiv.swap (0 : Fin 2) 1 = ![d j, d i] := by
      ext r; fin_cases r <;> rfl
    rw [hba] at ha; rw [hbb] at hb; rw [ha, hb]; ring
  have hdiag (i : ι) : α ![b i, b i] * β ![d i, d i] = 0 := by
    have ha := α.map_eq_zero_of_eq ![b i, b i] (i := 0) (j := 1) rfl (by decide)
    simp [ha]
  let f : ι → ι → ℝ := fun i j ↦ α ![b i, b j] * β ![d i, d j]
  have hsum_pair :
      (∑ i : ι, ∑ j : ι, f i j) =
        2 * ∑ s : powersetCard ι 2,
          f ((powersetCard.ofFinEmbEquiv.symm s) 0)
            ((powersetCard.ofFinEmbEquiv.symm s) 1) := by
    let pEmb : powersetCard ι 2 → ι × ι := fun s ↦
      (powersetCard.ofFinEmbEquiv.symm s 0, powersetCard.ofFinEmbEquiv.symm s 1)
    by_cases hne : (Finset.univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2)).Nonempty
    · obtain ⟨p0, hp0⟩ := hne
      have hp0' : p0.1 ≠ p0.2 := (Finset.mem_filter.mp hp0).2
      let s0 : powersetCard ι 2 :=
        ⟨{p0.1, p0.2}, powersetCard.mem_iff.mpr (Finset.card_pair hp0')⟩
      have hsum_bij :
          (∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2), f p.1 p.2) =
            2 * ∑ s : powersetCard ι 2, f (pEmb s).1 (pEmb s).2 := by
        have hmap :
            (∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2), f p.1 p.2) =
              ∑ s : powersetCard ι 2,
                ∑ p ∈ Finset.univ.filter
                    (fun p : ι × ι ↦ p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset ι) = s.1),
                  f p.1 p.2 := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : ι × ι ↦
              if h : p.1 ≠ p.2 then
                (⟨{p.1, p.2}, powersetCard.mem_iff.mpr (Finset.card_pair h)⟩ : powersetCard ι 2)
              else s0)
            (fun _ _ ↦ Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext ⟨a, c⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hac, h⟩
            rw [dite_eq_left hac] at h
            exact ⟨hac, congrArg Subtype.val h⟩
          · rintro ⟨hac, h⟩
            refine ⟨hac, ?_⟩
            rw [dite_eq_left hac]
            exact Subtype.ext h
        rw [hmap, Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        set i₀ := (powersetCard.ofFinEmbEquiv.symm s) 0
        set j₀ := (powersetCard.ofFinEmbEquiv.symm s) 1
        have hij : i₀ ≠ j₀ :=
          (powersetCard.ofFinEmbEquiv.symm s).injective.ne (by decide : (0 : Fin 2) ≠ 1)
        have hs1 : s.1 = {i₀, j₀} := by
          ext x
          change x ∈ s ↔ x ∈ ({i₀, j₀} : Finset ι)
          rw [← powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s x]
          simp [Set.mem_range, Fin.exists_fin_two, i₀, j₀, eq_comm]
        have hfilt :
            Finset.univ.filter (fun p : ι × ι ↦ p.1 ≠ p.2 ∧ ({p.1, p.2} : Finset ι) = s.1) =
              {(i₀, j₀), (j₀, i₀)} := by
          ext ⟨a, c⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq, hs1]
          constructor
          · rintro ⟨hac, hset⟩
            have ha : a = i₀ ∨ a = j₀ := by
              have := Finset.mem_insert.mp (hset ▸ Finset.mem_insert_self a {c})
              simpa using this
            have hc : c = i₀ ∨ c = j₀ := by
              have := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self c)
              simpa using this
            rcases ha with rfl | rfl <;> rcases hc with rfl | rfl
            · exact absurd rfl hac
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hac
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hij, rfl⟩
            · exact ⟨hij.symm, Finset.pair_comm j₀ i₀⟩
        rw [hfilt, Finset.sum_pair (fun h ↦ hij (Prod.mk.inj h).1)]
        have hs2 : f j₀ i₀ = f i₀ j₀ := hsymm i₀ j₀
        rw [hs2]; dsimp [pEmb, i₀, j₀]; ring
      have hdiag0 : (∑ p ∈ Finset.univ.filter (fun p : ι × ι ↦ ¬p.1 ≠ p.2), f p.1 p.2) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hp
        rw [hp]; exact hdiag p.2
      have hsplit : (∑ i : ι, ∑ j : ι, f i j) = ∑ p : ι × ι, f p.1 p.2 :=
        (Fintype.sum_prod_type (fun p : ι × ι ↦ f p.1 p.2)).symm
      rw [hsplit, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun p : ι × ι ↦ p.1 ≠ p.2)
        (fun p : ι × ι ↦ f p.1 p.2), hdiag0, add_zero, hsum_bij]
    · have hempty : ∀ i j : ι, i = j := fun i j ↦ by
        by_contra hij
        exact hne ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩
      have hise : IsEmpty (powersetCard ι 2) := ⟨fun s ↦ by
        have hij := (powersetCard.ofFinEmbEquiv.symm s).injective.ne (by decide : (0 : Fin 2) ≠ 1)
        exact hij (hempty _ _)⟩
      have h1 : (∑ i : ι, ∑ j : ι, f i j) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
          rw [hempty j i]; exact hdiag i
      rw [h1, Finset.sum_eq_zero (fun s _ ↦ isEmptyElim s), mul_zero]
  have hpow : (∑ s : powersetCard ι 2,
      α (b ∘ powersetCard.ofFinEmbEquiv.symm s) *
        β (d ∘ powersetCard.ofFinEmbEquiv.symm s)) =
      ∑ s : powersetCard ι 2,
        f ((powersetCard.ofFinEmbEquiv.symm s) 0)
          ((powersetCard.ofFinEmbEquiv.symm s) 1) := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    have h1 : (b ∘ powersetCard.ofFinEmbEquiv.symm s) =
        ![b (powersetCard.ofFinEmbEquiv.symm s 0),
          b (powersetCard.ofFinEmbEquiv.symm s 1)] := by
      ext r; fin_cases r <;> rfl
    have h2 : (d ∘ powersetCard.ofFinEmbEquiv.symm s) =
        ![d (powersetCard.ofFinEmbEquiv.symm s 0),
          d (powersetCard.ofFinEmbEquiv.symm s 1)] := by
      ext r; fin_cases r <;> rfl
    simp [f, h1, h2]
  rw [hpow, hsum_pair]; ring

/-- Orthonormal-basis formula for `alternatingFormInner` at degree 2:
`alternatingFormInner V 2 α β = 1/2 ∑_{i,j} α(b_i, b_j) β(b_i, b_j)`. -/
theorem alternatingFormInner_two_eq_half_sum_onb {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : OrthonormalBasis ι ℝ V) (α β : V [⋀^Fin 2]→L[ℝ] ℝ) :
    alternatingFormInner V 2 α β =
      (2⁻¹ : ℝ) * ∑ i : ι, ∑ j : ι, α ![b i, b j] * β ![b i, b j] := by
  have hd (i : ι) :
      LinearMap.BilinForm.dualBasis (innerₗ V) nondegenerate_inner b.toBasis i = b i := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    have heq (w : V) :
        inner ℝ (LinearMap.BilinForm.dualBasis (innerₗ V) nondegenerate_inner b.toBasis i) w =
          inner ℝ (b i) w := by
      rw [Module.Basis.inner_dualBasis_left]
      change (b.repr w) i = inner ℝ (b i) w
      rw [b.repr_apply_apply, real_inner_comm]
    rw [inner_sub_left, heq, sub_self]
  simpa [hd] using alternatingFormInner_two_eq_half_sum_basis b.toBasis α β

/-- Orthonormal-basis formula for `alternatingFormInner` at degree 3:
`6 * alternatingFormInner V 3 H H = ∑_{i,j,k} H(b_i, b_j, b_k)²`. -/
theorem six_mul_alternatingFormInner_three_eq_sum_sq {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    [LinearOrder ι] (b : OrthonormalBasis ι ℝ V) (H : V [⋀^Fin 3]→L[ℝ] ℝ) :
    6 * alternatingFormInner V 3 H H =
      ∑ i : ι, ∑ j : ι, ∑ k : ι, (H ![b i, b j, b k]) ^ 2 := by
  classical
  rw [alternatingFormInner_eq_sum b H H]
  have hsq_perm (σ : Equiv.Perm (Fin 3)) (v : Fin 3 → V) : (H (v ∘ σ)) ^ 2 = (H v) ^ 2 := by
    change (H.toAlternatingMap (v ∘ σ)) ^ 2 = (H.toAlternatingMap v) ^ 2
    rw [H.toAlternatingMap.map_perm v σ]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Units.smul_def, sq]
  let distinctTriples : Finset (ι × ι × ι) :=
    Finset.univ.filter fun t : ι × ι × ι ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2
  have hsum_all :
      (∑ i : ι, ∑ j : ι, ∑ k : ι, (H ![b i, b j, b k]) ^ 2) =
        ∑ t ∈ distinctTriples, (H ![b t.1, b t.2.1, b t.2.2]) ^ 2 := by
    have hprod2 : (∑ i : ι, ∑ p : ι × ι, (H ![b i, b p.1, b p.2]) ^ 2) =
        ∑ t : ι × ι × ι, (H ![b t.1, b t.2.1, b t.2.2]) ^ 2 :=
      (Fintype.sum_prod_type fun t : ι × ι × ι ↦ (H ![b t.1, b t.2.1, b t.2.2]) ^ 2).symm
    have h1 : (∑ i : ι, ∑ j : ι, ∑ k : ι, (H ![b i, b j, b k]) ^ 2) =
        ∑ t : ι × ι × ι, (H ![b t.1, b t.2.1, b t.2.2]) ^ 2 := by
      rw [← hprod2]
      refine Finset.sum_congr rfl fun i _ ↦
        (Fintype.sum_prod_type fun p : ι × ι ↦ (H ![b i, b p.1, b p.2]) ^ 2).symm
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : ι × ι × ι ↦ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)
      (fun t : ι × ι × ι ↦ (H ![b t.1, b t.2.1, b t.2.2]) ^ 2)]
    have hzero : (∑ t ∈ Finset.univ.filter
        (fun t : ι × ι × ι ↦ ¬(t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2)),
        (H ![b t.1, b t.2.1, b t.2.2]) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at ht
      by_cases h12 : t.1 = t.2.1
      · have hz := H.map_eq_zero_of_eq ![b t.1, b t.2.1, b t.2.2] (i := 0) (j := 1)
          (by simp [h12]) (by decide)
        simp [hz]
      · by_cases h13 : t.1 = t.2.2
        · have hz := H.map_eq_zero_of_eq ![b t.1, b t.2.1, b t.2.2] (i := 0) (j := 2)
            (by simp [h13]) (by decide)
          simp [hz]
        · have h23 := ht h12 h13
          have hz := H.map_eq_zero_of_eq ![b t.1, b t.2.1, b t.2.2] (i := 1) (j := 2)
            (by simp [h23]) (by decide)
          simp [hz]
    rw [hzero, add_zero]
  rw [hsum_all]
  by_cases hne : distinctTriples.Nonempty
  · obtain ⟨t0, ht0⟩ := hne
    have ht0' : t0.1 ≠ t0.2.1 ∧ t0.1 ≠ t0.2.2 ∧ t0.2.1 ≠ t0.2.2 := (Finset.mem_filter.mp ht0).2
    have hcard0 : ({t0.1, t0.2.1, t0.2.2} : Finset ι).card = 3 := by
      rw [Finset.card_insert_of_notMem (a := t0.1) (s := {t0.2.1, t0.2.2})
          (by simp [ht0'.1, ht0'.2.1]),
        Finset.card_pair ht0'.2.2]
    let s0 : powersetCard ι 3 :=
      ⟨{t0.1, t0.2.1, t0.2.2}, powersetCard.mem_iff.mpr hcard0⟩
    have hfiber :
        (∑ t ∈ distinctTriples, (H ![b t.1, b t.2.1, b t.2.2]) ^ 2) =
          ∑ s : powersetCard ι 3,
            ∑ t ∈ distinctTriples.filter
                (fun t : ι × ι × ι ↦ ({t.1, t.2.1, t.2.2} : Finset ι) = s.1),
              (H ![b t.1, b t.2.1, b t.2.2]) ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun t : ι × ι × ι ↦
          if h : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 then
            (⟨{t.1, t.2.1, t.2.2}, powersetCard.mem_iff.mpr (by
              rw [Finset.card_insert_of_notMem (a := t.1) (s := {t.2.1, t.2.2})
                  (by simp [h.1, h.2.1]),
                Finset.card_pair h.2.2])⟩ : powersetCard ι 3)
          else s0)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext ⟨a, c, e⟩
      simp only [Finset.mem_filter, distinctTriples, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h, hs⟩
        rw [dite_eq_left h] at hs
        exact ⟨h, congrArg Subtype.val hs⟩
      · rintro ⟨h, hs⟩
        refine ⟨h, ?_⟩
        rw [dite_eq_left h]
        exact Subtype.ext hs
    rw [hfiber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    set e₀ : Fin 3 ↪o ι := powersetCard.ofFinEmbEquiv.symm s
    have hrange : (s.1 : Set ι) = Set.range e₀ :=
      Set.ext fun z ↦ (powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem s z).symm
    let φ : Equiv.Perm (Fin 3) → ι × ι × ι := fun σ ↦ (e₀ (σ 0), e₀ (σ 1), e₀ (σ 2))
    have hφ_inj : Function.Injective φ := by
      intro σ₁ σ₂ h
      ext r
      have h0 : σ₁ 0 = σ₂ 0 := e₀.injective (Prod.mk.inj h).1
      have h1 : σ₁ 1 = σ₂ 1 := e₀.injective (Prod.mk.inj (Prod.mk.inj h).2).1
      have h2 : σ₁ 2 = σ₂ 2 := e₀.injective (Prod.mk.inj (Prod.mk.inj h).2).2
      fin_cases r
      · exact congrArg Fin.val h0
      · exact congrArg Fin.val h1
      · exact congrArg Fin.val h2
    have him : Finset.image φ Finset.univ =
        distinctTriples.filter (fun t : ι × ι × ι ↦ ({t.1, t.2.1, t.2.2} : Finset ι) = s.1) := by
      ext ⟨a, c, e⟩
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
        distinctTriples, Prod.mk.injEq, φ]
      constructor
      · rintro ⟨σ, ha, hc, he⟩
        subst ha hc he
        refine ⟨⟨e₀.injective.ne (σ.injective.ne (by decide)),
          e₀.injective.ne (σ.injective.ne (by decide)),
          e₀.injective.ne (σ.injective.ne (by decide))⟩, ?_⟩
        apply Finset.coe_injective
        rw [hrange]
        ext z
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_range]
        constructor
        · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
        · rintro ⟨r, rfl⟩
          have hr := (show σ.symm r = 0 ∨ σ.symm r = 1 ∨ σ.symm r = 2 by omega)
          rcases hr with hr | hr | hr
          · left; exact congrArg e₀ (by simpa using congrArg σ hr)
          · right; left; exact congrArg e₀ (by simpa using congrArg σ hr)
          · right; right; exact congrArg e₀ (by simpa using congrArg σ hr)
      · rintro ⟨⟨hac, hae, hce⟩, hset⟩
        have ha_r : a ∈ Set.range e₀ := by
          rw [← hrange]; exact Finset.mem_coe.mpr (hset ▸ Finset.mem_insert_self a _)
        have hc_r : c ∈ Set.range e₀ := by
          rw [← hrange]
          exact Finset.mem_coe.mpr (hset ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self c _))
        have he_r : e ∈ Set.range e₀ := by
          rw [← hrange]
          have hmem : e ∈ ({a, c, e} : Finset ι) :=
            Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self e))
          exact Finset.mem_coe.mpr (hset ▸ hmem)
        rcases ha_r with ⟨ia, rfl⟩
        rcases hc_r with ⟨ic, rfl⟩
        rcases he_r with ⟨ie, rfl⟩
        have hia_c : ia ≠ ic := fun h ↦ hac (congrArg e₀ h)
        have hia_e : ia ≠ ie := fun h ↦ hae (congrArg e₀ h)
        have hic_e : ic ≠ ie := fun h ↦ hce (congrArg e₀ h)
        let f : Fin 3 → Fin 3 := ![ia, ic, ie]
        have hf_inj : Function.Injective f := by
          intro u v huv; fin_cases u <;> fin_cases v
          · rfl
          · exact absurd huv hia_c
          · exact absurd huv hia_e
          · exact absurd huv.symm hia_c
          · rfl
          · exact absurd huv hic_e
          · exact absurd huv.symm hia_e
          · exact absurd huv.symm hic_e
          · rfl
        exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj), rfl, rfl, rfl⟩
    rw [← him, Finset.sum_image (fun σ₁ _ σ₂ _ h ↦ hφ_inj h)]
    have hperm_eq (σ : Equiv.Perm (Fin 3)) :
        (H ![b (φ σ).1, b (φ σ).2.1, b (φ σ).2.2]) ^ 2 = (H (b ∘ e₀)) ^ 2 := by
      have hvec : ![b (φ σ).1, b (φ σ).2.1, b (φ σ).2.2] = (b ∘ e₀) ∘ σ := by
        ext r; fin_cases r <;> rfl
      rw [hvec, hsq_perm]
    have hcard_perm : (Finset.univ : Finset (Equiv.Perm (Fin 3))).card = 6 := by decide
    simp_rw [hperm_eq, Finset.sum_const, hcard_perm, nsmul_eq_mul, Nat.cast_ofNat, sq]
  · have hdt : distinctTriples = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hise : IsEmpty (powersetCard ι 3) := ⟨fun s ↦ by
      set e₀ := powersetCard.ofFinEmbEquiv.symm s
      have hmem : (e₀ 0, e₀ 1, e₀ 2) ∈ distinctTriples :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          e₀.injective.ne (by decide), e₀.injective.ne (by decide), e₀.injective.ne (by decide)⟩
      rw [hdt] at hmem
      exact Finset.notMem_empty _ hmem⟩
    rw [hdt, Finset.sum_empty, Finset.sum_eq_zero (fun s _ ↦ isEmptyElim s), mul_zero]

section NSNSRegularityAndHelpers

variable {E Hm M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace Hm] {I : ModelWithCorners ℝ E Hm} [TopologicalSpace M] [ChartedSpace Hm M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Smoothness (`ContMDiffOn`) characterization for sections of the trivial scalar bundle
`Bundle.Trivial M ℝ`. -/
theorem contMDiffOn_trivial_mk_iff {n : ℕ∞ω} {f : M → ℝ} {u : Set M} :
    ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) n
        (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (f y)) u ↔
      ContMDiffOn I 𝓘(ℝ) n f u := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hx' := (Bundle.contMDiffWithinAt_section_iff (IB := I) (F := ℝ) (E := Bundle.Trivial M ℝ)
      (s := f) (a := u) (x₀ := x)).mp (h x hx)
    rwa [Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Bundle.Trivial M ℝ) x)] at hx'
  · refine (Bundle.contMDiffWithinAt_section_iff (IB := I) (F := ℝ) (E := Bundle.Trivial M ℝ)
      (s := f) (a := u) (x₀ := x)).mpr ?_
    rw [Bundle.Trivial.eq_trivialization M ℝ (trivializationAt ℝ (Bundle.Trivial M ℝ) x)]
    exact h x hx

/-- Smoothness (`C^∞`) of the evaluated `H`-contorsion vector field `y ↦ A_y (X y) (Z y)`. -/
theorem contMDiff_hContorsionOneForm_apply
    (g : ContMDiffNondegenerateMetric (I := I) (M := M)) (H : SmoothForm I M ℝ 3)
    {X Z : Π x : M, TangentSpace I x}
    (hX : ContMDiff I I.tangent ∞ (T% X)) (hZ : ContMDiff I I.tangent ∞ (T% Z)) :
    ContMDiff I I.tangent ∞ (T% (fun y ↦ hContorsionOneForm g H y (X y) (Z y))) := by
  let HR : RoughForm I M ℝ 3 := H.1
  have hH (y : M) : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 3]→L[ℝ] ℝ)) ∞
      (fun z ↦ TotalSpace.mk' (E [⋀^Fin 3]→L[ℝ] ℝ) z (HR z)) y := by
    simpa only [SmoothForm.toContMDiffSection_apply] using H.toContMDiffSection.contMDiff y
  let ψ : (y : M) → TangentSpace I y [⋀^Fin 1]→L[ℝ] ℝ :=
    fun y ↦ ((HR.interior Z).interior X) y
  have hψ : ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 1]→L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E [⋀^Fin 1]→L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z [⋀^Fin 1]→L[ℝ] ℝ) y (ψ y)) := fun y ↦
    RoughForm.contMDiffAt_interior (hX y) (RoughForm.contMDiffAt_interior (hZ y) (hH y))
  let Φ : (y : M) → TangentSpace I y →L[ℝ] ℝ := fun y ↦
    -(2⁻¹ : ℝ) •
      (ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I y) ℝ 0).symm (ψ y)
  have hΦ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun z ↦ TangentSpace I z →L[ℝ] ℝ) y (Φ y)) :=
    contMDiff_const.smul_section fun y ↦
      (contMDiffAt_ofSubsingleton_iff.mp (by simpa [ψ] using hψ y))
  refine (g.contMDiff_sharp le_rfl hΦ).congr fun y ↦ congrArg (TotalSpace.mk' E y) ?_
  refine (g.eq_sharp_iff y _ (Φ y)).2 fun w ↦ ?_
  have htuple : Matrix.vecCons (Z y) (Matrix.vecCons (X y) fun _ : Fin 1 ↦ w) =
      ![Z y, X y, w] := by
    ext i; fin_cases i <;> rfl
  rw [apply_hContorsionOneForm]
  simp [Φ, ψ, HR, RoughForm.interior_apply, htuple]

section WithRiemannian

variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

omit [FiniteDimensional ℝ E] in
/-- Smoothness (`C^∞`) of the pointwise Riemannian inner product of two smooth vector fields. -/
theorem contMDiff_inner_bundle {Y Z : Π x : M, TangentSpace I x}
    (hY : ContMDiff I I.tangent ∞ (T% Y)) (hZ : ContMDiff I I.tangent ∞ (T% Z)) :
    ContMDiff I 𝓘(ℝ) ∞ (fun y ↦ inner ℝ (Y y) (Z y)) := by
  let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
  have hc : ContMDiff I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun y ↦ TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y (g y (Y y) (Z y))) :=
    (g.contMDiff.clm_bundle_apply hY).clm_bundle_apply hZ
  have hs := contMDiffOn_univ.mpr hc
  rw [contMDiffOn_trivial_mk_iff] at hs
  have heq : (fun y ↦ inner ℝ (Y y) (Z y)) = fun y ↦ g y (Y y) (Z y) :=
    funext fun y ↦ (ContMDiffNondegenerateMetric.ofRiemannianBundle_apply I M y (Y y) (Z y)).symm
  rw [heq]
  exact contMDiffOn_univ.mp hs

/-- Smoothness (`C^∞`) of the 1-form `nsFluxOneForm B`. -/
theorem contMDiff_nsFluxOneForm (B : SmoothForm I M ℝ 2) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) ∞
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ)
        (E := fun y : M ↦ TangentSpace I y →L[ℝ] ℝ) x (nsFluxOneForm B x)) := by
  classical
  intro x₀
  let e := trivializationAt E (TangentSpace I) x₀
  let e' := trivializationAt ℝ (Bundle.Trivial M ℝ) x₀
  let bE := Module.finBasis ℝ E
  have hu_mem : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x₀
  have hu_open : IsOpen e.baseSet := e.open_baseSet
  have hmaps : MapsTo id e.baseSet (e.baseSet ∩ e'.baseSet) := fun _ hy ↦
    ⟨hy, by rw [Bundle.Trivial.eq_trivialization M ℝ e']; exact Set.mem_univ _⟩
  let v : Fin (Module.finrank ℝ E) → Π y : M, TangentSpace I y := fun i y ↦
    if hy : y ∈ e.baseSet then e.orthonormalBasis bE ⟨y, hy⟩ i else 0
  have hv (i : Fin (Module.finrank ℝ E)) :
      ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞ (fun y ↦ TotalSpace.mk' E y (v i y)) e.baseSet :=
    e.contMDiffOn_orthonormalBasis bE i
  have hhom := contMDiffOn_hom_of_localFrame (I := I) (n := (∞ : ℕ∞ω)) (e := e) (e' := e') bE
    (u := e.baseSet) contMDiffOn_id hmaps (A := nsFluxOneForm B) fun j ↦ ?_
  · exact hhom.contMDiffAt (hu_open.mem_nhds hu_mem)
  · have hej : ContMDiffOn I (I.prod 𝓘(ℝ, E)) ∞
        (fun y ↦ TotalSpace.mk' E y (e.localFrame bE j y)) e.baseSet :=
      e.contMDiffOn_localFrame_baseSet (n := ∞) bE j
    have hB_cd (i k : Fin (Module.finrank ℝ E)) :
        ContMDiffOn I 𝓘(ℝ) ∞ (fun y ↦ B.1 y ![v i y, v k y]) e.baseSet := by
      have happ := (B.contMDiff.contMDiffOn (s := e.baseSet)).continuousAlternatingMap_bundle_apply
        (b := id) (v := ![v i, v k]) fun r ↦ by fin_cases r; exacts [hv i, hv k]
      exact contMDiffOn_trivial_mk_iff.mp
        (happ.congr fun y _ ↦ congrArg (TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y)
          (by congr 1; ext r; fin_cases r <;> rfl))
    have hH_cd (i k : Fin (Module.finrank ℝ E)) :
        ContMDiffOn I 𝓘(ℝ) ∞
          (fun y ↦ (mextDerivₗ I 2 B).1 y ![e.localFrame bE j y, v i y, v k y]) e.baseSet := by
      have happ := ((mextDerivₗ I 2 B).contMDiff.contMDiffOn
        (s := e.baseSet)).continuousAlternatingMap_bundle_apply
        (b := id) (v := ![e.localFrame bE j, v i, v k])
        fun r ↦ by fin_cases r; exacts [hej, hv i, hv k]
      exact contMDiffOn_trivial_mk_iff.mp
        (happ.congr fun y _ ↦ congrArg (TotalSpace.mk' ℝ (E := Bundle.Trivial M ℝ) y)
          (by congr 1; ext r; fin_cases r <;> rfl))
    have hscal : ContMDiffOn I 𝓘(ℝ) ∞
        (fun y ↦ (2⁻¹ : ℝ) * ∑ i : Fin (Module.finrank ℝ E),
          ∑ k : Fin (Module.finrank ℝ E),
            B.1 y ![v i y, v k y] *
              (mextDerivₗ I 2 B).1 y ![e.localFrame bE j y, v i y, v k y]) e.baseSet :=
      contMDiffOn_const.mul <| contMDiffOn_finsetSum fun i _ ↦
        contMDiffOn_finsetSum fun k _ ↦ (hB_cd i k).mul (hH_cd i k)
    refine (contMDiffOn_trivial_mk_iff.mpr hscal).congr fun y hy ↦ ?_
    congr 1
    rw [nsFluxOneForm_apply,
      alternatingFormInner_two_eq_half_sum_onb (e.orthonormalBasis bE ⟨y, hy⟩)]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [v, hy, ↓reduceDIte, ContinuousAlternatingMap.curryLeftTopological_apply_apply]
    rfl

/-- Smoothness (`C^∞`) of the vector field `nsFluxVectorField B`. -/
theorem contMDiff_nsFluxVectorField (B : SmoothForm I M ℝ 2) :
    ContMDiff I I.tangent ∞ (T% (nsFluxVectorField B)) :=
  (ContMDiffNondegenerateMetric.ofRiemannianBundle I M).contMDiff_sharp le_rfl
    (contMDiff_nsFluxOneForm B)

/-- If `B` has compact support, then `nsFluxVectorField B` has compact support. -/
theorem hasCompactSupport_nsFluxVectorField (B : SmoothForm I M ℝ 2)
    (hc : HasCompactSupport (β := E [⋀^Fin 2]→L[ℝ] ℝ) B.1) :
    HasCompactSupport (β := E) (nsFluxVectorField B) := by
  refine hc.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ (isClosed_tsupport _))
  intro x hx
  by_contra hnt
  have hB0 : B.1 x = 0 := image_eq_zero_of_notMem_tsupport hnt
  have hV0 : nsFluxVectorField B x = 0 := by
    let g := ContMDiffNondegenerateMetric.ofRiemannianBundle I M
    change g.sharp x (nsFluxOneForm B x) = 0
    have h1 : nsFluxOneForm B x = 0 := by
      ext w
      rw [zero_apply, nsFluxOneForm_apply, hB0, map_zero, LinearMap.zero_apply]
    simp [h1]
  exact hx hV0

end WithRiemannian

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Manifold derivative of an inverse matrix `y ↦ (G y)⁻¹` at a point `x` where `G x = 1`. -/
theorem mvfderiv_inv_matrix_at_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {G : M → Matrix ι ι ℝ} {x : M}
    (hG : ∀ i j : ι, ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ G y i j) x)
    (hGx : G x = 1) (v : TangentSpace I x) (a c : ι) :
    mvfderiv I (fun y ↦ (G y)⁻¹ a c) x v = -mvfderiv I (fun y ↦ G y a c) x v := by
  have hunit : ∀ (u : ℤˣ) (r : ℝ), u • r = ((u : ℤ) : ℝ) * r := fun u r ↦ by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp
  have hdet_cd_gen : ∀ (H : M → Matrix ι ι ℝ),
      (∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ H y i j) x) →
      ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ (H y).det) x := fun H hH ↦ by
    have hrew : (fun y ↦ (H y).det) =
        fun y ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : ι, H y (σ i) i := by
      ext y; simp [Matrix.det_apply, hunit]
    rw [hrew]
    exact ContMDiffAt.sum fun σ _ ↦ contMDiffAt_const.mul (ContMDiffAt.prod fun i _ ↦ hH (σ i) i)
  have hdet_cd : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ (G y).det) x := hdet_cd_gen G hG
  have hdet1 : (G x).det ≠ 0 := by rw [hGx, Matrix.det_one]; exact one_ne_zero
  have hunit_ev : ∀ᶠ y in 𝓝 x, IsUnit (G y).det :=
    (hdet_cd.continuousAt.eventually_ne hdet1).mono fun _ h ↦ h.isUnit
  have hinv_cd (i j : ι) : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ (G y)⁻¹ i j) x := by
    have heq : (fun y ↦ (G y)⁻¹ i j) = fun y ↦ ((G y).det)⁻¹ * (G y).adjugate i j :=
      funext fun y ↦ by rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv]
    rw [heq]
    have hadj : ContMDiffAt I 𝓘(ℝ) ∞ (fun y ↦ (G y).adjugate i j) x := by
      have hrew : (fun y ↦ (G y).adjugate i j) =
          fun y ↦ ((G y).updateRow j (Pi.single i 1)).det := by
        ext y; exact Matrix.adjugate_apply (G y) i j
      rw [hrew]
      refine hdet_cd_gen _ fun μ ν ↦ ?_
      by_cases hμ : μ = j
      · subst hμ; simp [Matrix.updateRow_self, contMDiffAt_const]
      · simp [Matrix.updateRow_ne hμ, hG μ ν]
    exact (hdet_cd.inv₀ hdet1).mul hadj
  have hev : (fun y ↦ ∑ p : ι, (G y)⁻¹ a p * G y p c) =ᶠ[𝓝 x]
      fun _ ↦ (1 : Matrix ι ι ℝ) a c := by
    filter_upwards [hunit_ev] with y hy
    simpa [Matrix.mul_apply] using congr_fun (congr_fun (Matrix.nonsing_inv_mul (G y) hy) a) c
  have h0 : mvfderiv I (fun y ↦ ∑ p : ι, (G y)⁻¹ a p * G y p c) x v = 0 := by
    rw [hev.mvfderiv_eq, mvfderiv_const]; rfl
  have hfd (p : ι) : MDifferentiableAt I 𝓘(ℝ) (fun y ↦ (G y)⁻¹ a p * G y p c) x :=
    ((hinv_cd a p).mdifferentiableAt (by simp)).mul ((hG p c).mdifferentiableAt (by simp))
  have hsum : mvfderiv I (fun y ↦ ∑ p : ι, (G y)⁻¹ a p * G y p c) x v =
      mvfderiv I (fun y ↦ (G y)⁻¹ a c) x v + mvfderiv I (fun y ↦ G y a c) x v := by
    rw [congrArg (· v) (mvfderiv_fun_sum fun p _ ↦ hfd p), sum_apply]
    have hterm (p : ι) :
        mvfderiv I (fun y ↦ (G y)⁻¹ a p * G y p c) x v =
          mvfderiv I (fun y ↦ (G y)⁻¹ a p) x v * (if p = c then 1 else 0) +
          (if a = p then 1 else 0) * mvfderiv I (fun y ↦ G y p c) x v := by
      have hm := congrArg (· v) (mvfderiv_mul
        ((hinv_cd a p).mdifferentiableAt (by simp)) ((hG p c).mdifferentiableAt (by simp)))
      change mvfderiv I (fun y ↦ (G y)⁻¹ a p * G y p c) x v = _ at hm
      simp only [add_apply, smul_apply, smul_eq_mul] at hm
      rw [hm, hGx, inv_one, Matrix.one_apply, Matrix.one_apply]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, ite_mul, one_mul,
      zero_mul]
    simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hsum] at h0
  exact eq_neg_of_add_eq_zero_left h0

end NSNSRegularityAndHelpers

end NSNSAction

end Papers.arxiv_2106_09601
