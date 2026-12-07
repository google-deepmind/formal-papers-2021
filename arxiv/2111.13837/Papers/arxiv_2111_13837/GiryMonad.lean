module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Granda, Miguel Flores, "Category
   theory with examples in probability theory", arXiv:2111.13837,
   https://arxiv.org/abs/2111.13837. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.MeasureTheory.Constructions.SuslinProbability
public import PaperLib.MeasureTheory.Measure.Barycenter
public import Mathlib.MeasureTheory.Category.MeasCat

import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Ext

/-!
# The Giry Functor and Giry Monad on MeasCat

This module formalizes the Giry functor $\mathcal{P} : \mathbf{Meas} \to \mathbf{Meas}$,
the Dirac unit $\alpha : 1_{\mathbf{Meas}} \Rightarrow \mathcal{P}$, the Giry multiplication
$E : \mathcal{P} \circ \mathcal{P} \Rightarrow \mathcal{P}$, Giry's integration lemma, and the
resulting Giry monad on `MeasCat`, following Chapter 3 (Giry functor, natural transformations,
and Giry monad) of Gabriel Granda and Miguel Flores, *Category theory with examples in probability
theory* (`arXiv:2111.13837v2`, `Capitulos/03Categorias.tex`),
inside `namespace Papers.arxiv_2111_13837.Giry`.

## Main declarations

All declarations live in `Papers.arxiv_2111_13837.Giry`:

- `measurableSpace_eq_iSup_eval`, `measurableSpace_eq_generateFrom_eval`, `measurable_eval_real`,
  `measurable_iff_forall_measurableSet_apply_real`:
  coincidence of Mathlib's Giry $\sigma$-algebra on `ProbabilityMeasure X` with the smallest
  $\sigma$-algebra making all real-valued set evaluations $i_F(P) = P(F)$ measurable.
- `preimage_map_eval`, `measurable_map`, `map_id`, `map_id'`, `map_comp`:
  Giry measurability and functoriality of pushforward on `ProbabilityMeasure`.
- `preimage_diracProba_eval`, `preimage_diracProba_eval_of_mem_of_mem`,
  `preimage_diracProba_eval_of_mem_of_notMem`, `preimage_diracProba_eval_of_notMem_of_mem`,
  `preimage_diracProba_eval_of_notMem_of_notMem`, `map_diracProba`:
  the four-case generator preimage identity and naturality for `diracProba`.
- `measurable_barycenterProbMeasure`, `barycenterProbMeasure_apply_real`,
  `barycenterProbMeasure_map_map`, `barycenterProbMeasure_map_dirac`,
  `barycenterProbMeasure_barycenterProbMeasure`:
  Giry measurability, naturality, right unit, and associativity for `barycenterProbMeasure`.
- `lintegral_diracProba`, `measurable_lintegral_probabilityMeasure`,
  `lintegral_barycenterProbMeasure`, `integral_diracProba`,
  `measurable_integral_probabilityMeasure`,
  `integrable_integral_of_integrable_barycenterProbMeasure`,
  `integral_barycenterProbMeasure_of_integrable`,
  `integral_barycenterProbMeasure_of_bounded`:
  Giry's integration lemma in `ℝ≥0∞`-valued `lintegral`, bounded-measurable `ℝ`-valued, and
  barycenter-integrable `ℝ`-valued forms.
- `Prob`, `probUnit`, `probMult`, `probGiry`, `probGiry_natTrans_diagrams`,
  `probGiry_bool_witness`:
  the Giry functor, Dirac unit, Giry multiplication, bundled `CategoryTheory.Monad MeasCat`,
  functor-level monad diagrams, and a concrete non-vacuity witness on `Bool`.

## Source correspondence

- Definition (`\label{defi:FGiry}`):
  `Papers.arxiv_2111_13837.Giry.measurableSpace_eq_iSup_eval`,
  `Papers.arxiv_2111_13837.Giry.measurableSpace_eq_generateFrom_eval`,
  `Papers.arxiv_2111_13837.Giry.Prob`.
- Proposition (well-definedness of the Giry functor, lines 802–880):
  `Papers.arxiv_2111_13837.Giry.preimage_map_eval`,
  `Papers.arxiv_2111_13837.Giry.measurable_map`,
  `Papers.arxiv_2111_13837.Giry.map_id`,
  `Papers.arxiv_2111_13837.Giry.map_comp`, `Papers.arxiv_2111_13837.Giry.Prob`.
- Example (`\label{ejem:deltaDirac}`, lines 934–1050):
  `MeasureTheory.diracProba`, `MeasureTheory.measurable_diracProba`,
  `Papers.arxiv_2111_13837.Giry.preimage_diracProba_eval`,
  `Papers.arxiv_2111_13837.Giry.map_diracProba`, `Papers.arxiv_2111_13837.Giry.probUnit`.
- Definition (`\label{ejem:MonGiry}`) & observations (lines 1297–1379):
  `MeasureTheory.ProbabilityMeasure.barycenterProbMeasure`,
  `Papers.arxiv_2111_13837.Giry.measurable_barycenterProbMeasure`,
  `Papers.arxiv_2111_13837.Giry.barycenterProbMeasure_apply_real`,
  `Papers.arxiv_2111_13837.Giry.barycenterProbMeasure_map_map`,
  `Papers.arxiv_2111_13837.Giry.probMult`.
- Lemma (`\label{lema:monadaGirylema}`, lines 1384–1456):
  `Papers.arxiv_2111_13837.Giry.lintegral_diracProba`,
  `Papers.arxiv_2111_13837.Giry.measurable_lintegral_probabilityMeasure`,
  `Papers.arxiv_2111_13837.Giry.lintegral_barycenterProbMeasure`,
  `Papers.arxiv_2111_13837.Giry.integral_diracProba`,
  `Papers.arxiv_2111_13837.Giry.measurable_integral_probabilityMeasure`,
  `Papers.arxiv_2111_13837.Giry.integrable_integral_of_integrable_barycenterProbMeasure`,
  `Papers.arxiv_2111_13837.Giry.integral_barycenterProbMeasure_of_integrable`,
  `Papers.arxiv_2111_13837.Giry.integral_barycenterProbMeasure_of_bounded`.
- Monad laws & diagrams (lines 1458–1561):
  `MeasureTheory.ProbabilityMeasure.barycenterProbMeasure_dirac`,
  `Papers.arxiv_2111_13837.Giry.barycenterProbMeasure_map_dirac`,
  `Papers.arxiv_2111_13837.Giry.barycenterProbMeasure_barycenterProbMeasure`,
  `Papers.arxiv_2111_13837.Giry.probGiry`,
  `Papers.arxiv_2111_13837.Giry.probGiry_natTrans_diagrams`,
  `Papers.arxiv_2111_13837.Giry.probGiry_bool_witness`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2111_13837

open CategoryTheory Filter MeasureTheory Set
open MeasureTheory.ProbabilityMeasure
open scoped ENNReal NNReal

universe u

namespace Giry

/-! ### Part 1: Coincidence of Giry $\sigma$-Algebras on `ProbabilityMeasure` -/

section SigmaAlgebra

/-- Evaluation at a measurable set $F$ as a real-valued map $P \mapsto (P(F) : \mathbb{R})$
is measurable for Mathlib's Giry $\sigma$-algebra on `ProbabilityMeasure X`. -/
theorem measurable_eval_real {X : Type u} [MeasurableSpace X] {F : Set X} (hF : MeasurableSet F) :
    Measurable (fun P : ProbabilityMeasure X ↦ (P F : ℝ)) :=
  TauCeti.MeasureTheory.measurable_probabilityMeasure_apply_real hF

/-- Mathlib's Giry $\sigma$-algebra on `ProbabilityMeasure X` coincides with the smallest
$\sigma$-algebra making all real-valued set evaluations $i_F(P) = (P(F) : \mathbb{R})$ measurable
for measurable $F \subseteq X$. -/
theorem measurableSpace_eq_iSup_eval (X : Type u) [MeasurableSpace X] :
    (inferInstance : MeasurableSpace (ProbabilityMeasure X)) =
      ⨆ F : {F : Set X // MeasurableSet F},
        MeasurableSpace.comap (fun P : ProbabilityMeasure X ↦ (P F.1 : ℝ)) inferInstance := by
  let mGiry : MeasurableSpace (ProbabilityMeasure X) := inferInstance
  let mEval : MeasurableSpace (ProbabilityMeasure X) :=
    ⨆ F : {F : Set X // MeasurableSet F},
      MeasurableSpace.comap (fun P : ProbabilityMeasure X ↦ (P F.1 : ℝ)) inferInstance
  refine le_antisymm ?_ (iSup_le fun F ↦ (measurable_eval_real F.2).comap_le)
  have hcoe : @Measurable (ProbabilityMeasure X) (Measure X) mEval inferInstance
      (fun P ↦ (P : Measure X)) := by
    refine @Measure.measurable_of_measurable_coe X (ProbabilityMeasure X) _ mEval
      (fun P ↦ (P : Measure X)) fun s hs ↦ ?_
    have hEq : (fun P : ProbabilityMeasure X ↦ (P : Measure X) s) =
        fun P ↦ ENNReal.ofReal (P s : ℝ) := by
      funext P
      rw [← ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.ofReal_coe_nnreal]
    rw [hEq]
    refine ENNReal.measurable_ofReal.comp ?_
    exact @Measurable.of_comap_le (ProbabilityMeasure X) ℝ mEval inferInstance
      (fun P ↦ (P s : ℝ)) (le_iSup (fun F : {F : Set X // MeasurableSet F} ↦
        MeasurableSpace.comap (fun P : ProbabilityMeasure X ↦ (P F.1 : ℝ)) inferInstance) ⟨s, hs⟩)
  change mGiry ≤ mEval
  have hsub : mGiry = MeasurableSpace.comap Subtype.val Measure.instMeasurableSpace := rfl
  rw [hsub]
  exact hcoe.comap_le

/-- Mathlib's Giry $\sigma$-algebra on `ProbabilityMeasure X` is generated by the family of
cylinder preimages $\{i_F^{-1}(B) : F \in \mathcal{F}_X,\; B \in \mathcal{B}(\mathbb{R})\}$. -/
theorem measurableSpace_eq_generateFrom_eval (X : Type u) [MeasurableSpace X] :
    (inferInstance : MeasurableSpace (ProbabilityMeasure X)) =
      MeasurableSpace.generateFrom
        {A : Set (ProbabilityMeasure X) |
          ∃ (F : Set X) (_ : MeasurableSet F) (B : Set ℝ) (_ : MeasurableSet B),
            A = (fun P : ProbabilityMeasure X ↦ (P F : ℝ)) ⁻¹' B} := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [measurableSpace_eq_iSup_eval X]
    refine iSup_le fun F ↦ ?_
    refine measurable_iff_comap_le.mp ?_
    intro B hB
    exact MeasurableSpace.measurableSet_generateFrom ⟨F.1, F.2, B, hB, rfl⟩
  · rintro A ⟨F, hF, B, hB, rfl⟩
    exact (measurable_eval_real hF) hB

/-- A map $g : T \to \mathcal{P}(X)$ is measurable for the Giry $\sigma$-algebra if and only if
every real-valued coordinate $t \mapsto (g(t)(F) : \mathbb{R})$ is measurable for measurable
$F \subseteq X$. -/
theorem measurable_iff_forall_measurableSet_apply_real {T X : Type*} [MeasurableSpace T]
    [MeasurableSpace X] {g : T → ProbabilityMeasure X} :
    Measurable g ↔ ∀ F : Set X, MeasurableSet F → Measurable (fun t ↦ (g t F : ℝ)) := by
  constructor
  · intro hg F hF
    exact (measurable_eval_real hF).comp hg
  · intro h
    rw [measurable_iff_comap_le]
    have hσ : (ProbabilityMeasure.instMeasurableSpace : MeasurableSpace (ProbabilityMeasure X)) =
        _ := measurableSpace_eq_iSup_eval X
    rw [hσ, MeasurableSpace.comap_iSup]
    refine iSup_le fun F ↦ ?_
    rw [MeasurableSpace.comap_comp]
    exact (h F.1 F.2).comap_le

end SigmaAlgebra

/-! ### Part 2: Pushforward Functoriality and Measurability on `ProbabilityMeasure` -/

section Functor

variable {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]

/-- Generator preimage identity for pushforward on `ProbabilityMeasure`:
$(\mathcal{P}(f))^{-1}(i_F^{-1}(B)) = i_{f^{-1}(F)}^{-1}(B)$. -/
theorem preimage_map_eval {f : X → Y} (hf : Measurable f) {F : Set Y} (hF : MeasurableSet F)
    (B : Set ℝ) :
    (fun P : ProbabilityMeasure X ↦ P.map f) ⁻¹'
        ((fun Q : ProbabilityMeasure Y ↦ (Q F : ℝ)) ⁻¹' B) =
      (fun P : ProbabilityMeasure X ↦ (P (f ⁻¹' F) : ℝ)) ⁻¹' B := by
  ext P
  simp only [mem_preimage]
  rw [P.map_apply hf.aemeasurable hF]

/-- Pushing a probability measure forward along a measurable map $f : X \to Y$ is measurable for
the Giry $\sigma$-algebra. -/
theorem measurable_map {f : X → Y} (hf : Measurable f) :
    Measurable (fun P : ProbabilityMeasure X ↦ P.map f) := by
  rw [measurable_iff_forall_measurableSet_apply_real]
  intro F hF
  have hEq : (fun P : ProbabilityMeasure X ↦ ((P.map f) F : ℝ)) =
      fun P : ProbabilityMeasure X ↦ (P (f ⁻¹' F) : ℝ) := by
    funext P
    rw [P.map_apply hf.aemeasurable hF]
  rw [hEq]
  exact measurable_eval_real (hf hF)

/-- Pushing a probability measure forward along `id` returns the same probability measure. -/
theorem map_id (P : ProbabilityMeasure X) : P.map id = P :=
  toMeasure_injective Measure.map_id

/-- Pushing a probability measure forward along `fun x ↦ x` returns the same measure. -/
theorem map_id' (P : ProbabilityMeasure X) : P.map (fun x ↦ x) = P :=
  map_id P

/-- Pushforward of probability measures respects composition of measurable functions. -/
theorem map_comp (P : ProbabilityMeasure X) {f : X → Y} {g : Y → Z}
    (hg : Measurable g) (hf : Measurable f) :
    P.map (g ∘ f) = (P.map f).map g :=
  toMeasure_injective (Measure.map_map hg hf).symm

end Functor

/-! ### Part 3: Dirac Unit Preimage Identity and Naturality -/

section Dirac

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Generator preimage identity for `diracProba`: the preimage of the cylinder
$\{P : (P(F) : \mathbb{R}) \in B\}$ under $x \mapsto \delta_x$ splits into the four cases
depending on whether $1 \in B$ and $0 \in B$. -/
theorem preimage_diracProba_eval {F : Set X} (hF : MeasurableSet F) (B : Set ℝ) :
    (diracProba : X → ProbabilityMeasure X) ⁻¹'
        ((fun P : ProbabilityMeasure X ↦ (P F : ℝ)) ⁻¹' B) =
      ({_x : X | (1 : ℝ) ∈ B} ∩ F) ∪ ({_x : X | (0 : ℝ) ∈ B} ∩ Fᶜ) := by
  classical
  ext x
  have hval : ((diracProba x : ProbabilityMeasure X) F : ℝ) = if x ∈ F then 1 else 0 := by
    have hcoe : ((diracProba x : ProbabilityMeasure X) F : ℝ≥0∞) =
        (diracProba x : Measure X) F :=
      ennreal_coeFn_eq_coeFn_toMeasure (diracProba x) F
    rw [diracProba_toMeasure_apply' x hF] at hcoe
    by_cases hx : x ∈ F
    · simp only [hx, indicator_of_mem, Pi.one_apply, ENNReal.coe_eq_one] at hcoe
      simp [hx, hcoe]
    · simp only [hx, not_false_eq_true, indicator_of_notMem, ENNReal.coe_eq_zero] at hcoe
      simp [hx, hcoe]
  simp only [mem_preimage, mem_union, mem_inter_iff, mem_ofPred_eq, mem_compl_iff]
  rw [hval]
  by_cases hx : x ∈ F <;> simp [hx]

/-- Case 1 of the generator preimage identity for `diracProba`: if $1 \in B$ and $0 \in B$, the
preimage is `Set.univ`. -/
theorem preimage_diracProba_eval_of_mem_of_mem {F : Set X} (hF : MeasurableSet F) {B : Set ℝ}
    (h1 : (1 : ℝ) ∈ B) (h0 : (0 : ℝ) ∈ B) :
    (diracProba : X → ProbabilityMeasure X) ⁻¹'
        ((fun P : ProbabilityMeasure X ↦ (P F : ℝ)) ⁻¹' B) = Set.univ := by
  rw [preimage_diracProba_eval hF B]
  ext x
  simp [h1, h0]

/-- Case 2 of the generator preimage identity for `diracProba`: if $1 \in B$ and $0 \notin B$,
the preimage is `F`. -/
theorem preimage_diracProba_eval_of_mem_of_notMem {F : Set X} (hF : MeasurableSet F) {B : Set ℝ}
    (h1 : (1 : ℝ) ∈ B) (h0 : (0 : ℝ) ∉ B) :
    (diracProba : X → ProbabilityMeasure X) ⁻¹'
        ((fun P : ProbabilityMeasure X ↦ (P F : ℝ)) ⁻¹' B) = F := by
  rw [preimage_diracProba_eval hF B]
  ext x
  simp [h1, h0]

/-- Case 3 of the generator preimage identity for `diracProba`: if $1 \notin B$ and $0 \in B$,
the preimage is `Fᶜ`. -/
theorem preimage_diracProba_eval_of_notMem_of_mem {F : Set X} (hF : MeasurableSet F) {B : Set ℝ}
    (h1 : (1 : ℝ) ∉ B) (h0 : (0 : ℝ) ∈ B) :
    (diracProba : X → ProbabilityMeasure X) ⁻¹'
        ((fun P : ProbabilityMeasure X ↦ (P F : ℝ)) ⁻¹' B) = Fᶜ := by
  rw [preimage_diracProba_eval hF B]
  ext x
  simp [h1, h0]

/-- Case 4 of the generator preimage identity for `diracProba`: if $1 \notin B$ and $0 \notin B$,
the preimage is `∅`. -/
theorem preimage_diracProba_eval_of_notMem_of_notMem {F : Set X} (hF : MeasurableSet F) {B : Set ℝ}
    (h1 : (1 : ℝ) ∉ B) (h0 : (0 : ℝ) ∉ B) :
    (diracProba : X → ProbabilityMeasure X) ⁻¹'
        ((fun P : ProbabilityMeasure X ↦ (P F : ℝ)) ⁻¹' B) = ∅ := by
  rw [preimage_diracProba_eval hF B]
  ext x
  simp [h1, h0]

/-- Naturality of the Dirac unit: pushing $\delta_x$ forward along a measurable map $f$ yields
$\delta_{f(x)}$. -/
theorem map_diracProba {f : X → Y} (hf : Measurable f) (x : X) :
    (diracProba x).map f = diracProba (f x) :=
  toMeasure_injective (Measure.map_dirac' hf x)

end Dirac

/-! ### Part 4: Giry Multiplication (`barycenterProbMeasure`) Measurability and Naturality -/

section Multiplication

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- The Giry multiplication `barycenterProbMeasure` is measurable from
`ProbabilityMeasure (ProbabilityMeasure X)` to `ProbabilityMeasure X`. -/
theorem measurable_barycenterProbMeasure :
    Measurable (barycenterProbMeasure (X := X)) := by
  rw [measurable_iff_forall_measurableSet_apply_real]
  intro F hF
  have hEq : (fun π' : ProbabilityMeasure (ProbabilityMeasure X) ↦
      ((barycenterProbMeasure π') F : ℝ)) =
      fun π' : ProbabilityMeasure (ProbabilityMeasure X) ↦
        ((Measure.barycenterMeasure (π' : Measure (ProbabilityMeasure X))) F).toReal := by
    funext π'
    rw [← coe_barycenterProbMeasure π', ← ennreal_coeFn_eq_coeFn_toMeasure]
    rfl
  rw [hEq]
  exact ENNReal.measurable_toReal.comp
    (((Measure.measurable_coe hF).comp Measure.measurable_barycenterMeasure).comp
      measurable_subtype_coe)

/-- Evaluation of `barycenterProbMeasure` on a measurable set $F$ as a real-valued integral
$\int_{\mathcal{P}(X)} (P(F) : \mathbb{R}) \, d\pi'(P)$. -/
theorem barycenterProbMeasure_apply_real (π' : ProbabilityMeasure (ProbabilityMeasure X))
    {F : Set X} (hF : MeasurableSet F) :
    (barycenterProbMeasure π' F : ℝ) =
      ∫ P : ProbabilityMeasure X, (P F : ℝ) ∂(π' : Measure _) := by
  have hint_eq : (∫ P : ProbabilityMeasure X, (P F : ℝ) ∂(π' : Measure _)) =
      (∫⁻ P : ProbabilityMeasure X, ((P : Measure X) F) ∂(π' : Measure _)).toReal := by
    have hnn : (fun P : ProbabilityMeasure X ↦ ((P : Measure X) F)) =
        fun P ↦ ENNReal.ofReal (P F : ℝ) := by
      funext P
      rw [← ennreal_coeFn_eq_coeFn_toMeasure, ENNReal.ofReal_coe_nnreal]
    rw [integral_eq_lintegral_of_nonneg_ae
      (f := fun P : ProbabilityMeasure X ↦ (P F : ℝ))
      (Eventually.of_forall fun P ↦ NNReal.coe_nonneg (P F))
      (measurable_eval_real hF).aestronglyMeasurable, ← hnn]
  rw [hint_eq, ← Measure.barycenterMeasure_apply (π' : Measure _) hF,
    ← coe_barycenterProbMeasure π', ← ennreal_coeFn_eq_coeFn_toMeasure]
  rfl

/-- Naturality of the Giry multiplication `barycenterProbMeasure`:
$E_Y(\mathcal{P}(\mathcal{P}(f))(\pi')) = \mathcal{P}(f)(E_X(\pi'))$. -/
theorem barycenterProbMeasure_map_map {f : X → Y} (hf : Measurable f)
    (π' : ProbabilityMeasure (ProbabilityMeasure X)) :
    barycenterProbMeasure (π'.map (fun P ↦ P.map f)) = (barycenterProbMeasure π').map f := by
  ext s hs
  simp only [coe_barycenterProbMeasure, toMeasure_map]
  rw [Measure.barycenterMeasure_apply _ hs, Measure.map_apply hf hs,
    Measure.barycenterMeasure_apply _ (hf hs)]
  have hm : Measurable (fun P : ProbabilityMeasure Y ↦ (P : Measure Y) s) :=
    (Measure.measurable_coe hs).comp measurable_subtype_coe
  rw [lintegral_map hm (measurable_map hf)]
  refine lintegral_congr_ae (Eventually.of_forall fun P ↦ ?_)
  exact P.map_apply' hf.aemeasurable hs

end Multiplication

/-! ### Part 5: Giry's Integration Lemma -/

section GiryLemma

variable {X : Type*} [MeasurableSpace X]

/-- Part 1 of Giry's lemma (`ℝ≥0∞` form): Lebesgue integration against `diracProba x₀`
evaluates any measurable function `θ : X → ℝ≥0∞` at `x₀`. -/
theorem lintegral_diracProba {θ : X → ℝ≥0∞} (hθ : Measurable θ) (x₀ : X) :
    ∫⁻ x, θ x ∂(diracProba x₀ : Measure X) = θ x₀ :=
  lintegral_dirac' x₀ hθ

/-- Part 2 of Giry's lemma (`ℝ≥0∞` form): for any measurable `θ : X → ℝ≥0∞`, the map
$P \mapsto \int_X \theta \, dP$ is measurable for the Giry $\sigma$-algebra on
`ProbabilityMeasure X`. -/
theorem measurable_lintegral_probabilityMeasure {θ : X → ℝ≥0∞} (hθ : Measurable θ) :
    Measurable (fun P : ProbabilityMeasure X ↦ ∫⁻ x, θ x ∂(P : Measure X)) :=
  (Measure.measurable_lintegral hθ).comp measurable_subtype_coe

/-- Part 3 of Giry's lemma (`ℝ≥0∞` form): for any measurable `θ : X → ℝ≥0∞` and any
`π' : ProbabilityMeasure (ProbabilityMeasure X)`,
$\int_X \theta \, dE(\pi') = \int_{\mathcal{P}(X)} \left(\int_X \theta \, dP\right) d\pi'(P)$. -/
theorem lintegral_barycenterProbMeasure {θ : X → ℝ≥0∞} (hθ : Measurable θ)
    (π' : ProbabilityMeasure (ProbabilityMeasure X)) :
    ∫⁻ x, θ x ∂(barycenterProbMeasure π' : Measure X) =
      ∫⁻ P : ProbabilityMeasure X, (∫⁻ x, θ x ∂(P : Measure X)) ∂(π' : Measure _) := by
  rw [coe_barycenterProbMeasure]
  exact Measure.lintegral_barycenterMeasure (π' : Measure _) hθ

/-- Part 1 of Giry's lemma (`ℝ` form): Bochner integration against `diracProba x₀` evaluates
any measurable function `θ : X → ℝ` at `x₀`. -/
theorem integral_diracProba {θ : X → ℝ} (hθ : Measurable θ) (x₀ : X) :
    ∫ x, θ x ∂(diracProba x₀ : Measure X) = θ x₀ :=
  integral_dirac' θ x₀ hθ.stronglyMeasurable

private lemma integrable_iff_ofReal_lintegral_lt_top {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) {θ : Y → ℝ} (hθ : Measurable θ) :
    Integrable θ μ ↔
      (∫⁻ x, ENNReal.ofReal (θ x) ∂μ < ∞) ∧ (∫⁻ x, ENNReal.ofReal (-θ x) ∂μ < ∞) := by
  have hpos_nn : (fun x ↦ ‖max (θ x) 0‖ₑ) = fun x ↦ ENNReal.ofReal (θ x) := by
    funext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right _ _)]
    by_cases hx : 0 ≤ θ x
    · simp [max_eq_left hx]
    · have hlt : θ x ≤ 0 := le_of_not_ge hx
      simp [max_eq_right hlt, ENNReal.ofReal_eq_zero.mpr hlt]
  have hneg_nn : (fun x ↦ ‖max (-θ x) 0‖ₑ) = fun x ↦ ENNReal.ofReal (-θ x) := by
    funext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (le_max_right _ _)]
    by_cases hx : 0 ≤ -θ x
    · simp [max_eq_left hx]
    · have hlt : -θ x ≤ 0 := le_of_not_ge hx
      simp [max_eq_right hlt, ENNReal.ofReal_eq_zero.mpr hlt]
  constructor
  · intro hInt
    refine ⟨?_, ?_⟩
    · simpa [HasFiniteIntegral, hpos_nn] using hInt.pos_part.2
    · simpa [HasFiniteIntegral, hneg_nn] using hInt.neg_part.2
  · rintro ⟨hpos, hneg⟩
    have hIntPos : Integrable (fun x ↦ max (θ x) 0) μ :=
      ⟨(hθ.max measurable_const).aestronglyMeasurable,
        by simpa [HasFiniteIntegral, hpos_nn] using hpos⟩
    have hIntNeg : Integrable (fun x ↦ max (-θ x) 0) μ :=
      ⟨(hθ.neg.max measurable_const).aestronglyMeasurable,
        by simpa [HasFiniteIntegral, hneg_nn] using hneg⟩
    have hsub : θ = (fun x ↦ max (θ x) 0) - fun x ↦ max (-θ x) 0 := by
      funext x
      dsimp only [Pi.sub_apply]
      rcases le_total (θ x) 0 with hx | hx
      · have hnegx : 0 ≤ -θ x := neg_nonneg.mpr hx
        simp [max_eq_right hx, max_eq_left hnegx]
      · have hnegx : -θ x ≤ 0 := neg_nonpos.mpr hx
        simp [max_eq_left hx, max_eq_right hnegx]
    rw [hsub]
    exact hIntPos.sub hIntNeg

/-- Part 2 of Giry's lemma (`ℝ` form): for any measurable `θ : X → ℝ`, the map
$P \mapsto \int_X \theta \, dP$ is measurable for the Giry $\sigma$-algebra on
`ProbabilityMeasure X`. -/
theorem measurable_integral_probabilityMeasure {θ : X → ℝ} (hθ : Measurable θ) :
    Measurable (fun P : ProbabilityMeasure X ↦ ∫ x, θ x ∂(P : Measure X)) := by
  let gPos : ProbabilityMeasure X → ℝ≥0∞ := fun P ↦ ∫⁻ x, ENNReal.ofReal (θ x) ∂(P : Measure X)
  let gNeg : ProbabilityMeasure X → ℝ≥0∞ := fun P ↦ ∫⁻ x, ENNReal.ofReal (-θ x) ∂(P : Measure X)
  have hgPos : Measurable gPos :=
    measurable_lintegral_probabilityMeasure (ENNReal.measurable_ofReal.comp hθ)
  have hgNeg : Measurable gNeg :=
    measurable_lintegral_probabilityMeasure (ENNReal.measurable_ofReal.comp hθ.neg)
  let S : Set (ProbabilityMeasure X) := {P | gPos P < ∞ ∧ gNeg P < ∞}
  have hS : MeasurableSet S :=
    (measurableSet_lt hgPos measurable_const).inter (measurableSet_lt hgNeg measurable_const)
  have hEq : (fun P : ProbabilityMeasure X ↦ ∫ x, θ x ∂(P : Measure X)) =
      S.indicator (fun P ↦ (gPos P).toReal - (gNeg P).toReal) := by
    funext P
    have hInt : Integrable θ (P : Measure X) ↔ P ∈ S :=
      integrable_iff_ofReal_lintegral_lt_top (P : Measure X) hθ
    by_cases hP : P ∈ S
    · rw [indicator_of_mem hP]
      exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hInt.mpr hP)
    · rw [indicator_of_notMem hP]
      exact integral_undef (mt hInt.mp hP)
  rw [hEq]
  exact ((hgPos.ennreal_toReal).sub (hgNeg.ennreal_toReal)).indicator hS

private lemma integrable_of_bounded {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsFiniteMeasure μ] {θ : Y → ℝ} (hθ : Measurable θ) (C : ℝ) (hC : ∀ x, |θ x| ≤ C) :
    Integrable θ μ :=
  Integrable.of_bound hθ.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)

/-- If $\theta : X \to \mathbb{R}$ is measurable and integrable against $E(\pi')$, then
$P \mapsto \int_X \theta \, dP$ is $\pi'$-integrable (guarding the outer Bochner integral in Part 3
of Giry's lemma). -/
theorem integrable_integral_of_integrable_barycenterProbMeasure {θ : X → ℝ} (hθ : Measurable θ)
    (π' : ProbabilityMeasure (ProbabilityMeasure X))
    (hInt : Integrable θ (barycenterProbMeasure π' : Measure X)) :
    Integrable (fun P : ProbabilityMeasure X ↦ ∫ x, θ x ∂(P : Measure X)) (π' : Measure _) := by
  let θPos : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (θ x)
  let θNeg : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (-θ x)
  have hθPos : Measurable θPos := ENNReal.measurable_ofReal.comp hθ
  have hθNeg : Measurable θNeg := ENNReal.measurable_ofReal.comp hθ.neg
  let gPos : ProbabilityMeasure X → ℝ≥0∞ := fun P ↦ ∫⁻ x, θPos x ∂(P : Measure X)
  let gNeg : ProbabilityMeasure X → ℝ≥0∞ := fun P ↦ ∫⁻ x, θNeg x ∂(P : Measure X)
  have hgPos : Measurable gPos := measurable_lintegral_probabilityMeasure hθPos
  have hgNeg : Measurable gNeg := measurable_lintegral_probabilityMeasure hθNeg
  have hlintPos : ∫⁻ P : ProbabilityMeasure X, gPos P ∂(π' : Measure _) =
      ∫⁻ x, θPos x ∂(barycenterProbMeasure π' : Measure X) :=
    (lintegral_barycenterProbMeasure hθPos π').symm
  have hlintNeg : ∫⁻ P : ProbabilityMeasure X, gNeg P ∂(π' : Measure _) =
      ∫⁻ x, θNeg x ∂(barycenterProbMeasure π' : Measure X) :=
    (lintegral_barycenterProbMeasure hθNeg π').symm
  have hIntBary := (integrable_iff_ofReal_lintegral_lt_top _ hθ).mp hInt
  have hPos_lt_top : ∫⁻ P : ProbabilityMeasure X, gPos P ∂(π' : Measure _) < ∞ := by
    rw [hlintPos]; exact hIntBary.1
  have hNeg_lt_top : ∫⁻ P : ProbabilityMeasure X, gNeg P ∂(π' : Measure _) < ∞ := by
    rw [hlintNeg]; exact hIntBary.2
  have haePos : ∀ᵐ P ∂(π' : Measure _), gPos P < ∞ :=
    ae_lt_top hgPos hPos_lt_top.ne
  have haeNeg : ∀ᵐ P ∂(π' : Measure _), gNeg P < ∞ :=
    ae_lt_top hgNeg hNeg_lt_top.ne
  have hint_gPos : Integrable (fun P : ProbabilityMeasure X ↦ (gPos P).toReal) (π' : Measure _) :=
    integrable_toReal_of_lintegral_ne_top hgPos.aemeasurable hPos_lt_top.ne
  have hint_gNeg : Integrable (fun P : ProbabilityMeasure X ↦ (gNeg P).toReal) (π' : Measure _) :=
    integrable_toReal_of_lintegral_ne_top hgNeg.aemeasurable hNeg_lt_top.ne
  have hsub_ae : (fun P : ProbabilityMeasure X ↦ (gPos P).toReal - (gNeg P).toReal) =ᵐ[(π' :
      Measure _)] fun P : ProbabilityMeasure X ↦ ∫ x, θ x ∂(P : Measure X) := by
    filter_upwards [haePos, haeNeg] with P hPpos hPneg
    have hIntP : Integrable θ (P : Measure X) :=
      (integrable_iff_ofReal_lintegral_lt_top (P : Measure X) hθ).mpr ⟨hPpos, hPneg⟩
    exact (integral_eq_lintegral_pos_part_sub_lintegral_neg_part hIntP).symm
  exact (hint_gPos.sub hint_gNeg).congr hsub_ae

/-- Part 3 of Giry's lemma (`ℝ` form, $E(\pi')$-integrable version): if $\theta : X \to \mathbb{R}$
is measurable and integrable against $E(\pi') = \mathrm{barycenterProbMeasure}(\pi')$, then
$\int_X \theta \, dE(\pi') = \int_{\mathcal{P}(X)} \left(\int_X \theta \, dP\right) d\pi'(P)$. -/
theorem integral_barycenterProbMeasure_of_integrable {θ : X → ℝ} (hθ : Measurable θ)
    (π' : ProbabilityMeasure (ProbabilityMeasure X))
    (hInt : Integrable θ (barycenterProbMeasure π' : Measure X)) :
    ∫ x, θ x ∂(barycenterProbMeasure π' : Measure X) =
      ∫ P : ProbabilityMeasure X, (∫ x, θ x ∂(P : Measure X)) ∂(π' : Measure _) := by
  let θPos : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (θ x)
  let θNeg : X → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (-θ x)
  have hθPos : Measurable θPos := ENNReal.measurable_ofReal.comp hθ
  have hθNeg : Measurable θNeg := ENNReal.measurable_ofReal.comp hθ.neg
  let gPos : ProbabilityMeasure X → ℝ≥0∞ := fun P ↦ ∫⁻ x, θPos x ∂(P : Measure X)
  let gNeg : ProbabilityMeasure X → ℝ≥0∞ := fun P ↦ ∫⁻ x, θNeg x ∂(P : Measure X)
  have hgPos : Measurable gPos := measurable_lintegral_probabilityMeasure hθPos
  have hgNeg : Measurable gNeg := measurable_lintegral_probabilityMeasure hθNeg
  have hlintPos : ∫⁻ P : ProbabilityMeasure X, gPos P ∂(π' : Measure _) =
      ∫⁻ x, θPos x ∂(barycenterProbMeasure π' : Measure X) :=
    (lintegral_barycenterProbMeasure hθPos π').symm
  have hlintNeg : ∫⁻ P : ProbabilityMeasure X, gNeg P ∂(π' : Measure _) =
      ∫⁻ x, θNeg x ∂(barycenterProbMeasure π' : Measure X) :=
    (lintegral_barycenterProbMeasure hθNeg π').symm
  have hIntBary := (integrable_iff_ofReal_lintegral_lt_top _ hθ).mp hInt
  have hPos_lt_top : ∫⁻ P : ProbabilityMeasure X, gPos P ∂(π' : Measure _) < ∞ := by
    rw [hlintPos]; exact hIntBary.1
  have hNeg_lt_top : ∫⁻ P : ProbabilityMeasure X, gNeg P ∂(π' : Measure _) < ∞ := by
    rw [hlintNeg]; exact hIntBary.2
  have haePos : ∀ᵐ P ∂(π' : Measure _), gPos P < ∞ :=
    ae_lt_top hgPos hPos_lt_top.ne
  have haeNeg : ∀ᵐ P ∂(π' : Measure _), gNeg P < ∞ :=
    ae_lt_top hgNeg hNeg_lt_top.ne
  have hint_gPos : Integrable (fun P : ProbabilityMeasure X ↦ (gPos P).toReal) (π' : Measure _) :=
    integrable_toReal_of_lintegral_ne_top hgPos.aemeasurable hPos_lt_top.ne
  have hint_gNeg : Integrable (fun P : ProbabilityMeasure X ↦ (gNeg P).toReal) (π' : Measure _) :=
    integrable_toReal_of_lintegral_ne_top hgNeg.aemeasurable hNeg_lt_top.ne
  have hsub_ae : (fun P : ProbabilityMeasure X ↦ ∫ x, θ x ∂(P : Measure X)) =ᵐ[(π' : Measure _)]
      fun P : ProbabilityMeasure X ↦ (gPos P).toReal - (gNeg P).toReal := by
    filter_upwards [haePos, haeNeg] with P hPpos hPneg
    have hIntP : Integrable θ (P : Measure X) :=
      (integrable_iff_ofReal_lintegral_lt_top (P : Measure X) hθ).mpr ⟨hPpos, hPneg⟩
    exact integral_eq_lintegral_pos_part_sub_lintegral_neg_part hIntP
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hInt,
    integral_congr_ae hsub_ae, integral_sub hint_gPos hint_gNeg,
    integral_toReal hgPos.aemeasurable haePos, integral_toReal hgNeg.aemeasurable haeNeg,
    hlintPos, hlintNeg]

/-- Part 3 of Giry's lemma (bounded-measurable `ℝ` form): if $\theta : X \to \mathbb{R}$ is
measurable and bounded, then
$\int_X \theta \, dE(\pi') = \int_{\mathcal{P}(X)} \left(\int_X \theta \, dP\right) d\pi'(P)$. -/
theorem integral_barycenterProbMeasure_of_bounded {θ : X → ℝ} (hθ : Measurable θ)
    (hbdd : ∃ C : ℝ, ∀ x, |θ x| ≤ C)
    (π' : ProbabilityMeasure (ProbabilityMeasure X)) :
    ∫ x, θ x ∂(barycenterProbMeasure π' : Measure X) =
      ∫ P : ProbabilityMeasure X, (∫ x, θ x ∂(P : Measure X)) ∂(π' : Measure _) := by
  obtain ⟨C, hC⟩ := hbdd
  exact integral_barycenterProbMeasure_of_integrable hθ π'
    (integrable_of_bounded (barycenterProbMeasure π' : Measure X) hθ C hC)

end GiryLemma

/-! ### Part 6: Giry Monad Laws on `ProbabilityMeasure` -/

section MonadLaws

variable {X : Type*} [MeasurableSpace X]

/-- Right unit law for the Giry monad on `ProbabilityMeasure`:
$E_X(\mathcal{P}(\alpha_X)(P)) = P$. -/
theorem barycenterProbMeasure_map_dirac (P : ProbabilityMeasure X) :
    barycenterProbMeasure (P.map diracProba) = P := by
  ext s hs
  rw [coe_barycenterProbMeasure, Measure.barycenterMeasure_apply _ hs, toMeasure_map]
  have hm : Measurable (fun Q : ProbabilityMeasure X ↦ (Q : Measure X) s) :=
    (Measure.measurable_coe hs).comp measurable_subtype_coe
  rw [lintegral_map hm measurable_diracProba]
  have hEq : (fun x : X ↦ (diracProba x : Measure X) s) = s.indicator 1 := by
    funext x
    exact diracProba_toMeasure_apply' x hs
  rw [hEq, lintegral_indicator_one hs]

/-- Associativity law for the Giry monad on `ProbabilityMeasure`:
$E_X(E_{\mathcal{P}(X)}(\pi'')) = E_X(\mathcal{P}(E_X)(\pi''))$. -/
theorem barycenterProbMeasure_barycenterProbMeasure
    (π'' : ProbabilityMeasure (ProbabilityMeasure (ProbabilityMeasure X))) :
    barycenterProbMeasure (barycenterProbMeasure π'') =
      barycenterProbMeasure (π''.map barycenterProbMeasure) := by
  ext s hs
  simp only [coe_barycenterProbMeasure, toMeasure_map]
  rw [Measure.barycenterMeasure_apply _ hs, Measure.barycenterMeasure_apply _ hs]
  have hm : Measurable (fun P : ProbabilityMeasure X ↦ (P : Measure X) s) :=
    (Measure.measurable_coe hs).comp measurable_subtype_coe
  rw [lintegral_map hm measurable_barycenterProbMeasure,
    Measure.lintegral_barycenterMeasure (π'' : Measure _) hm]
  refine lintegral_congr_ae (Eventually.of_forall fun π' ↦ ?_)
  dsimp only
  rw [coe_barycenterProbMeasure, Measure.barycenterMeasure_apply _ hs]

end MonadLaws

/-! ### Part 7: The Giry Functor and Monad on `MeasCat` -/

section MeasCatMonad

/-- The Giry probability functor $\mathcal{P} : \mathbf{Meas} \to \mathbf{Meas}$, sending a
measurable space $X$ to `ProbabilityMeasure X` with its Giry $\sigma$-algebra and a measurable map
$f : X \to Y$ to pushforward $P \mapsto P.\mathrm{map}\,f$. -/
def Prob : MeasCat.{u} ⥤ MeasCat.{u} where
  obj X := MeasCat.of (ProbabilityMeasure X)
  map f := ⟨fun P : ProbabilityMeasure _ ↦ P.map f, measurable_map f.2⟩
  map_id _ := Subtype.ext <| funext map_id
  map_comp f g := Subtype.ext <| funext fun P ↦ map_comp P g.2 f.2

/-- Object action of the Giry probability functor `Prob`. -/
theorem Prob_obj (X : MeasCat.{u}) : Prob.obj X = MeasCat.of (ProbabilityMeasure X) :=
  rfl

/-- Pointwise morphism action of the Giry probability functor `Prob`. -/
@[simp]
theorem Prob_map_apply {X Y : MeasCat.{u}} (f : X ⟶ Y) (P : ProbabilityMeasure X) :
    (Prob.map f) P = P.map f :=
  rfl

/-- The Dirac unit natural transformation $\alpha : 1_{\mathbf{Meas}} \Rightarrow \mathcal{P}$,
whose component at $X$ sends $x \in X$ to `diracProba x`. -/
def probUnit : 𝟭 MeasCat.{u} ⟶ Prob.{u} where
  app _ := ⟨diracProba, measurable_diracProba⟩
  naturality _ _ f := Subtype.ext <| funext fun x ↦ (map_diracProba f.2 x).symm

/-- Pointwise component evaluation of `probUnit`. -/
theorem probUnit_app_apply (X : MeasCat.{u}) (x : X) :
    (probUnit.app X) x = diracProba x :=
  rfl

/-- The Giry multiplication natural transformation
$E : \mathcal{P} \circ \mathcal{P} \Rightarrow \mathcal{P}$, whose component at $X$ sends
$\pi' \in \mathcal{P}(\mathcal{P}(X))$ to `ProbabilityMeasure.barycenterProbMeasure π'`. -/
def probMult : Prob.{u} ⋙ Prob.{u} ⟶ Prob.{u} where
  app _ := ⟨barycenterProbMeasure, measurable_barycenterProbMeasure⟩
  naturality _ _ f := Subtype.ext <| funext fun π' ↦ barycenterProbMeasure_map_map f.2 π'

/-- Pointwise component evaluation of `probMult`. -/
theorem probMult_app_apply (X : MeasCat.{u})
    (π' : ProbabilityMeasure (ProbabilityMeasure X)) :
    (probMult.app X) π' = barycenterProbMeasure π' :=
  rfl

/-- The Giry monad on `MeasCat`, consisting of the Giry functor `Prob`, the Dirac unit
`probUnit`, and the barycenter multiplication `probMult`. -/
def probGiry : CategoryTheory.Monad MeasCat.{u} where
  toFunctor := Prob.{u}
  η := probUnit.{u}
  μ := probMult.{u}
  assoc _ := Subtype.ext <| funext fun π'' ↦
    (barycenterProbMeasure_barycenterProbMeasure π'').symm
  left_unit _ := Subtype.ext <| funext barycenterProbMeasure_dirac
  right_unit _ := Subtype.ext <| funext barycenterProbMeasure_map_dirac

/-- Underlying functor of `probGiry`. -/
@[simp]
theorem probGiry_toFunctor : probGiry.{u}.toFunctor = Prob.{u} :=
  rfl

/-- Unit natural transformation of `probGiry`. -/
@[simp]
theorem probGiry_η : probGiry.{u}.η = probUnit.{u} :=
  rfl

/-- Multiplication natural transformation of `probGiry`. -/
@[simp]
theorem probGiry_μ : probGiry.{u}.μ = probMult.{u} :=
  rfl

/-- The probability-measure Giry monad `probGiry` satisfies the three functor-level natural
transformation diagrams (left unit, right unit, and associativity) from the final observation of
`Capitulos/03Categorias.tex`. -/
theorem probGiry_natTrans_diagrams :
    (Functor.whiskerLeft probGiry.{u}.toFunctor probGiry.{u}.η ≫ probGiry.{u}.μ =
      𝟙 probGiry.{u}.toFunctor) ∧
      (Functor.whiskerRight probGiry.{u}.η probGiry.{u}.toFunctor ≫ probGiry.{u}.μ =
        𝟙 probGiry.{u}.toFunctor) ∧
      (Functor.whiskerRight probGiry.{u}.μ probGiry.{u}.toFunctor ≫ probGiry.{u}.μ =
        Functor.whiskerLeft probGiry.{u}.toFunctor probGiry.{u}.μ ≫ probGiry.{u}.μ) :=
  ⟨NatTrans.ext (funext fun X ↦ probGiry.{u}.left_unit X),
    NatTrans.ext (funext fun X ↦ probGiry.{u}.right_unit X),
    NatTrans.ext (funext fun X ↦ probGiry.{u}.assoc X)⟩

/-- Non-vacuity and separation witness on `Bool` exercising `probGiry`: the uniform mixture
$\frac{1}{2}\delta_{\delta_{\mathrm{false}}} + \frac{1}{2}\delta_{\delta_{\mathrm{true}}}$
is mapped by `probGiry.μ` to the fair Bernoulli distribution $\frac{1}{2}\delta_{\mathrm{false}} +
\frac{1}{2}\delta_{\mathrm{true}}$, which is distinct from `probGiry.η.app (MeasCat.of Bool) false`
while `probGiry.μ` acts as a left inverse to `probGiry.η`. -/
theorem probGiry_bool_witness :
    let B : MeasCat.{0} := MeasCat.of Bool
    let δ₀ : ProbabilityMeasure Bool := probGiry.η.app B false
    let δ₁ : ProbabilityMeasure Bool := probGiry.η.app B true
    let Γ : ProbabilityMeasure (ProbabilityMeasure Bool) :=
      ⟨(2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac δ₀ +
          (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac δ₁, by
        refine ⟨?_⟩
        simp only [add_apply, smul_apply, smul_eq_mul,
          MeasureTheory.Measure.dirac_apply_of_mem (mem_univ _), mul_one]
        exact ENNReal.inv_two_add_inv_two⟩
    let fair : ProbabilityMeasure Bool := probGiry.μ.app B Γ
    (fair : MeasureTheory.Measure Bool) {false} = 2⁻¹ ∧
      fair ≠ δ₀ ∧
      probGiry.μ.app B (probGiry.η.app (probGiry.obj B) δ₀) = δ₀ := by
  intro B δ₀ δ₁ Γ fair
  have hfair : (fair : MeasureTheory.Measure Bool) =
      (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac false +
        (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac true := by
    change (barycenterProbMeasure Γ : MeasureTheory.Measure Bool) = _
    rw [coe_barycenterProbMeasure]
    change MeasureTheory.Measure.barycenterMeasure
      ((2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac δ₀ +
        (2⁻¹ : ℝ≥0∞) • MeasureTheory.Measure.dirac δ₁) = _
    rw [MeasureTheory.Measure.barycenterMeasure_add,
      MeasureTheory.Measure.barycenterMeasure_smul,
      MeasureTheory.Measure.barycenterMeasure_smul,
      MeasureTheory.Measure.barycenterMeasure_dirac,
      MeasureTheory.Measure.barycenterMeasure_dirac]
    rfl
  have hmass : (fair : MeasureTheory.Measure Bool) {false} = 2⁻¹ := by
    rw [hfair]
    simp [MeasureTheory.Measure.dirac_apply' _ (measurableSet_singleton _)]
  have hne : fair ≠ δ₀ := by
    intro h
    have h0 :=
      congrArg (fun P : ProbabilityMeasure Bool ↦ (P : MeasureTheory.Measure Bool) {false}) h
    rw [hmass] at h0
    have hδ : (δ₀ : MeasureTheory.Measure Bool) {false} = 1 := by
      change ((diracProba false : ProbabilityMeasure Bool) : MeasureTheory.Measure Bool) {false} = 1
      simp [diracProba_toMeasure_apply' _ (measurableSet_singleton _)]
    rw [hδ] at h0
    exact absurd h0 (by norm_num)
  have hunit : probGiry.μ.app B (probGiry.η.app (probGiry.obj B) δ₀) = δ₀ := by
    change barycenterProbMeasure (diracProba δ₀) = δ₀
    exact barycenterProbMeasure_dirac δ₀
  exact ⟨hmass, hne, hunit⟩

end MeasCatMonad

end Giry

end Papers.arxiv_2111_13837
