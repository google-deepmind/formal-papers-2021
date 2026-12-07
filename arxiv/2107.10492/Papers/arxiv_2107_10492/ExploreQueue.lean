module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Gopalan, Venkatesh Saligrama,
   Braghadeesh Lakshminarayanan, "Bandit Quickest Changepoint Detection", arXiv:2107.10492 (v3),
   https://arxiv.org/abs/2107.10492. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Probability.Moments.SubGaussian
public import Papers.arxiv_2107_10492.ExploreDrift
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Bandit Quickest Changepoint Detection: Exploration Queue Concentration and Overtaking Bounds

This module formalizes mutual independence, drift expectations, and centered sub-Gaussian moment
generating function bounds for per-round exploration increments, greedy action optimality outside
the bad event $B_t$, post-change queue overtaking probability bounds, and pre-change exploration
queue integrability for Gopalan, Saligrama, and Lakshminarayanan, *Bandit Quickest Changepoint
Detection* (`arXiv:2107.10492v3`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2107_10492.iIndepFun_exploreIncrement`,
  `integral_exploreIncrement_changeMeasure_one`,
  `integral_exploreIncrement_self_changeMeasure_one`,
  `hasSubgaussianMGF_exploreIncrement_sub_changeMeasure_one`,
  `hasSubgaussianMGF_exploreIncrement_self_sub_changeMeasure_one`,
  `hasSubgaussianMGF_exploreIncrement_sub_two_sq_changeMeasure_one`: mutual independence, drift
  formulas, and sub-Gaussian MGF bounds for exploration increments.
- `Papers.arxiv_2107_10492.exploreBadEvent`, `measurableSet_exploreBadEvent`,
  `actionAt_eq_optAction_of_notMem_exploreBadEvent`: bad event $B_t$ and greedy action optimality
  on $B_t^c \cap \{E_t = 0\}$.
- `Papers.arxiv_2107_10492.postChange_overtake_prob_le`,
  `measureReal_exploreQueue_shiftTraj_eq_integral_noChangeMeasure`,
  `measureReal_biUnion_exploreBadEvent_le`, `measureReal_exploreBadEvent_le`,
  `integrable_exploreQueue_noChangeMeasure`: post-change overtaking bounds, window union bounds,
  and pre-change queue integrability.

## Source correspondence

- `bqcd_arxiv.tex:639-640`: finiteness of $\mathbb{E}^{(\infty)}[Q_\nu^{(1)}(\theta)]$.
- `bqcd_arxiv.tex:1086-1155`, `1213-1219` (`\label{app:detectiondelay}` Steps 1 & 3): exploration
  increment sub-Gaussian concentration, bad event $B_t$, and window overtaking bounds.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2107_10492

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
universe u v

public section

private lemma measurable_finset_sup'_real {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
      rw [show (fun ω ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun i ↦ f i ω)) =
        fun ω ↦ f a ω ⊔ t.sup' hne (fun i ↦ f i ω) from funext fun _ ↦ Finset.sup'_cons hne _]
      exact (hf a (Finset.mem_cons_self a t)).sup
        (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

section ExploreIncrementSubgaussian

section StepProperties

variable {Θ : Type v} {A X : Type u} [MeasurableSpace A] [MeasurableSpace X]

omit [MeasurableSpace A] in
private lemma integrable_llr_of_hasSubgaussianLLR {Pobs : Θ → A → Measure X}
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] {θ₀ θ θ' θ'' : Θ} {Θ₁ : Finset Θ} {r : ℝ}
    (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r) (hθ : θ ∈ insert θ₀ (Θ₁ : Set Θ))
    (hθ' : θ' ∈ insert θ₀ (Θ₁ : Set Θ)) (hθ'' : θ'' ∈ insert θ₀ (Θ₁ : Set Θ)) (a : A) :
    Integrable (llr (Pobs θ' a) (Pobs θ'' a)) (Pobs θ a) := by
  have hsub := ((hasSubgaussianLLR_iff.mp hLLR).2.2 θ hθ θ' hθ' θ'' hθ'' a).integrable
  rw [show llr (Pobs θ' a) (Pobs θ'' a) =
    fun x ↦ (llr (Pobs θ' a) (Pobs θ'' a) x - ∫ y, llr (Pobs θ' a) (Pobs θ'' a) y ∂Pobs θ a) +
      ∫ y, llr (Pobs θ' a) (Pobs θ'' a) y ∂Pobs θ a by ext x; ring]
  exact hsub.add (integrable_const _)

omit [MeasurableSpace A] in
private lemma integral_llr_of_hasSubgaussianLLR {Pobs : Θ → A → Measure X}
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] {θ₀ θStar θ : Θ} {Θ₁ : Finset Θ} {r : ℝ}
    (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r) (hStar : θStar ∈ insert θ₀ (Θ₁ : Set Θ))
    (hθ : θ ∈ insert θ₀ (Θ₁ : Set Θ)) (a : A) :
    ∫ x, llr (Pobs θ a) (Pobs θ₀ a) x ∂Pobs θStar a =
      marginalKLReal Pobs θStar θ₀ a - marginalKLReal Pobs θStar θ a := by
  have hac := (hasSubgaussianLLR_iff.mp hLLR).2.1
  have h0_mem : θ₀ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert θ₀ _
  have h_add := TauCeti.llr_add_llr (γ := Pobs θStar a) (π := Pobs θ a) (R := Pobs θ₀ a)
    (hac θStar hStar θ hθ a) (hac θStar hStar θ₀ h0_mem a)
  have hae : llr (Pobs θ a) (Pobs θ₀ a) =ᵐ[Pobs θStar a]
      fun x ↦ llr (Pobs θStar a) (Pobs θ₀ a) x - llr (Pobs θStar a) (Pobs θ a) x := by
    filter_upwards [h_add] with x hx; simp only [Pi.add_apply] at hx; linarith
  rw [integral_congr_ae hae,
    integral_sub (integrable_llr_of_hasSubgaussianLLR hLLR hStar hStar h0_mem a)
      (integrable_llr_of_hasSubgaussianLLR hLLR hStar hStar hθ a),
    ← toReal_klDiv_of_measure_eq (hac θStar hStar θ₀ h0_mem a) (by simp),
    ← toReal_klDiv_of_measure_eq (hac θStar hStar θ hθ a) (by simp),
    ← marginalKLReal_def, ← marginalKLReal_def]

private lemma iIndepFun_stepPair {V : Type u} [MeasurableSpace V] [Fintype A]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (D : BanditChangeDetector V A X) (θseq : ℕ → Θ) :
    iIndepFun (fun (l : ℕ) (ω : TrajSpace V A X) ↦ (randAt l ω, armObsAt l ω))
      (Measure.infinitePi (coordMeasureFamily Pobs D θseq)) := by
  classical
  let Z : (p : ℕ ⊕ ℕ) → TrajSpace V A X → TrajCoord V A X p := fun p ω ↦ ω p
  let B : ℕ → Set (ℕ ⊕ ℕ) := fun l ↦ {Sum.inl l, Sum.inr l}
  have hB : Pairwise fun i j ↦ Disjoint (B i) (B j) := fun i j hij ↦ Set.disjoint_left.mpr
    fun p hp₁ hp₂ ↦ by
      simp only [B, Set.mem_insert_iff, Set.mem_singleton_iff] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with h | h <;> cases h <;> exact hij rfl
  have hf : ∀ l, Measurable[TauCeti.Probability.blockSigma Z (B l)]
      (fun ω : TrajSpace V A X ↦ (randAt l ω, armObsAt l ω)) := fun l ↦ by
    have h1 : Measurable[TauCeti.Probability.blockSigma Z (B l)] (randAt (V := V) l) := by
      rw [funext (randAt_def l)]
      exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (by simp [B])
    have h2 : Measurable[TauCeti.Probability.blockSigma Z (B l)]
        (armObsAt (V := V) (A := A) (X := X) l) := by
      rw [funext (armObsAt_def l)]
      exact TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (by simp [B])
    let _ : MeasurableSpace (TrajSpace V A X) := TauCeti.Probability.blockSigma Z (B l)
    exact h1.prodMk h2
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro s sets hs
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.set_biInter_insert, Finset.prod_insert ha]
      have hdisj : Disjoint (B a) (⋃ i ∈ s, B i) :=
        Set.disjoint_iUnion₂_right.mpr fun i hi ↦ hB (fun heq ↦ ha (heq ▸ hi))
      have hind := TauCeti.Probability.indep_blockSigma_of_disjoint
        (iIndepFun_coord_infinitePi Pobs D θseq) (fun p ↦ measurable_pi_apply p) hdisj
      have hs_meas : MeasurableSet[TauCeti.Probability.blockSigma Z (⋃ i ∈ s, B i)]
          (⋂ i ∈ s, (fun ω ↦ (randAt i ω, armObsAt i ω)) ⁻¹' sets i) :=
        MeasurableSet.biInter s.countable_toSet fun i hi ↦
          TauCeti.Probability.blockSigma_mono (Set.subset_biUnion_of_mem hi) _
            (hf i (hs i (Finset.mem_insert_of_mem hi)))
      rw [(Indep_iff _ _ _).mp hind _ _ (hf a (hs a (Finset.mem_insert_self a s))) hs_meas,
        ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)]

private lemma measurable_stepIncFun [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) {θ : Θ} (hmeas : ∀ a : A, Measurable (fun x ↦ G.obsFun θ x a)) :
    Measurable (fun z : (Bool × A) × (A → X) ↦
      if z.1.1 then G.obsFun θ (z.2 z.1.2) z.1.2 else 0) := by
  have he : Measurable (fun z : (Bool × A) × (A → X) ↦ z.1.1) :=
    measurable_fst.comp measurable_fst
  have ha : Measurable (fun z : (Bool × A) × (A → X) ↦ z.1.2) :=
    measurable_snd.comp measurable_fst
  have hf : Measurable (fun (z : (Bool × A) × (A → X)) (a : A) ↦ G.obsFun θ (z.2 a) a) :=
    measurable_pi_iff.mpr fun a ↦ (hmeas a).comp ((measurable_pi_apply a).comp measurable_snd)
  exact Measurable.ite (he (measurableSet_singleton true))
    (measurable_eval_action (f := fun z a ↦ G.obsFun θ (z.2 a) a) hf ha) measurable_const

private lemma iIndepFun_exploreIncrement_of_measurable [Fintype A] [MeasurableSingletonClass A]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (G : EpsGreedyDetector Θ A X) {θ : Θ}
    (hmeas : ∀ a : A, Measurable (fun x ↦ G.obsFun θ x a)) (θseq : ℕ → Θ) :
    iIndepFun (exploreIncrement G θ)
      (Measure.infinitePi (coordMeasureFamily Pobs G.toDetector θseq)) := by
  let φ : (Bool × A) × (A → X) → ℝ := fun z ↦ if z.1.1 then G.obsFun θ (z.2 z.1.2) z.1.2 else 0
  have heq : exploreIncrement G θ = fun l ↦ φ ∘ fun ω ↦ (randAt l ω, armObsAt l ω) := by
    ext l ω; rw [Function.comp_apply, exploreIncrement_def, exploreCoin_def, exploreAction_def]
  rw [heq]
  exact (iIndepFun_stepPair Pobs G.toDetector θseq).comp (fun _ ↦ φ)
    (fun _ ↦ measurable_stepIncFun G hmeas)

/-- Mutual independence of `exploreIncrement G θ` across all rounds under any trajectory product
measure `Measure.infinitePi (coordMeasureFamily Pobs G.toDetector θseq)`. -/
theorem iIndepFun_exploreIncrement [Fintype A] [MeasurableSingletonClass A]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (G : EpsGreedyDetector Θ A X) {θ : Θ} (hθ : θ ∈ G.Θ₁) (θseq : ℕ → Θ) :
    iIndepFun (exploreIncrement G θ)
      (Measure.infinitePi (coordMeasureFamily Pobs G.toDetector θseq)) :=
  iIndepFun_exploreIncrement_of_measurable Pobs G (G.measurable_obsFun θ hθ) θseq

private lemma integral_coinProdPMF [Fintype A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (h : Bool × A → ℝ) :
    ∫ p, h p ∂(G.coinLaw.prod G.π.toMeasure) =
      G.ε * (∑ a : A, (G.π a).toReal * h (true, a)) +
        (1 - G.ε) * (∑ a : A, (G.π a).toReal * h (false, a)) := by
  rw [integral_prod h Integrable.of_finite, EpsGreedyDetector.coinLaw_def,
    integral_bernoulliMeasure]
  simp only [PMF.integral_eq_sum, smul_eq_mul, Finset.mul_sum]

private lemma integrable_and_integral_stepPair [Fintype A] [MeasurableSingletonClass A]
    (Pobs : Θ → A → Measure X) [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (G : EpsGreedyDetector Θ A X) (θseq : ℕ → Θ) (l : ℕ) (g : Bool → A → X → ℝ)
    (hg_meas : ∀ e a, Measurable (g e a))
    (hg_int : ∀ e a, Integrable (g e a) (Pobs (θseq l) a)) :
    Integrable
      (fun ω ↦ g (exploreCoin l ω) (exploreAction l ω) (armObsAt l ω (exploreAction l ω)))
      (Measure.infinitePi (coordMeasureFamily Pobs G.toDetector θseq)) ∧
    ∫ ω, g (exploreCoin l ω) (exploreAction l ω) (armObsAt l ω (exploreAction l ω))
        ∂(Measure.infinitePi (coordMeasureFamily Pobs G.toDetector θseq)) =
      G.ε * (∑ a : A, (G.π a).toReal * ∫ x, g true a x ∂Pobs (θseq l) a) +
        (1 - G.ε) * (∑ a : A, (G.π a).toReal * ∫ x, g false a x ∂Pobs (θseq l) a) := by
  let μ := Measure.infinitePi (coordMeasureFamily Pobs G.toDetector θseq)
  let νea := G.coinLaw.prod G.π.toMeasure
  let νy := Measure.pi fun a : A ↦ Pobs (θseq l) a
  let F : (Bool × A) × (A → X) → ℝ := fun z ↦ g z.1.1 z.1.2 (z.2 z.1.2)
  have hF_meas : Measurable F := by
    have he : Measurable (fun z : (Bool × A) × (A → X) ↦ z.1.1) :=
      measurable_fst.comp measurable_fst
    have ha : Measurable (fun z : (Bool × A) × (A → X) ↦ z.1.2) :=
      measurable_snd.comp measurable_fst
    have ht : Measurable (fun (z : (Bool × A) × (A → X)) (a : A) ↦ g true a (z.2 a)) :=
      measurable_pi_iff.mpr fun a ↦
        (hg_meas true a).comp ((measurable_pi_apply a).comp measurable_snd)
    have hf : Measurable (fun (z : (Bool × A) × (A → X)) (a : A) ↦ g false a (z.2 a)) :=
      measurable_pi_iff.mpr fun a ↦
        (hg_meas false a).comp ((measurable_pi_apply a).comp measurable_snd)
    rw [show F = fun z ↦ if z.1.1 then g true z.1.2 (z.2 z.1.2) else g false z.1.2 (z.2 z.1.2) by
      ext ⟨⟨e, a⟩, y⟩; cases e <;> rfl]
    exact Measurable.ite (he (measurableSet_singleton true))
      (measurable_eval_action (A := A) (Y := ℝ) ht ha)
      (measurable_eval_action (A := A) (Y := ℝ) hf ha)
  have hmap_pair : μ.map (fun ω ↦ (randAt l ω, armObsAt l ω)) = νea.prod νy := by
    have hind : IndepFun (randAt l) (armObsAt l) μ := by
      rw [funext (randAt_def l), funext (armObsAt_def l)]
      exact (iIndepFun_coord_infinitePi Pobs G.toDetector θseq).indepFun (by simp)
    rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_randAt l).aemeasurable
      (measurable_armObsAt l).aemeasurable).mp hind]
    dsimp only [μ, νea, νy]
    rw [map_randAt_infinitePi, map_armObsAt_infinitePi, EpsGreedyDetector.toDetector_randLaw]
  have hy_eval : ∀ (e : Bool) (a : A),
      Integrable (fun y : A → X ↦ g e a (y a)) νy ∧
        ∫ y, g e a (y a) ∂νy = ∫ x, g e a x ∂Pobs (θseq l) a := fun e a ↦ by
    have hm : νy.map (fun y : A → X ↦ y a) = Pobs (θseq l) a := by
      simpa [νy] using
        (MeasureTheory.measurePreserving_eval (fun b : A ↦ Pobs (θseq l) b) a).map_eq
    refine ⟨?_, by rw [← hm, integral_map (measurable_pi_apply a).aemeasurable
      (hg_meas e a).aestronglyMeasurable]⟩
    have hi := hg_int e a
    rwa [← hm, integrable_map_measure (hg_meas e a).aestronglyMeasurable
      (measurable_pi_apply a).aemeasurable] at hi
  have hF_int : Integrable F (νea.prod νy) :=
    (integrable_prod_iff hF_meas.aestronglyMeasurable).mpr
      ⟨ae_of_all _ fun p ↦ (hy_eval p.1 p.2).1, Integrable.of_finite⟩
  have hp_meas : Measurable (fun ω : TrajSpace (Bool × A) A X ↦ (randAt l ω, armObsAt l ω)) :=
    (measurable_randAt l).prodMk (measurable_armObsAt l)
  refine ⟨?_, ?_⟩
  · rw [show (fun ω : TrajSpace (Bool × A) A X ↦
        g (exploreCoin l ω) (exploreAction l ω) (armObsAt l ω (exploreAction l ω))) =
        F ∘ fun ω ↦ (randAt l ω, armObsAt l ω) by
          ext ω; simp [F, exploreCoin_def, exploreAction_def],
      ← integrable_map_measure hF_meas.aestronglyMeasurable hp_meas.aemeasurable, hmap_pair]
    exact hF_int
  · change ∫ ω, g (exploreCoin l ω) (exploreAction l ω) (armObsAt l ω (exploreAction l ω)) ∂μ = _
    simp_rw [show ∀ ω : TrajSpace (Bool × A) A X,
      g (exploreCoin l ω) (exploreAction l ω) (armObsAt l ω (exploreAction l ω)) =
        F (randAt l ω, armObsAt l ω) from fun _ ↦ by simp [F, exploreCoin_def, exploreAction_def]]
    rw [← integral_map hp_meas.aemeasurable hF_meas.aestronglyMeasurable, hmap_pair,
      integral_prod F hF_int, integral_coinProdPMF]
    simp_rw [F, (hy_eval _ _).2]

/-- Expectation of `exploreIncrement G θ l` under $\mathbb{P}^{(1, \theta^*)}$ equals
$\epsilon (\bar{D}_{\theta^*, \theta_0} - \bar{D}_{\theta^*, \theta})$. -/
theorem integral_exploreIncrement_changeMeasure_one [Fintype A] [MeasurableSingletonClass A]
    {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (G : EpsGreedyDetector Θ A X) {θ₀ θStar θ : Θ} {Θ₁ : Finset Θ} {r : ℝ}
    (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r) (hStar : θStar ∈ Θ₁) (hθ : θ ∈ Θ₁)
    (hobs : ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x) (l : ℕ) :
    ∫ ω, exploreIncrement G θ l ω ∂(changeMeasure Pobs θ₀ G.toDetector 1 θStar) =
      G.ε * (avgExploreKL Pobs G.π θStar θ₀ - avgExploreKL Pobs G.π θStar θ) := by
  let g : Bool → A → X → ℝ := fun e a x ↦ if e then llr (Pobs θ a) (Pobs θ₀ a) x else 0
  have hg_meas : ∀ e a, Measurable (g e a) := fun e a ↦ by
    cases e <;> [exact measurable_const; exact measurable_llr _ _]
  have hStar_mem : θStar ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert_of_mem _ hStar
  have hθ_mem : θ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert_of_mem _ hθ
  have h0_mem : θ₀ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert θ₀ _
  have hg_int : ∀ e a, Integrable (g e a) (Pobs (changeParam θ₀ 1 θStar l) a) := fun e a ↦ by
    rw [changeParam_one]; cases e
    · exact integrable_zero _ _ _
    · exact integrable_llr_of_hasSubgaussianLLR hLLR hStar_mem hθ_mem h0_mem a
  rw [changeMeasure_def, show exploreIncrement G θ l =
      fun ω ↦ g (exploreCoin l ω) (exploreAction l ω) (armObsAt l ω (exploreAction l ω)) by
        ext ω; rw [exploreIncrement_def]; cases exploreCoin l ω <;> simp [g, hobs],
    (integrable_and_integral_stepPair Pobs G (changeParam θ₀ 1 θStar) l g hg_meas hg_int).2]
  simp only [changeParam_one, g, ↓reduceIte, Bool.false_eq_true, integral_zero, mul_zero,
    Finset.sum_const_zero, add_zero]
  simp_rw [integral_llr_of_hasSubgaussianLLR hLLR hStar_mem hθ_mem, mul_sub,
    Finset.sum_sub_distrib, ← avgExploreKL_def]
  ring

/-- Specialization of `integral_exploreIncrement_changeMeasure_one` to `θ = θStar`. -/
theorem integral_exploreIncrement_self_changeMeasure_one [Fintype A] [MeasurableSingletonClass A]
    {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (G : EpsGreedyDetector Θ A X) {θ₀ θStar : Θ} {Θ₁ : Finset Θ} {r : ℝ}
    (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r) (hStar : θStar ∈ Θ₁)
    (hobs : ∀ x a, G.obsFun θStar x a = llr (Pobs θStar a) (Pobs θ₀ a) x) (l : ℕ) :
    ∫ ω, exploreIncrement G θStar l ω ∂(changeMeasure Pobs θ₀ G.toDetector 1 θStar) =
      G.ε * avgExploreKL Pobs G.π θStar θ₀ := by
  rw [integral_exploreIncrement_changeMeasure_one G hLLR hStar hStar hobs l,
    avgExploreKL_self, sub_zero]

/-- Centered sub-Gaussian MGF bound with parameter `Real.toNNReal (r + Dmax ^ 2)` for
`exploreIncrement G θ l` under $\mathbb{P}^{(1, \theta^*)}$. -/
theorem hasSubgaussianMGF_exploreIncrement_sub_changeMeasure_one [Fintype A]
    [MeasurableSingletonClass A] {Pobs : Θ → A → Measure X}
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (G : EpsGreedyDetector Θ A X)
    {θ₀ θStar θ : Θ} {Θ₁ : Finset Θ} {Dmax r : ℝ}
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁) (hθ : θ ∈ Θ₁)
    (hobs : ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x) (l : ℕ) :
    HasSubgaussianMGF
      (fun ω ↦ exploreIncrement G θ l ω -
        G.ε * (avgExploreKL Pobs G.π θStar θ₀ - avgExploreKL Pobs G.π θStar θ))
      (Real.toNNReal (r + Dmax ^ 2)) (changeMeasure Pobs θ₀ G.toDetector 1 θStar) := by
  have hD0 : 0 ≤ Dmax := (hasBoundedMarginalKL_iff.mp hKL).1
  obtain ⟨hr, _, hsub_llr⟩ := hasSubgaussianLLR_iff.mp hLLR
  have hStar_mem : θStar ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert_of_mem _ hStar
  have hθ_mem : θ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert_of_mem _ hθ
  have h0_mem : θ₀ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert θ₀ _
  let μdrift : ℝ := G.ε * (avgExploreKL Pobs G.π θStar θ₀ - avgExploreKL Pobs G.π θStar θ)
  let K : Bool × A → ℝ := fun p ↦
    if p.1 then marginalKLReal Pobs θStar θ₀ p.2 - marginalKLReal Pobs θStar θ p.2 else 0
  have hK_mean : ∫ p, K p ∂(G.coinLaw.prod G.π.toMeasure) = μdrift := by
    rw [integral_coinProdPMF]
    simp only [K, ↓reduceIte, Bool.false_eq_true, mul_zero, Finset.sum_const_zero, add_zero]
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← avgExploreKL_def]; rfl
  have hK_Icc : ∀ p : Bool × A, K p ∈ Set.Icc (-Dmax) Dmax := by
    rintro ⟨(_ | _), a⟩
    · dsimp [K]; exact ⟨by linarith, hD0⟩
    · dsimp [K]
      have h10 := marginalKLReal_nonneg Pobs θStar θ₀ a
      have h1d := marginalKLReal_le_of_hasBoundedMarginalKL hKL hStar_mem h0_mem a
      have h20 := marginalKLReal_nonneg Pobs θStar θ a
      have h2d := marginalKLReal_le_of_hasBoundedMarginalKL hKL hStar_mem hθ_mem a
      exact ⟨by linarith, by linarith⟩
  have hK_subG := hasSubgaussianMGF_of_mem_Icc (μ := G.coinLaw.prod G.π.toMeasure)
    (a := -Dmax) (b := Dmax) (Measurable.of_discrete (f := K)).aemeasurable (ae_of_all _ hK_Icc)
  have hK_mgf : ∀ t : ℝ, ∫ p, Real.exp (t * (K p - μdrift)) ∂(G.coinLaw.prod G.π.toMeasure) ≤
      Real.exp (Dmax ^ 2 * t ^ 2 / 2) := fun t ↦ by
    have hm := hK_subG.mgf_le t; rw [mgf, hK_mean] at hm
    refine hm.trans (Real.exp_le_exp.mpr ?_)
    have hnorm : (((‖Dmax - -Dmax‖₊ / 2) ^ 2 : ℝ≥0) : ℝ) = Dmax ^ 2 := by
      push_cast; rw [Real.norm_eq_abs, sub_neg_eq_add, abs_of_nonneg (by linarith)]; ring
    rw [hnorm]
  let g : ℝ → Bool → A → X → ℝ := fun t e a x ↦
    Real.exp (t * ((if e then llr (Pobs θ a) (Pobs θ₀ a) x else 0) - μdrift))
  have hg_meas : ∀ t e a, Measurable (g t e a) := fun t e a ↦ by
    cases e
    · dsimp [g]; exact measurable_const
    · dsimp [g]; exact Real.measurable_exp.comp
        (measurable_const.mul ((measurable_llr _ _).sub measurable_const))
  have htrue_eq : ∀ t a, g t true a = fun x ↦ Real.exp (t * (K (true, a) - μdrift)) *
      Real.exp (t * (llr (Pobs θ a) (Pobs θ₀ a) x -
        ∫ y, llr (Pobs θ a) (Pobs θ₀ a) y ∂Pobs θStar a)) := fun t a ↦ by
    ext x; dsimp [g, K]
    rw [integral_llr_of_hasSubgaussianLLR hLLR hStar_mem hθ_mem a, ← Real.exp_add]; congr 1; ring
  have hg_int : ∀ t e a, Integrable (g t e a) (Pobs (changeParam θ₀ 1 θStar l) a) :=
    fun t e a ↦ by
      rw [changeParam_one]; cases e
      · dsimp [g]; exact integrable_const _
      · rw [htrue_eq t a]
        exact ((hsub_llr θStar hStar_mem θ hθ_mem θ₀ h0_mem a).integrable_exp_mul t).const_mul _
  have hfun : ∀ t : ℝ, (fun ω ↦ Real.exp (t * (exploreIncrement G θ l ω -
      G.ε * (avgExploreKL Pobs G.π θStar θ₀ - avgExploreKL Pobs G.π θStar θ)))) =
      fun ω ↦ g t (exploreCoin l ω) (exploreAction l ω) (armObsAt l ω (exploreAction l ω)) :=
    fun t ↦ by
      ext ω; change Real.exp (t * (exploreIncrement G θ l ω - μdrift)) = _
      rw [exploreIncrement_def]; cases exploreCoin l ω <;> simp [g, hobs]
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [changeMeasure_def, hfun t]
    exact (integrable_and_integral_stepPair Pobs G _ l (g t) (hg_meas t) (hg_int t)).1
  · rw [mgf, changeMeasure_def, hfun t,
      (integrable_and_integral_stepPair Pobs G _ l (g t) (hg_meas t) (hg_int t)).2]
    have htrue_le : ∀ a : A, ∫ x, g t true a x ∂Pobs (changeParam θ₀ 1 θStar l) a ≤
        Real.exp (t * (K (true, a) - μdrift)) * Real.exp (r * t ^ 2 / 2) := fun a ↦ by
      rw [changeParam_one, htrue_eq t a, integral_const_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [mgf, Real.coe_toNNReal r hr.le] using
        (hsub_llr θStar hStar_mem θ hθ_mem θ₀ h0_mem a).mgf_le t) (Real.exp_pos _).le
    have hfalse_le : ∀ a : A, ∫ x, g t false a x ∂Pobs (changeParam θ₀ 1 θStar l) a ≤
        Real.exp (t * (K (false, a) - μdrift)) * Real.exp (r * t ^ 2 / 2) := fun a ↦ by
      rw [changeParam_one, show ∫ x, g t false a x ∂Pobs θStar a =
        Real.exp (t * (K (false, a) - μdrift)) by dsimp [g, K]; simp]
      exact le_mul_of_one_le_right (Real.exp_pos _).le
        (Real.one_le_exp (div_nonneg (mul_nonneg hr.le (sq_nonneg t)) (by norm_num)))
    have hsum_le :
        G.ε * (∑ a : A, (G.π a).toReal * ∫ x, g t true a x ∂Pobs (changeParam θ₀ 1 θStar l) a) +
          (1 - G.ε) *
            (∑ a : A, (G.π a).toReal * ∫ x, g t false a x ∂Pobs (changeParam θ₀ 1 θStar l) a) ≤
        (∫ p, Real.exp (t * (K p - μdrift)) ∂(G.coinLaw.prod G.π.toMeasure)) *
          Real.exp (r * t ^ 2 / 2) := by
      rw [integral_coinProdPMF, add_mul, mul_assoc, mul_assoc, Finset.sum_mul, Finset.sum_mul]
      refine add_le_add
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) G.hε0)
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ ?_) (sub_nonneg.mpr G.hε1))
      · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (htrue_le a) ENNReal.toReal_nonneg
      · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hfalse_le a) ENNReal.toReal_nonneg
    refine (hsum_le.trans (mul_le_mul_of_nonneg_right (hK_mgf t) (Real.exp_pos _).le)).trans ?_
    rw [← Real.exp_add, Real.coe_toNNReal (r + Dmax ^ 2) (by positivity)]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Ground-truth specialization of
`hasSubgaussianMGF_exploreIncrement_sub_changeMeasure_one`. -/
theorem hasSubgaussianMGF_exploreIncrement_self_sub_changeMeasure_one [Fintype A]
    [MeasurableSingletonClass A] {Pobs : Θ → A → Measure X}
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (G : EpsGreedyDetector Θ A X)
    {θ₀ θStar : Θ} {Θ₁ : Finset Θ} {Dmax r : ℝ}
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁)
    (hobs : ∀ x a, G.obsFun θStar x a = llr (Pobs θStar a) (Pobs θ₀ a) x) (l : ℕ) :
    HasSubgaussianMGF
      (fun ω ↦ exploreIncrement G θStar l ω - G.ε * avgExploreKL Pobs G.π θStar θ₀)
      (Real.toNNReal (r + Dmax ^ 2)) (changeMeasure Pobs θ₀ G.toDetector 1 θStar) := by
  simpa [avgExploreKL_self] using
    hasSubgaussianMGF_exploreIncrement_sub_changeMeasure_one G hKL hLLR hStar hStar hobs l

/-- Centered sub-Gaussian MGF bound with parameter `Real.toNNReal (r + 2 * Dmax ^ 2)` for
`exploreIncrement G θ l` under $\mathbb{P}^{(1, \theta^*)}$. -/
theorem hasSubgaussianMGF_exploreIncrement_sub_two_sq_changeMeasure_one [Fintype A]
    [MeasurableSingletonClass A] {Pobs : Θ → A → Measure X}
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (G : EpsGreedyDetector Θ A X)
    {θ₀ θStar θ : Θ} {Θ₁ : Finset Θ} {Dmax r : ℝ}
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁) (hθ : θ ∈ Θ₁)
    (hobs : ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x) (l : ℕ) :
    HasSubgaussianMGF
      (fun ω ↦ exploreIncrement G θ l ω -
        G.ε * (avgExploreKL Pobs G.π θStar θ₀ - avgExploreKL Pobs G.π θStar θ))
      (Real.toNNReal (r + 2 * Dmax ^ 2)) (changeMeasure Pobs θ₀ G.toDetector 1 θStar) := by
  have h1 := hasSubgaussianMGF_exploreIncrement_sub_changeMeasure_one G hKL hLLR hStar hθ hobs l
  refine ⟨h1.integrable_exp_mul, fun t ↦ (h1.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
  have hle : (Real.toNNReal (r + Dmax ^ 2) : ℝ) ≤ (Real.toNNReal (r + 2 * Dmax ^ 2) : ℝ) := by
    exact_mod_cast Real.toNNReal_mono (by nlinarith [sq_nonneg Dmax])
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hle (sq_nonneg t)) (by norm_num)

end StepProperties

end ExploreIncrementSubgaussian

/-! ### Bad exploration event, greedy action optimality, overtaking bounds, and integrability -/

section ExploreOvertaking

private lemma pastPairs_apply {V A X : Type u} [MeasurableSpace V] [MeasurableSpace A]
    [MeasurableSpace X] (D : BanditChangeDetector V A X) (n : ℕ)
    (ω : TrajSpace V A X) (j : Fin n) :
    pastPairs D n ω j = (randAt j.1 ω, obsAt D j.1 ω) := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ k ih =>
      refine Fin.lastCases ?_ ?_ j
      · simp
      · intro i; simpa using (pastPairs_castSucc D k ω i).trans (ih i)

variable {Θ : Type v} {A X : Type u} [MeasurableSpace A] [MeasurableSpace X]

private def pastExploreQueue (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ)
    (past : Fin n → (Bool × A) × X) : ℝ :=
  (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one fun k ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ k ≤ j.1),
      if (past j).1.1 then G.obsFun θ (past j).2 (past j).1.2 else 0

private lemma pastExploreQueue_pastPairs [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ) (ω : TrajSpace (Bool × A) A X) :
    pastExploreQueue G θ n (pastPairs G.toDetector n ω) = exploreQueue G θ n ω := by
  rw [exploreQueue_eq_sup'_sum_Ico, pastExploreQueue]
  refine Finset.sup'_congr _ rfl fun k _ ↦ Finset.sum_bij (fun j _ ↦ j.1) ?_ ?_ ?_ ?_
  · intro j hj; exact Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.2⟩
  · intro j₁ _ j₂ _ h; exact Fin.ext h
  · intro l hl
    obtain ⟨hkl, hln⟩ := Finset.mem_Ico.mp hl
    exact ⟨⟨l, hln⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl⟩, rfl⟩
  · intro j _
    rw [pastPairs_apply, exploreIncrement_def, obsAt_def, actionAt_epsGreedy,
      exploreCoin_def, exploreAction_def]
    cases (randAt j.1 ω).1 <;> simp

private lemma measurable_pastExploreQueue [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) {θ : Θ} (hθ : θ ∈ G.Θ₁) (n : ℕ) :
    Measurable (pastExploreQueue G θ n) := by
  refine measurable_finset_sup'_real _ fun k _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  have hpj : Measurable (fun past : Fin n → (Bool × A) × X ↦ past j) := measurable_pi_apply j
  have hf : Measurable (fun (past : Fin n → (Bool × A) × X) (a : A) ↦ G.obsFun θ (past j).2 a) :=
    measurable_pi_iff.mpr fun a ↦ (G.measurable_obsFun θ hθ a).comp (measurable_snd.comp hpj)
  exact Measurable.ite ((measurable_fst.comp (measurable_fst.comp hpj))
      (measurableSet_singleton true))
    (measurable_eval_action (f := fun past a ↦ G.obsFun θ (past j).2 a) hf
      (measurable_snd.comp (measurable_fst.comp hpj))) measurable_const

/-- Measurability of the per-round exploration increment `exploreIncrement G θ l`. -/
theorem measurable_exploreIncrement [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) {θ : Θ} (hθ : θ ∈ G.Θ₁) (l : ℕ) :
    Measurable (exploreIncrement G θ l) := by
  have heq : exploreIncrement G θ l =
      (fun z : (Bool × A) × (A → X) ↦ if z.1.1 then G.obsFun θ (z.2 z.1.2) z.1.2 else 0) ∘
        fun ω ↦ (randAt l ω, armObsAt l ω) := by
    ext ω; rw [Function.comp_apply, exploreIncrement_def, exploreCoin_def, exploreAction_def]
  rw [heq]
  exact (measurable_stepIncFun G (G.measurable_obsFun θ hθ)).comp
    ((measurable_randAt l).prodMk (measurable_armObsAt l))

/-- Measurability of the exploration CUSUM queue `exploreQueue G θ n`. -/
theorem measurable_exploreQueue [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) {θ : Θ} (hθ : θ ∈ G.Θ₁) (n : ℕ) :
    Measurable (exploreQueue G θ n) := by
  rw [← funext (pastExploreQueue_pastPairs G θ n)]
  exact (measurable_pastExploreQueue G hθ n).comp (measurable_pastPairs G.toDetector n)

/-- Bad exploration event $B_{n+1}$ at decision round `n + 1`: some candidate parameter
$\theta \in \Theta^{(1)}$ with $a^*(\theta) \ne a^*(\theta^*)$ has exploration queue
$Q_{n+1}^{(1)}(\theta) \ge Q_{n+1}^{(1)}(\theta^*)$. -/
def exploreBadEvent (G : EpsGreedyDetector Θ A X) (θStar : Θ) (n : ℕ) :
    Set (TrajSpace (Bool × A) A X) :=
  {ω | ∃ θ ∈ G.Θ₁, G.optAction θ ≠ G.optAction θStar ∧
    exploreQueue G θStar n ω ≤ exploreQueue G θ n ω}

@[simp]
theorem mem_exploreBadEvent {G : EpsGreedyDetector Θ A X} {θStar : Θ} {n : ℕ}
    {ω : TrajSpace (Bool × A) A X} :
    ω ∈ exploreBadEvent G θStar n ↔
      ∃ θ ∈ G.Θ₁, G.optAction θ ≠ G.optAction θStar ∧
        exploreQueue G θStar n ω ≤ exploreQueue G θ n ω :=
  Iff.rfl

theorem measurableSet_exploreBadEvent [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) {θStar : Θ} (hStar : θStar ∈ G.Θ₁) (n : ℕ) :
    MeasurableSet (exploreBadEvent G θStar n) := by
  classical
  rw [show exploreBadEvent G θStar n =
      ⋃ θ ∈ G.Θ₁.filter (fun θ ↦ G.optAction θ ≠ G.optAction θStar),
        {ω | exploreQueue G θStar n ω ≤ exploreQueue G θ n ω} by
    ext ω; simp [exploreBadEvent, and_assoc]]
  exact Finset.measurableSet_biUnion _ fun θ hθ ↦
    measurableSet_le (measurable_exploreQueue G hStar n)
      (measurable_exploreQueue G (Finset.mem_of_mem_filter θ hθ) n)

/-- On $B_{n+1}^c \cap \{E_{n+1} = 0\}$, $\epsilon$-GCD selects the ground-truth most informative
action $a^*(\theta^*)$. -/
theorem actionAt_eq_optAction_of_notMem_exploreBadEvent [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) {θStar : Θ} (hStar : θStar ∈ G.Θ₁) {n : ℕ}
    {ω : TrajSpace (Bool × A) A X} (hnotB : ω ∉ exploreBadEvent G θStar n)
    (hcoin : exploreCoin n ω = false) :
    actionAt G.toDetector n ω = G.optAction θStar := by
  simp only [actionAt_epsGreedy, hcoin, Bool.false_eq_true, ↓reduceIte]
  exact map_argmaxList_eq_of_lt G.order_ne_nil ((G.mem_order_iff θStar).mpr hStar)
    fun θ hθ hne ↦ lt_of_not_ge fun hle ↦ hnotB ⟨θ, (G.mem_order_iff θ).mp hθ, hne, hle⟩

/-- Fixed-initial-queue post-change overtaking probability bound under
$\mathbb{P}^{(1, \theta^*)}$. -/
theorem postChange_overtake_prob_le [Fintype A] [MeasurableSingletonClass A]
    {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (G : EpsGreedyDetector Θ A X) {θ₀ θStar θ : Θ} {Θ₁ : Finset Θ} {Dmax r : ℝ}
    (hKL : HasBoundedMarginalKL Pobs θ₀ Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r)
    (hStar : θStar ∈ Θ₁) (hθ : θ ∈ Θ₁)
    (hobsStar : ∀ x a, G.obsFun θStar x a = llr (Pobs θStar a) (Pobs θ₀ a) x)
    (hobs : ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    {s : ℕ} (hs : 1 ≤ s) (q : ℝ) :
    (changeMeasure Pobs θ₀ G.toDetector 1 θStar).real
        {ω | ∑ l ∈ Finset.range s, exploreIncrement G θStar l ω ≤
          q + (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
            (fun i ↦ ∑ l ∈ Finset.Ico i s, exploreIncrement G θ l ω)} ≤
      Real.exp (- (G.ε ^ 2 * (s : ℝ) * (paramGap Pobs G.π θ₀ θStar θ) ^ 2) /
        (2 * (r + Dmax ^ 2))) +
      if q < G.ε * (s : ℝ) * paramGap Pobs G.π θ₀ θStar θ then
        Real.exp (- (G.ε * (s : ℝ) * paramGap Pobs G.π θ₀ θStar θ - q) ^ 2 /
          (2 * (s : ℝ) * (r + 2 * Dmax ^ 2)))
      else 1 := by
  let μ₁ := changeMeasure Pobs θ₀ G.toDetector 1 θStar
  let D₀ := avgExploreKL Pobs G.π θStar θ₀
  let Dθ := avgExploreKL Pobs G.π θStar θ
  let δ := D₀ - Dθ
  let Δ := paramGap Pobs G.π θ₀ θStar θ
  have hr : 0 < r := (hasSubgaussianLLR_iff.mp hLLR).1
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hΔ_id : D₀ - Δ = max δ 0 + Δ := by
    dsimp [D₀, Dθ, δ, Δ]; linarith [paramGap_def Pobs G.π θ₀ θStar θ]
  let W : ℕ → TrajSpace (Bool × A) A X → ℝ :=
    fun l ω ↦ -(exploreIncrement G θStar l ω - G.ε * D₀)
  let Z : ℕ → TrajSpace (Bool × A) A X → ℝ :=
    fun l ω ↦ exploreIncrement G θ l ω - G.ε * δ
  let E₁ : Set (TrajSpace (Bool × A) A X) :=
    {ω | G.ε * (s : ℝ) * Δ ≤ ∑ l ∈ Finset.range s, W l ω}
  let E₂ : Set (TrajSpace (Bool × A) A X) :=
    {ω | G.ε * (s : ℝ) * Δ - q ≤ (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
      (fun i ↦ ∑ l ∈ Finset.Ico i s, Z l ω)}
  have hsub : {ω | ∑ l ∈ Finset.range s, exploreIncrement G θStar l ω ≤
      q + (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ ∑ l ∈ Finset.Ico i s, exploreIncrement G θ l ω)} ⊆ E₁ ∪ E₂ := by
    intro ω hω
    by_cases h1 : ω ∈ E₁
    · exact Or.inl h1
    · refine Or.inr ?_
      simp only [E₁, Set.mem_ofPred_eq, not_le] at h1
      have hW_sum : ∑ l ∈ Finset.range s, W l ω =
          (s : ℝ) * (G.ε * D₀) - ∑ l ∈ Finset.range s, exploreIncrement G θStar l ω := by
        simp only [W, neg_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
      have hZ_sup : (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
          (fun i ↦ ∑ l ∈ Finset.Ico i s, exploreIncrement G θ l ω) ≤
          (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
            (fun i ↦ ∑ l ∈ Finset.Ico i s, Z l ω) + G.ε * (s : ℝ) * max δ 0 := by
        refine Finset.sup'_le _ _ fun i hi ↦ ?_
        have hdecomp : ∑ l ∈ Finset.Ico i s, exploreIncrement G θ l ω =
            (∑ l ∈ Finset.Ico i s, Z l ω) + ((s - i : ℕ) : ℝ) * (G.ε * δ) := by
          simp only [Z, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          ring
        have hle_z := Finset.le_sup' (fun j ↦ ∑ l ∈ Finset.Ico j s, Z l ω) hi
        have hcard : ((s - i : ℕ) : ℝ) ≤ (s : ℝ) := by exact_mod_cast Nat.sub_le s i
        have hdrift : ((s - i : ℕ) : ℝ) * (G.ε * δ) ≤ G.ε * (s : ℝ) * max δ 0 :=
          calc ((s - i : ℕ) : ℝ) * (G.ε * δ)
              ≤ ((s - i : ℕ) : ℝ) * (G.ε * max δ 0) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_max_left δ 0) G.hε0)
                  (Nat.cast_nonneg _)
            _ ≤ (s : ℝ) * (G.ε * max δ 0) :=
                mul_le_mul_of_nonneg_right hcard (mul_nonneg G.hε0 (le_max_right δ 0))
            _ = G.ε * (s : ℝ) * max δ 0 := by ring
        linarith
      simp only [E₂, Set.mem_ofPred_eq]; rw [Set.mem_ofPred_eq] at hω
      have hψ : G.ε * (s : ℝ) * D₀ - G.ε * (s : ℝ) * Δ =
          G.ε * (s : ℝ) * max δ 0 + G.ε * (s : ℝ) * Δ := by
        calc G.ε * (s : ℝ) * D₀ - G.ε * (s : ℝ) * Δ
            = G.ε * (s : ℝ) * (D₀ - Δ) := by ring
          _ = G.ε * (s : ℝ) * (max δ 0 + Δ) := by rw [hΔ_id]
          _ = G.ε * (s : ℝ) * max δ 0 + G.ε * (s : ℝ) * Δ := by ring
      linarith
  refine ((measureReal_mono hsub (measure_ne_top _ _)).trans
    (measureReal_union_le E₁ E₂)).trans (add_le_add ?_ ?_)
  · have hmeasStar : ∀ a : A, Measurable (fun x ↦ G.obsFun θStar x a) := fun a ↦ by
      rw [funext fun x ↦ hobsStar x a]; exact measurable_llr _ _
    have hW_indep : iIndepFun W μ₁ := by
      dsimp only [μ₁]; rw [changeMeasure_def]
      exact (iIndepFun_exploreIncrement_of_measurable Pobs G hmeasStar _).comp
        (fun _ x ↦ -(x - G.ε * D₀)) (fun _ ↦ by fun_prop)
    have hW_subG : ∀ l < s, HasSubgaussianMGF (W l) (Real.toNNReal (r + Dmax ^ 2)) μ₁ :=
      fun l _ ↦ (hasSubgaussianMGF_exploreIncrement_self_sub_changeMeasure_one G hKL hLLR hStar
        hobsStar l).neg
    have hεΔ0 : 0 ≤ G.ε * (s : ℝ) * Δ :=
      mul_nonneg (mul_nonneg G.hε0 (Nat.cast_nonneg s)) (paramGap_nonneg Pobs G.π θ₀ θStar θ)
    refine (HasSubgaussianMGF.measure_sum_range_ge_le_of_iIndepFun hW_indep hW_subG hεΔ0).trans_eq
      ?_
    rw [Real.coe_toNNReal (r + Dmax ^ 2) (by positivity)]
    congr 1; dsimp [Δ]; field_simp
  · by_cases hqlt : q < G.ε * (s : ℝ) * Δ
    · simp only [show q < G.ε * (s : ℝ) * paramGap Pobs G.π θ₀ θStar θ from hqlt, ↓reduceIte]
      have hmeasθ : ∀ a : A, Measurable (fun x ↦ G.obsFun θ x a) := fun a ↦ by
        rw [funext fun x ↦ hobs x a]; exact measurable_llr _ _
      have hZ_indep : iIndepFun Z μ₁ := by
        dsimp only [μ₁]; rw [changeMeasure_def]
        exact (iIndepFun_exploreIncrement_of_measurable Pobs G hmeasθ _).comp
          (fun _ x ↦ x - G.ε * δ) (fun _ ↦ by fun_prop)
      have hZ_subG : ∀ l < s, HasSubgaussianMGF (Z l) (Real.toNNReal (r + 2 * Dmax ^ 2)) μ₁ :=
        fun l _ ↦ hasSubgaussianMGF_exploreIncrement_sub_two_sq_changeMeasure_one G hKL hLLR
          hStar hθ hobs l
      have hZ_mean : ∀ l < s, ∫ ω, Z l ω ∂μ₁ = 0 := fun l hl ↦ by
        have hint : Integrable (exploreIncrement G θ l) μ₁ := by
          rw [show exploreIncrement G θ l = fun ω ↦ Z l ω + G.ε * δ by ext ω; simp [Z]]
          exact (hZ_subG l hl).integrable.add (integrable_const _)
        dsimp only [Z]
        rw [integral_sub hint (integrable_const _),
          integral_exploreIncrement_changeMeasure_one G hLLR hStar hθ hobs l,
          integral_const, probReal_univ, one_smul]
        dsimp [δ, D₀, Dθ]; ring
      have hc2 : 0 < Real.toNNReal (r + 2 * Dmax ^ 2) := Real.toNNReal_pos.mpr (by positivity)
      have hmax := measureReal_sup'_sum_Ico_ge_le_exp hc2 hZ_indep hZ_mean hZ_subG
        (sub_pos.mpr hqlt)
      have hs0 : s ≠ 0 := by omega
      simp only [hs0, ↓reduceIte, Real.coe_toNNReal (r + 2 * Dmax ^ 2) (by positivity)] at hmax
      exact hmax
    · simp only [show ¬(q < G.ε * (s : ℝ) * paramGap Pobs G.π θ₀ θStar θ) from hqlt, ↓reduceIte]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Queue-level Tonelli decoupling identity between `exploreQueue G θ (ν - 1)` and
`shiftTraj (ν - 1)`. -/
theorem measureReal_exploreQueue_shiftTraj_eq_integral_noChangeMeasure
    [Fintype A] [MeasurableSingletonClass A] (Pobs : Θ → A → Measure X)
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)] (θ₀ : Θ) (G : EpsGreedyDetector Θ A X)
    {θ : Θ} (hθ : θ ∈ G.Θ₁) (ν : ℕ) (θStar : Θ)
    {S : Set (ℝ × TrajSpace (Bool × A) A X)} (hS : MeasurableSet S) :
    (changeMeasure Pobs θ₀ G.toDetector ν θStar).real
        {ω | (exploreQueue G θ (ν - 1) ω, shiftTraj (ν - 1) ω) ∈ S} =
      ∫ ω, (changeMeasure Pobs θ₀ G.toDetector 1 θStar).real
        {ω' | (exploreQueue G θ (ν - 1) ω, ω') ∈ S} ∂(noChangeMeasure Pobs θ₀ G.toDetector) := by
  let f : (Fin (ν - 1) → (Bool × A) × X) × TrajSpace (Bool × A) A X →
      ℝ × TrajSpace (Bool × A) A X := Prod.map (pastExploreQueue G θ (ν - 1)) id
  have hf : Measurable f := (measurable_pastExploreQueue G hθ (ν - 1)).prodMap measurable_id
  simpa only [f, Prod.map_apply, id_eq, Set.mem_preimage, pastExploreQueue_pastPairs] using
    measureReal_pastPairs_shiftTraj_eq_integral_noChangeMeasure Pobs θ₀ G.toDetector ν θStar
      (hf hS)

private lemma shifted_overtake_of_exploreQueue_le (G : EpsGreedyDetector Θ A X)
    (θStar θ : Θ) (d s : ℕ) {ω : TrajSpace (Bool × A) A X}
    (hle : exploreQueue G θStar (d + s) ω ≤ exploreQueue G θ (d + s) ω) :
    ∑ l ∈ Finset.range s, exploreIncrement G θStar l (shiftTraj d ω) ≤
      exploreQueue G θ d ω + (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ ∑ l ∈ Finset.Ico i s, exploreIncrement G θ l (shiftTraj d ω)) := by
  have hlhs : ∑ l ∈ Finset.range s, exploreIncrement G θStar l (shiftTraj d ω) ≤
      exploreQueue G θStar (d + s) ω := by
    refine (le_of_eq ?_).trans (sum_Ico_le_exploreQueue G θStar ω (Nat.le_add_right d s))
    refine Finset.sum_bij (fun l _ ↦ d + l) ?_ ?_ ?_ ?_
    · intro l hl; rw [Finset.mem_range] at hl; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro l₁ _ l₂ _ _; omega
    · intro m hm; obtain ⟨_, _⟩ := Finset.mem_Ico.mp hm
      exact ⟨m - d, Finset.mem_range.mpr (by omega), by omega⟩
    · intro l _; exact exploreIncrement_shiftTraj G θStar d l ω
  have hrhs : exploreQueue G θ (d + s) ω ≤
      exploreQueue G θ d ω + (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ ∑ l ∈ Finset.Ico i s, exploreIncrement G θ l (shiftTraj d ω)) := by
    refine (exploreQueue_le_add_postChange_sup' G θ ω (Nat.le_add_right d s)).trans
      (add_le_add le_rfl (Finset.sup'_le _ _ fun j hj ↦ ?_))
    obtain ⟨hdj, hjs⟩ := Finset.mem_Icc.mp hj
    have heq : ∑ m ∈ Finset.Ico j (d + s), exploreIncrement G θ m ω =
        ∑ l ∈ Finset.Ico (j - d) s, exploreIncrement G θ l (shiftTraj d ω) := by
      symm; refine Finset.sum_bij (fun l _ ↦ d + l) ?_ ?_ ?_ ?_
      · intro l hl; obtain ⟨_, _⟩ := Finset.mem_Ico.mp hl
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro l₁ _ l₂ _ _; omega
      · intro m hm; obtain ⟨_, _⟩ := Finset.mem_Ico.mp hm
        exact ⟨m - d, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro l _; exact exploreIncrement_shiftTraj G θ d l ω
    rw [heq]
    exact Finset.le_sup' (fun i ↦ ∑ l ∈ Finset.Ico i s, exploreIncrement G θ l (shiftTraj d ω))
      (Finset.mem_range.mpr (by omega))
  exact hlhs.trans (hle.trans hrhs)

/-- Window union bound on post-change bad exploration events over a finite set `S` of positive
post-change offsets `s ≥ 1`. -/
theorem measureReal_biUnion_exploreBadEvent_le [Fintype A] [DecidableEq A]
    [MeasurableSingletonClass A] {Pobs : Θ → A → Measure X}
    [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (G : EpsGreedyDetector Θ A X) {θ₀ θStar : Θ} {Dmax r : ℝ}
    (hKL : HasBoundedMarginalKL Pobs θ₀ G.Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r)
    (hStar : θStar ∈ G.Θ₁)
    (hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    (ν : ℕ) {S : Finset ℕ} (hS : ∀ s ∈ S, 1 ≤ s) :
    (changeMeasure Pobs θ₀ G.toDetector ν θStar).real
        (⋃ s ∈ S, exploreBadEvent G θStar (ν - 1 + s)) ≤
      ∑ θ ∈ G.Θ₁ with G.optAction θ ≠ G.optAction θStar,
        ((∑ s ∈ S,
            Real.exp (- (G.ε ^ 2 * (s : ℝ) * (paramGap Pobs G.π θ₀ θStar θ) ^ 2) /
              (2 * (r + Dmax ^ 2)))) +
          ∫ ω, min 1 (∑ s ∈ S,
            if exploreQueue G θ (ν - 1) ω <
                G.ε * (s : ℝ) * paramGap Pobs G.π θ₀ θStar θ then
              Real.exp (- (G.ε * (s : ℝ) * paramGap Pobs G.π θ₀ θStar θ -
                exploreQueue G θ (ν - 1) ω) ^ 2 / (2 * (s : ℝ) * (r + 2 * Dmax ^ 2)))
            else 1) ∂(noChangeMeasure Pobs θ₀ G.toDetector)) := by
  let μ₁ := changeMeasure Pobs θ₀ G.toDetector 1 θStar
  let μ0 := noChangeMeasure Pobs θ₀ G.toDetector
  have hswap : (⋃ s ∈ S, exploreBadEvent G θStar (ν - 1 + s)) ⊆
      ⋃ θ ∈ G.Θ₁.filter (fun θ ↦ G.optAction θ ≠ G.optAction θStar),
        ⋃ s ∈ S, {ω | exploreQueue G θStar (ν - 1 + s) ω ≤ exploreQueue G θ (ν - 1 + s) ω} := by
    intro ω hω
    simp only [Set.mem_iUnion, exists_prop, mem_exploreBadEvent, Finset.mem_filter] at hω ⊢
    rcases hω with ⟨s, hs, θ, hθ, hne, hle⟩; exact ⟨θ, ⟨hθ, hne⟩, s, hs, hle⟩
  refine ((measureReal_mono hswap (measure_ne_top _ _)).trans
    (measureReal_biUnion_finset_le _ _)).trans (Finset.sum_le_sum fun θ hθf ↦ ?_)
  have hθ : θ ∈ G.Θ₁ := Finset.mem_of_mem_filter θ hθf
  let T : Set (ℝ × TrajSpace (Bool × A) A X) :=
    ⋃ s ∈ S, {z | ∑ l ∈ Finset.range s, exploreIncrement G θStar l z.2 ≤
      z.1 + (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
        (fun i ↦ ∑ l ∈ Finset.Ico i s, exploreIncrement G θ l z.2)}
  have hT_meas : MeasurableSet T := Finset.measurableSet_biUnion _ fun s _ ↦
    measurableSet_le
      (Finset.measurable_sum _ fun l _ ↦
        (measurable_exploreIncrement G hStar l).comp measurable_snd)
      (measurable_fst.add (measurable_finset_sup'_real _ fun _ _ ↦
        Finset.measurable_sum _ fun l _ ↦
          (measurable_exploreIncrement G hθ l).comp measurable_snd))
  have hincl : (⋃ s ∈ S,
      {ω | exploreQueue G θStar (ν - 1 + s) ω ≤ exploreQueue G θ (ν - 1 + s) ω}) ⊆
      {ω | (exploreQueue G θ (ν - 1) ω, shiftTraj (ν - 1) ω) ∈ T} := by
    intro ω hω; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, T] at hω ⊢
    rcases hω with ⟨s, hs, hle⟩
    exact ⟨s, hs, shifted_overtake_of_exploreQueue_le G θStar θ (ν - 1) s hle⟩
  refine ((measureReal_mono hincl (measure_ne_top _ _)).trans_eq
    (measureReal_exploreQueue_shiftTraj_eq_integral_noChangeMeasure
      Pobs θ₀ G hθ ν θStar hT_meas)).trans ?_
  let Aterm : ℕ → ℝ := fun s ↦
    Real.exp (- (G.ε ^ 2 * (s : ℝ) * (paramGap Pobs G.π θ₀ θStar θ) ^ 2) / (2 * (r + Dmax ^ 2)))
  let Bterm : ℝ → ℕ → ℝ := fun q s ↦
    if q < G.ε * (s : ℝ) * paramGap Pobs G.π θ₀ θStar θ then
      Real.exp (- (G.ε * (s : ℝ) * paramGap Pobs G.π θ₀ θStar θ - q) ^ 2 /
        (2 * (s : ℝ) * (r + 2 * Dmax ^ 2)))
    else 1
  have hq_meas := measurable_exploreQueue G hθ (ν - 1)
  have hfib_int : Integrable (fun ω ↦ μ₁.real {ω' | (exploreQueue G θ (ν - 1) ω, ω') ∈ T}) μ0 :=
    Integrable.of_bound (ENNReal.measurable_toReal.comp
      ((measurable_measure_prodMk_left hT_meas).comp hq_meas)).aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg measureReal_nonneg]
        exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  have hB_meas : Measurable (fun ω ↦ min 1 (∑ s ∈ S, Bterm (exploreQueue G θ (ν - 1) ω) s)) :=
    measurable_const.min (Finset.measurable_sum _ fun s _ ↦ by
      dsimp only [Bterm]
      exact Measurable.ite (measurableSet_lt hq_meas measurable_const)
        (Real.measurable_exp.comp (((measurable_const.sub hq_meas).pow_const 2).neg.div_const _))
        measurable_const)
  have hB_int : Integrable (fun ω ↦ min 1 (∑ s ∈ S, Bterm (exploreQueue G θ (ν - 1) ω) s)) μ0 :=
    Integrable.of_bound hB_meas.aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
      rw [Real.norm_of_nonneg (le_min zero_le_one (Finset.sum_nonneg fun s _ ↦ by
        dsimp only [Bterm]; split_ifs <;> positivity))]
      exact min_le_left 1 _)
  have hpt : ∀ ω, μ₁.real {ω' | (exploreQueue G θ (ν - 1) ω, ω') ∈ T} ≤
      (∑ s ∈ S, Aterm s) + min 1 (∑ s ∈ S, Bterm (exploreQueue G θ (ν - 1) ω) s) := fun ω ↦ by
    set q := exploreQueue G θ (ν - 1) ω
    have h1 : μ₁.real {ω' | (q, ω') ∈ T} ≤ 1 :=
      (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have h2 : μ₁.real {ω' | (q, ω') ∈ T} ≤ (∑ s ∈ S, Aterm s) + ∑ s ∈ S, Bterm q s := by
      rw [show {ω' | (q, ω') ∈ T} = ⋃ s ∈ S,
          {ω' | ∑ l ∈ Finset.range s, exploreIncrement G θStar l ω' ≤
            q + (Finset.range (s + 1)).sup' Finset.nonempty_range_add_one
              (fun i ↦ ∑ l ∈ Finset.Ico i s, exploreIncrement G θ l ω')} by ext ω'; simp [T],
        ← Finset.sum_add_distrib]
      exact (measureReal_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun s hs ↦
        postChange_overtake_prob_le G hKL hLLR hStar hθ
          (hobs θStar hStar) (hobs θ hθ) (hS s hs) q)
    have hA0 : 0 ≤ ∑ s ∈ S, Aterm s := Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    rcases le_total 1 (∑ s ∈ S, Bterm q s) with hge1 | hle1
    · rw [min_eq_left hge1]; linarith
    · rw [min_eq_right hle1]; exact h2
  refine (integral_mono hfib_int ((integrable_const _).add hB_int) hpt).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) hB_int, integral_const, probReal_univ, one_smul]

/-- Single-round bad-event probability bound integrated over the pre-change queue law
$\mathbb{P}^{(\infty)}$. -/
theorem measureReal_exploreBadEvent_le [Fintype A] [DecidableEq A] [MeasurableSingletonClass A]
    {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (G : EpsGreedyDetector Θ A X) {θ₀ θStar : Θ} {Dmax r : ℝ}
    (hKL : HasBoundedMarginalKL Pobs θ₀ G.Θ₁ Dmax) (hLLR : HasSubgaussianLLR Pobs θ₀ G.Θ₁ r)
    (hStar : θStar ∈ G.Θ₁)
    (hobs : ∀ θ ∈ G.Θ₁, ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x)
    (ν : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    (changeMeasure Pobs θ₀ G.toDetector ν θStar).real (exploreBadEvent G θStar (ν - 1 + s)) ≤
      ∑ θ ∈ G.Θ₁ with G.optAction θ ≠ G.optAction θStar,
        (Real.exp (- (G.ε ^ 2 * (s : ℝ) * (paramGap Pobs G.π θ₀ θStar θ) ^ 2) /
            (2 * (r + Dmax ^ 2))) +
          ∫ ω, (if exploreQueue G θ (ν - 1) ω <
              G.ε * (s : ℝ) * paramGap Pobs G.π θ₀ θStar θ then
            Real.exp (- (G.ε * (s : ℝ) * paramGap Pobs G.π θ₀ θStar θ -
              exploreQueue G θ (ν - 1) ω) ^ 2 / (2 * (s : ℝ) * (r + 2 * Dmax ^ 2)))
          else 1) ∂(noChangeMeasure Pobs θ₀ G.toDetector)) := by
  have hbi := measureReal_biUnion_exploreBadEvent_le G hKL hLLR hStar hobs ν (S := {s})
    (fun t ht ↦ by simp only [Finset.mem_singleton] at ht; omega)
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Finset.sum_singleton] at hbi
  refine hbi.trans_eq (Finset.sum_congr rfl fun θ _ ↦ ?_)
  congr 1; refine integral_congr_ae (ae_of_all _ fun ω ↦ min_eq_right ?_)
  split_ifs
  · have hr : 0 < r := (hasSubgaussianLLR_iff.mp hLLR).1
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
    exact Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  · exact le_rfl

/-- Pre-change integrability of the exploration CUSUM queue: for every `θ ∈ Θ₁` and every round
`n`, $\mathbb{E}^{(\infty)}[Q_{n+1}^{(1)}(\theta)] < \infty$. -/
theorem integrable_exploreQueue_noChangeMeasure [Fintype A] [MeasurableSingletonClass A]
    {Pobs : Θ → A → Measure X} [∀ θ a, IsProbabilityMeasure (Pobs θ a)]
    (G : EpsGreedyDetector Θ A X) {θ₀ θ : Θ} {Θ₁ : Finset Θ} {r : ℝ}
    (hLLR : HasSubgaussianLLR Pobs θ₀ Θ₁ r) (hθ : θ ∈ Θ₁)
    (hobs : ∀ x a, G.obsFun θ x a = llr (Pobs θ a) (Pobs θ₀ a) x) (n : ℕ) :
    Integrable (exploreQueue G θ n) (noChangeMeasure Pobs θ₀ G.toDetector) := by
  have h0_mem : θ₀ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert θ₀ _
  have hθ_mem : θ ∈ insert θ₀ (Θ₁ : Set Θ) := Set.mem_insert_of_mem _ hθ
  induction n with
  | zero => rw [funext (exploreQueue_zero G θ)]; exact integrable_zero _ _ _
  | succ k ih =>
      let g : Bool → A → X → ℝ := fun e a x ↦ if e then llr (Pobs θ a) (Pobs θ₀ a) x else 0
      have hg_meas : ∀ e a, Measurable (g e a) := fun e a ↦ by
        cases e <;> [exact measurable_const; exact measurable_llr _ _]
      have hg_int : ∀ e a, Integrable (g e a) (Pobs θ₀ a) := fun e a ↦ by
        cases e
        · exact integrable_zero _ _ _
        · exact integrable_llr_of_hasSubgaussianLLR hLLR h0_mem hθ_mem h0_mem a
      have hinc : Integrable (exploreIncrement G θ k) (noChangeMeasure Pobs θ₀ G.toDetector) := by
        rw [noChangeMeasure_def, show exploreIncrement G θ k = fun ω ↦
          g (exploreCoin k ω) (exploreAction k ω) (armObsAt k ω (exploreAction k ω)) by
            ext ω; rw [exploreIncrement_def]; cases exploreCoin k ω <;> simp [g, hobs]]
        exact (integrable_and_integral_stepPair Pobs G (fun _ ↦ θ₀) k g hg_meas hg_int).1
      rw [funext (exploreQueue_succ G θ k)]
      exact (ih.add hinc).sup (integrable_const 0)

end ExploreOvertaking

end

end Papers.arxiv_2107_10492
