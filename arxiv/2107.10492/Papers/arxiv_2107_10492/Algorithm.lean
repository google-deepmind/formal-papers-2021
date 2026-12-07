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
public import Mathlib.Probability.Distributions.Bernoulli
public import PaperLib.Statistics.Sequential.ChangePoint
public import Papers.arxiv_2107_10492.Trajectory

/-!
# Bandit Quickest Changepoint Detection: The $\epsilon$-GCD Algorithm and CUSUM Queues

This module formalizes deterministic list-ordered tie-breaking `argmaxList`, the exploration-MLE
$\epsilon$-Greedy Change Detector ($\epsilon$-GCD, Algorithm 1), its
exploration and exploitation CUSUM queue processes (`exploreQueue`, `exploitQueue`), and the
full-data MLE variant of Gopalan, Saligrama, and
Lakshminarayanan, *Bandit Quickest Changepoint Detection* (`arXiv:2107.10492v3`).

## Main declarations

- `Papers.arxiv_2107_10492.argmaxList`: deterministic measurable tie-breaking `argmax` over a
  nonempty parameter list.
- `Papers.arxiv_2107_10492.EpsGreedyDetector`, `mkEpsGreedyLLR`: specification and canonical
  log-likelihood-ratio constructor of $\epsilon$-GCD.
- `Papers.arxiv_2107_10492.EpsGreedyDetector.toDetector`, `exploreQueue`, `exploitQueue`:
  realization of $\epsilon$-GCD as a causal `BanditChangeDetector` together with its exploration
  and exploitation CUSUM statistics $Q_t^{(1)}(\theta)$ and $Q_t^{(2)}(\theta)$.
- `Papers.arxiv_2107_10492.EpsGreedyDetector.toFullDataDetector`, `fullDataExploitQueue`:
  full-data MLE variant of $\epsilon$-GCD from Appendix C.1.

## Source correspondence

- `bqcd_arxiv.tex:305-310`, `518-550`: $\epsilon$-GCD algorithm and
  Lindley/CUSUM queue recursions.
- `bqcd_arxiv.tex:618`: log-likelihood-ratio specialization $g_\theta(x, a) =
  \log \frac{f_\theta(x \mid a)}{f_{\theta_0}(x \mid a)}$.
- `bqcd_arxiv.tex:1274-1301`: full-data MLE $\epsilon$-GCD.
-/

namespace Papers.arxiv_2107_10492

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal

universe u v

public section

/-! ### Deterministic list-ordered `argmax` -/

section ArgmaxList

/-- Deterministic measurable tie-breaking `argmax` of `q : Θ → ℝ` along a nonempty list `order`. -/
noncomputable def argmaxList {Θ : Type*} : (order : List Θ) → order ≠ [] → (Θ → ℝ) → Θ
  | [], h, _ => absurd rfl h
  | [θ], _, _ => θ
  | θ :: θ' :: rest, _, q =>
      if q (argmaxList (θ' :: rest) (List.cons_ne_nil θ' rest) q) ≤ q θ then θ
      else argmaxList (θ' :: rest) (List.cons_ne_nil θ' rest) q

theorem argmaxList_mem {Θ : Type*} :
    ∀ (order : List Θ) (hne : order ≠ []) (q : Θ → ℝ), argmaxList order hne q ∈ order
  | [], hne, _ => absurd rfl hne
  | [_], _, _ => List.mem_singleton.mpr rfl
  | θ :: θ' :: rest, _, q => by
      dsimp only [argmaxList]
      split_ifs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem θ (argmaxList_mem (θ' :: rest) _ q)

theorem le_argmaxList {Θ : Type*} :
    ∀ (order : List Θ) (hne : order ≠ []) (q : Θ → ℝ) {θ : Θ},
      θ ∈ order → q θ ≤ q (argmaxList order hne q)
  | [], hne, _, _, _ => absurd rfl hne
  | [_], _, _, _, hmem => by
      dsimp only [argmaxList]
      rw [List.mem_singleton.mp hmem]
  | θ₀ :: θ₁ :: rest, _, q, θ, hmem => by
      dsimp only [argmaxList]
      have ih := fun {x} hx ↦ le_argmaxList (θ₁ :: rest) (List.cons_ne_nil θ₁ rest) q (θ := x) hx
      rcases List.mem_cons.mp hmem with rfl | htail
      · split_ifs with hle
        · exact le_rfl
        · exact le_of_lt (lt_of_not_ge hle)
      · split_ifs with hle
        · exact (ih htail).trans hle
        · exact ih htail

theorem map_argmaxList_eq_of_lt {Θ α : Type*} {order : List Θ} (hne : order ≠ [])
    {q : Θ → ℝ} {g : Θ → α} {θStar : Θ} (hStar : θStar ∈ order)
    (hlt : ∀ θ ∈ order, g θ ≠ g θStar → q θ < q θStar) :
    g (argmaxList order hne q) = g θStar := by
  by_contra hne_g
  have h1 : q (argmaxList order hne q) < q θStar :=
    hlt (argmaxList order hne q) (argmaxList_mem order hne q) hne_g
  exact absurd (le_argmaxList order hne q hStar) (not_le_of_gt h1)

/-- Singleton evaluation for `argmaxList`. -/
theorem argmaxList_singleton {Θ : Type*} (θ : Θ) {hne : [θ] ≠ []} (q : Θ → ℝ) :
    argmaxList [θ] hne q = θ := by
  rfl

/-- Cons-step evaluation for `argmaxList` on lists of length at least two. -/
theorem argmaxList_cons_cons {Θ : Type*} (θ θ' : Θ) (rest : List Θ)
    {hne : θ :: θ' :: rest ≠ []} (q : Θ → ℝ) :
    argmaxList (θ :: θ' :: rest) hne q =
      if q (argmaxList (θ' :: rest) (List.cons_ne_nil θ' rest) q) ≤ q θ then θ
      else argmaxList (θ' :: rest) (List.cons_ne_nil θ' rest) q := by
  rfl

/-- On a two-element list `[θ₁, θ₂]`, `argmaxList` selects `θ₁` whenever `q θ₂ ≤ q θ₁`. -/
theorem argmaxList_pair_of_le {Θ : Type*} (θ₁ θ₂ : Θ) {hne : [θ₁, θ₂] ≠ []} (q : Θ → ℝ)
    (hle : q θ₂ ≤ q θ₁) : argmaxList [θ₁, θ₂] hne q = θ₁ := by
  rw [argmaxList_cons_cons, argmaxList_singleton]
  simp [hle]

private theorem measurable_eval_argmaxList {Ω Θ : Type*} [MeasurableSpace Ω]
    {f : Ω → Θ → ℝ} :
    ∀ (order : List Θ) (hne : order ≠ []),
      (∀ θ ∈ order, Measurable (fun ω ↦ f ω θ)) →
      Measurable (fun ω ↦ f ω (argmaxList order hne (f ω)))
  | [], hne, _ => absurd rfl hne
  | [θ₀], _, hf => by
      dsimp only [argmaxList]
      exact hf θ₀ (List.mem_singleton.mpr rfl)
  | θ₀ :: θ₁ :: rest, _, hf => by
      have ih := measurable_eval_argmaxList (θ₁ :: rest) (List.cons_ne_nil θ₁ rest)
        (fun θ hθ ↦ hf θ (List.mem_cons_of_mem θ₀ hθ))
      have h0 := hf θ₀ List.mem_cons_self
      have heq : (fun ω ↦ f ω (argmaxList (θ₀ :: θ₁ :: rest)
          (List.cons_ne_nil θ₀ (θ₁ :: rest)) (f ω))) =
          fun ω ↦ if f ω (argmaxList (θ₁ :: rest) (List.cons_ne_nil θ₁ rest) (f ω)) ≤ f ω θ₀
            then f ω θ₀
            else f ω (argmaxList (θ₁ :: rest) (List.cons_ne_nil θ₁ rest) (f ω)) := by
        ext ω
        dsimp only [argmaxList]
        split_ifs <;> rfl
      rw [heq]
      exact Measurable.ite (measurableSet_le ih h0) h0 ih

theorem measurable_comp_argmaxList {Ω Θ α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    (g : Θ → α) {f : Ω → Θ → ℝ} :
    ∀ (order : List Θ) (hne : order ≠ []),
      (∀ θ ∈ order, Measurable (fun ω ↦ f ω θ)) →
      Measurable (fun ω ↦ g (argmaxList order hne (f ω)))
  | [], hne, _ => absurd rfl hne
  | [θ₀], _, _ => by
      dsimp only [argmaxList]
      exact measurable_const
  | θ₀ :: θ₁ :: rest, _, hf => by
      have ih_val := measurable_eval_argmaxList (θ₁ :: rest) (List.cons_ne_nil θ₁ rest)
        (fun θ hθ ↦ hf θ (List.mem_cons_of_mem θ₀ hθ))
      have ih_g := measurable_comp_argmaxList g (θ₁ :: rest) (List.cons_ne_nil θ₁ rest)
        (fun θ hθ ↦ hf θ (List.mem_cons_of_mem θ₀ hθ))
      have h0 := hf θ₀ List.mem_cons_self
      have heq : (fun ω ↦ g (argmaxList (θ₀ :: θ₁ :: rest)
          (List.cons_ne_nil θ₀ (θ₁ :: rest)) (f ω))) =
          fun ω ↦ if f ω (argmaxList (θ₁ :: rest) (List.cons_ne_nil θ₁ rest) (f ω)) ≤ f ω θ₀
            then g θ₀
            else g (argmaxList (θ₁ :: rest) (List.cons_ne_nil θ₁ rest) (f ω)) := by
        ext ω
        dsimp only [argmaxList]
        split_ifs <;> rfl
      rw [heq]
      exact Measurable.ite (measurableSet_le ih_val h0) measurable_const ih_g

end ArgmaxList

/-! ### Exploration coin and exploratory action projections -/

section CoinAction

variable {A X : Type u}

/-- Exploration coin indicator $E_{n+1} \in \mathrm{Bool}$ at round `n + 1` in $\epsilon$-GCD. -/
def exploreCoin (n : ℕ) (ω : TrajSpace (Bool × A) A X) : Bool :=
  (randAt n ω).1

theorem exploreCoin_def (n : ℕ) (ω : TrajSpace (Bool × A) A X) :
    exploreCoin n ω = (randAt n ω).1 := by
  rw [exploreCoin]

/-- Exploratory action draw $A_{n+1}^{\mathrm{exp}} \in A$ at round `n + 1` in $\epsilon$-GCD. -/
def exploreAction (n : ℕ) (ω : TrajSpace (Bool × A) A X) : A :=
  (randAt n ω).2

theorem exploreAction_def (n : ℕ) (ω : TrajSpace (Bool × A) A X) :
    exploreAction n ω = (randAt n ω).2 := by
  rw [exploreAction]

end CoinAction

/-! ### The $\epsilon$-GCD algorithm and full-data MLE variant -/

/-- Specification of the $\epsilon$-Greedy Change Detector ($\epsilon$-GCD) over per-round
internal randomness `(E_t, A_t^{\mathrm{exp}}) ∈ Bool × A`. -/
structure EpsGreedyDetector (Θ : Type v) (A X : Type u) [MeasurableSpace A]
    [MeasurableSpace X] where
  /-- Forced exploration probability $\epsilon \in [0, 1]$. -/
  ε : ℝ
  /-- Nonnegativity of $\epsilon$. -/
  hε0 : 0 ≤ ε
  /-- Upper bound $\epsilon \leq 1$. -/
  hε1 : ε ≤ 1
  /-- Known pre-change parameter $\theta_0$. -/
  θ₀ : Θ
  /-- Finite set of candidate post-change parameters $\Theta^{(1)}$. -/
  Θ₁ : Finset Θ
  /-- Nonemptiness of $\Theta^{(1)}$. -/
  hΘ₁ : Θ₁.Nonempty
  /-- Tie-breaking list of $\Theta^{(1)}$ for
  $\arg\max_{\theta \in \Theta^{(1)}} Q_t^{(1)}(\theta)$. -/
  order : List Θ
  /-- Nonemptiness of `order`. -/
  order_ne_nil : order ≠ []
  /-- Agreement between `order` and `Θ₁`. -/
  mem_order_iff : ∀ θ, θ ∈ order ↔ θ ∈ Θ₁
  /-- Exponential stopping threshold $\beta \geq 1$. -/
  β : ℝ
  /-- Threshold bound $\beta \geq 1$. -/
  hβ : 1 ≤ β
  /-- Exploration distribution $\pi$ over sensing actions $\mathcal{A}$. -/
  π : PMF A
  /-- Oracle greedy action map $\theta \mapsto a^*(\theta)$. -/
  optAction : Θ → A
  /-- Observation processing function $g_\theta(x, a)$. -/
  obsFun : Θ → X → A → ℝ
  /-- Measurability of $x \mapsto g_\theta(x, a)$ for each $\theta \in \Theta^{(1)}$ and
  $a \in A$. -/
  measurable_obsFun : ∀ θ ∈ Θ₁, ∀ a : A, Measurable (fun x ↦ obsFun θ x a)

section EpsGreedyAPI

variable {Θ : Type v} {A X : Type u} [MeasurableSpace A] [MeasurableSpace X]

/-- Bernoulli measure $\mathrm{Ber}(\epsilon)$ on `Bool` governing the exploration coin $E_t$. -/
noncomputable def EpsGreedyDetector.coinLaw (G : EpsGreedyDetector Θ A X) : Measure Bool :=
  bernoulliMeasure true false ⟨G.ε, G.hε0, G.hε1⟩

theorem EpsGreedyDetector.coinLaw_def (G : EpsGreedyDetector Θ A X) :
    G.coinLaw = bernoulliMeasure true false ⟨G.ε, G.hε0, G.hε1⟩ := by
  rw [EpsGreedyDetector.coinLaw]

instance instIsProbabilityMeasureCoinLaw (G : EpsGreedyDetector Θ A X) :
    IsProbabilityMeasure G.coinLaw := by
  rw [EpsGreedyDetector.coinLaw_def]
  infer_instance

/-- Canonical log-likelihood-ratio $\epsilon$-GCD constructor setting
$g_\theta(x, a) = \mathrm{llr}(P_\theta(\cdot \mid a), P_{\theta_0}(\cdot \mid a))(x)$ and
choosing $a^*(\theta) \in \arg\max_{a \in A} D(\theta(a) \| \theta_0(a))$. -/
noncomputable def mkEpsGreedyLLR [Fintype A] [Nonempty A]
    (Pobs : Θ → A → Measure X) (θ₀ : Θ) (Θ₁ : Finset Θ) (hΘ₁ : Θ₁.Nonempty)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : 1 ≤ β) (π : PMF A) :
    EpsGreedyDetector Θ A X :=
  let L : List Θ := Θ₁.toList
  have hL : L ≠ [] := by
    rcases hΘ₁ with ⟨θ, hθ⟩
    intro hnil
    have hm : θ ∈ L := Finset.mem_toList.mpr hθ
    rw [hnil] at hm
    exact List.not_mem_nil hm
  { ε := ε
    hε0 := hε0
    hε1 := hε1
    θ₀ := θ₀
    Θ₁ := Θ₁
    hΘ₁ := hΘ₁
    order := L
    order_ne_nil := hL
    mem_order_iff := fun _ ↦ Finset.mem_toList
    β := β
    hβ := hβ
    π := π
    optAction := fun θ ↦ (exists_eq_maxMarginalKL Pobs θ θ₀).choose
    obsFun := fun θ x a ↦ llr (Pobs θ a) (Pobs θ₀ a) x
    measurable_obsFun := fun θ _ a ↦ measurable_llr (Pobs θ a) (Pobs θ₀ a) }

theorem mkEpsGreedyLLR_isMostInformativeAction [Fintype A] [Nonempty A]
    (Pobs : Θ → A → Measure X) (θ₀ : Θ) (Θ₁ : Finset Θ) (hΘ₁ : Θ₁.Nonempty)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : 1 ≤ β) (π : PMF A) (θ : Θ) :
    IsMostInformativeAction Pobs θ₀ θ
      ((mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0 hε1 β hβ π).optAction θ) := by
  rw [isMostInformativeAction_iff]
  intro b
  dsimp [mkEpsGreedyLLR]
  rw [(exists_eq_maxMarginalKL Pobs θ θ₀).choose_spec]
  exact le_maxMarginalKL Pobs θ θ₀ b

@[simp]
theorem mkEpsGreedyLLR_obsFun [Fintype A] [Nonempty A]
    (Pobs : Θ → A → Measure X) (θ₀ : Θ) (Θ₁ : Finset Θ) (hΘ₁ : Θ₁.Nonempty)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : 1 ≤ β) (π : PMF A)
    (θ : Θ) (x : X) (a : A) :
    (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0 hε1 β hβ π).obsFun θ x a =
      llr (Pobs θ a) (Pobs θ₀ a) x := by
  rfl

theorem mkEpsGreedyLLR_ε [Fintype A] [Nonempty A]
    (Pobs : Θ → A → Measure X) (θ₀ : Θ) (Θ₁ : Finset Θ) (hΘ₁ : Θ₁.Nonempty)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : 1 ≤ β) (π : PMF A) :
    (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0 hε1 β hβ π).ε = ε := by
  rfl

theorem mkEpsGreedyLLR_θ₀ [Fintype A] [Nonempty A]
    (Pobs : Θ → A → Measure X) (θ₀ : Θ) (Θ₁ : Finset Θ) (hΘ₁ : Θ₁.Nonempty)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : 1 ≤ β) (π : PMF A) :
    (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0 hε1 β hβ π).θ₀ = θ₀ := by
  rfl

theorem mkEpsGreedyLLR_Θ₁ [Fintype A] [Nonempty A]
    (Pobs : Θ → A → Measure X) (θ₀ : Θ) (Θ₁ : Finset Θ) (hΘ₁ : Θ₁.Nonempty)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : 1 ≤ β) (π : PMF A) :
    (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0 hε1 β hβ π).Θ₁ = Θ₁ := by
  rfl

theorem mkEpsGreedyLLR_β [Fintype A] [Nonempty A]
    (Pobs : Θ → A → Measure X) (θ₀ : Θ) (Θ₁ : Finset Θ) (hΘ₁ : Θ₁.Nonempty)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : 1 ≤ β) (π : PMF A) :
    (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0 hε1 β hβ π).β = β := by
  rfl

theorem mkEpsGreedyLLR_π [Fintype A] [Nonempty A]
    (Pobs : Θ → A → Measure X) (θ₀ : Θ) (Θ₁ : Finset Θ) (hΘ₁ : Θ₁.Nonempty)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : 1 ≤ β) (π : PMF A) :
    (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0 hε1 β hβ π).π = π := by
  rfl

theorem mkEpsGreedyLLR_optAction [Fintype A] [Nonempty A]
    (Pobs : Θ → A → Measure X) (θ₀ : Θ) (Θ₁ : Finset Θ) (hΘ₁ : Θ₁.Nonempty)
    (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (β : ℝ) (hβ : 1 ≤ β) (π : PMF A) (θ : Θ) :
    (mkEpsGreedyLLR Pobs θ₀ Θ₁ hΘ₁ ε hε0 hε1 β hβ π).optAction θ =
      (exists_eq_maxMarginalKL Pobs θ θ₀).choose := by
  rfl

/-- Recursive computation of the exploration and exploitation CUSUM queues `(Q^{(1)}, Q^{(2)})`
from a prefix `Fin n → (Bool × A) × X` of round outcomes. -/
noncomputable def epsGreedyQueuesFromPast (G : EpsGreedyDetector Θ A X) :
    (n : ℕ) → (Fin n → (Bool × A) × X) → (Θ → ℝ) × (Θ → ℝ)
  | 0, _ => (fun _ ↦ 0, fun _ ↦ 0)
  | n + 1, past =>
      let prev := epsGreedyQueuesFromPast G n (Fin.init past)
      let step := past (Fin.last n)
      let e := step.1.1
      let aExp := step.1.2
      let x := step.2
      let aPlayed := if e then aExp else G.optAction (argmaxList G.order G.order_ne_nil prev.1)
      (fun θ ↦ max (prev.1 θ + if e then G.obsFun θ x aPlayed else 0) 0,
       fun θ ↦ max (prev.2 θ + if e then 0 else G.obsFun θ x aPlayed) 0)

private theorem measurable_obsFun_action [Countable A] [MeasurableSingletonClass A]
    {Ω : Type*} [MeasurableSpace Ω] (G : EpsGreedyDetector Θ A X) {θ : Θ} (hθ : θ ∈ G.Θ₁)
    {fx : Ω → X} {fa : Ω → A} (hfx : Measurable fx) (hfa : Measurable fa) :
    Measurable (fun ω ↦ G.obsFun θ (fx ω) (fa ω)) := by
  have hf : Measurable (fun ω : Ω ↦ fun a : A ↦ G.obsFun θ (fx ω) a) :=
    measurable_pi_iff.mpr fun a ↦ (G.measurable_obsFun θ hθ a).comp hfx
  exact measurable_eval_action hf hfa

private theorem measurable_epsGreedyQueuesFromPast [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (n : ℕ) :
    (∀ θ ∈ G.Θ₁, Measurable (fun past : Fin n → (Bool × A) × X ↦
      (epsGreedyQueuesFromPast G n past).1 θ)) ∧
    (∀ θ ∈ G.Θ₁, Measurable (fun past : Fin n → (Bool × A) × X ↦
      (epsGreedyQueuesFromPast G n past).2 θ)) := by
  induction n with
  | zero =>
      exact ⟨fun _ _ ↦ measurable_const, fun _ _ ↦ measurable_const⟩
  | succ n ih =>
      have h_init : Measurable (Fin.init : (Fin (n + 1) → (Bool × A) × X) → _) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castSucc i)
      have h_last : Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦ past (Fin.last n)) :=
        measurable_pi_apply (Fin.last n)
      have h_e : Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦
          (past (Fin.last n)).1.1) := measurable_fst.comp (measurable_fst.comp h_last)
      have h_aexp : Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦
          (past (Fin.last n)).1.2) := measurable_snd.comp (measurable_fst.comp h_last)
      have h_x : Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦
          (past (Fin.last n)).2) := measurable_snd.comp h_last
      have h_q1 : ∀ θ ∈ G.order, Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦
          (epsGreedyQueuesFromPast G n (Fin.init past)).1 θ) :=
        fun θ hθ ↦ (ih.1 θ ((G.mem_order_iff θ).mp hθ)).comp h_init
      have h_greedy : Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦
          G.optAction (argmaxList G.order G.order_ne_nil
            (epsGreedyQueuesFromPast G n (Fin.init past)).1)) :=
        measurable_comp_argmaxList G.optAction G.order G.order_ne_nil h_q1
      have h_act : Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦
          if (past (Fin.last n)).1.1 then (past (Fin.last n)).1.2
          else G.optAction (argmaxList G.order G.order_ne_nil
            (epsGreedyQueuesFromPast G n (Fin.init past)).1)) :=
        Measurable.ite (h_e (measurableSet_singleton true)) h_aexp h_greedy
      constructor
      · intro θ hθ
        have h_obs := measurable_obsFun_action G hθ h_x h_act
        have h_inc : Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦
            if (past (Fin.last n)).1.1 then
              G.obsFun θ (past (Fin.last n)).2
                (if (past (Fin.last n)).1.1 then (past (Fin.last n)).1.2
                else G.optAction (argmaxList G.order G.order_ne_nil
                  (epsGreedyQueuesFromPast G n (Fin.init past)).1))
            else 0) :=
          Measurable.ite (h_e (measurableSet_singleton true)) h_obs measurable_const
        dsimp only [epsGreedyQueuesFromPast]
        exact (((ih.1 θ hθ).comp h_init).add h_inc).max measurable_const
      · intro θ hθ
        have h_obs := measurable_obsFun_action G hθ h_x h_act
        have h_inc : Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦
            if (past (Fin.last n)).1.1 then (0 : ℝ)
            else G.obsFun θ (past (Fin.last n)).2
              (if (past (Fin.last n)).1.1 then (past (Fin.last n)).1.2
              else G.optAction (argmaxList G.order G.order_ne_nil
                (epsGreedyQueuesFromPast G n (Fin.init past)).1))) :=
          Measurable.ite (h_e (measurableSet_singleton true)) measurable_const h_obs
        dsimp only [epsGreedyQueuesFromPast]
        exact (((ih.2 θ hθ).comp h_init).add h_inc).max measurable_const

private theorem measurable_finset_sup' {Ω ι : Type*} [MeasurableSpace Ω] {s : Finset ι}
    (hs : s.Nonempty) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun ω ↦ s.sup' hs (fun i ↦ f i ω)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
      simpa using hf a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
      have ha := hf a (Finset.mem_cons_self a t)
      have ht := ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
      have heq : (fun ω ↦ (Finset.cons a t hat).sup' (Finset.cons_nonempty hat) (fun i ↦ f i ω)) =
          fun ω ↦ f a ω ⊔ t.sup' hne (fun i ↦ f i ω) := by
        ext ω; exact Finset.sup'_cons hne _
      rw [heq]
      exact ha.sup ht

private theorem measurable_decide_le {Ω : Type*} [MeasurableSpace Ω] {f g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) :
    Measurable (fun ω ↦ decide (f ω ≤ g ω)) := by
  have heq : (fun ω ↦ decide (f ω ≤ g ω)) = fun ω ↦ if f ω ≤ g ω then true else false := by
    ext ω; by_cases h : f ω ≤ g ω <;> simp [h]
  rw [heq]
  exact Measurable.ite (measurableSet_le hf hg) measurable_const measurable_const

/-- Realization of `EpsGreedyDetector` as a causal `BanditChangeDetector (Bool × A) A X`. -/
noncomputable def EpsGreedyDetector.toDetector [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) : BanditChangeDetector (Bool × A) A X where
  randLaw := G.coinLaw.prod G.π.toMeasure
  stopRule n h :=
    decide (Real.log G.β ≤ G.Θ₁.sup' G.hΘ₁ (epsGreedyQueuesFromPast G n h.1).2)
  measurable_stopRule n := by
    have hsup : Measurable (fun h : StepHist (Bool × A) X n ↦
        G.Θ₁.sup' G.hΘ₁ (epsGreedyQueuesFromPast G n h.1).2) :=
      measurable_finset_sup' G.hΘ₁ fun θ hθ ↦
        ((measurable_epsGreedyQueuesFromPast G n).2 θ hθ).comp measurable_fst
    exact measurable_decide_le measurable_const hsup
  actionRule n h :=
    if h.2.1 then h.2.2
    else G.optAction (argmaxList G.order G.order_ne_nil (epsGreedyQueuesFromPast G n h.1).1)
  measurable_actionRule n := by
    have h_e : Measurable (fun h : StepHist (Bool × A) X n ↦ h.2.1) :=
      measurable_fst.comp measurable_snd
    have h_aexp : Measurable (fun h : StepHist (Bool × A) X n ↦ h.2.2) :=
      measurable_snd.comp measurable_snd
    have h_greedy : Measurable (fun h : StepHist (Bool × A) X n ↦
        G.optAction (argmaxList G.order G.order_ne_nil (epsGreedyQueuesFromPast G n h.1).1)) :=
      measurable_comp_argmaxList G.optAction G.order G.order_ne_nil fun θ hθ ↦
        ((measurable_epsGreedyQueuesFromPast G n).1 θ ((G.mem_order_iff θ).mp hθ)).comp
          measurable_fst
    exact Measurable.ite (h_e (measurableSet_singleton true)) h_aexp h_greedy

@[simp]
theorem EpsGreedyDetector.toDetector_randLaw [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) :
    G.toDetector.randLaw = G.coinLaw.prod G.π.toMeasure := by
  rfl

@[simp]
theorem EpsGreedyDetector.toDetector_stopRule [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (n : ℕ) (h : StepHist (Bool × A) X n) :
    G.toDetector.stopRule n h =
      decide (Real.log G.β ≤ G.Θ₁.sup' G.hΘ₁ (epsGreedyQueuesFromPast G n h.1).2) := by
  rfl

@[simp]
theorem EpsGreedyDetector.toDetector_actionRule [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (n : ℕ) (h : StepHist (Bool × A) X n) :
    G.toDetector.actionRule n h =
      if h.2.1 then h.2.2
      else G.optAction (argmaxList G.order G.order_ne_nil (epsGreedyQueuesFromPast G n h.1).1) := by
  rfl

/-- Per-round exploration increment $U_{n+1}(\theta) = E_{n+1} g_\theta(X_{n+1}, A_{n+1})$
(`bqcd_arxiv.tex:1069`), which depends solely on the round-`(n + 1)` primitive coordinates. -/
def exploreIncrement (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ)
    (ω : TrajSpace (Bool × A) A X) : ℝ :=
  if exploreCoin n ω then G.obsFun θ (armObsAt n ω (exploreAction n ω)) (exploreAction n ω) else 0

theorem exploreIncrement_def (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ)
    (ω : TrajSpace (Bool × A) A X) :
    exploreIncrement G θ n ω =
      if exploreCoin n ω then G.obsFun θ (armObsAt n ω (exploreAction n ω)) (exploreAction n ω)
      else 0 := by
  rw [exploreIncrement]

/-- Per-round exploitation increment $(1 - E_{n+1}) g_\theta(X_{n+1}, A_{n+1})$
(`bqcd_arxiv.tex:1160`). -/
noncomputable def exploitIncrement [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ) (ω : TrajSpace (Bool × A) A X) : ℝ :=
  if exploreCoin n ω then 0
  else G.obsFun θ (obsAt G.toDetector n ω) (actionAt G.toDetector n ω)

theorem exploitIncrement_def [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ) (ω : TrajSpace (Bool × A) A X) :
    exploitIncrement G θ n ω =
      if exploreCoin n ω then 0
      else G.obsFun θ (obsAt G.toDetector n ω) (actionAt G.toDetector n ω) := by
  rw [exploitIncrement]

/-- Exploration CUSUM queue $Q_{n+1}^{(1)}(\theta)$ at the start of round `n + 1`, defined via
`ProbabilityTheory.cusumProcess` (`bqcd_arxiv.tex:309`, `538`, `1069`). -/
noncomputable def exploreQueue (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ)
    (ω : TrajSpace (Bool × A) A X) : ℝ :=
  cusumProcess (exploreIncrement G θ) n ω

theorem exploreQueue_def (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ)
    (ω : TrajSpace (Bool × A) A X) :
    exploreQueue G θ n ω = cusumProcess (exploreIncrement G θ) n ω := by
  rw [exploreQueue]

@[simp]
theorem exploreQueue_zero (G : EpsGreedyDetector Θ A X) (θ : Θ)
    (ω : TrajSpace (Bool × A) A X) :
    exploreQueue G θ 0 ω = 0 := by
  rw [exploreQueue, cusumProcess_zero]

theorem exploreQueue_succ (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ)
    (ω : TrajSpace (Bool × A) A X) :
    exploreQueue G θ (n + 1) ω = max (exploreQueue G θ n ω + exploreIncrement G θ n ω) 0 := by
  rw [exploreQueue, exploreQueue, cusumProcess_succ]

theorem exploreQueue_nonneg (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ)
    (ω : TrajSpace (Bool × A) A X) :
    0 ≤ exploreQueue G θ n ω := by
  rw [exploreQueue]
  exact cusumProcess_nonneg _ n ω

theorem exploreQueue_eq_sup'_sum_Ico (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ)
    (ω : TrajSpace (Bool × A) A X) :
    exploreQueue G θ n ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ ∑ j ∈ Finset.Ico k n, exploreIncrement G θ j ω) := by
  rw [exploreQueue, cusumProcess_eq_sup'_sum_Ico]

/-- Exploitation CUSUM queue $Q_{n+1}^{(2)}(\theta)$ at the start of round `n + 1`, defined via
`ProbabilityTheory.cusumProcess` (`bqcd_arxiv.tex:543`, `1160-1162`). -/
noncomputable def exploitQueue [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ) (ω : TrajSpace (Bool × A) A X) : ℝ :=
  cusumProcess (exploitIncrement G θ) n ω

theorem exploitQueue_def [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ) (ω : TrajSpace (Bool × A) A X) :
    exploitQueue G θ n ω = cusumProcess (exploitIncrement G θ) n ω := by
  rw [exploitQueue]

@[simp]
theorem exploitQueue_zero [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (θ : Θ) (ω : TrajSpace (Bool × A) A X) :
    exploitQueue G θ 0 ω = 0 := by
  rw [exploitQueue, cusumProcess_zero]

theorem exploitQueue_succ [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ) (ω : TrajSpace (Bool × A) A X) :
    exploitQueue G θ (n + 1) ω = max (exploitQueue G θ n ω + exploitIncrement G θ n ω) 0 := by
  rw [exploitQueue, exploitQueue, cusumProcess_succ]

theorem exploitQueue_nonneg [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ) (ω : TrajSpace (Bool × A) A X) :
    0 ≤ exploitQueue G θ n ω := by
  rw [exploitQueue]
  exact cusumProcess_nonneg _ n ω

theorem exploitQueue_eq_sup'_sum_Ico [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ) (ω : TrajSpace (Bool × A) A X) :
    exploitQueue G θ n ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ ∑ j ∈ Finset.Ico k n, exploitIncrement G θ j ω) := by
  rw [exploitQueue, cusumProcess_eq_sup'_sum_Ico]

theorem epsGreedyQueuesFromPast_pastPairs [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (n : ℕ) (ω : TrajSpace (Bool × A) A X) :
    epsGreedyQueuesFromPast G n (pastPairs G.toDetector n ω) =
      (fun θ ↦ exploreQueue G θ n ω, fun θ ↦ exploitQueue G θ n ω) := by
  induction n with
  | zero =>
      ext θ <;> simp [epsGreedyQueuesFromPast]
  | succ n ih =>
      have hinit : Fin.init (pastPairs G.toDetector (n + 1) ω) = pastPairs G.toDetector n ω := by
        ext i <;> simp [Fin.init]
      have hlast : pastPairs G.toDetector (n + 1) ω (Fin.last n) =
          (randAt n ω, obsAt G.toDetector n ω) := pastPairs_last G.toDetector n ω
      have hact : actionAt G.toDetector n ω =
          if exploreCoin n ω then exploreAction n ω
          else G.optAction (argmaxList G.order G.order_ne_nil (fun θ ↦ exploreQueue G θ n ω)) := by
        rw [actionAt_def, stepHist_def, EpsGreedyDetector.toDetector_actionRule,
          exploreCoin_def, exploreAction_def, ih]
      ext θ
      · simp only [epsGreedyQueuesFromPast, hinit, hlast, ih, exploreQueue_succ, exploreIncrement,
          exploreCoin_def, exploreAction_def]
        congr 1
        by_cases he : (randAt n ω).1 = true
        · rw [obsAt_def, hact, exploreCoin_def, exploreAction_def]
          simp [he]
        · simp [he]
      · simp only [epsGreedyQueuesFromPast, hinit, hlast, ih, exploitQueue_succ, exploitIncrement]
        rw [hact, exploreCoin_def, exploreAction_def]

theorem stopDecision_epsGreedy_iff [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (n : ℕ) (ω : TrajSpace (Bool × A) A X) :
    stopDecision G.toDetector n ω = true ↔
      Real.log G.β ≤ G.Θ₁.sup' G.hΘ₁ (fun θ ↦ exploitQueue G θ n ω) := by
  rw [stopDecision_def, stepHist_def, EpsGreedyDetector.toDetector_stopRule,
    epsGreedyQueuesFromPast_pastPairs]
  simp

theorem actionAt_epsGreedy [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (n : ℕ) (ω : TrajSpace (Bool × A) A X) :
    actionAt G.toDetector n ω =
      if exploreCoin n ω then exploreAction n ω
      else G.optAction (argmaxList G.order G.order_ne_nil (fun θ ↦ exploreQueue G θ n ω)) := by
  rw [actionAt_def, stepHist_def, EpsGreedyDetector.toDetector_actionRule,
    exploreCoin_def, exploreAction_def, epsGreedyQueuesFromPast_pastPairs]

/-- Recursive computation of `(Q^{\mathrm{all}}, Q^{(2)})` for the full-data MLE variant of
$\epsilon$-GCD. -/
noncomputable def fullDataQueuesFromPast (G : EpsGreedyDetector Θ A X) :
    (n : ℕ) → (Fin n → (Bool × A) × X) → (Θ → ℝ) × (Θ → ℝ)
  | 0, _ => (fun _ ↦ 0, fun _ ↦ 0)
  | n + 1, past =>
      let prev := fullDataQueuesFromPast G n (Fin.init past)
      let step := past (Fin.last n)
      let e := step.1.1
      let aExp := step.1.2
      let x := step.2
      let aPlayed := if e then aExp else G.optAction (argmaxList G.order G.order_ne_nil prev.1)
      (fun θ ↦ max (prev.1 θ + G.obsFun θ x aPlayed) 0,
       fun θ ↦ max (prev.2 θ + if e then 0 else G.obsFun θ x aPlayed) 0)

private theorem measurable_fullDataQueuesFromPast [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (n : ℕ) :
    (∀ θ ∈ G.Θ₁, Measurable (fun past : Fin n → (Bool × A) × X ↦
      (fullDataQueuesFromPast G n past).1 θ)) ∧
    (∀ θ ∈ G.Θ₁, Measurable (fun past : Fin n → (Bool × A) × X ↦
      (fullDataQueuesFromPast G n past).2 θ)) := by
  induction n with
  | zero =>
      exact ⟨fun _ _ ↦ measurable_const, fun _ _ ↦ measurable_const⟩
  | succ n ih =>
      have h_init : Measurable (Fin.init : (Fin (n + 1) → (Bool × A) × X) → _) :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (Fin.castSucc i)
      have h_last : Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦ past (Fin.last n)) :=
        measurable_pi_apply (Fin.last n)
      have h_e : Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦
          (past (Fin.last n)).1.1) := measurable_fst.comp (measurable_fst.comp h_last)
      have h_aexp : Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦
          (past (Fin.last n)).1.2) := measurable_snd.comp (measurable_fst.comp h_last)
      have h_x : Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦
          (past (Fin.last n)).2) := measurable_snd.comp h_last
      have h_q1 : ∀ θ ∈ G.order, Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦
          (fullDataQueuesFromPast G n (Fin.init past)).1 θ) :=
        fun θ hθ ↦ (ih.1 θ ((G.mem_order_iff θ).mp hθ)).comp h_init
      have h_greedy : Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦
          G.optAction (argmaxList G.order G.order_ne_nil
            (fullDataQueuesFromPast G n (Fin.init past)).1)) :=
        measurable_comp_argmaxList G.optAction G.order G.order_ne_nil h_q1
      have h_act : Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦
          if (past (Fin.last n)).1.1 then (past (Fin.last n)).1.2
          else G.optAction (argmaxList G.order G.order_ne_nil
            (fullDataQueuesFromPast G n (Fin.init past)).1)) :=
        Measurable.ite (h_e (measurableSet_singleton true)) h_aexp h_greedy
      constructor
      · intro θ hθ
        have h_obs := measurable_obsFun_action G hθ h_x h_act
        dsimp only [fullDataQueuesFromPast]
        exact (((ih.1 θ hθ).comp h_init).add h_obs).max measurable_const
      · intro θ hθ
        have h_obs := measurable_obsFun_action G hθ h_x h_act
        have h_inc : Measurable (fun past : Fin (n + 1) → (Bool × A) × X ↦
            if (past (Fin.last n)).1.1 then (0 : ℝ)
            else G.obsFun θ (past (Fin.last n)).2
              (if (past (Fin.last n)).1.1 then (past (Fin.last n)).1.2
              else G.optAction (argmaxList G.order G.order_ne_nil
                (fullDataQueuesFromPast G n (Fin.init past)).1))) :=
          Measurable.ite (h_e (measurableSet_singleton true)) measurable_const h_obs
        dsimp only [fullDataQueuesFromPast]
        exact (((ih.2 θ hθ).comp h_init).add h_inc).max measurable_const

/-- Full-data MLE variant of $\epsilon$-GCD, where the parameter estimate uses observations from
all rounds while the stopping rule continues to threshold the exploitation CUSUM queue
$Q^{(2)}$. -/
noncomputable def EpsGreedyDetector.toFullDataDetector [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) : BanditChangeDetector (Bool × A) A X where
  randLaw := G.coinLaw.prod G.π.toMeasure
  stopRule n h :=
    decide (Real.log G.β ≤ G.Θ₁.sup' G.hΘ₁ (fullDataQueuesFromPast G n h.1).2)
  measurable_stopRule n := by
    have hsup : Measurable (fun h : StepHist (Bool × A) X n ↦
        G.Θ₁.sup' G.hΘ₁ (fullDataQueuesFromPast G n h.1).2) :=
      measurable_finset_sup' G.hΘ₁ fun θ hθ ↦
        ((measurable_fullDataQueuesFromPast G n).2 θ hθ).comp measurable_fst
    exact measurable_decide_le measurable_const hsup
  actionRule n h :=
    if h.2.1 then h.2.2
    else G.optAction (argmaxList G.order G.order_ne_nil (fullDataQueuesFromPast G n h.1).1)
  measurable_actionRule n := by
    have h_e : Measurable (fun h : StepHist (Bool × A) X n ↦ h.2.1) :=
      measurable_fst.comp measurable_snd
    have h_aexp : Measurable (fun h : StepHist (Bool × A) X n ↦ h.2.2) :=
      measurable_snd.comp measurable_snd
    have h_greedy : Measurable (fun h : StepHist (Bool × A) X n ↦
        G.optAction (argmaxList G.order G.order_ne_nil (fullDataQueuesFromPast G n h.1).1)) :=
      measurable_comp_argmaxList G.optAction G.order G.order_ne_nil fun θ hθ ↦
        ((measurable_fullDataQueuesFromPast G n).1 θ ((G.mem_order_iff θ).mp hθ)).comp
          measurable_fst
    exact Measurable.ite (h_e (measurableSet_singleton true)) h_aexp h_greedy

@[simp]
theorem EpsGreedyDetector.toFullDataDetector_randLaw [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) :
    G.toFullDataDetector.randLaw = G.coinLaw.prod G.π.toMeasure := by
  rfl

@[simp]
theorem EpsGreedyDetector.toFullDataDetector_stopRule [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (n : ℕ) (h : StepHist (Bool × A) X n) :
    G.toFullDataDetector.stopRule n h =
      decide (Real.log G.β ≤ G.Θ₁.sup' G.hΘ₁ (fullDataQueuesFromPast G n h.1).2) := by
  rfl

@[simp]
theorem EpsGreedyDetector.toFullDataDetector_actionRule [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (n : ℕ) (h : StepHist (Bool × A) X n) :
    G.toFullDataDetector.actionRule n h =
      if h.2.1 then h.2.2
      else G.optAction (argmaxList G.order G.order_ne_nil (fullDataQueuesFromPast G n h.1).1) := by
  rfl

/-- Exploitation increment process for `G.toFullDataDetector`. -/
noncomputable def fullDataExploitIncrement [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ) (ω : TrajSpace (Bool × A) A X) : ℝ :=
  if exploreCoin n ω then 0
  else G.obsFun θ (obsAt G.toFullDataDetector n ω) (actionAt G.toFullDataDetector n ω)

theorem fullDataExploitIncrement_def [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ) (ω : TrajSpace (Bool × A) A X) :
    fullDataExploitIncrement G θ n ω =
      if exploreCoin n ω then 0
      else G.obsFun θ (obsAt G.toFullDataDetector n ω) (actionAt G.toFullDataDetector n ω) := by
  rw [fullDataExploitIncrement]

/-- Exploitation CUSUM queue for `G.toFullDataDetector`. -/
noncomputable def fullDataExploitQueue [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ) (ω : TrajSpace (Bool × A) A X) : ℝ :=
  cusumProcess (fullDataExploitIncrement G θ) n ω

theorem fullDataExploitQueue_def [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ) (ω : TrajSpace (Bool × A) A X) :
    fullDataExploitQueue G θ n ω = cusumProcess (fullDataExploitIncrement G θ) n ω := by
  rw [fullDataExploitQueue]

theorem fullDataExploitQueue_eq_sup'_sum_Ico [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (θ : Θ) (n : ℕ) (ω : TrajSpace (Bool × A) A X) :
    fullDataExploitQueue G θ n ω =
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k ↦ ∑ j ∈ Finset.Ico k n, fullDataExploitIncrement G θ j ω) := by
  rw [fullDataExploitQueue, cusumProcess_eq_sup'_sum_Ico]

theorem stopDecision_fullData_iff [Countable A] [MeasurableSingletonClass A]
    (G : EpsGreedyDetector Θ A X) (n : ℕ) (ω : TrajSpace (Bool × A) A X) :
    stopDecision G.toFullDataDetector n ω = true ↔
      Real.log G.β ≤ G.Θ₁.sup' G.hΘ₁ (fun θ ↦ fullDataExploitQueue G θ n ω) := by
  have h2 : ∀ k (ω' : TrajSpace (Bool × A) A X),
      (fullDataQueuesFromPast G k (pastPairs G.toFullDataDetector k ω')).2 =
        fun θ ↦ fullDataExploitQueue G θ k ω' := by
    intro k
    induction k with
    | zero =>
        intro ω'; ext θ; simp [fullDataQueuesFromPast, fullDataExploitQueue]
    | succ k ih =>
        intro ω'
        have hinit : Fin.init (pastPairs G.toFullDataDetector (k + 1) ω') =
            pastPairs G.toFullDataDetector k ω' := by
          ext i <;> simp [Fin.init]
        have hlast : pastPairs G.toFullDataDetector (k + 1) ω' (Fin.last k) =
            (randAt k ω', obsAt G.toFullDataDetector k ω') :=
          pastPairs_last G.toFullDataDetector k ω'
        have hact : actionAt G.toFullDataDetector k ω' =
            if exploreCoin k ω' then exploreAction k ω'
            else G.optAction (argmaxList G.order G.order_ne_nil
              (fullDataQueuesFromPast G k (pastPairs G.toFullDataDetector k ω')).1) := by
          rw [actionAt_def, stepHist_def, EpsGreedyDetector.toFullDataDetector_actionRule,
            exploreCoin_def, exploreAction_def]
        ext θ
        simp only [fullDataQueuesFromPast, hinit, hlast, ih ω', fullDataExploitQueue,
          cusumProcess_succ, fullDataExploitIncrement]
        rw [hact, exploreCoin_def, exploreAction_def]
  rw [stopDecision_def, stepHist_def, EpsGreedyDetector.toFullDataDetector_stopRule, h2 n ω]
  simp

end EpsGreedyAPI

end

end Papers.arxiv_2107_10492
