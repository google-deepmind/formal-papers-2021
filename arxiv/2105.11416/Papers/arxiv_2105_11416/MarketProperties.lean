module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiqi Zhang, Victor M. Zavala,
   "Remunerating Space-Time, Load-Shifting Flexibility from Data Centers in Electricity
   Markets", arXiv:2105.11416 (v1), https://arxiv.org/abs/2105.11416. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2105_11416.StrongDuality

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# Space-Time Market Economic Properties: Equilibrium, Adequacy, Recovery, and Welfare

Fundamental economic properties of the space-time electricity market clearing formulation from
Section 3.1 of Zhang and Zavala (`arXiv:2105.11416v3`):

1. **Competitive equilibrium** (Theorem `thm:st_comp_eq`): `IsSTCompetitiveEquilibrium`,
   `stZeroGap_iff`, `st_competitive_equilibrium_of_zero_gap`,
   `isSTPrimalOptimal_of_competitive_equilibrium`, `isSTDualOptimal_of_competitive_equilibrium`,
   `exists_stCompetitiveEquilibrium_of_isSTPrimalOptimal`,
   `exists_stCompetitiveEquilibrium_of_nonneg`.
2. **Revenue adequacy** (Theorem `thm:st_rev_ade`): `st_revenue_adequacy`.
3. **Cost recovery** (Theorem `thm:st_nonneg_remun`): `st_cost_recovery`.
4. **Higher welfare with more flexibility** (Theorem `thm:higher_welfare`): `liftPrimalSol`,
   `liftPrimalSol_isSTPrimalFeasible`, `stPrimalObj_liftPrimalSol`, `st_higher_welfare_obj`,
   `st_higher_welfare_surplus`, `st_higher_welfare_finset`.

## Main declarations

- `Papers.arxiv_2105_11416.IsSTCompetitiveEquilibrium`,
  `Papers.arxiv_2105_11416.stZeroGap_iff`,
  `Papers.arxiv_2105_11416.st_competitive_equilibrium_of_zero_gap`,
  `Papers.arxiv_2105_11416.exists_stCompetitiveEquilibrium_of_isSTPrimalOptimal`,
  `Papers.arxiv_2105_11416.exists_stCompetitiveEquilibrium_of_nonneg`.
- `Papers.arxiv_2105_11416.st_revenue_adequacy`,
  `Papers.arxiv_2105_11416.st_cost_recovery`.
- `Papers.arxiv_2105_11416.liftPrimalSol`,
  `Papers.arxiv_2105_11416.st_higher_welfare_obj`,
  `Papers.arxiv_2105_11416.st_higher_welfare_surplus`,
  `Papers.arxiv_2105_11416.st_higher_welfare_finset`.

## Source correspondence

- Theorem `thm:st_comp_eq` (Competitive Equilibrium, Section 3.1): `IsSTCompetitiveEquilibrium`,
  `stZeroGap_iff`, `st_competitive_equilibrium_of_zero_gap`,
  `exists_stCompetitiveEquilibrium_of_isSTPrimalOptimal`.
- Theorem `thm:st_rev_ade` (Revenue Adequacy, Section 3.1): `st_revenue_adequacy`.
- Theorem `thm:st_nonneg_remun` (Cost Recovery, Section 3.1): `st_cost_recovery`.
- Theorem `thm:higher_welfare` (Higher Welfare with More Flexibility, Section 3.1):
  `st_higher_welfare_obj`, `st_higher_welfare_surplus`, `st_higher_welfare_finset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2105_11416

/-! ### 1. Competitive equilibrium and zero-gap optimality characterization -/

/-- Competitive equilibrium for the space-time market clearing problem: primal feasibility, dual
feasibility, individual profit maximization for suppliers, consumers, virtual links, and the
period transmission subproblems, together with computing capacity complementary slackness. -/
def IsSTCompetitiveEquilibrium {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (x : STPrimalSol N T S D L V) (y : STDualSol N T) : Prop :=
  IsSTPrimalFeasible M links δbar x ∧ IsSTDualFeasible y ∧
  (∀ i t p', 0 ≤ p' → p' ≤ M.capP i t →
    (y.π (M.supplierNode i) t - M.bidPriceP i t) * p' ≤ stSupplierProfit M y.π i t x.p) ∧
  (∀ j t d', 0 ≤ d' → d' ≤ M.capD j t →
    (M.bidPriceD j t - y.piHat (M.consumerNode j) t) * d' ≤ stConsumerProfit M y.piHat j t x.d) ∧
  (∀ v δ', 0 ≤ δ' → δ' ≤ δbar v →
    (y.piHat (links v).snd.1 (links v).snd.2 -
      y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) * δ' ≤
      stVirtualLinkProfit links y.piHat v x.δ) ∧
  (∀ t (f_t : STDirEdge L → ℝ) (θ_t : N → ℝ),
    (∀ l, f_t (l, true) - f_t (l, false) =
      M.susceptance l * (θ_t (M.snd l) - θ_t (M.recv l))) →
    (∀ l, -M.angleLimit l t ≤ θ_t (M.recv l) - θ_t (M.snd l) ∧
      θ_t (M.recv l) - θ_t (M.snd l) ≤ M.angleLimit l t) →
    (∀ k, 0 ≤ f_t k) →
    (∑ k, stDirEdgeProfit M (fun n => y.π n t) t k f_t) ≤
      (∑ k, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t))) ∧
  (∀ n t, y.ωu n t * (M.compCap n t - withdrawnLoad M links x n t) = 0) ∧
  (∀ n t, y.ωl n t * withdrawnLoad M links x n t = 0)

lemma isSTCompetitiveEquilibrium_def {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (x : STPrimalSol N T S D L V) (y : STDualSol N T) :
    IsSTCompetitiveEquilibrium M links δbar x y =
      (IsSTPrimalFeasible M links δbar x ∧ IsSTDualFeasible y ∧
       (∀ i t p', 0 ≤ p' → p' ≤ M.capP i t →
         (y.π (M.supplierNode i) t - M.bidPriceP i t) * p' ≤ stSupplierProfit M y.π i t x.p) ∧
       (∀ j t d', 0 ≤ d' → d' ≤ M.capD j t →
         (M.bidPriceD j t - y.piHat (M.consumerNode j) t) * d' ≤
           stConsumerProfit M y.piHat j t x.d) ∧
       (∀ v δ', 0 ≤ δ' → δ' ≤ δbar v →
         (y.piHat (links v).snd.1 (links v).snd.2 -
           y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) * δ' ≤
           stVirtualLinkProfit links y.piHat v x.δ) ∧
       (∀ t (f_t : STDirEdge L → ℝ) (θ_t : N → ℝ),
         (∀ l, f_t (l, true) - f_t (l, false) =
           M.susceptance l * (θ_t (M.snd l) - θ_t (M.recv l))) →
         (∀ l, -M.angleLimit l t ≤ θ_t (M.recv l) - θ_t (M.snd l) ∧
           θ_t (M.recv l) - θ_t (M.snd l) ≤ M.angleLimit l t) →
         (∀ k, 0 ≤ f_t k) →
         (∑ k, stDirEdgeProfit M (fun n => y.π n t) t k f_t) ≤
           (∑ k, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t))) ∧
       (∀ n t, y.ωu n t * (M.compCap n t - withdrawnLoad M links x n t) = 0) ∧
       (∀ n t, y.ωl n t * withdrawnLoad M links x n t = 0)) := by rfl

@[simp, grind =]
lemma isSTCompetitiveEquilibrium_iff {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (x : STPrimalSol N T S D L V) (y : STDualSol N T) :
    IsSTCompetitiveEquilibrium M links δbar x y ↔
      IsSTPrimalFeasible M links δbar x ∧ IsSTDualFeasible y ∧
      (∀ i t p', 0 ≤ p' → p' ≤ M.capP i t →
        (y.π (M.supplierNode i) t - M.bidPriceP i t) * p' ≤ stSupplierProfit M y.π i t x.p) ∧
      (∀ j t d', 0 ≤ d' → d' ≤ M.capD j t →
        (M.bidPriceD j t - y.piHat (M.consumerNode j) t) * d' ≤
          stConsumerProfit M y.piHat j t x.d) ∧
      (∀ v δ', 0 ≤ δ' → δ' ≤ δbar v →
        (y.piHat (links v).snd.1 (links v).snd.2 -
          y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) * δ' ≤
          stVirtualLinkProfit links y.piHat v x.δ) ∧
      (∀ t (f_t : STDirEdge L → ℝ) (θ_t : N → ℝ),
        (∀ l, f_t (l, true) - f_t (l, false) =
          M.susceptance l * (θ_t (M.snd l) - θ_t (M.recv l))) →
        (∀ l, -M.angleLimit l t ≤ θ_t (M.recv l) - θ_t (M.snd l) ∧
          θ_t (M.recv l) - θ_t (M.snd l) ≤ M.angleLimit l t) →
        (∀ k, 0 ≤ f_t k) →
        (∑ k, stDirEdgeProfit M (fun n => y.π n t) t k f_t) ≤
          (∑ k, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t))) ∧
      (∀ n t, y.ωu n t * (M.compCap n t - withdrawnLoad M links x n t) = 0) ∧
      (∀ n t, y.ωl n t * withdrawnLoad M links x n t = 0) := by rfl

private lemma mul_le_max_zero_mul {a z u : ℝ} (hz0 : 0 ≤ z) (hzu : z ≤ u) :
    a * z ≤ max a 0 * u := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, zero_mul]
    exact mul_nonpos_of_nonpos_of_nonneg ha hz0
  · rw [max_eq_left ha]
    exact mul_le_mul_of_nonneg_left hzu ha

private lemma mul_eq_max_zero_mul_iff {a z u : ℝ} (hz0 : 0 ≤ z) (hzu : z ≤ u) :
    a * z = max a 0 * u ↔ ∀ z', 0 ≤ z' → z' ≤ u → a * z' ≤ a * z := by
  refine ⟨fun h z' hz'0 hz'u => h ▸ mul_le_max_zero_mul hz'0 hz'u, fun h => ?_⟩
  apply le_antisymm (mul_le_max_zero_mul hz0 hzu)
  rcases le_total a 0 with ha | ha
  · rw [max_eq_right ha, zero_mul]
    simpa using h 0 le_rfl (hz0.trans hzu)
  · rw [max_eq_left ha]
    exact h u (hz0.trans hzu) le_rfl

private lemma sum2_nonneg_eq_zero_of_le {α β : Type*} [Fintype α] [Fintype β]
    {f : α → β → ℝ} (hf : ∀ a b, 0 ≤ f a b) (hsum : (∑ a, ∑ b, f a b) ≤ 0) (a : α) (b : β) :
    f a b = 0 := by
  have hle : (∑ a', ∑ b', f a' b') = 0 :=
    le_antisymm hsum (Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b' _ => hf a' b')
  have ha := (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ =>
    Finset.sum_nonneg fun b' _ => hf a' b')).mp hle a (Finset.mem_univ a)
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun b' _ => hf a b')).mp ha b (Finset.mem_univ b)

private lemma sum1_nonneg_eq_zero_of_le {α : Type*} [Fintype α]
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) (hsum : (∑ a, f a) ≤ 0) (a : α) :
    f a = 0 := by
  have hle : (∑ a', f a') = 0 := le_antisymm hsum (Finset.sum_nonneg fun a' _ => hf a')
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun a' _ => hf a')).mp hle a (Finset.mem_univ a)

/-- **Zero-gap optimality characterization**: for primal feasible `x` and dual feasible `y`,
equality `stDualFun M links \delta bar y = stPrimalObj M links x` holds if and only if `(x, y)` is
a competitive equilibrium. -/
theorem stZeroGap_iff {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t)
    {x : STPrimalSol N T S D L V} (hx : IsSTPrimalFeasible M links δbar x)
    {y : STDualSol N T} (hy : IsSTDualFeasible y) :
    stDualFun M links δbar y = stPrimalObj M links x ↔
      IsSTCompetitiveEquilibrium M links δbar x y := by
  have hx' := hx
  have hy' := hy
  rw [isSTPrimalFeasible_iff] at hx
  rw [isSTDualFeasible_iff] at hy
  rcases hx with ⟨hbal, hkvl, hcomp, hd, hp, hang, hδ, hf⟩
  have hgap : stPrimalObj M links x - stDualFun M links δbar y =
      (∑ t, ∑ j, (max (M.bidPriceD j t - y.piHat (M.consumerNode j) t) 0 * M.capD j t -
        stConsumerProfit M y.piHat j t x.d)) +
      (∑ t, ∑ i, (max (y.π (M.supplierNode i) t - M.bidPriceP i t) 0 * M.capP i t -
        stSupplierProfit M y.π i t x.p)) +
      (∑ t, (stTransMaxProfit M (fun n => y.π n t) t -
        ∑ k, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t))) +
      (∑ v, (max (y.piHat (links v).snd.1 (links v).snd.2 -
          y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) 0 * δbar v -
        stVirtualLinkProfit links y.piHat v x.δ)) +
      (∑ n, ∑ t, y.ωu n t * (M.compCap n t - withdrawnLoad M links x n t)) +
      (∑ n, ∑ t, y.ωl n t * withdrawnLoad M links x n t) := by
    have h1 := stLagrangian_sub_stDualFun_eq M links δbar x y
    have h2 := stPrimalObj_sub_stLagrangian_eq M links hbal y
    linarith
  have hD_nn : ∀ t j, 0 ≤ max (M.bidPriceD j t - y.piHat (M.consumerNode j) t) 0 * M.capD j t -
      stConsumerProfit M y.piHat j t x.d := fun t j =>
    sub_nonneg.mpr (by rw [stConsumerProfit_def]; exact mul_le_max_zero_mul (hd j t).1 (hd j t).2)
  have hS_nn : ∀ t i, 0 ≤ max (y.π (M.supplierNode i) t - M.bidPriceP i t) 0 * M.capP i t -
      stSupplierProfit M y.π i t x.p := fun t i =>
    sub_nonneg.mpr (by rw [stSupplierProfit_def]; exact mul_le_max_zero_mul (hp i t).1 (hp i t).2)
  have hF_nn : ∀ t, 0 ≤ stTransMaxProfit M (fun n => y.π n t) t -
      ∑ k, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t) :=
    fun t => sub_nonneg.mpr (sum_stDirEdgeProfit_le_stTransMaxProfit M (fun n => y.π n t) t
      (fun l => hbpF l t) (f_t := fun k' => x.f k' t) (θ_t := fun n => x.θ n t)
      (fun l => hkvl l t) (fun l => hang l t) (fun k => hf k t))
  have hV_nn : ∀ v, 0 ≤ max (y.piHat (links v).snd.1 (links v).snd.2 -
      y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) 0 * δbar v -
      stVirtualLinkProfit links y.piHat v x.δ := fun v =>
    sub_nonneg.mpr (by rw [stVirtualLinkProfit_def]; exact mul_le_max_zero_mul (hδ v).1 (hδ v).2)
  have hU_nn : ∀ n t, 0 ≤ y.ωu n t * (M.compCap n t - withdrawnLoad M links x n t) :=
    fun n t => mul_nonneg (hy.1 n t) (sub_nonneg.mpr (hcomp n t).2)
  have hL_nn : ∀ n t, 0 ≤ y.ωl n t * withdrawnLoad M links x n t :=
    fun n t => mul_nonneg (hy.2 n t) (hcomp n t).1
  rw [eq_comm, ← sub_eq_zero, hgap, isSTCompetitiveEquilibrium_iff]
  constructor
  · intro h0
    have hsumD_nn : 0 ≤ ∑ t, ∑ j, (max (M.bidPriceD j t - y.piHat (M.consumerNode j) t) 0 *
        M.capD j t - stConsumerProfit M y.piHat j t x.d) :=
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun j _ => hD_nn t j
    have hsumS_nn : 0 ≤ ∑ t, ∑ i, (max (y.π (M.supplierNode i) t - M.bidPriceP i t) 0 *
        M.capP i t - stSupplierProfit M y.π i t x.p) :=
      Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun i _ => hS_nn t i
    have hsumF_nn : 0 ≤ ∑ t, (stTransMaxProfit M (fun n => y.π n t) t -
        ∑ k, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t)) :=
      Finset.sum_nonneg fun t _ => hF_nn t
    have hsumV_nn : 0 ≤ ∑ v, (max (y.piHat (links v).snd.1 (links v).snd.2 -
        y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) 0 * δbar v -
        stVirtualLinkProfit links y.piHat v x.δ) :=
      Finset.sum_nonneg fun v _ => hV_nn v
    have hsumU_nn : 0 ≤ ∑ n, ∑ t, y.ωu n t * (M.compCap n t - withdrawnLoad M links x n t) :=
      Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun t _ => hU_nn n t
    have hsumL_nn : 0 ≤ ∑ n, ∑ t, y.ωl n t * withdrawnLoad M links x n t :=
      Finset.sum_nonneg fun n _ => Finset.sum_nonneg fun t _ => hL_nn n t
    have hD0 : ∀ t j, stConsumerProfit M y.piHat j t x.d =
        max (M.bidPriceD j t - y.piHat (M.consumerNode j) t) 0 * M.capD j t := fun t j =>
      (sub_eq_zero.mp (sum2_nonneg_eq_zero_of_le hD_nn (by linarith) t j)).symm
    have hS0 : ∀ t i, stSupplierProfit M y.π i t x.p =
        max (y.π (M.supplierNode i) t - M.bidPriceP i t) 0 * M.capP i t := fun t i =>
      (sub_eq_zero.mp (sum2_nonneg_eq_zero_of_le hS_nn (by linarith) t i)).symm
    have hV0 : ∀ v, stVirtualLinkProfit links y.piHat v x.δ =
        max (y.piHat (links v).snd.1 (links v).snd.2 -
          y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) 0 * δbar v := fun v =>
      (sub_eq_zero.mp (sum1_nonneg_eq_zero_of_le hV_nn (by linarith) v)).symm
    have hF0 : ∀ t, (∑ k, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t)) =
        stTransMaxProfit M (fun n => y.π n t) t := fun t =>
      (sub_eq_zero.mp (sum1_nonneg_eq_zero_of_le hF_nn (by linarith) t)).symm
    refine ⟨hx', hy',
      fun i t => by
        rw [stSupplierProfit_def]
        exact (mul_eq_max_zero_mul_iff (hp i t).1 (hp i t).2).mp
          (by rw [← stSupplierProfit_def]; exact hS0 t i),
      fun j t => by
        rw [stConsumerProfit_def]
        exact (mul_eq_max_zero_mul_iff (hd j t).1 (hd j t).2).mp
          (by rw [← stConsumerProfit_def]; exact hD0 t j),
      fun v => by
        rw [stVirtualLinkProfit_def]
        exact (mul_eq_max_zero_mul_iff (hδ v).1 (hδ v).2).mp
          (by rw [← stVirtualLinkProfit_def]; exact hV0 v),
      fun t f_t θ_t hkvl_t hang_t hf_t => (hF0 t) ▸
        sum_stDirEdgeProfit_le_stTransMaxProfit M (fun n => y.π n t) t
          (fun l => hbpF l t) hkvl_t hang_t hf_t,
      fun n t => sum2_nonneg_eq_zero_of_le hU_nn (by linarith) n t,
      fun n t => sum2_nonneg_eq_zero_of_le hL_nn (by linarith) n t⟩
  · rintro ⟨_, _, hSopt, hDopt, hVopt, hFopt, hU0, hL0⟩
    have hD0 : ∀ t j, max (M.bidPriceD j t - y.piHat (M.consumerNode j) t) 0 * M.capD j t -
        stConsumerProfit M y.piHat j t x.d = 0 := fun t j => by
      rw [stConsumerProfit_def]
      exact sub_eq_zero.mpr ((mul_eq_max_zero_mul_iff (hd j t).1 (hd j t).2).mpr
        (by simpa only [stConsumerProfit_def] using hDopt j t)).symm
    have hS0 : ∀ t i, max (y.π (M.supplierNode i) t - M.bidPriceP i t) 0 * M.capP i t -
        stSupplierProfit M y.π i t x.p = 0 := fun t i => by
      rw [stSupplierProfit_def]
      exact sub_eq_zero.mpr ((mul_eq_max_zero_mul_iff (hp i t).1 (hp i t).2).mpr
        (by simpa only [stSupplierProfit_def] using hSopt i t)).symm
    have hV0 : ∀ v, max (y.piHat (links v).snd.1 (links v).snd.2 -
          y.piHat (links v).recv.1 (links v).recv.2 - (links v).bidPrice) 0 * δbar v -
        stVirtualLinkProfit links y.piHat v x.δ = 0 := fun v => by
      rw [stVirtualLinkProfit_def]
      exact sub_eq_zero.mpr ((mul_eq_max_zero_mul_iff (hδ v).1 (hδ v).2).mpr
        (by simpa only [stVirtualLinkProfit_def] using hVopt v)).symm
    have hF0 : ∀ t, stTransMaxProfit M (fun n => y.π n t) t -
        ∑ k, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t) = 0 := fun t => by
      have hle1 : stTransMaxProfit M (fun n => y.π n t) t ≤
          ∑ k, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t) := by
        rw [stTransMaxProfit_def]
        refine csSup_le (nonempty_stTransProfitSet M (fun n => y.π n t) t
          (fun l => by linarith [(hang l t).1, (hang l t).2])) fun _ hval => ?_
        rw [stTransProfitSet_def] at hval
        rcases hval with ⟨f_t, θ_t, hkvl_t, hang_t, hf_t, rfl⟩
        exact hFopt t f_t θ_t hkvl_t hang_t hf_t
      have hle2 := sum_stDirEdgeProfit_le_stTransMaxProfit M (fun n => y.π n t) t
        (fun l => hbpF l t) (f_t := fun k' => x.f k' t) (θ_t := fun n => x.θ n t)
        (fun l => hkvl l t) (fun l => hang l t) (fun k => hf k t)
      linarith
    simp_rw [hD0, hS0, hV0, hF0, hU0, hL0, Finset.sum_const_zero, add_zero]

/-- **Competitive equilibrium from zero duality gap**: any primal feasible `x` and dual feasible
`y` with `stDualFun M links \delta bar y = stPrimalObj M links x` form a competitive equilibrium. -/
theorem st_competitive_equilibrium_of_zero_gap {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t)
    {x : STPrimalSol N T S D L V} (hx : IsSTPrimalFeasible M links δbar x)
    {y : STDualSol N T} (hy : IsSTDualFeasible y)
    (hgap : stDualFun M links δbar y = stPrimalObj M links x) :
    IsSTCompetitiveEquilibrium M links δbar x y :=
  (stZeroGap_iff M links δbar hbpF hx hy).mp hgap

/-- Every competitive equilibrium allocation `x` is primal optimal. -/
theorem isSTPrimalOptimal_of_competitive_equilibrium {N T S D L V : Type*}
    [Finite N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t)
    {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y) :
    IsSTPrimalOptimal M links δbar x := by
  cases nonempty_fintype N
  have hce' := hce
  rw [isSTCompetitiveEquilibrium_iff] at hce'
  have hgap := (stZeroGap_iff M links δbar hbpF hce'.1 hce'.2.1).mpr hce
  rw [isSTPrimalOptimal_iff]
  exact ⟨hce'.1, fun x' hx' => hgap ▸ stWeakDuality M links δbar hbpF hx' hce'.2.1⟩

/-- Every competitive equilibrium price vector `y` is dual optimal. -/
theorem isSTDualOptimal_of_competitive_equilibrium {N T S D L V : Type*}
    [Fintype N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t)
    {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y) :
    IsSTDualOptimal M links δbar y := by
  have hce' := hce
  rw [isSTCompetitiveEquilibrium_iff] at hce'
  have hgap := (stZeroGap_iff M links δbar hbpF hce'.1 hce'.2.1).mpr hce
  rw [isSTDualOptimal_iff]
  exact ⟨hce'.2.1, fun y' hy' => (stWeakDuality M links δbar hbpF hce'.1 hy').trans_eq hgap.symm⟩

/-- **Competitive equilibrium from primal optimality**: every primal optimal allocation `x` admits
a dual optimal multiplier vector `y` forming a competitive equilibrium `(x, y)`. -/
theorem exists_stCompetitiveEquilibrium_of_isSTPrimalOptimal {N T S D L V : Type*}
    [Finite N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    (hbpF : ∀ l t, 0 ≤ M.bidPriceF l t)
    {x : STPrimalSol N T S D L V} (hx : IsSTPrimalOptimal M links δbar x) :
    ∃ y : STDualSol N T, IsSTCompetitiveEquilibrium M links δbar x y := by
  cases nonempty_fintype N
  obtain ⟨y, hyOpt, hEq⟩ :=
    exists_isSTDualOptimal_of_isSTPrimalOptimal M links δbar hbpF hx
  rw [isSTPrimalOptimal_iff] at hx
  rw [isSTDualOptimal_iff] at hyOpt
  exact ⟨y, st_competitive_equilibrium_of_zero_gap M links δbar hbpF hx.1 hyOpt.1 hEq⟩

/-- Unconditional existence of a competitive equilibrium `(x, y)` for any nonnegative space-time
market and nonnegative virtual-link capacities. -/
theorem exists_stCompetitiveEquilibrium_of_nonneg {N T S D L V : Type*}
    [Finite N] [Finite T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T) (δbar : V → ℝ)
    (hM : M.Nonneg) (hδ : ∀ v, 0 ≤ δbar v) :
    ∃ (x : STPrimalSol N T S D L V) (y : STDualSol N T),
      IsSTCompetitiveEquilibrium M links δbar x y := by
  cases nonempty_fintype N
  cases nonempty_fintype T
  have hM' := hM
  rw [SpaceTimeMarket.nonneg_iff] at hM'
  rcases hM' with ⟨_, _, _, _, _, hbpF, _, _⟩
  obtain ⟨x, y, hxOpt, hyOpt, hEq⟩ :=
    exists_isSTPrimalOptimal_and_isSTDualOptimal M links δbar hM hδ
  rw [isSTPrimalOptimal_iff] at hxOpt
  rw [isSTDualOptimal_iff] at hyOpt
  exact ⟨x, y, st_competitive_equilibrium_of_zero_gap M links δbar hbpF hxOpt.1 hyOpt.1 hEq.symm⟩

/-! ### 2. Revenue adequacy, cost recovery, and higher welfare with more flexibility -/

private lemma sum_mul_sum_filter_eq' {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (c : β → ℝ) (a : α → ℝ) :
    (∑ b : β, c b * ∑ x with g x = b, a x) = ∑ x : α, c (g x) * a x := by
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ g (fun x => c (g x) * a x)]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

private lemma sum_nt_mul_sum_filter_eq' {N T V : Type*}
    [Fintype N] [Fintype T] [Fintype V] [DecidableEq N] [DecidableEq T]
    (g : V → N × T) (c : N → T → ℝ) (a : V → ℝ) :
    (∑ n : N, ∑ t : T, c n t * ∑ v with g v = (n, t), a v) =
      ∑ v : V, c (g v).1 (g v).2 * a v := by
  have hprod := (Fintype.sum_prod_type
    (fun p : N × T => c p.1 p.2 * ∑ v with g v = p, a v)).symm
  dsimp only at hprod
  rw [hprod]
  exact sum_mul_sum_filter_eq' g (fun p : N × T => c p.1 p.2) a

/-- **Revenue adequacy**: for any nodal-balanced allocation `x` and any locational marginal price
vector `\pi`, total consumer payments equal the sum of supplier, transmission, and virtual-link
revenues. -/
theorem st_revenue_adequacy {N T S D L V : Type*}
    [Finite N] [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (x : STPrimalSol N T S D L V) (π : N → T → ℝ)
    (hbal : ∀ n t,
      (∑ k with stDirRec M k = n, x.f k t) + (∑ i with M.supplierNode i = n, x.p i t) +
        (∑ v with (links v).snd = (n, t), x.δ v) =
      (∑ k with stDirSnd M k = n, x.f k t) + (∑ j with M.consumerNode j = n, x.d j t) +
        (∑ v with (links v).recv = (n, t), x.δ v)) :
    (∑ j, ∑ t, π (M.consumerNode j) t * x.d j t) =
      (∑ i, ∑ t, π (M.supplierNode i) t * x.p i t) +
      (∑ k, ∑ t, (π (stDirRec M k) t - π (stDirSnd M k) t) * x.f k t) +
      (∑ v, (π (links v).snd.1 (links v).snd.2 -
        π (links v).recv.1 (links v).recv.2) * x.δ v) := by
  cases nonempty_fintype N
  have hsum : (∑ t, ∑ n, π n t * (
      (∑ k with stDirRec M k = n, x.f k t) + (∑ i with M.supplierNode i = n, x.p i t) +
      (∑ v with (links v).snd = (n, t), x.δ v))) =
      (∑ t, ∑ n, π n t * (
        (∑ k with stDirSnd M k = n, x.f k t) + (∑ j with M.consumerNode j = n, x.d j t) +
        (∑ v with (links v).recv = (n, t), x.δ v))) :=
    Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun n _ => by rw [hbal n t]
  have hrec : (∑ t, ∑ n, π n t * ∑ k with stDirRec M k = n, x.f k t) =
      ∑ t, ∑ k, π (stDirRec M k) t * x.f k t :=
    Finset.sum_congr rfl fun t _ =>
      sum_mul_sum_filter_eq' (stDirRec M) (fun n => π n t) (fun k => x.f k t)
  have hsnd : (∑ t, ∑ n, π n t * ∑ k with stDirSnd M k = n, x.f k t) =
      ∑ t, ∑ k, π (stDirSnd M k) t * x.f k t :=
    Finset.sum_congr rfl fun t _ =>
      sum_mul_sum_filter_eq' (stDirSnd M) (fun n => π n t) (fun k => x.f k t)
  have hsup : (∑ t, ∑ n, π n t * ∑ i with M.supplierNode i = n, x.p i t) =
      ∑ t, ∑ i, π (M.supplierNode i) t * x.p i t :=
    Finset.sum_congr rfl fun t _ =>
      sum_mul_sum_filter_eq' M.supplierNode (fun n => π n t) (fun i => x.p i t)
  have hcon : (∑ t, ∑ n, π n t * ∑ j with M.consumerNode j = n, x.d j t) =
      ∑ t, ∑ j, π (M.consumerNode j) t * x.d j t :=
    Finset.sum_congr rfl fun t _ =>
      sum_mul_sum_filter_eq' M.consumerNode (fun n => π n t) (fun j => x.d j t)
  have hvsnd : (∑ t, ∑ n, π n t * ∑ v with (links v).snd = (n, t), x.δ v) =
      ∑ v, π (links v).snd.1 (links v).snd.2 * x.δ v := by
    rw [Finset.sum_comm]
    exact sum_nt_mul_sum_filter_eq' (fun v => (links v).snd) π x.δ
  have hvrec : (∑ t, ∑ n, π n t * ∑ v with (links v).recv = (n, t), x.δ v) =
      ∑ v, π (links v).recv.1 (links v).recv.2 * x.δ v := by
    rw [Finset.sum_comm]
    exact sum_nt_mul_sum_filter_eq' (fun v => (links v).recv) π x.δ
  simp_rw [mul_add, Finset.sum_add_distrib] at hsum
  rw [hrec, hsup, hvsnd, hsnd, hcon, hvrec] at hsum
  rw [Finset.sum_comm (f := fun j t => π (M.consumerNode j) t * x.d j t),
    Finset.sum_comm (f := fun i t => π (M.supplierNode i) t * x.p i t),
    Finset.sum_comm (f := fun k t => (π (stDirRec M k) t - π (stDirSnd M k) t) * x.f k t)]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  linarith

/-- **Cost recovery**: at any competitive equilibrium `(x, y)`, every supplier, every consumer,
every virtual link, and every period's transmission network earns nonnegative profit. -/
theorem st_cost_recovery {N T S D L V : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar : V → ℝ) {x : STPrimalSol N T S D L V} {y : STDualSol N T}
    (hce : IsSTCompetitiveEquilibrium M links δbar x y) :
    (∀ i t, 0 ≤ stSupplierProfit M y.π i t x.p) ∧
    (∀ j t, 0 ≤ stConsumerProfit M y.piHat j t x.d) ∧
    (∀ v, 0 ≤ stVirtualLinkProfit links y.piHat v x.δ) ∧
    (∀ t, 0 ≤ ∑ k, stDirEdgeProfit M (fun n => y.π n t) t k (fun k' => x.f k' t)) := by
  rw [isSTCompetitiveEquilibrium_iff] at hce
  rcases hce with ⟨hx, _, hSopt, hDopt, hVopt, hFopt, _, _⟩
  rw [isSTPrimalFeasible_iff] at hx
  rcases hx with ⟨_, _, _, hd, hp, hang, hδ, _⟩
  refine ⟨fun i t => ?_, fun j t => ?_, fun v => ?_, fun t => ?_⟩
  · simpa using hSopt i t 0 le_rfl ((hp i t).1.trans (hp i t).2)
  · simpa using hDopt j t 0 le_rfl ((hd j t).1.trans (hd j t).2)
  · simpa using hVopt v 0 le_rfl ((hδ v).1.trans (hδ v).2)
  · have h0 := hFopt t (fun _ => 0) (fun _ => 0) (fun _ => by simp)
      (fun l => ⟨by linarith [(hang l t).1, (hang l t).2],
        by linarith [(hang l t).1, (hang l t).2]⟩)
      (fun _ => le_rfl)
    simpa [stDirEdgeProfit_def] using h0

/-- Lift of a primal allocation `x` along a map `ι : V₁ → V₂` embedding a virtual-link set `V₁`
into `V₂`. -/
def liftPrimalSol {N T S D L V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₂]
    (ι : V₁ → V₂) (x : STPrimalSol N T S D L V₁) : STPrimalSol N T S D L V₂ where
  d := x.d
  p := x.p
  f := x.f
  θ := x.θ
  δ := fun v' => ∑ v with ι v = v', x.δ v

lemma liftPrimalSol_def {N T S D L V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₂]
    (ι : V₁ → V₂) (x : STPrimalSol N T S D L V₁) :
    liftPrimalSol ι x =
      { d := x.d
        p := x.p
        f := x.f
        θ := x.θ
        δ := fun v' => ∑ v with ι v = v', x.δ v } := by rfl

private lemma liftPrimalSol_δ_apply_of_injective {N T S D L V₁ V₂ : Type*}
    [Fintype V₁] [DecidableEq V₂]
    {ι : V₁ → V₂} (hι : Function.Injective ι) (x : STPrimalSol N T S D L V₁) (v : V₁) :
    (liftPrimalSol ι x).δ (ι v) = x.δ v := by
  classical
  simp [liftPrimalSol_def, Finset.sum_filter, hι.eq_iff]

private lemma sum_liftPrimalSol_δ {N T S D L V₁ V₂ : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    (ι : V₁ → V₂) (x : STPrimalSol N T S D L V₁) (q : V₂ → ℝ) :
    (∑ v' : V₂, q v' * (liftPrimalSol ι x).δ v') = ∑ v : V₁, q (ι v) * x.δ v := by
  simp only [liftPrimalSol_def]
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_fiberwise Finset.univ ι (fun v => q (ι v) * x.δ v)]
  refine Finset.sum_congr rfl fun v' _ => Finset.sum_congr rfl fun v hv => ?_
  rw [(Finset.mem_filter.mp hv).2]

private lemma sum_filter_liftPrimalSol_δ {N T S D L V₁ V₂ α : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq V₂] [DecidableEq α]
    (ι : V₁ → V₂) (x : STPrimalSol N T S D L V₁) (g : V₂ → α) (a : α) :
    (∑ v' with g v' = a, (liftPrimalSol ι x).δ v') = ∑ v with g (ι v) = a, x.δ v := by
  simp_rw [Finset.sum_filter]
  have h := sum_liftPrimalSol_δ ι x (fun v' => if g v' = a then (1 : ℝ) else 0)
  simpa only [ite_mul, one_mul, zero_mul] using h

/-- Lifting a primal feasible solution along an injective virtual-link embedding preserves
primal feasibility. -/
theorem liftPrimalSol_isSTPrimalFeasible {N T S D L V₁ V₂ : Type*}
    [Fintype S] [Fintype D] [Fintype L] [Fintype V₁] [Fintype V₂]
    [DecidableEq N] [DecidableEq T] [DecidableEq V₂]
    (M : SpaceTimeMarket N T S D L)
    (links₁ : V₁ → VirtualLink N T) (links₂ : V₂ → VirtualLink N T)
    (δbar₁ : V₁ → ℝ) (δbar₂ : V₂ → ℝ)
    {ι : V₁ → V₂} (hι : Function.Injective ι)
    (hlink : ∀ v, links₂ (ι v) = links₁ v)
    (hcap : ∀ v, δbar₁ v ≤ δbar₂ (ι v))
    (hnonneg : ∀ v', v' ∉ Set.range ι → 0 ≤ δbar₂ v')
    {x : STPrimalSol N T S D L V₁} (hx : IsSTPrimalFeasible M links₁ δbar₁ x) :
    IsSTPrimalFeasible M links₂ δbar₂ (liftPrimalSol ι x) := by
  rw [isSTPrimalFeasible_iff] at hx ⊢
  rcases hx with ⟨hbal, hkvl, hcomp, hd, hp, hang, hδ, hf⟩
  have hsnd : ∀ n t, (∑ v' with (links₂ v').snd = (n, t), (liftPrimalSol ι x).δ v') =
      ∑ v with (links₁ v).snd = (n, t), x.δ v := fun n t => by
    rw [sum_filter_liftPrimalSol_δ ι x (fun v' => (links₂ v').snd) (n, t)]
    simp_rw [hlink]
  have hrec : ∀ n t, (∑ v' with (links₂ v').recv = (n, t), (liftPrimalSol ι x).δ v') =
      ∑ v with (links₁ v).recv = (n, t), x.δ v := fun n t => by
    rw [sum_filter_liftPrimalSol_δ ι x (fun v' => (links₂ v').recv) (n, t)]
    simp_rw [hlink]
  have hwl : ∀ n t, withdrawnLoad M links₂ (liftPrimalSol ι x) n t =
      withdrawnLoad M links₁ x n t := fun n t => by
    rw [withdrawnLoad_def, withdrawnLoad_def, hsnd n t, hrec n t, liftPrimalSol_def]
  refine ⟨fun n t => ?_, ?_, fun n t => by rw [hwl n t]; exact hcomp n t,
    ?_, ?_, ?_, fun v' => ?_, ?_⟩
  · have h := hbal n t
    rw [hsnd n t, hrec n t, liftPrimalSol_def]
    exact h
  · rw [liftPrimalSol_def]; exact hkvl
  · rw [liftPrimalSol_def]; exact hd
  · rw [liftPrimalSol_def]; exact hp
  · rw [liftPrimalSol_def]; exact hang
  · by_cases hv' : v' ∈ Set.range ι
    · rcases hv' with ⟨v, rfl⟩
      rw [liftPrimalSol_δ_apply_of_injective hι x v]
      exact ⟨(hδ v).1, (hδ v).2.trans (hcap v)⟩
    · have hzero : (liftPrimalSol ι x).δ v' = 0 := by
        rw [liftPrimalSol_def]
        exact Finset.sum_eq_zero fun v hv => absurd ⟨v, (Finset.mem_filter.mp hv).2⟩ hv'
      rw [hzero]
      exact ⟨le_rfl, hnonneg v' hv'⟩
  · rw [liftPrimalSol_def]; exact hf

/-- Lifting a primal allocation along an injective virtual-link embedding preserves
`stPrimalObj`. -/
theorem stPrimalObj_liftPrimalSol {N T S D L V₁ V₂ : Type*}
    [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V₁] [Fintype V₂] [DecidableEq V₂]
    (M : SpaceTimeMarket N T S D L)
    (links₁ : V₁ → VirtualLink N T) (links₂ : V₂ → VirtualLink N T)
    {ι : V₁ → V₂} (hlink : ∀ v, links₂ (ι v) = links₁ v) (x : STPrimalSol N T S D L V₁) :
    stPrimalObj M links₂ (liftPrimalSol ι x) = stPrimalObj M links₁ x := by
  rw [stPrimalObj_def, stPrimalObj_def]
  have hv := sum_liftPrimalSol_δ ι x (fun v' => (links₂ v').bidPrice)
  simp_rw [hlink] at hv
  rw [hv, liftPrimalSol_def]

/-- **Higher welfare with more flexibility — primal objective**: embedding virtual links
`V₁ \hookrightarrow V₂` with weakly larger capacities decreases the infimal primal objective. -/
theorem st_higher_welfare_obj {N T S D L V₁ V₂ : Type*}
    [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V₁] [Fintype V₂]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L)
    (links₁ : V₁ → VirtualLink N T) (links₂ : V₂ → VirtualLink N T)
    (δbar₁ : V₁ → ℝ) (δbar₂ : V₂ → ℝ)
    (hM : M.Nonneg) (hδ₁ : ∀ v, 0 ≤ δbar₁ v)
    {ι : V₁ → V₂} (hι : Function.Injective ι)
    (hlink : ∀ v, links₂ (ι v) = links₁ v)
    (hcap : ∀ v, δbar₁ v ≤ δbar₂ (ι v))
    (hnonneg : ∀ v', v' ∉ Set.range ι → 0 ≤ δbar₂ v') :
    sInf (stPrimalObj M links₂ '' {x | IsSTPrimalFeasible M links₂ δbar₂ x}) ≤
      sInf (stPrimalObj M links₁ '' {x | IsSTPrimalFeasible M links₁ δbar₁ x}) := by
  classical
  have hbdd₂ := bddBelow_stPrimalObj M links₂ δbar₂ hM
  have hne₁ : (stPrimalObj M links₁ '' {x | IsSTPrimalFeasible M links₁ δbar₁ x}).Nonempty :=
    ⟨stPrimalObj M links₁ STPrimalSol.zero, STPrimalSol.zero,
      zero_isSTPrimalFeasible M links₁ δbar₁ hM hδ₁, rfl⟩
  apply le_csInf hne₁
  rintro _ ⟨x, hx, rfl⟩
  rw [← stPrimalObj_liftPrimalSol M links₁ links₂ hlink x]
  exact csInf_le hbdd₂ ⟨liftPrimalSol ι x,
    liftPrimalSol_isSTPrimalFeasible M links₁ links₂ δbar₁ δbar₂ hι hlink hcap hnonneg hx, rfl⟩

/-- **Higher welfare with more flexibility — social surplus**: embedding virtual links
`V₁ \hookrightarrow V₂` with weakly larger capacities increases the supremal social surplus. -/
theorem st_higher_welfare_surplus {N T S D L V₁ V₂ : Type*}
    [Fintype T] [Fintype S] [Fintype D] [Fintype L] [Fintype V₁] [Fintype V₂]
    [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L)
    (links₁ : V₁ → VirtualLink N T) (links₂ : V₂ → VirtualLink N T)
    (δbar₁ : V₁ → ℝ) (δbar₂ : V₂ → ℝ)
    (hM : M.Nonneg) (hδ₁ : ∀ v, 0 ≤ δbar₁ v)
    {ι : V₁ → V₂} (hι : Function.Injective ι)
    (hlink : ∀ v, links₂ (ι v) = links₁ v)
    (hcap : ∀ v, δbar₁ v ≤ δbar₂ (ι v))
    (hnonneg : ∀ v', v' ∉ Set.range ι → 0 ≤ δbar₂ v') :
    sSup (stSocialSurplus M links₁ '' {x | IsSTPrimalFeasible M links₁ δbar₁ x}) ≤
      sSup (stSocialSurplus M links₂ '' {x | IsSTPrimalFeasible M links₂ δbar₂ x}) := by
  classical
  obtain ⟨lb, hlb⟩ := bddBelow_stPrimalObj M links₂ δbar₂ hM
  have hbdd₂ :
      BddAbove (stSocialSurplus M links₂ '' {x | IsSTPrimalFeasible M links₂ δbar₂ x}) := by
    refine ⟨-lb, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [stSocialSurplus_def]
    exact neg_le_neg (hlb ⟨x, hx, rfl⟩)
  have hne₁ : (stSocialSurplus M links₁ '' {x | IsSTPrimalFeasible M links₁ δbar₁ x}).Nonempty :=
    ⟨stSocialSurplus M links₁ STPrimalSol.zero, STPrimalSol.zero,
      zero_isSTPrimalFeasible M links₁ δbar₁ hM hδ₁, rfl⟩
  apply csSup_le hne₁
  rintro _ ⟨x, hx, rfl⟩
  have hobj := stPrimalObj_liftPrimalSol M links₁ links₂ hlink x
  have hsurp : stSocialSurplus M links₁ x = stSocialSurplus M links₂ (liftPrimalSol ι x) := by
    simp only [stSocialSurplus_def, hobj]
  rw [hsurp]
  exact le_csSup hbdd₂ ⟨liftPrimalSol ι x,
    liftPrimalSol_isSTPrimalFeasible M links₁ links₂ δbar₁ δbar₂ hι hlink hcap hnonneg hx, rfl⟩

/-- `Finset` subset corollary of higher welfare with more flexibility: expanding a finite set of
active virtual links `s₁ \subseteq s₂` with weakly larger capacities increases the supremal social
surplus. -/
theorem st_higher_welfare_finset {N T S D L V : Type*}
    [Fintype T] [Fintype S] [Fintype D] [Fintype L] [DecidableEq N] [DecidableEq T]
    (M : SpaceTimeMarket N T S D L) (links : V → VirtualLink N T)
    (δbar₁ δbar₂ : V → ℝ) {s₁ s₂ : Finset V} (hs : s₁ ⊆ s₂)
    (hM : M.Nonneg) (hδ₁ : ∀ v ∈ s₁, 0 ≤ δbar₁ v)
    (hcap : ∀ v ∈ s₁, δbar₁ v ≤ δbar₂ v)
    (hnonneg : ∀ v ∈ s₂, v ∉ s₁ → 0 ≤ δbar₂ v) :
    sSup (stSocialSurplus M (fun v : s₁ => links v.1) ''
        {x | IsSTPrimalFeasible M (fun v : s₁ => links v.1) (fun v : s₁ => δbar₁ v.1) x}) ≤
      sSup (stSocialSurplus M (fun v : s₂ => links v.1) ''
        {x | IsSTPrimalFeasible M (fun v : s₂ => links v.1) (fun v : s₂ => δbar₂ v.1) x}) := by
  let ι : s₁ → s₂ := fun v => ⟨v.1, hs v.2⟩
  have hι : Function.Injective ι := fun a b h => Subtype.ext (congrArg (Subtype.val : s₂ → V) h)
  refine st_higher_welfare_surplus M
    (fun v : s₁ => links v.1) (fun v : s₂ => links v.1)
    (fun v : s₁ => δbar₁ v.1) (fun v : s₂ => δbar₂ v.1)
    hM (fun v => hδ₁ v.1 v.2) hι
    (fun _ => rfl) (fun v => hcap v.1 v.2) (fun v' hv' => ?_)
  exact hnonneg v'.1 v'.2 fun hv₁ => hv' ⟨⟨v'.1, hv₁⟩, rfl⟩

end Papers.arxiv_2105_11416
