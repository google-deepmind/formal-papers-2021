module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Xu, Joel Vaughan, Jie Chen, Aijun
   Zhang, Agus Sudjianto, "Traversing the Local Polytopes of ReLU Neural Networks: A Unified
   Approach for Network Verification", arXiv:2111.08922 (v2), https://arxiv.org/abs/2111.08922.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Convex.ReluPolytope.HalfspaceSystem
public import PaperLib.Optimization.Convex.ReluPolytope.Multilayer

/-!
# Local Polytopes, Boundaries, and Adjacency of ReLU Neural Networks (`arXiv:2111.08922`, §§2–3)

Formalizes Sections 2 and 3 of Xu, Vaughan, Chen, Zhang, and Sudjianto (*Traversing the Local
Polytopes of ReLU Neural Networks: A Unified Approach for Network Verification*,
`arXiv:2111.08922v2`) on canonical `TauCeti.Neuromanifold.MLPSpec` and `Optimization` polyhedral
carriers:

- **One-hidden-layer ReLU networks (§2.1)**: `oneHiddenLayerNN` (`eq:relu_nn_I`), exact bridge to
  `Optimization.reluSpec ![P, M, Q]`, point encoding `oneHiddenCode` (`eq:polytope_encode`),
  sign-code local polytopes `oneHiddenPolytope` (`eq:polytope`), interior code uniqueness,
  zero-masking (`eq:zero_masking`–`eq:zero_masking_locally_linear`), exact local affine output
  models, and boundary continuity.
- **Multilayer ReLU networks (§2.2)**: recursive effective pre-activation equations
  (`eq:cal_ieq_begin`–`eq:coeffs_level_l`), nested local polytopes (`eq:polytope_level_l`), local
  linear readout (`eq:local_model`), continuity across shared boundaries, and full space covering.
- **Redundant inequalities, boundaries, and adjacency (§3)**: Definition 1 (`def:redundant_ieq`),
  Lemma 1 (`them:redundant_ieq`) and duplicate-inequality sharpness (`Appendix`), Definition 2
  (`def:boundary_adj`) both on general constraint families and on sign-code halfspaces, and
  level-$l$ one-adjacency (`Optimization.IsLevelOneAdjacent`) together with a planar witness showing
  that boundary-sharing level-2 polytopes in distinct level-1 parents are not level-2 adjacent.

## Source correspondence

- `main.tex` (`arXiv:2111.08922v2`):
  - §2.1 (``, lines 185–239): `oneHiddenLayerNN`, `oneHiddenParams`,
    `oneHiddenLayerNN_eq_realize`, `oneHiddenCode`, `oneHiddenPolytope`,
    `oneHiddenCode_unique_of_strict`, `oneHiddenMaskedWeight`, `oneHiddenMaskedBias`,
    `relu_preact_eq_masked_of_mem_oneHiddenPolytope`, `oneHiddenOutWeight`, `oneHiddenOutBias`,
    `oneHiddenLayerNN_eq_localLinear_of_mem`, `oneHidden_localLinear_eq_on_inter`.
  - §2.2 (``, lines 241–278): `multilayer_eff_base`,
    `multilayer_eff_step`, `multilayer_localPolytope_step`, `multilayer_local_linear_model`,
    `multilayer_localLinear_eq_on_inter`, `iUnion_localPolytope_eq_univ`.
  - §3 (``, lines 280–304) & Appendix (lines 604–613):
    `redundantIneq_of_flipped_empty`, `exists_redundant_not_flipped_empty`, `flippedIneqSet`,
    `IsConstraintBoundary`, `IsConstraintOneAdjacent`, `isConstraintBoundary_signedAffine_iff`,
    `isOneAdjacent_signedAffine_iff`, `exists_nonLevelOneAdjacent_boundary_sharing`.

## Formalization Notes

None in §§2–3.
-/

open Matrix Set PaperLib

namespace Papers.arxiv_2111_08922

section OneHiddenLayer

/-- One-hidden-layer ReLU neural network `x ↦ W^o *ᵥ ReLU(W *ᵥ x + b) + b^o`. -/
@[expose]
public def oneHiddenLayerNN {P M Q : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (Wo : Matrix (Fin Q) (Fin M) ℝ) (bo : Fin Q → ℝ) (x : Fin P → ℝ) : Fin Q → ℝ :=
  Wo *ᵥ (fun m ↦ Real.relu ((W *ᵥ x + b) m)) + bo

public lemma oneHiddenLayerNN_def {P M Q : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (Wo : Matrix (Fin Q) (Fin M) ℝ) (bo : Fin Q → ℝ) (x : Fin P → ℝ) :
    oneHiddenLayerNN W b Wo bo x = Wo *ᵥ (fun m ↦ Real.relu ((W *ᵥ x + b) m)) + bo := rfl

@[simp, grind =]
public lemma oneHiddenLayerNN_apply {P M Q : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (Wo : Matrix (Fin Q) (Fin M) ℝ) (bo : Fin Q → ℝ) (x : Fin P → ℝ) (q : Fin Q) :
    oneHiddenLayerNN W b Wo bo x q =
      (Wo *ᵥ (fun m ↦ Real.relu ((W *ᵥ x + b) m))) q + bo q := rfl

/-- Canonical `TauCeti.Neuromanifold.MLPSpec` parameter tuple for a 1-hidden-layer ReLU NN of
widths `![P, M, Q]`. -/
@[expose]
public def oneHiddenParams {P M Q : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (Wo : Matrix (Fin Q) (Fin M) ℝ) (bo : Fin Q → ℝ) :
    (Optimization.reluSpec ![P, M, Q]).Parameters
  | ⟨0, _⟩ => (W, b)
  | ⟨1, _⟩ => (Wo, bo)

@[simp, grind =]
public lemma oneHiddenParams_zero {P M Q : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (Wo : Matrix (Fin Q) (Fin M) ℝ) (bo : Fin Q → ℝ) :
    oneHiddenParams W b Wo bo 0 = (W, b) := rfl

@[simp, grind =]
public lemma oneHiddenParams_one {P M Q : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (Wo : Matrix (Fin Q) (Fin M) ℝ) (bo : Fin Q → ℝ) :
    oneHiddenParams W b Wo bo 1 = (Wo, bo) := rfl

/-- Exact agreement between `oneHiddenLayerNN` and `(Optimization.reluSpec ![P, M, Q]).realize`.
-/
public theorem oneHiddenLayerNN_eq_realize {P M Q : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (Wo : Matrix (Fin Q) (Fin M) ℝ) (bo : Fin Q → ℝ) (x : Fin P → ℝ) :
    oneHiddenLayerNN W b Wo bo x =
      (Optimization.reluSpec ![P, M, Q]).realize (oneHiddenParams W b Wo bo) x := by
  let θ := oneHiddenParams W b Wo bo
  have h0 : (Optimization.reluSpec ![P, M, Q]).evalPrefix θ x 0 = x :=
    (Optimization.reluSpec ![P, M, Q]).evalPrefix_zero θ x
  have h1 : (Optimization.reluSpec ![P, M, Q]).evalPrefix θ x 1 =
      fun m ↦ Real.relu ((W *ᵥ x + b) m) := by
    ext m
    have hev := congrFun ((Optimization.reluSpec ![P, M, Q]).evalPrefix_succ θ x 0) m
    have hact : (Optimization.reluSpec ![P, M, Q]).layerActivation 0 = Real.relu :=
      (Optimization.reluSpec ![P, M, Q]).layerActivation_of_lt 0 (by decide)
    change (Optimization.reluSpec ![P, M, Q]).evalPrefix θ x 1 m =
      (Optimization.reluSpec ![P, M, Q]).layerActivation 0
        (((θ 0).1 *ᵥ (Optimization.reluSpec ![P, M, Q]).evalPrefix θ x 0) m + (θ 0).2 m) at hev
    rw [hev, hact, h0]
    rfl
  ext q
  have hreal := congrFun ((Optimization.reluSpec ![P, M, Q]).realize_succ θ x) q
  change (Optimization.reluSpec ![P, M, Q]).realize θ x q =
    ((θ (Fin.last 1)).1 *ᵥ (Optimization.reluSpec ![P, M, Q]).evalPrefix θ x 1) q +
      (θ (Fin.last 1)).2 q at hreal
  rw [hreal, h1]
  rfl

/-- Every 1-hidden-layer ReLU neural network is globally continuous on `Fin P → ℝ`. -/
public theorem continuous_oneHiddenLayerNN {P M Q : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (Wo : Matrix (Fin Q) (Fin M) ℝ) (bo : Fin Q → ℝ) :
    Continuous (oneHiddenLayerNN W b Wo bo) := by
  have heq : oneHiddenLayerNN W b Wo bo =
      fun x ↦ (Optimization.reluSpec ![P, M, Q]).realize (oneHiddenParams W b Wo bo) x :=
    funext (oneHiddenLayerNN_eq_realize W b Wo bo)
  rw [heq]
  exact Optimization.continuous_realize_relu ![P, M, Q] (oneHiddenParams W b Wo bo)

/-- Polytope point encoder `C(x) = 𝟙(W x + b ≥ 0)` for a 1-hidden-layer ReLU NN. -/
@[expose]
public noncomputable def oneHiddenCode {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (x : Fin P → ℝ) : Fin M → Bool :=
  Optimization.encodeHalfspaces (fun m ↦ W m) b x

public lemma oneHiddenCode_def {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (x : Fin P → ℝ) :
    oneHiddenCode W b x = Optimization.encodeHalfspaces (fun m ↦ W m) b x := rfl

@[simp, grind =]
public lemma oneHiddenCode_apply {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (x : Fin P → ℝ) (m : Fin M) :
    oneHiddenCode W b x m = decide (0 ≤ (W *ᵥ x + b) m) := rfl

/-- Local polytope `R_c` defined by the `M` halfspaces of a 1-hidden-layer ReLU NN. -/
@[expose]
public def oneHiddenPolytope {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (c : Fin M → Bool) : Set (Fin P → ℝ) :=
  Optimization.signPolytope (fun m ↦ W m) b c

public lemma oneHiddenPolytope_def {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (c : Fin M → Bool) :
    oneHiddenPolytope W b c = Optimization.signPolytope (fun m ↦ W m) b c := rfl

@[simp, grind =]
public theorem mem_oneHiddenPolytope_iff {P M : ℕ} {W : Matrix (Fin M) (Fin P) ℝ}
    {b : Fin M → ℝ} {c : Fin M → Bool} {x : Fin P → ℝ} :
    x ∈ oneHiddenPolytope W b c ↔
      ∀ m, (c m = true → 0 ≤ (W *ᵥ x + b) m) ∧ (c m = false → (W *ᵥ x + b) m ≤ 0) := by
  simp only [oneHiddenPolytope_def, Optimization.mem_signPolytope_iff_branch]
  rfl

public theorem convex_oneHiddenPolytope {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (c : Fin M → Bool) :
    Convex ℝ (oneHiddenPolytope W b c) :=
  Optimization.convex_signPolytope (fun m ↦ W m) b c

public theorem isClosed_oneHiddenPolytope {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ)
    (c : Fin M → Bool) :
    IsClosed (oneHiddenPolytope W b c) :=
  Optimization.isClosed_signPolytope (fun m ↦ W m) b c

public theorem mem_oneHiddenPolytope_oneHiddenCode {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (x : Fin P → ℝ) :
    x ∈ oneHiddenPolytope W b (oneHiddenCode W b x) :=
  Optimization.mem_signPolytope_encodeHalfspaces (fun m ↦ W m) b x

public theorem iUnion_oneHiddenPolytope_eq_univ {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) :
    (⋃ c : Fin M → Bool, oneHiddenPolytope W b c) = univ :=
  Optimization.iUnion_signPolytope_eq_univ (fun m ↦ W m) b

/-- Interior uniqueness of binary activation coding: if `x` lies off all partitioning hyperplanes
`(W *ᵥ x + b) m ≠ 0`, then `oneHiddenCode W b x` is the unique code whose polytope contains `x`.
-/
public theorem oneHiddenCode_unique_of_strict {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) {x : Fin P → ℝ} (hstrict : ∀ m, (W *ᵥ x + b) m ≠ 0)
    {c : Fin M → Bool} (hx : x ∈ oneHiddenPolytope W b c) :
    c = oneHiddenCode W b x := by
  rw [mem_oneHiddenPolytope_iff] at hx
  ext m
  rcases hx m with ⟨ht, hf⟩
  cases hcm : c m
  · have hle := hf hcm
    have hlt : (W *ᵥ x + b) m < 0 := lt_of_le_of_ne hle (hstrict m)
    rw [oneHiddenCode_apply]
    exact (decide_eq_false (not_le.mpr hlt)).symm
  · have hge := ht hcm
    rw [oneHiddenCode_apply]
    exact (decide_eq_true hge).symm

/-- Zero-masked hidden weight matrix `W̃_c` obtained by zeroing rows where `c m = false`. -/
@[expose]
public def oneHiddenMaskedWeight {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ) (c : Fin M → Bool) :
    Matrix (Fin M) (Fin P) ℝ :=
  Optimization.maskRows W c

public lemma oneHiddenMaskedWeight_def {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (c : Fin M → Bool) :
    oneHiddenMaskedWeight W c = Optimization.maskRows W c := rfl

@[simp, grind =]
public lemma oneHiddenMaskedWeight_apply {P M : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (c : Fin M → Bool) (m : Fin M) (p : Fin P) :
    oneHiddenMaskedWeight W c m p = if c m then W m p else 0 := rfl

/-- Zero-masked hidden bias vector `b̃_c` obtained by zeroing coordinates where `c m = false`. -/
@[expose]
public def oneHiddenMaskedBias {M : ℕ} (b : Fin M → ℝ) (c : Fin M → Bool) : Fin M → ℝ :=
  Optimization.maskVec b c

public lemma oneHiddenMaskedBias_def {M : ℕ} (b : Fin M → ℝ) (c : Fin M → Bool) :
    oneHiddenMaskedBias b c = Optimization.maskVec b c := rfl

@[simp, grind =]
public lemma oneHiddenMaskedBias_apply {M : ℕ} (b : Fin M → ℝ) (c : Fin M → Bool) (m : Fin M) :
    oneHiddenMaskedBias b c m = if c m then b m else 0 := rfl

/-- On `oneHiddenPolytope W b c`, ReLU reduces to the zero-masked affine transformation. -/
public theorem relu_preact_eq_masked_of_mem_oneHiddenPolytope {P M : ℕ}
    (W : Matrix (Fin M) (Fin P) ℝ) (b : Fin M → ℝ) (c : Fin M → Bool) {x : Fin P → ℝ}
    (hx : x ∈ oneHiddenPolytope W b c) :
    (fun m ↦ Real.relu ((W *ᵥ x + b) m)) =
      oneHiddenMaskedWeight W c *ᵥ x + oneHiddenMaskedBias b c :=
  Optimization.maskRows_mulVec_add_maskVec W b c x hx

/-- Local linear output weight matrix `Ŵ^o_c = W^o W̃_c` for a 1-hidden-layer ReLU NN. -/
@[expose]
public def oneHiddenOutWeight {P M Q : ℕ} (Wo : Matrix (Fin Q) (Fin M) ℝ)
    (W : Matrix (Fin M) (Fin P) ℝ) (c : Fin M → Bool) : Matrix (Fin Q) (Fin P) ℝ :=
  Wo * oneHiddenMaskedWeight W c

public lemma oneHiddenOutWeight_def {P M Q : ℕ} (Wo : Matrix (Fin Q) (Fin M) ℝ)
    (W : Matrix (Fin M) (Fin P) ℝ) (c : Fin M → Bool) :
    oneHiddenOutWeight Wo W c = Wo * oneHiddenMaskedWeight W c := rfl

/-- Local linear output bias vector `b̂^o_c = W^o b̃_c + b^o` for a 1-hidden-layer ReLU NN. -/
@[expose]
public def oneHiddenOutBias {M Q : ℕ} (Wo : Matrix (Fin Q) (Fin M) ℝ) (b : Fin M → ℝ)
    (bo : Fin Q → ℝ) (c : Fin M → Bool) : Fin Q → ℝ :=
  Wo *ᵥ oneHiddenMaskedBias b c + bo

public lemma oneHiddenOutBias_def {M Q : ℕ} (Wo : Matrix (Fin Q) (Fin M) ℝ) (b : Fin M → ℝ)
    (bo : Fin Q → ℝ) (c : Fin M → Bool) :
    oneHiddenOutBias Wo b bo c = Wo *ᵥ oneHiddenMaskedBias b c + bo := rfl

/-- Exact local linear output relation `o = Ŵ^o_c x + b̂^o_c` on every 1-hidden-layer polytope
`oneHiddenPolytope W b c`. -/
public theorem oneHiddenLayerNN_eq_localLinear_of_mem {P M Q : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (Wo : Matrix (Fin Q) (Fin M) ℝ) (bo : Fin Q → ℝ) (c : Fin M → Bool)
    {x : Fin P → ℝ} (hx : x ∈ oneHiddenPolytope W b c) :
    oneHiddenLayerNN W b Wo bo x =
      oneHiddenOutWeight Wo W c *ᵥ x + oneHiddenOutBias Wo b bo c := by
  rw [oneHiddenLayerNN_def, relu_preact_eq_masked_of_mem_oneHiddenPolytope W b c hx]
  rw [mulVec_add, mulVec_mulVec]
  exact add_assoc _ _ _

/-- Continuity of local linear models across polytope boundaries: on any intersection
`oneHiddenPolytope W b c₁ ∩ oneHiddenPolytope W b c₂`, the two affine output models agree. -/
public theorem oneHidden_localLinear_eq_on_inter {P M Q : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (Wo : Matrix (Fin Q) (Fin M) ℝ) (bo : Fin Q → ℝ) (c₁ c₂ : Fin M → Bool)
    {x : Fin P → ℝ} (hx₁ : x ∈ oneHiddenPolytope W b c₁) (hx₂ : x ∈ oneHiddenPolytope W b c₂) :
    oneHiddenOutWeight Wo W c₁ *ᵥ x + oneHiddenOutBias Wo b bo c₁ =
      oneHiddenOutWeight Wo W c₂ *ᵥ x + oneHiddenOutBias Wo b bo c₂ := by
  rw [← oneHiddenLayerNN_eq_localLinear_of_mem W b Wo bo c₁ hx₁]
  exact oneHiddenLayerNN_eq_localLinear_of_mem W b Wo bo c₂ hx₂

/-- Canonical lift from 1-hidden-layer codes `Fin M → Bool` to `Optimization.ReluCode ![P, M, Q]`.
-/
@[expose]
public def oneHiddenToReluCode {P M Q : ℕ} (c : Fin M → Bool) :
    Optimization.ReluCode ![P, M, Q] :=
  fun k j ↦
    have hk : k.1 = 0 := Fin.val_eq_zero k
    have hdim : ![P, M, Q] ⟨min (k.1 + 1) (1 + 1), Nat.lt_succ_of_le (min_le_right _ _)⟩ = M := by
      simp
    c ⟨j.1, lt_of_lt_of_eq j.2 hdim⟩

/-- Equivalence between `Fin M → Bool` and `Optimization.ReluCode ![P, M, Q]`. -/
@[expose]
public def oneHiddenCodeEquiv (P M Q : ℕ) :
    (Fin M → Bool) ≃ Optimization.ReluCode ![P, M, Q] where
  toFun := oneHiddenToReluCode
  invFun r j := r 0 ⟨j.1, j.2⟩
  left_inv c := by ext j; rfl
  right_inv r := by
    ext k j
    have hk : k = 0 := Fin.ext (Fin.val_eq_zero k)
    subst hk
    rfl

@[simp, grind =]
public lemma oneHiddenCodeEquiv_apply (P M Q : ℕ) (c : Fin M → Bool) :
    oneHiddenCodeEquiv P M Q c = oneHiddenToReluCode c := rfl

@[simp, grind =]
public lemma oneHiddenCodeEquiv_symm_apply (P M Q : ℕ) (r : Optimization.ReluCode ![P, M, Q])
    (j : Fin M) :
    (oneHiddenCodeEquiv P M Q).symm r j = r 0 ⟨j.1, j.2⟩ := rfl

@[simp]
public lemma lastCode_oneHiddenToReluCode {P M Q : ℕ} (c : Fin M → Bool) :
    Optimization.lastCode (by decide : 0 + 1 ≤ 1 + 1) (oneHiddenToReluCode (P := P) (Q := Q) c) =
      fun j ↦ c ⟨j.1, lt_of_lt_of_eq j.isLt (by simp)⟩ := by
  ext j
  rfl

/-- Equivalence between `oneHiddenPolytope` and the `L = 1` hierarchical `localPolytope`. -/
public theorem oneHiddenPolytope_eq_localPolytope {P M Q : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (Wo : Matrix (Fin Q) (Fin M) ℝ) (bo : Fin Q → ℝ)
    (c : Fin M → Bool) :
    oneHiddenPolytope W b c =
      Optimization.localPolytope ![P, M, Q] (oneHiddenParams W b Wo bo) 1 le_rfl
        (oneHiddenToReluCode c) := by
  rw [Optimization.localPolytope_succ, Optimization.localPolytope_zero, univ_inter,
    lastCode_oneHiddenToReluCode]
  rfl

/-- Equivalence between `oneHiddenOutWeight` and `Optimization.localOutWeight` for `L = 1`. -/
public theorem oneHiddenOutWeight_eq_localOutWeight {P M Q : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (Wo : Matrix (Fin Q) (Fin M) ℝ) (bo : Fin Q → ℝ)
    (c : Fin M → Bool) :
    oneHiddenOutWeight Wo W c =
      Optimization.localOutWeight ![P, M, Q] (oneHiddenParams W b Wo bo)
        (oneHiddenToReluCode c) := by
  ext i j
  rfl

/-- Equivalence between `oneHiddenOutBias` and `Optimization.localOutBias` for `L = 1`. -/
public theorem oneHiddenOutBias_eq_localOutBias {P M Q : ℕ} (W : Matrix (Fin M) (Fin P) ℝ)
    (b : Fin M → ℝ) (Wo : Matrix (Fin Q) (Fin M) ℝ) (bo : Fin Q → ℝ)
    (c : Fin M → Bool) :
    oneHiddenOutBias Wo b bo c =
      Optimization.localOutBias ![P, M, Q] (oneHiddenParams W b Wo bo)
        (oneHiddenToReluCode c) := by
  ext q
  rfl

end OneHiddenLayer

section Multilayer

/-- Base case `(Ŵ¹, b̂¹) = (W¹, b¹)` of the recursive hierarchical effective affine system. -/
public theorem multilayer_eff_base {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (p : Optimization.ReluPrefixCode d 0) :
    Optimization.effWeight d θ 0 (Nat.zero_le L) p =
        Optimization.layerWeight d θ 0 (Nat.zero_le L) ∧
      Optimization.effBias d θ 0 (Nat.zero_le L) p =
        Optimization.layerBias d θ 0 (Nat.zero_le L) :=
  ⟨rfl, rfl⟩

/-- Recursive step expressing `(Ŵ^{l+1}, b̂^{l+1})` via the zero-masked matrix and bias at level
`l`. -/
public theorem multilayer_eff_step {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) {l : ℕ} (hl : l + 1 ≤ L)
    (p : Optimization.ReluPrefixCode d (l + 1)) :
    Optimization.effWeight d θ (l + 1) hl p =
        Optimization.layerWeight d θ (l + 1) hl * Optimization.maskedWeight d θ l hl p ∧
      Optimization.effBias d θ (l + 1) hl p =
        Optimization.layerWeight d θ (l + 1) hl *ᵥ Optimization.maskedBias d θ l hl p +
          Optimization.layerBias d θ (l + 1) hl :=
  ⟨Optimization.effWeight_succ d θ hl p, Optimization.effBias_succ d θ hl p⟩

/-- Recursive hierarchical polytope step at level `l + 1 ≤ L`. -/
public theorem multilayer_localPolytope_step {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) {l : ℕ} (hl : l + 1 ≤ L)
    (p : Optimization.ReluPrefixCode d (l + 1)) :
    Optimization.localPolytope d θ (l + 1) hl p =
      Optimization.localPolytope d θ l (Nat.le_of_succ_le hl) (Optimization.initCode p) ∩
        Optimization.signPolytope
          (fun i ↦ Optimization.effWeight d θ l (Nat.le_of_succ_le hl)
            (Optimization.initCode p) i)
          (Optimization.effBias d θ l (Nat.le_of_succ_le hl) (Optimization.initCode p))
          (Optimization.lastCode (Nat.succ_le_succ (Nat.le_of_succ_le hl)) p) :=
  Optimization.localPolytope_succ d θ hl p

/-- Local linear output model on any level-`L` local polytope. -/
public theorem multilayer_local_linear_model {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (c : Optimization.ReluCode d)
    {x : Fin (d 0) → ℝ} (hx : x ∈ Optimization.localPolytope d θ L le_rfl c) :
    (Optimization.reluSpec d).realize θ x =
      Optimization.localOutWeight d θ c *ᵥ x + Optimization.localOutBias d θ c :=
  Optimization.realize_eq_localOut_of_mem_localPolytope d θ c hx

/-- Continuity across adjacent/shared boundaries: two level-`L` local linear models agree on
every point of their intersection. -/
public theorem multilayer_localLinear_eq_on_inter {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) (c₁ c₂ : Optimization.ReluCode d)
    {x : Fin (d 0) → ℝ} (hx₁ : x ∈ Optimization.localPolytope d θ L le_rfl c₁)
    (hx₂ : x ∈ Optimization.localPolytope d θ L le_rfl c₂) :
    Optimization.localOutWeight d θ c₁ *ᵥ x + Optimization.localOutBias d θ c₁ =
      Optimization.localOutWeight d θ c₂ *ᵥ x + Optimization.localOutBias d θ c₂ := by
  rw [← Optimization.realize_eq_localOut_of_mem_localPolytope d θ c₁ hx₁]
  exact Optimization.realize_eq_localOut_of_mem_localPolytope d θ c₂ hx₂

/-- Full ambient space partition by level-`L` local polytopes. -/
public theorem iUnion_localPolytope_eq_univ {L : ℕ} (d : Fin (L + 2) → ℕ)
    (θ : (Optimization.reluSpec d).Parameters) :
    (⋃ c : Optimization.ReluCode d, Optimization.localPolytope d θ L le_rfl c) = univ := by
  ext x
  simp only [mem_iUnion, mem_univ, iff_true]
  exact ⟨Optimization.encodeRelu d θ x, Optimization.mem_localPolytope_encodeRelu d θ x⟩

end Multilayer

section BoundariesAndAdjacency

/-- Flipped-inequality sufficiency for redundancy: if flipping the `m`-th inequality yields an
empty set, then `g m` is redundant. -/
public theorem redundantIneq_of_flipped_empty {E ι : Type*} (g : ι → E → ℝ) (m : ι)
    (hflip : {x | (∀ k, k ≠ m → g k x ≤ 0) ∧ 0 ≤ g m x} = ∅) :
    Optimization.IsRedundantIneq g m :=
  Optimization.isRedundantIneq_of_flipped_empty hflip

/-- Duplicate-constraint sharpness: a redundant inequality in a nonempty system need not have an
empty flipped-inequality set. -/
public theorem exists_redundant_not_flipped_empty :
    ∃ (g : Fin 2 → ℝ → ℝ),
      (Optimization.ineqSet g).Nonempty ∧
      Optimization.IsRedundantIneq g 0 ∧
      {x | (∀ k, k ≠ 0 → g k x ≤ 0) ∧ 0 ≤ g 0 x}.Nonempty :=
  Optimization.exists_isRedundantIneq_not_flipped_empty

/-- Flipped inequality set `R̂_m = {x | (∀ k ≠ m, g_k(x) ≤ 0) ∧ 0 ≤ g_m(x)}`. -/
@[expose]
public def flippedIneqSet {E ι : Type*} (g : ι → E → ℝ) (m : ι) : Set E :=
  {x | (∀ k, k ≠ m → g k x ≤ 0) ∧ 0 ≤ g m x}

public lemma flippedIneqSet_def {E ι : Type*} (g : ι → E → ℝ) (m : ι) :
    flippedIneqSet g m = {x | (∀ k, k ≠ m → g k x ≤ 0) ∧ 0 ≤ g m x} := rfl

@[simp, grind =]
public lemma mem_flippedIneqSet_iff {E ι : Type*} {g : ι → E → ℝ} {m : ι} {x : E} :
    x ∈ flippedIneqSet g m ↔ (∀ k, k ≠ m → g k x ≤ 0) ∧ 0 ≤ g m x := Iff.rfl

/-- Hyperplane `g_m(x) = 0` is a boundary of nonempty `ineqSet g` when `flippedIneqSet g m` is
nonempty. -/
@[expose]
public def IsConstraintBoundary {E ι : Type*} (g : ι → E → ℝ) (m : ι) : Prop :=
  (Optimization.ineqSet g).Nonempty ∧ (flippedIneqSet g m).Nonempty

@[simp, grind =]
public theorem isConstraintBoundary_iff {E ι : Type*} (g : ι → E → ℝ) (m : ι) :
    IsConstraintBoundary g m ↔
      (Optimization.ineqSet g).Nonempty ∧ (flippedIneqSet g m).Nonempty := Iff.rfl

/-- Set `R'` is one-adjacent to `ineqSet g` when `R' = flippedIneqSet g m` for some boundary index
`m`. -/
@[expose]
public def IsConstraintOneAdjacent {E ι : Type*} (g : ι → E → ℝ) (R' : Set E) : Prop :=
  ∃ m, IsConstraintBoundary g m ∧ R' = flippedIneqSet g m

@[simp, grind =]
public theorem isConstraintOneAdjacent_iff {E ι : Type*} (g : ι → E → ℝ) (R' : Set E) :
    IsConstraintOneAdjacent g R' ↔ ∃ m, IsConstraintBoundary g m ∧ R' = flippedIneqSet g m :=
  Iff.rfl

/-- Specialization of `flippedIneqSet` to sign-code polyhedra: flipping inequality `m` in
`Optimization.signedAffine w b c` coincides with `Optimization.signPolytope w b (flipBit c m)`. -/
public theorem flippedIneqSet_signedAffine_eq {P : ℕ} {ι : Type*} [DecidableEq ι]
    (w : ι → Fin P → ℝ) (b : ι → ℝ) (c : ι → Bool) (m : ι) :
    flippedIneqSet (Optimization.signedAffine w b c) m =
      Optimization.signPolytope w b (Optimization.flipBit c m) := by
  ext x
  simp only [mem_flippedIneqSet_iff, Optimization.mem_signPolytope_iff]
  refine ⟨fun ⟨hne, h0⟩ k ↦ ?_, fun hx ↦ ⟨fun k hk ↦ ?_, ?_⟩⟩
  · by_cases hkm : k = m
    · subst hkm
      rw [Optimization.signedAffine_flipBit_self]
      linarith
    · rw [Optimization.signedAffine_flipBit_ne w b c hkm]
      exact hne k hkm
  · have hxk := hx k
    rwa [Optimization.signedAffine_flipBit_ne w b c hk] at hxk
  · have hxm := hx m
    rw [Optimization.signedAffine_flipBit_self] at hxm
    linarith

/-- Equivalence between `IsConstraintBoundary` on `signedAffine w b c` and
`Optimization.IsBoundaryHyperplane w b c m`. -/
public theorem isConstraintBoundary_signedAffine_iff {P : ℕ} {ι : Type*} [DecidableEq ι]
    (w : ι → Fin P → ℝ) (b : ι → ℝ) (c : ι → Bool) (m : ι) :
    IsConstraintBoundary (Optimization.signedAffine w b c) m ↔
      Optimization.IsBoundaryHyperplane w b c m := by
  rw [isConstraintBoundary_iff, Optimization.isBoundaryHyperplane_iff,
    Optimization.signPolytope_def, flippedIneqSet_signedAffine_eq]

/-- Equivalence between `IsConstraintOneAdjacent` on `signedAffine w b c` and
`Optimization.IsOneAdjacentIn w b univ`. -/
public theorem isOneAdjacent_signedAffine_iff {P : ℕ} {ι : Type*} [DecidableEq ι]
    (w : ι → Fin P → ℝ) (b : ι → ℝ) (c c' : ι → Bool) :
    (∃ m, c' = Optimization.flipBit c m ∧
      IsConstraintBoundary (Optimization.signedAffine w b c) m) ↔
      Optimization.IsOneAdjacentIn w b univ c c' := by
  rw [Optimization.isOneAdjacentIn_iff]
  refine ⟨fun ⟨m, hm, hb⟩ ↦ ?_, fun ⟨hc, hc', m, hm⟩ ↦ ?_⟩
  · rw [isConstraintBoundary_signedAffine_iff, Optimization.isBoundaryHyperplane_iff] at hb
    refine ⟨?_, ?_, m, hm⟩
    · simpa using hb.1
    · rw [hm]
      simpa using hb.2
  · refine ⟨m, hm, ?_⟩
    rw [isConstraintBoundary_signedAffine_iff, Optimization.isBoundaryHyperplane_iff]
    rw [hm] at hc'
    exact ⟨by simpa using hc, by simpa using hc'⟩

/-- Two nonempty level-2 polytopes lying in different level-1 polytopes can share a boundary
point without being level-2 one-adjacent. -/
public theorem exists_nonLevelOneAdjacent_boundary_sharing :
    let d : Fin 4 → ℕ := fun _ ↦ 1
    ∃ (θ : (Optimization.reluSpec d).Parameters) (p q : Optimization.ReluPrefixCode d 2),
      (Optimization.localPolytope d θ 2 le_rfl p).Nonempty ∧
      (Optimization.localPolytope d θ 2 le_rfl q).Nonempty ∧
      (Optimization.localPolytope d θ 2 le_rfl p ∩
        Optimization.localPolytope d θ 2 le_rfl q).Nonempty ∧
      ¬ Optimization.IsLevelOneAdjacent d θ (by decide : 1 + 1 ≤ 2) univ p q := by
  intro d
  let W0 : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
  let b0 : Fin 1 → ℝ := ![0]
  let W1 : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
  let b1 : Fin 1 → ℝ := ![0]
  let W2 : Matrix (Fin 1) (Fin 1) ℝ := ![![1]]
  let b2 : Fin 1 → ℝ := ![0]
  let θ : (Optimization.reluSpec d).Parameters := fun i ↦
    match i with
    | ⟨0, _⟩ => (W0, b0)
    | ⟨1, _⟩ => (W1, b1)
    | ⟨2, _⟩ => (W2, b2)
  let p : Optimization.ReluPrefixCode d 2 := fun k _ ↦ if k.1 = 0 then false else true
  let q : Optimization.ReluPrefixCode d 2 := fun k _ ↦ if k.1 = 0 then true else true
  have hp_bit0 : Optimization.lastCode (L := 2) (by decide : 0 + 1 ≤ 2 + 1)
      (Optimization.initCode p) ⟨0, by decide⟩ = false := rfl
  have hp_bit1 : Optimization.lastCode (L := 2) (by decide : 1 + 1 ≤ 2 + 1)
      p ⟨0, by decide⟩ = true := rfl
  have hq_bit0 : Optimization.lastCode (L := 2) (by decide : 0 + 1 ≤ 2 + 1)
      (Optimization.initCode q) ⟨0, by decide⟩ = true := rfl
  have hq_bit1 : Optimization.lastCode (L := 2) (by decide : 1 + 1 ≤ 2 + 1)
      q ⟨0, by decide⟩ = true := rfl
  have hbias0_p : Optimization.effBias d θ 0 (by decide : 0 ≤ 2)
      (Optimization.initCode (Optimization.initCode p)) ⟨0, by decide⟩ = 0 := rfl
  have hbias0_q : Optimization.effBias d θ 0 (by decide : 0 ≤ 2)
      (Optimization.initCode (Optimization.initCode q)) ⟨0, by decide⟩ = 0 := rfl
  have hbias1_p : Optimization.effBias d θ 1 (by decide : 1 ≤ 2)
      (Optimization.initCode p) ⟨0, by decide⟩ = 0 := by
    rw [Optimization.effBias_succ]
    have hm : Optimization.maskedBias d θ 0 (by decide : 0 + 1 ≤ 2) (Optimization.initCode p) =
        0 := by
      ext i; fin_cases i; rfl
    rw [hm, mulVec_zero, zero_add]
    rfl
  have hbias1_q : Optimization.effBias d θ 1 (by decide : 1 ≤ 2)
      (Optimization.initCode q) ⟨0, by decide⟩ = 0 := by
    rw [Optimization.effBias_succ]
    have hm : Optimization.maskedBias d θ 0 (by decide : 0 + 1 ≤ 2) (Optimization.initCode q) =
        0 := by
      ext i; fin_cases i; rfl
    rw [hm, mulVec_zero, zero_add]
    rfl
  have hp0 : (0 : Fin 1 → ℝ) ∈ Optimization.localPolytope d θ 2 le_rfl p := by
    rw [Optimization.localPolytope_succ, Optimization.localPolytope_succ,
      Optimization.localPolytope_zero, univ_inter]
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · fin_cases m
      rw [Optimization.signedAffine_false hp_bit0, dotProduct_zero, zero_add, hbias0_p]
    · fin_cases m
      rw [Optimization.signedAffine_true hp_bit1, dotProduct_zero, zero_add, hbias1_p, neg_zero]
  have hq0 : (0 : Fin 1 → ℝ) ∈ Optimization.localPolytope d θ 2 le_rfl q := by
    rw [Optimization.localPolytope_succ, Optimization.localPolytope_succ,
      Optimization.localPolytope_zero, univ_inter]
    refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
    · fin_cases m
      rw [Optimization.signedAffine_true hq_bit0, dotProduct_zero, zero_add, hbias0_q, neg_zero]
    · fin_cases m
      rw [Optimization.signedAffine_true hq_bit1, dotProduct_zero, zero_add, hbias1_q, neg_zero]
  refine ⟨θ, p, q, ⟨0, hp0⟩, ⟨0, hq0⟩, ⟨0, hp0, hq0⟩, ?_⟩
  intro hadj
  have hinit := (Optimization.isLevelOneAdjacent_iff d θ (by decide : 1 + 1 ≤ 2) univ p q).mp hadj
  have h0 : Optimization.initCode p 0 ⟨0, by decide⟩ =
      Optimization.initCode q 0 ⟨0, by decide⟩ :=
    congrFun (congrFun hinit.1 0) ⟨0, by decide⟩
  have hp_init : Optimization.initCode p 0 ⟨0, by decide⟩ = false := rfl
  have hq_init : Optimization.initCode q 0 ⟨0, by decide⟩ = true := rfl
  rw [hp_init, hq_init] at h0
  cases h0

end BoundariesAndAdjacency

end Papers.arxiv_2111_08922
