# $\eta$-Ricci Solitons on Contact Pseudo-Metric Manifolds

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Eftekhar Asgharzadeh and Morteza Faghfouri, *$\eta$-Ricci solitons on contact pseudo-metric manifolds* (`arXiv:2103.05052v1`).

## Scope

All formalizable definitions, lemmas, propositions, theorems, corollaries, and examples from `arXiv:2103.05052v1` (`main.tex`) are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms.

Every result is stated directly on smooth finite-dimensional Hausdorff manifolds (`IsManifold I ∞ M`, `[T2Space M]`, `[FiniteDimensional ℝ E]`) equipped with a canonical pseudo-Riemannian metric (`TauCeti.Manifold.ContMDiffNondegenerateMetric`), its Levi-Civita connection (`g.leviCivitaConnection`), and a pointwise almost contact structure (`TauCeti.AlmostContactStructure`).

Four mathematical discrepancies in `arXiv:2103.05052v1` are documented in `## Formalization Notes`, each accompanied by a proof of the amended statement (and, for items 1–3, a compiling Lean counterexample on a concrete contact pseudo-metric manifold):

1. **Theorem 3.1 (timelike `ε = -1` case) & Theorem 3.3(a)**: In the timelike case `ε = -1`, the term `R(X, ξ)(𝓛_V ξ)` carries a factor of `ε` so `(𝓛_V η)(X)` cancels for both `ε = ±1`; consequently, a unified formula governs both signs and non-Killing `η`-Ricci solitons also exist when `ξ` is timelike (counterexample in `Examples.lean`: `counterexample_thm3_1_and_thm3_3a`).
2. **Example 1 (`ε = 1`, `λ - μ = 6`)**: The vector field `V` is non-Killing if and only if `λ ≠ 2` (at `λ = 2, μ = -4`, `V = 0` is Killing; proved in `example1_spacelike_soliton`).
3. **Theorem 3.5**: The theorem statement omits the non-vanishing hypothesis on the proportionality factor `f` in `V = f ξ` (which is assumed in the paper's proof); without it, `V = 0` on Blair's flat `3`-dimensional contact metric manifold yields a counterexample (`counterexample_thm3_5_zero_potential`).
4. **Lemma 3.2**: The theorem statement omits the `η`-Ricci soliton hypothesis `(g, V, λ, μ)` (leaving `λ, μ` unbound while invoking eq. (1) in the proof); adding `hsol : S.IsEtaRicciSoliton V lam mu` yields `ricciNormSq_add_eq_zero_of_isEtaEinsteinConst` in `SasakianSolitons.lean`.

## Section-to-Module Map

| Source item (`arXiv:2103.05052v1`, `main.tex`) | Module | Primary Lean declaration(s) |
|:--- |:--- |:--- |
| Section 1–2 definitions: almost contact, contact, `K`-contact, Sasakian, `η`-Einstein, `η`-Ricci soliton, gradient `η`-Ricci soliton (`main.tex:46–150`) | `Defs.lean` | `AlmostContactPseudoMetricStructure`, `IsContactPseudoMetric`, `IsKContactPseudoMetric`, `IsSasakianPseudoMetric`, `IsEtaEinstein`, `IsEtaEinsteinConst`, `IsEtaRicciSoliton`, `IsGradientEtaRicciSoliton` |
| Definition 1: `𝒟`-homothetically fixed (`main.tex:152–154`) | `Defs.lean` | `AlmostContactPseudoMetricStructure.IsDHomotheticallyFixed` |
| Section 2 contact & `K`-contact identities (`main.tex:86–101`) | `ContactBasics.lean` | `trace_hOp`, `trace_hOp_comp_φ`, `η_hOp`, `hOp_φ_eq_neg_φ_hOp`, `hOp_ξ`, `covDerivPhi_ξ`, `covDeriv_ξ_eq`, `ricciTensor_ξ_ξ`, `ricciOp_ξ_of_isKContact`, `covDeriv_ξ_eq_of_isKContact` |
| Lemma 2.1 (`main.tex:103–117`) | `SasakianSolitons.lean` | `covDerivRicciOp_ξ_of_isKContact`, `covDerivRicciOp_along_ξ_of_isKContact` |
| Section 2 Sasakian identities (`main.tex:121–122`) | `ContactBasics.lean` | `IsSasakianPseudoMetric.covDerivPhi_eq`, `IsSasakianPseudoMetric.curvatureTensor_ξ` |
| Lemma 2.2 (`main.tex:125–147`) | `ContactBasics.lean` | `IsSasakianPseudoMetric.ricciOp_comp_φ` |
| Theorem 3.1 (`main.tex:160–230`) | `SasakianSolitons.lean` | `ricciOp_eq_of_isEtaRicciSoliton`, `ricciTensor_eq_of_isEtaRicciSoliton`, `isEtaEinsteinConst_of_isEtaRicciSoliton`, `scalarCurvature_eq_of_isEtaRicciSoliton` (unified `ε = ±1` repair) and `ricciTensor_eq_of_isEtaRicciSoliton_spacelike`, `scalarCurvature_eq_of_isEtaRicciSoliton_spacelike` (`ε = 1`) |
| Lemma 3.2 (`main.tex:234–267`) | `SasakianSolitons.lean` | `ricciNormSq_add_eq_zero_of_isEtaEinsteinConst` |
| Theorem 3.3 (`main.tex:269–313`) | `SasakianSolitons.lean` | `isKillingField_iff_of_isEtaRicciSoliton`, `dHomotheticallyFixed_and_lieDerivPhi_eq_zero_of_not_isKillingField` (unified `ε = ±1` repair), `dHomotheticallyFixed_and_lieDerivPhi_eq_zero_of_not_isKillingField_spacelike` (part (b)) |
| Example 1 (`main.tex:314–320`) | `Examples.lean` | `example1Metric`, `example1Structure`, `example1_isSasakian`, `example1_ricciTensor`, `example1_isDHomotheticallyFixed`, `example1Vec`, `example1_spacelike_soliton`, `example1_timelike_paperVec_iff` |
| Proposition 3.4 (`main.tex:321–341`) | `GradientAndCollinear.lean` | `isEtaEinsteinConst_of_isKContact_isGradientEtaRicciSoliton`, `param_eq_of_isKContact_isGradientEtaRicciSoliton`, `isEtaEinsteinConst_and_param_eq_of_isKContact_isGradientEtaRicciSoliton` |
| Theorem 3.5 (`main.tex:344–389`) | `GradientAndCollinear.lean` | `isKContact_and_isEtaEinsteinConst_of_collinear_ξ`, `isKContact_and_isEtaEinsteinConst_and_param_eq_of_collinear_ξ`, `isKContact_and_isEtaEinsteinConst_of_collinear_ξ_connected` |
| Section 4 `(κ, μ)`-contact definition & formulas (eqs. (43)–(48), `main.tex:391–409`) | `Defs.lean`, `KappaMuBasics.lean`, `KappaMuCurvature.lean` | `IsKappaMuContactPseudoMetric`, `hOp_sq`, `ricciOp_ξ`, `covDerivHOp_ξ`, `ricciOp_eq`, `ricciTensor_eq`, `scalarCurvature_eq` |
| Lemma 4.1 (`main.tex:411–450`, eq. (49)) | `KappaMuSolitons.lean` | `IsKappaMuContactPseudoMetric.param_relation_of_isGradientEtaRicciSoliton` |
| Theorem 4.2 (`main.tex:451–483`) | `KappaMuSolitons.lean` | `IsKappaMuContactPseudoMetric.classification_of_isGradientEtaRicciSoliton` |
| Corollary 1 (`main.tex:484–486`) | `KappaMuSolitons.lean` | `IsKappaMuContactPseudoMetric.kappa_and_mu_eq_zero_of_isGradientRicciSoliton`, `IsKappaMuContactPseudoMetric.curvatureTensor_ξ_eq_zero_of_isGradientRicciSoliton` |
| Concrete manifold instantiations | `KappaMuSolitons.lean` | `intendedDomain_section3_example1_spacelike`, `intendedDomain_section3_example1_timelike`, `intendedDomain_prop3_4_and_thm3_5_example1`, `intendedDomain_section4_blair` |

Supporting modules:

- `PhiBasis.lean`: pointwise pseudo-orthonormal `φ`-basis construction (`exists_pseudoOrthonormalPhiBasis`).
- `YanoCalculus.lean`: pseudo-Riemannian Lie derivative identities for connections, curvature, Ricci tensor, scalar curvature, and `dη`.

## Formalization Notes

The following mathematical discrepancies were found while formalizing Eftekhar Asgharzadeh and Morteza Faghfouri, *$\eta$-Ricci solitons on contact pseudo-metric manifolds*, `arXiv:2103.05052v1` (`main.tex`, submitted 2021-03-08). Each item below is backed by a compiling Lean counterexample on a concrete contact pseudo-metric manifold satisfying all standing assumptions of the paper, together with a proof of the amended result under standard Lean axioms.

---

### 1. Theorem 3.1 (eqs. (18)–(19)) and Theorem 3.3(a): Timelike Reeb Field (`ε = -1`)

- **Source location**: `arXiv:2103.05052v1`, `main.tex:160–168` (Theorem 3.1, eqs. (18)–(19)), `main.tex:217` (eq. (26)), `main.tex:221–229` (eq. (28)), and `main.tex:269–278` (Theorem 3.3(a)).
- **Note**: In the proof of Theorem 3.1, Lie-differentiating $R(X, \xi)\xi = X - \eta(X)\xi$ along $V$ yields
  $$(\mathsterling_V R)(X, \xi)\xi + R(X, \mathsterling_V \xi)\xi + R(X, \xi)(\mathsterling_V \xi) = -(\mathsterling_V \eta)(X)\xi - \eta(X)\mathsterling_V\xi.$$
  Using the Sasakian curvature identity $R(X, Y)\xi = \eta(Y)X - \eta(X)Y$ and the pair/skew symmetries of the Riemann curvature tensor,
  $$g(R(X, \xi)W, Y) = g(R(Y, W)\xi, X) = \eta(W)g(Y, X) - \eta(Y)g(W, X).$$
  Since $\eta(Y) = \epsilon g(\xi, Y)$, this gives $R(X, \xi)W = \eta(W)X - \epsilon g(X, W)\xi$, which carries a factor of $\epsilon$ on the $g(X, W)\xi$ term. Combining this with eq. (26) (`main.tex:217`, $\epsilon(\mathsterling_V \eta)(X) - g(X, \mathsterling_V \xi) + 2(2n + \lambda\epsilon + \mu)\eta(X) = 0$) cancels the $(\mathsterling_V \eta)(X)\xi$ term for **both** $\epsilon = 1$ and $\epsilon = -1$ (since $\epsilon^2 = 1$). In eq. (28) (`main.tex:222`), the missing $\epsilon$ factor produced a spurious $\frac{\epsilon - 1}{4}((\mathsterling_V \eta)X)\xi$ term that vanishes when $\epsilon = 1$ but alters the $\eta \otimes \eta$ coefficient of $\Ric$ and the scalar curvature $r$ when $\epsilon = -1$. The downstream deduction in Theorem 3.3(a) (`main.tex:272, 277`) that every $\eta$-Ricci soliton with timelike $\xi$ must have a Killing potential vector field $V$ relies on the altered $\epsilon = -1$ formula of eq. (18) and does not hold in general.
- **Counterexample**: On the 3-dimensional ($n = 1$) timelike ($\epsilon = -1$) Sasakian pseudo-metric manifold $(\mathbb{R}^3, \varphi, \xi, \eta, g)$ of Example 1 (`main.tex:314–320`), the smooth vector field
  $$W = x\frac{\partial}{\partial x} + y\frac{\partial}{\partial y} + 2z\frac{\partial}{\partial z}$$
  with $\lambda = -3$ and $\mu = -3$ satisfies $\mathsterling_W g + 2\Ric + 2\lambda g + 2\mu\,\eta\otimes\eta = 0$, while:
  1. $W$ is **not** a Killing vector field (at $0$, $(\mathsterling_W g)(\partial_x, \partial_x) = \frac{1}{2} \neq 0$), contradicting Theorem 3.3(a);
  2. $\Ric(\xi, \xi) = 2$, whereas eq. (18) (`main.tex:164`) evaluates to $1 \neq 2$;
  3. $r = 2$, whereas eq. (19) (`main.tex:165`) evaluates to $3 \neq 2$.

  Formalized in `Papers/arxiv-2103.05052/Examples.lean` as `counterexample_thm3_1_and_thm3_3a`.
- **Amended statements**: For **both** $\epsilon = \pm 1$ on any $(2n + 1)$-dimensional Sasakian pseudo-metric manifold admitting an $\eta$-Ricci soliton $(g, V, \lambda, \mu)$:
  1. $\Ric = \bigl(n\epsilon + \frac{\mu\epsilon - \lambda}{2}\bigr)g + \bigl(n + \frac{\lambda\epsilon - \mu}{2}\bigr)\eta \otimes \eta$ and $r = 2n^2\epsilon + n(\mu\epsilon - \lambda + 2\epsilon)$ (`ricciTensor_eq_of_isEtaRicciSoliton`, `scalarCurvature_eq_of_isEtaRicciSoliton` in `SasakianSolitons.lean`, reducing to eqs. (18)–(19) when $\epsilon = 1$).
  2. $V$ is a Killing vector field if and only if $\epsilon\lambda + \mu + 2n = 0$ (`isKillingField_iff_of_isEtaRicciSoliton`).
  3. If $n > 0$ and $V$ is not Killing, then $\epsilon\lambda - \mu = 2n + 4$, $\Ric = -2\epsilon g + 2(n + 1)\eta \otimes \eta$ (so $M$ is $\mathcal{D}$-homothetically fixed), and $\mathsterling_V\varphi = 0$ (`dHomotheticallyFixed_and_lieDerivPhi_eq_zero_of_not_isKillingField`).

---

### 2. Example 1 (Spacelike Case, `λ = 2, μ = -4` Boundary Point)

- **Source location**: `arXiv:2103.05052v1`, `main.tex:314–320` (Example 1, specifically `main.tex:319`).
- **Note**: For $\epsilon = 1$ (spacelike $\xi$) and $\lambda - \mu = 6$, the paper states that $(g, V, \lambda, \mu)$ is an $\eta$-Ricci soliton, $\mathsterling_V\varphi = 0$, and "$V$ is not a Killing vector field." Substituting $\epsilon = 1$ and $\mu = \lambda - 6$ into the paper's formula (`main.tex:317`) gives
  $$V = (2 - \lambda)x\frac{\partial}{\partial x} + (2 - \lambda)y\frac{\partial}{\partial y} + 2(2 - \lambda)z\frac{\partial}{\partial z},$$
  which vanishes identically when $\lambda = 2$ (and $\mu = -4$). At $(\lambda, \mu) = (2, -4)$, $V = 0$ is a Killing vector field.
- **Counterexample and repaired characterization**: Formalized in `Papers/arxiv-2103.05052/Examples.lean` as `example1_spacelike_soliton`, which proves that for $\epsilon = 1$ and $\lambda - \mu = 6$, $(g, V, \lambda, \mu)$ is an $\eta$-Ricci soliton with $\mathsterling_V\varphi = 0$, and $V$ is non-Killing **if and only if** $\lambda \neq 2$.

---

### 3. Theorem 3.5: Omitted Non-Vanishing Hypothesis on the Proportionality Function

- **Source location**: `arXiv:2103.05052v1`, `main.tex:344–346` (Theorem 3.5 statement) vs. `main.tex:348` (proof).
- **Note**: Theorem 3.5 states that if a contact pseudo-metric manifold admits an $\eta$-Ricci soliton $(g, V, \lambda, \mu)$ with $V$ pointwise collinear with $\xi$ and $Q\varphi = \varphi Q$, then $M$ is an $\eta$-Einstein $K$-contact pseudo-metric manifold with $\Ric = -\lambda g - \mu\eta\otimes\eta$ and $-\epsilon\lambda - \mu = 2n$. The proof immediately writes *"Let $V = f\xi$, where $f$ is a non-zero smooth function on the manifold $M$"* (`main.tex:348`) and later divides out $f$ to deduce $\mathsterling_\xi g = 0$. Without a non-vanishing hypothesis on $f$ (allowing $V = 0 \cdot \xi = 0$), the $K$-contact conclusion and the parameter identity $-\epsilon\lambda - \mu = 2n$ fail.
- **Counterexample**: On Blair's flat $3$-dimensional ($n = 1$) Riemannian contact metric manifold $(\mathbb{R}^3, \varphi, \xi, \eta, g)$ (`blairMetric`, `blairStructure` in `Examples.lean`), the metric is flat ($\Ric = 0$, $Q = 0$, so $Q\varphi = \varphi Q$ holds trivially), and $V = 0 \cdot \xi = 0$ defines an $\eta$-Ricci soliton with $\lambda = 0, \mu = 0$ that is collinear with $\xi$. However, $\xi$ is not a Killing vector field (so the manifold is not $K$-contact) and $-\epsilon\lambda - \mu = 0 \neq 2 = 2n$.

  Formalized in `Papers/arxiv-2103.05052/Examples.lean` as `counterexample_thm3_5_zero_potential`.
- **Amended statements**: Adding the non-vanishing hypothesis (`∀ x, f x ≠ 0`, or `∃ x, f x ≠ 0` when $M$ is connected, together with $n > 0$) restores all conclusions of Theorem 3.5; formalized in `Papers/arxiv-2103.05052/GradientAndCollinear.lean` as `isKContact_and_isEtaEinsteinConst_of_collinear_ξ`, `isKContact_and_isEtaEinsteinConst_and_param_eq_of_collinear_ξ`, and `isKContact_and_isEtaEinsteinConst_of_collinear_ξ_connected`.

---

### 4. Lemma 3.2: Omitted $\eta$-Ricci Soliton Hypothesis

- **Source location**: `arXiv:2103.05052v1`, `main.tex:234–240` (Lemma 3.2 statement, eq. (29)) vs. `main.tex:241–267` (proof).
- **Note**: The statement of Lemma 3.2 (`main.tex:234–240`) assumes only that $(M, \varphi, \xi, \eta, g)$ is a $(2n + 1)$-dimensional contact pseudo-metric manifold satisfying $\Ric = ag + b\,\eta \otimes \eta$ with $a, b \in \mathbb{R}$, leaving the constants $\lambda$ and $\mu$ in eq. (29) ($\Ric^{ij}\Ric_{ij} + \lambda r + \mu(\epsilon a + b) = 0$) unintroduced. The proof immediately invokes eq. (1) ($\mathsterling_V g + 2\Ric + 2\lambda g + 2\mu\,\eta \otimes \eta = 0$), implicitly assuming that the manifold carries an $\eta$-Ricci soliton $(g, V, \lambda, \mu)$. (Without the soliton hypothesis, eq. (29) does not hold for arbitrary $\lambda, \mu$: for example, on `example1Structure` with $\Ric^{ij}\Ric_{ij} = 12$, taking $\lambda = \mu = 0$ yields $12 \neq 0$.)
- **Amended statement**: Formalized in `SasakianSolitons.lean` as `ricciNormSq_add_eq_zero_of_isEtaEinsteinConst`, adding the explicit hypothesis `hsol : S.IsEtaRicciSoliton V lam mu` and proving `ricciNormSq g x + lam * g.scalarCurvature g.leviCivitaConnection x + mu * (S.eps * a + b) = 0`.

## Source & Attribution

- **Title**: *$\eta-$Ricci solitons on contact pseudo-metric manifolds*
- **Author(s)**: Eftekhar Asgharzadeh, Morteza Faghfouri
- **Copyright**: Copyright © 2021 Eftekhar Asgharzadeh, Morteza Faghfouri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2103.05052v1 (`arXiv:2103.05052v1`, submitted 2021-03-08); arXiv math.DG (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
