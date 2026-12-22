# No closed-form formula for Stiefel geodesics

A Lean 4 formalization of *No closed-form formula for Stiefel geodesics* by Rongbiao Thomas Wang and Lek-Heng Lim.

For the real Stiefel manifold with its canonical metric, let $n \geq 4$ and $2 \leq k \leq n-2$. For every $\rho>0$, the proof constructs a fixed frame $X$, a tangent vector $H$ at $X$, and an elementary real-analytic curve of frames $Y(s)$. Near $s=0$, the endpoints have distance less than $\rho$ and the minimizing geodesic $\gamma_s$ is unique. **The same curve rules out formulas for all four quantities in (3.1).**

| Quantity | Scalar function excluded by the proof |
| --- | --- |
| Riemannian logarithm | $[\dot\gamma_s(0)]_{2,1}$ |
| Geodesic | $[\gamma_s(1/2)]_{3,1}$ |
| Distance | $d(X,Y(s))$ |
| Parallel transport | $[P_{X,Y(s)}(H)]_{3,1}$ |

## Fixed Painlevé solution

[Stiefel.Painleve.corollary](Stiefel/Painleve.lean) proves that none of the four functions above is quasi-Liouvillian over $\mathbb{C}(s)(u,u',u'',\ldots)$ when $u$ is one fixed meromorphic solution of any of the [six Painlevé equations, DLMF 32.2.1–32.2.6](https://dlmf.nist.gov/32.2#i). The parameters are arbitrary constants. A denominator must be nonzero as a germ, so an isolated zero or pole at the origin is allowed.

- [Painleve.lean](Stiefel/Painleve.lean) defines the coefficient field explicitly and gives the complex-variable statement `Stiefel.Painleve.complex_corollary`. [PainleveComplex.lean](Stiefel/PainleveComplex.lean) proves that restriction to the real parameter preserves differentiation and detects equality of complex meromorphic germs.
- [PainleveCorollary.lean](Stiefel/PainleveCorollary.lean) proves the finite-tower and uniform conclusions. In particular, `Stiefel.Painleve.no_uniform_tower` allows the fixed solution and all of its derivatives as additional inputs on each test arc.

## Reproduce the verification

Install [Elan](https://github.com/leanprover/elan) and Git. From the directory containing `lakefile.toml`, run

```sh
lake exe cache get
lake --wfail build
lake env lean Audit.lean
```

The toolchain and mathlib are pinned to **v4.32.0**. The [Lake manifest](lake-manifest.json) fixes the dependency revisions. The first build downloads dependencies and mathlib's compiled cache. The manuscript and a LaTeX installation are unnecessary.

[Audit.lean](Audit.lean) prints the main statements and their axioms, then checks the transitive axiom dependencies of every declaration in the imported project modules. The only permitted axioms are `propext`, `Classical.choice`, and `Quot.sound`. The audit fails on proof placeholders or extra axioms. For an additional kernel replay of the project declarations, run

```sh
lake env leanchecker Stiefel
```

The [GitHub Actions workflow](.github/workflows/lean.yml) builds the project and runs the axiom audit. It expects this directory at the repository root. Generated dependencies and build products under `.lake/` are excluded by `.gitignore`.

## Read the statements

- [Main.lean](Stiefel/Main.lean) contains `Stiefel.theorem_3_1` and the definitions `Witness`, `Solves`, and `NoFormula`. The witness includes existence, uniqueness, the length bound against all continuously differentiable competitors, the initial-value matrix exponential, and the four exclusions.
- [Uniform.lean](Stiefel/Uniform.lean) contains `Stiefel.no_uniform_tower` and `Stiefel.no_uniform_formula`. For each of the four choices of `Quantity`, no candidate satisfying the stated substitution rule is correct on every well-posed input in any positive distance range.
- [Obstruction.lean](Stiefel/Obstruction.lean) contains `Stiefel.Branch.inverse_excluded`, the non-representability conclusion of Lemma 3.2, and `Stiefel.Branch.four_exclusions` for the actual meromorphic germs.

The indices use the block order of the manuscript. With $m=k-2$ and $r=n-k-2$, the row blocks have sizes $2,2,m,r$ and the column blocks have sizes $2,m$. The main theorem checks both cardinalities. Empty blocks are allowed, including $k=2,n=4$.

## What counts as a formula

[FormulaStep and FormulaTower](Stiefel/Tower.lean) describe finite constructions. Starting with the inputs and constants, each level allows field arithmetic and differentiation. An adjunction may introduce an algebraic element, a solution of a nonzero first-order polynomial equation $p(y,y')=0$, or a solution of a linear differential equation of arbitrary finite order with nonzero leading coefficient. Primitives, exponentials and logarithms also have explicit rules.

[Closed.lean](Stiefel/Closed.lean) gives the closure formulation used in the proof. [ScalarODE.lean](Stiefel/ScalarODE.lean) verifies the scalar ODE rules, including the companion-system reduction. `FormulaTower.le` proves by induction that every finite tower lies in every field closed under these operations and containing its inputs. Intermediate quantities can live in a larger characteristic-zero differential field. No hypothesis that the extension preserves the field of constants is needed.

[Germs.lean](Stiefel/Germs.lean) realizes the outputs as germs of complex-valued functions of a real variable. Equality means agreement on a punctured neighborhood of zero. For analytic representatives it implies agreement on a neighborhood including zero. The proof excludes construction from either the independent variable or the endpoint entries and all complex constants.

For the uniform statement, [SpecializesWith](Stiefel/Uniform.lean) spells out the substitution step. With $X$, $H$ and time fixed, on any well-posed trigonometric input arc with analytic scalar output, the output germ must be obtainable from the input germs. The proof permits a different finite tower on each arc. This formulation covers the paper's specialization argument. It does not assign a meaning to a candidate that is undefined on an entire test arc and is then extended by a separate limiting operation.

## Proof guide

The formalization follows the witness in Section 3 and uses several alternative arguments.

1. **Analytic inverse.** [Inverse.lean](Stiefel/Inverse.lean) writes $x=e^{iu}$ and $f=e^{iv}$. It constructs analytic angles satisfying $\cos v=\cos\varepsilon\cos u$, $g\sin v=\cos\varepsilon\sin u$, and $s=u+gv$. [AnalyticPhase.lean](Stiefel/AnalyticPhase.lean) verifies the differential identities, nonvanishing conditions and all four scalar formulas in the germ field.
2. **Logarithmic differentials.** [Residue.lean](Stiefel/Residue.lean) uses field norms in place of Puiseux expansions. A nonconstant algebraic primitive would make a nonzero constant a sum of rational logarithmic derivatives, all of which vanish at infinity. [RankOne.lean](Stiefel/RankOne.lean) proves the commutator calculation and the resulting contradiction.
3. **First-order and linear equations.** [Maximal.lean](Stiefel/Maximal.lean) constructs a maximal differential subfield over which $x$ is transcendental. [Descent.lean](Stiefel/Descent.lean) proves closure under first-order equations. [Universal.lean](Stiefel/Universal.lean) supplies fundamental matrices in an extension. [Horizontal.lean](Stiefel/Horizontal.lean), [Eigen.lean](Stiefel/Eigen.lean) and [Linear.lean](Stiefel/Linear.lean) use a commuting derivation and a finite-dimensional eigenvector argument for linear systems. [Extension.lean](Stiefel/Extension.lean) pulls the result back to the original field. This avoids assuming a differential Galois correspondence.
4. **Canonical geometry.** [Geometry.lean](Stiefel/Geometry.lean) computes the active blocks and [GeoMatrix.lean](Stiefel/GeoMatrix.lean) embeds them in real matrices of the required sizes. [GeoExponential.lean](Stiefel/GeoExponential.lean) verifies the matrix exponential formula. [GeoConnection.lean](Stiefel/GeoConnection.lean) checks the trace metric, tangency, symmetry of the Christoffel term and metric compatibility. [Uniqueness.lean](Stiefel/Uniqueness.lean) proves uniqueness of transport for the full canonical equation of [Edelman, Arias and Smith, equations (2.49)–(2.50)](https://arxiv.org/pdf/physics/9806030#page=13).
5. **Local minimality.** [GeoEnergy.lean](Stiefel/GeoEnergy.lean) and [GeoMinimal.lean](Stiefel/GeoMinimal.lean) prove a direct comparison for squared speed below $1/2048$. [Distance.lean](Stiefel/Distance.lean) identifies the minimizing geodesic and its initial velocity. [Length.lean](Stiefel/Length.lean) proves equality with the infimum of integrated lengths over continuously differentiable joining curves, including curves with stationary points.
6. **Recovery.** The logarithm entry recovers $x$ by exponentiation. The [midpoint](Stiefel/Midpoint.lean) and transport entries each give a nonzero quadratic for $x$. Differentiating the squared speed as a function of $s$ recovers the logarithm entry from the distance. [Inputs.lean](Stiefel/Inputs.lean) proves that substituting the elementary endpoint entries preserves obtainability.

### Proof of the Painlevé corollary

The Lean proof uses a local algebraic argument in place of the manuscript’s analytic continuation step. It requires no assumption about global continuation of Painlevé solutions.

1. [Conjugate descent](Stiefel/PainleveConjugates.lean) shows that a hypothetical algebraic dependence would give an element $w$ of the two-generator field $K(u,u')$ that is transcendental over the maximal differential subfield $K$ and algebraic over $K(x)$. Here $x$ is the inverse phase denoted by $y$ in the corollary.
2. [Critical coordinates](Stiefel/PainleveCritical.lean) give a parameter $T$ for which both $DT$ and $Dw$ have simple poles at $T=0$. [Ramification](Stiefel/PainleveRamification.lean) constructs a valuation above this point. Normalizing the order so that differentiation lowers nonzero orders by one gives $Dw$ order $-1/2$.
3. The regular coordinates for [Painlevé I–IV](Stiefel/PainleveLow.lean) and [V–VI](Stiefel/PainleveHigh.lean) express the solution as a quotient of elements whose derivatives of every order are regular. [Integer orders](Stiefel/PainleveInteger.lean) then force the order of $Dw$ to be an integer. [PainleveLocal.lean](Stiefel/PainleveLocal.lean) proves the contradiction.
4. [PainleveExtension.lean](Stiefel/PainleveExtension.lean) proves the inverse is transcendental over the enlarged coefficient field and supplies the exclusion used to recover all four outputs.

The project covers the real canonical Stiefel theorem and the fixed-solution Painlevé corollary. The separate special-function corollary and other manifold models remain outside its scope.
