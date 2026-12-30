<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All six main results of the paper are proved given cited results from the literature, listed below. There are no custom Lean axioms.

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | The proof library builds and its terms pass Lean's kernel. | Passed |
| nanoda | An independent checker verified the exported proofs of the six compared theorems. | Passed |
| Comparator | All six compared theorems match the stated Lean declarations in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_exact_fluid_dynamics_boltzmann/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Every Hard-Sphere Boltzmann Gas Near Equilibrium in a Periodic Box Follows an Exact Closed Fluid System, up to an Exponentially Decaying Error

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_exact_fluid_dynamics_boltzmann).

All six main results are conditional on cited results. The external inputs are not proved here. They appear as explicit hypotheses, with no custom Lean axioms.

## What is proved

The graph results concern hard spheres on the three-dimensional unit torus. Maxwellians have positive mass and temperature. The essential supremum norm uses the weight (1 + ‖v‖²)^(q/2) with q > 6. Planar means that the spatial dependence is only on the first coordinate. A solution is nonnegative, bounded in that norm on bounded time intervals and has jointly measurable representatives satisfying the characteristic integral equation after each restart and spatial translation. Equalities of states are understood almost everywhere.

A cutoff is admissible when it is positive, is strictly below the ceiling and excludes generator eigenvalues with real part equal to its negative. The constructed graph is local. Its tracking rate is the cutoff itself, fixed before choosing the partner. No uniqueness or analyticity of the manifold is asserted.

The six declarations below have the prefix `ExactFluid`. The independent [statement file](RegistryChallenge.lean) has six open proof bodies. The [solution](RegistrySolution.lean) imports their proofs.

| Printed result | Lean declaration | Conclusion |
|---|---|---|
| Theorem 2.1 | `Results.manifold` | For every admissible cutoff and positive slope bound, every sufficiently small positive radius gives a nonnegative Lipschitz graph tangent to the slow space. It contains nearby Maxwellians, is locally invariant, commutes with translations and gives every nearby solution a unique partner at the fixed rate. |
| Proposition 2.7 | `Results.fluid` | For admissible cutoffs at most a temperature-dependent constant times the mass, finitely many Fourier moments distinguish the slow modes. For each sufficiently small radius the proof constructs a graph on which the moments recover the state by a Lipschitz map. Real linear combinations obey autonomous equations with the exact fluxes. |
| Proposition 2.9 | `Results.slow` | Fix mean velocity and temperature. For sufficiently large mass ρ, admissible cutoffs from C∗/ρ inclusive to βρ exclusive exist. For each such cutoff, arbitrarily small nonconstant planar solutions on sufficiently small graphs attain the slowest nonzero linear rate with two-sided exponential bounds. |
| Corollary 2.10 | `Results.planar` | On any graph as in Theorem 2.1 at the matched Maxwellian, every solution with planar initial data of any size has an entry time from which exactly one partner tracks it at the graph’s prescribed rate. That partner is planar. The proof also constructs graphs, partners and their exact flux law for every cutoff in a nonempty interval. See `PlanarLaw.Integrated.on_manifold` in the library for the law on a prescribed graph in the full fluid range under the slope condition. |
| Proposition 3.1 | `Results.memory` | In the whole space, take bounded histories with jointly measurable representatives and initial fields, each of norm at most ε. On any measurable time interval starting at and containing zero, a unique forced solution in the class bounded by Cε forgets initial data exponentially. For fixed initial data the effect of earlier forcing differences decays exponentially when the forcings agree on (s,t]. The functional preserves every common spatial period. It reconstructs Boltzmann perturbations bounded by ε/C with projected field bounded by ε. |
| Theorem 4.1 and Remark 4.2 | `theorem_4_1_of_gradFormula` | At wave numbers of magnitude at least k₀ρ for a fixed k₀ > 0, there is no nonzero eigenvector with f/√M in L² or with (1 + ‖v‖²)^(q/2) f essentially bounded for q > 6. No nonzero finite-dimensional space is invariant under a strongly continuous Gaussian semigroup with the specified generator relation, or supports the specified linear mild evolution on polynomially decaying states. |

The library also shows how the results fit together. `exact_system` gives a single graph with the closed equations and the sharp planar orbit for admissible cutoffs in the overlap of Propositions 2.7 and 2.9. `corollary_2_10` supplies the cutoff range and constructs graphs for the planar application. `remark_2_8` identifies sufficiently small graphs of the construction with matched Maxwellians when the cutoff is in the fluid range and either the mass or the product of mass and cutoff is sufficiently small. After Theorem 4.1, `FrequencySpectrum.high_spectrum` identifies the Gaussian spectrum with the closure of the symbol range and with the essential spectrum defined by compact perturbations. It uses global Grad data and single-operator Riesz on the velocity space. These declarations are outside the six comparisons.

## Mathematical inputs

The [companion paper](https://doi.org/10.5281/zenodo.25767900) supplies the collision estimates, Grad representation and bounds, microscopic gap, finite-time uniqueness, near-equilibrium stability and large planar relaxation used in §1.4. The [proof guide](WHAT_TO_READ.md) specifies the kernel normalization, row estimates, projections and functional spaces. The other cited results are Brouwer's fixed-point theorem, the Riesz decomposition of a bounded operator with compact approximation error strictly below the decomposition radius and Kato's local analytic perturbation theorem.

- **Theorem 2.1** uses the equilibrium, signed collision and large-velocity estimates, Grad formula with positive coefficients and its row estimates, finite uniqueness, stability, Riesz and Brouwer.
- **Proposition 2.7** uses those graph inputs with a common Grad formula and row estimates at every Maxwellian, a positive microscopic gap at unit mass and zero mean, and the linear flow. The library constructs this flow.
- **Proposition 2.9** uses the signed and large-velocity estimates, finite uniqueness, stability at every equilibrium for the given q, the same global Grad inputs and normalized gap, Kato, Riesz and Brouwer.
- **Corollary 2.10** uses the graph and fluid inputs and the companion planar theorem at q. It takes a solution whose planar initial data have the same mass, momentum and energy as the reference Maxwellian. The theorem constructs a linear flow and the closed law.
- **Proposition 3.1** takes the signed and large-velocity estimates, the Grad formula and row estimates, and a positive microscopic gap at the reference Maxwellian.
- **Theorem 4.1 and Remark 4.2** use the Grad formula at every Maxwellian with A = (2π)^(−3/2) and B > 0, the weighted unit-kernel row bound, and signed collision and unit large-velocity estimates for every q > 6.

The [claim map](CLAIM_MAP.tsv) distinguishes the six compared statements from the supporting proofs. An axiom check concerns logical dependencies. It does not establish the hypotheses.

## How to verify

Install [Lean via elan](https://lean-lang.org/install/), Git, Bash and Python 3. Use a Linux environment that supports Lake's comparator sandbox. In this directory run

```sh
bash scripts/check.sh
```

The script checks the source hashes, builds the proof library with the pinned toolchain and Mathlib, prints the six theorem types and their axiom dependencies, and runs Lake Comparator. On success it ends with `PASS: six proofs match the six Lean statements.` The expected placeholder warnings concern only the six comparison statements.

Copyright (C) Dave Goel 2026–now. All rights reserved.
