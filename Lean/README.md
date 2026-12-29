# Lean companion 1.1.0

**Intervals of Ising critical couplings near the cubic lattice** · K. Hübner

Start with [Path](CubicLimit/Path.lean) for the main analytic comparison. [Threshold](CubicLimit/Threshold.lean) and [Limit](CubicLimit/Limit.lean) describe how the conclusions follow from response and interval data. The paper is a mathematical proof with a partial Lean companion. Theorems 1 and 2 require the mathematical arguments in the paper.

The fixed-temperature input of Lemma 4 is Proposition 2 of K. Hübner, [*Prescribing the Ising critical coupling on Cayley graphs*](https://hexagonmath.org/2612.11626v1), Hexagon 2612.11626v1, §5.3. Neither this invocation nor the verification of all its graph hypotheses has been formalized. Sections 9.1 and 9.2 give the two main proofs. The arithmetic arguments in §10.1, including the reciprocal polynomial and the eventual irrationality of its physical root, are outside this formalization.

## Reproduction

The project uses Lean 4.29.0 and mathlib revision `8a178386ffc0f5fef0b77738bb5449d50efeea95` in the pinned manifest. In this folder, with Lean and Lake installed, run

~~~sh
lake exe cache get
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
~~~

The original build used a local mathlib cache. [Audit](Audit.lean) prints dependencies for named theorems. [Replay](Replay.lean) replays the safe declarations in the project modules against their external dependencies, rejects project axiom declarations and checks the requested names. The logs in [Checks](../Checks) report the precise target list. Private auxiliary lemmas also participate in the replay. A successful replay certifies the Lean statements with their stated hypotheses. It cannot certify their statistical mechanical interpretation.

## What is checked

| File | Main conclusion | Inputs or steps remaining on paper |
| --- | --- | --- |
| [Path](CubicLimit/Path.lean) | `hessian_of_moments` and `hessian_of_DSS` pass from scalar field comparison to matrix bounds. `gram_distance`, `path_loss`, `path_bound` and `path_limit` give the normalized distance, weighted path inequality, interpolation and limiting argument in §5. | The field comparison of Ding, Song and Sun, moment and derivative identities, the Griffiths comparisons and convergence of spin correlations. One indexes the finite set of visited sites, allowing repeated visits. |
| [Threshold](CubicLimit/Threshold.lean) | Attachment and free-product identities, the cubic window, the explicit constant in (2), a sufficient starting level 1000 for the cubic choices, inversion at a fixed target, and `full_interval` by continuity and strict monotonicity. | Geometry, existence of physical susceptibilities and their realization as the input family. |
| [Hot](CubicLimit/Hot.lean) | Ordered transfer profile, folded sampling, combining the four frequency regions in dimension three and the cubic subcritical power calculation. | Spectral representation, infrared inequality, shell averages and bulk bounds. The face coefficient can include a logarithm. |
| [Geometry](CubicLimit/Geometry.lean) | Forty results including pressure totals, incidence, local and large dyadic scales, choice of a common endpoint, integrated path selection, detour estimates, `uniform_leg`, `cold_comparison` and `eventual_crossing` in dimension three. | Supplying the actual torus, losses, edge budgets, paths and incidence data, (9), monotonicity and the spin interpretations. The module takes the path comparison as input. |
| [Limit](CubicLimit/Limit.lean) | Interval width, prescribed grid points, dense selection and convergence, rational density, the planar scale and gluing inequalities and summation over targets. | Physical crossing estimates, the FKG events, the choices of rectangles, limiting analytic estimates and the construction of the selected graphs. |
| [Interior](CubicLimit/Interior.lean) | Strict selection starting from a finite prefix, attainment for all intermediate targets with that prefix, and the half-overlap estimate for one choice in §9. | Derivation of the exponential margin, iteration of the quantitative estimate, its translation to physical crossings and agreement of all indexed neighbourhoods. |
| [Farey](CubicLimit/Farey.lean) | Supplementary arithmetic. Midpoint pigeonhole, separation, exceptional denominators, block obstruction, irrationality reductions and infinitely many approximants given exceptional scales. | No existence proof of exceptional scales. Neither Roth's theorem nor a classification of the cubic limit is formalized. |

## Adapted modules

[Selection](CubicLimit/Selection.lean), [Estimates](CubicLimit/Estimates.lean), [Green](CubicLimit/Green.lean), [Stops](CubicLimit/Stops.lean), [Lamp](CubicLimit/Lamp.lean) and [Magnetic](CubicLimit/Magnetic.lean) are renamed or excerpted from the author's Cayley interval project. They handle binary selection, the radial recurrence, derivative propagation, related counting estimates and an abstract magnetic growth argument. Some numerical lemmas refer to examples of that companion work and are not needed for this proof. The combinatorial identification of the walks, the three-generator graph and covering construction, the higher-dimensional spin arguments and the transcendence theorem for individual endpoints remain mathematical arguments in the paper.

The scripts [finite.py](../Checks/finite.py) and [controls.py](../Checks/controls.py) use the Python standard library and exact integer and rational operations. Run both with assertions enabled. The finite tests are separate from the formalization. The new checks include 1,399,680 combinations of ordered four-spin systems and simple paths. The controls round each square root down to a rational before comparing the two sides of (7).

