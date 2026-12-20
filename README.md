# Joint invariance of the stationary horizon

This branch prepares one result for Palomar, the **finite-direction invariance assertion of Theorem 2.1** in Busani, Seppäläinen and Sorensen, [*The stationary horizon and semi-infinite geodesics in the directed landscape*](https://doi.org/10.1214/23-AOP1655), *Annals of Probability* **52** (2024), 1–66 ([preprint](https://arxiv.org/abs/2203.13242)). The [full project and theorem table](https://github.com/EvSorensen/stationary-horizon/blob/c8e20464581bbff13a1d90b60e3c8cd81d0434d4/PROGRESS.md) cover a wider collection of results.

## What the theorem says

Take any finite strictly increasing list of real directions. Start with independent two-sided Brownian motions pinned at zero, one for each direction $a$, with variance rate $2$ and drift $2a$. For each prefix of this list, apply the Brownian queue transform from right to left. This gives a tuple of dependent continuous profiles, the stationary horizon at the selected directions.

For any fixed time $t=c^3>0$, evolve **all** the profiles using one common random sheet independent of the tuple. If $L$ denotes the unit-time parabolic Airy sheet, the evolved height of profile $g$ at $x$ is

$$H_g(x)=\sup_{z\in\mathbb R}\{g(z)+c L(z/c^2,x/c^2)\}.$$

Almost surely every maximum is attained for every endpoint and every selected direction. Recenter each evolved profile by subtracting its height at zero. The resulting tuple has the original joint law as a tuple of continuous functions, including its dependence across directions.

[The statement](HorizonChallenge.lean) constructs a single coupling of the unit-time sheet with Brownian last-passage environments. At level $k$ it uses $k+1$ independent standard two-sided Brownian rows, with no independence requirement between levels. The centered, scaled passage surfaces converge in probability uniformly on each compact set. Their defining formula applies where the endpoints are ordered, which eventually includes every fixed compact window. The same limiting sheet law works for every direction list and positive time. The queue formulas specify a measurable version almost surely under the product input law.

The empty list gives an empty tuple. The selected result does not assert a common probability-one event across times or all real directions, uniqueness of an invariant law, attraction, or the paper’s geodesic results. It specifies the sheet by a Brownian scaling limit and does not require the reader to assume a directed landscape or any queue identity.

## How the proof differs from the paper

Section 3 of the paper uses convergence of **exponential last-passage percolation** to the directed landscape. We use **Brownian last-passage percolation (BLPP)** following the proof and conventions of Chapter 3 of [Evan Sorensen’s dissertation](https://arxiv.org/abs/2306.09584). The Brownian queues have variance rate one before scaling and the limiting profiles have variance rate two. The proof bypasses Appendix C, Lemma 3.2 and Theorem D.4.

We take zero-temperature limits of the positive-temperature results in [Chris Janjigian’s KPZ repository](https://github.com/cjanjigi/KPZ/tree/a53033792dac607210b2eeed332135701c603dbc). Both the joint queue output law and independence of past output increments from future workload pass to the limit. For the Airy sheet coupling we use [Chris Janjigian’s autoformalization](https://github.com/scottnarmstrong/KPZ-directed-landscape/pull/1) of [Dauvergne, Ortmann and Virág](https://arxiv.org/abs/1812.00309) in [Scott Armstrong’s repository](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/48c6307aa2e2bf69ff05e8c5f919656dcc924e3f/contrib/DirectedLandscapeDOV).

| Step | Lean result |
| --- | --- |
| Brownian Burke property, dissertation Theorem 2.2.2 | [`brownian_burke`](StationaryHorizon/Burke.lean) |
| Joint BLPP invariance | [`blpp_invariance`](StationaryHorizon/BLPPInvariance.lean) |
| Control of maximizing exit points | [`SheetApproximation.exit_tight`](StationaryHorizon/SheetApproximation.lean) |
| Coupled BLPP limit and quadrangle inequality | [`sheet_approximation_exists` and `preliminary_ordered`](StationaryHorizon/DOV.lean) |
| Joint invariance after scaling | [`SheetApproximation.stationary_scaled`](StationaryHorizon/TimeSlice.lean) |
| Theorem 2.1, finite-direction invariance | [`HorizonRegistry.stationary_horizon_invariance`](HorizonSolution.lean) |

## Checking the entry

The [Comparator configuration](comparator.json) pairs [HorizonChallenge.lean](HorizonChallenge.lean) with [HorizonSolution.lean](HorizonSolution.lean). The standalone Mathlib challenge deliberately leaves the proof as `sorry`. The solution repeats the definitions and statement independently and supplies the proof. The two files declare the same names and should be built separately. [formalization.yaml](formalization.yaml) records the scope, sources and review status.

From the repository root with [Elan](https://github.com/leanprover/elan) installed, use the pinned toolchain and manifest.

```sh
lake exe cache get
lake build HorizonChallenge
lake build HorizonSolution
lake env lean Audit.lean
```

The audit prints the axioms of the solution theorem. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. Building these files locally does not run [Palomar’s independent verification](https://github.com/PalomarRegistry/PalomarSubmission).

Two upstream snapshots contain overlapping Lean module names. Lake fetches KPZ at its pinned revision. The 808 shared modules used here are identical in the two snapshots. The 552 DOV modules that need separate paths are included under [HorizonDOV](HorizonDOV) with a prefix on the relevant imports. See [NOTICE](NOTICE) for provenance and the original license notices.

### Local audit

Lean checked the Mathlib challenge separately. The 60 project modules and solution were checked against the compiled upstream sources at the revisions above, using the upstream module names. The solution theorem depended only on `propext`, `Classical.choice` and `Quot.sound`. For the packaged layout, the DOV sources were compared after removing the import prefix and added header. Lake resolved the resulting import graph, including 552 DOV modules and 874 KPZ modules. A clean rebuild with the prefixed paths and an independent Comparator run remain separate checks.

## Authorship and acknowledgment

Evan Sorensen is an Assistant Professor of Mathematics at Indiana University Bloomington. He directed the mathematical scope and the choice of proof. OpenAI Codex agents generated and revised Lean statements, proofs, verification checks and documentation. This entry makes no claim of independent human review or Palomar acceptance.

Evan Sorensen benefited from access to a GPT Pro 200 seat provided by Amol Aggarwal as part of OpenAI’s support for researchers affiliated with the Simons Foundation, and in particular in relation to the Targeted Simons Research Group on Universality of Integrable Systems.

Project code and documentation are licensed under [Apache-2.0](LICENSE). External dependencies retain their own terms.
