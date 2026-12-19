# Stationary horizon

Lean 4 formalization of *The stationary horizon and semi-infinite geodesics in the directed landscape* by Busani, Seppäläinen and Sorensen.

[Published in *The Annals of Probability* **52**(1), 1–66 (2024)](https://doi.org/10.1214/23-AOP1655) · [arXiv preprint](https://arxiv.org/abs/2203.13242)

## How the proof differs from the paper

**The paper uses convergence of exponential last-passage percolation (LPP) to the directed landscape.** In [Section 3](https://arxiv.org/pdf/2203.13242#page=11), the authors use stationary exponential queues and convergence of the rescaled exponential Busemann process to the stationary horizon to prove KPZ fixed point invariance in Theorem 2.1.

**This formalization uses Brownian last-passage percolation (BLPP).** We follow the alternative proof and conventions of Chapter 3 of [Evan Sorensen’s thesis](https://arxiv.org/abs/2306.09584).

We derive the **Brownian queue results** by taking the zero-temperature limit of the positive-temperature Burke theorems formalized in [Chris Janjigian’s KPZ repository](https://github.com/cjanjigi/KPZ/tree/a53033792dac607210b2eeed332135701c603dbc). In [Burke.lean](StationaryHorizon/Burke.lean), we pass both the joint law of the queue outputs and the independence of past output increments from the future workload to the limit. This proves the Brownian Burke property in Theorem 2.2.2 of the thesis.

The Brownian Burke property gives joint invariance for finitely many profiles under BLPP. To pass this invariance to the KPZ fixed point, we localize the exit points and use the convergence of BLPP to the directed landscape. For this convergence step, we use [Chris Janjigian’s autoformalization](https://github.com/scottnarmstrong/KPZ-directed-landscape/pull/1) of *The directed landscape* by Dauvergne, Ortmann and Virág (DOV) in [Scott Armstrong’s KPZ-directed-landscape repository](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/48c6307aa2e2bf69ff05e8c5f919656dcc924e3f/contrib/DirectedLandscapeDOV).

In the thesis notation, the BLPP queues use $G^1$ and the KPZ fixed point uses $G^{\sqrt{2}}$. A profile $G^\sigma_\xi$ has Brownian variance rate $\sigma^2$ and drift $\sigma^2\xi$. Thus the limiting profile in direction $\xi$ has variance rate $2$ and drift $2\xi$.

## Acknowledgment

Evan Sorensen benefited from access to a GPT Pro 200 seat provided by Amol Aggarwal as part of OpenAI’s support for researchers affiliated with the Simons Foundation, and in particular in relation to the Targeted Simons Research Group on Universality of Integrable Systems.

## Verification scope

The main theorems are verified. The [theorem table](PROGRESS.md) covers **55 results in the BLPP scope**. These comprise 54 complete entries and the needed symmetries from B.1. The separate reflections in B.1(iii), the exponential LPP limits in Lemma 3.2 and Theorem D.4, and Appendix C are outside scope. The table records qualifications for [Lemma 8.4](PROGRESS.md#lemma-84), [Lemma B.5](PROGRESS.md#lemma-b5) and [Theorem D.5](PROGRESS.md#theorem-d5iv).

**Theorem 2.1** is verified in [Main.lean](StationaryHorizon/Main.lean) as `StationaryHorizon.stationary_horizon`. The proof covers invariance, attractiveness and uniqueness. [LandscapeBound.lean](StationaryHorizon/LandscapeBound.lean) derives the global estimate of Lemma B.2 from the directed landscape law. Theorems 5.1, 5.3 and 5.5 give the global Busemann construction, its law and the description of its discontinuities. Theorem 5.9 constructs semi-infinite geodesics. Section 6 and Theorems 7.1 and 7.3 give their ordering, uniqueness, coalescence and classification.

### Semi-infinite geodesics

[Calibration.lean](StationaryHorizon/Calibration.lean) characterizes maximizers by equality of the landscape and the signed cocycle. [MaxesBound.lean](StationaryHorizon/MaxesBound.lean) compares two starts before the time window. The farther start pays a smaller quadratic penalty, which bounds the whole set of near maximizers uniformly as the two observation times approach each other. [RayConsistency.lean](StationaryHorizon/RayConsistency.lean) uses the quadrangle inequality to exchange endpoints, proving Lemma 5.15 without a geometric crossing construction.

[GeodesicPath.lean](StationaryHorizon/GeodesicPath.lean) represents a geodesic by continuity and equality in metric composition at all triples of times. Induction gives the equality for every finite partition. [RayContinuity.lean](StationaryHorizon/RayContinuity.lean) derives continuity directly from the short-time estimate on each bounded window. [Splice.lean](StationaryHorizon/Splice.lean) allows arbitrary connecting geodesics. [RaySpeed.lean](StationaryHorizon/RaySpeed.lean) separates distinct directions using an intermediate exceptional direction with divergent gap. The resulting strict inequality and the quadrangle bound trap the speed of every maximizer. [SignedGeodesics.lean](StationaryHorizon/SignedGeodesics.lean) combines these facts in Theorem 5.9.

[SignedDrift.lean](StationaryHorizon/SignedDrift.lean) interpolates the horizontal Brownian slopes between integer times by vertical landscape comparisons. [LineEscape.lean](StationaryHorizon/LineEscape.lean) uses divergent increments at fixed rational times to show that the maximizing endpoints escape in both direction limits. [DirectionLimits.lean](StationaryHorizon/DirectionLimits.lean) restarts at an intermediate rational time and compares to the direction-zero ray to reach every later observation time.

## Building and verification

**Source correction.** [Theorem D.5(iv), page 64](https://arxiv.org/pdf/2203.13242#page=64) gives a negative probability at x = 1/16, ξ = 16 and z = 0. See the [Lean counterexample and proposed correction](PROGRESS.md#theorem-d5iv). The cited formula gives 16x for the denominator of the final exponential.

Use Git and elan with the checked-in lean-toolchain (Lean 4.35.0-rc2). Run these commands from the project root, including the submodule step when updating an older checkout.

    git submodule update --init --depth 1
    lake exe cache get
    lake build
    lake env lean Audit.lean

The last command reports transitive axioms for 1,394 local theorems, four definitions used in the theorem table and six upstream declarations. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. The default entry point [StationaryHorizon.lean](StationaryHorizon.lean) and [Audit.lean](Audit.lean) cover the BLPP proofs.

The exponential LPP files have a separate entry point and audit. To check that optional supplement, run

    lake build StationaryHorizon.ExponentialSupplement
    lake env lean AuditExponential.lean

### Coverage of the audit

The source contains 26 theorems, 35 lemmas and four corollaries. After the exclusions, the theorem table covers 22 theorems, 29 lemmas and four corollaries. The entry for B.1 specifies exactly which symmetries are included.

| Files | Modules | Lines of Lean |
|---|---:|---:|
| BLPP proof modules | 466 | 30,655 |
| BLPP entry point and audit | 2 | 1,865 |
| Optional exponential proofs | 61 | 4,140 |
| Optional entry point and audit | 2 | 259 |
| Upstream Lake configuration | 1 | 34 |
| Total | 532 | 36,953 |

These counts include comments, blank lines and the two adapted LPP files in the optional supplement. They exclude dependency source trees and generated files.

## Dependency review

* [KPZ](https://github.com/cjanjigi/KPZ/tree/a53033792dac607210b2eeed332135701c603dbc) pins mathlib at 065356127b1dc0016f66b7283ce0ce2c4055aa55. In PathLaws.Frozen.KH.StationaryOCYBurke, blpp_burke concerns down-right paths. The positive-temperature queue_product_law_of_full gives a joint law at unit diffusion. Neither statement by itself gives dissertation Theorem 2.2.2. The proof uses KPZHorizon.burke_product_law_provider and KPZHorizon.BurkeCut.cut_independence. Both pass the axiom audit.
* [LPP](https://github.com/cjanjigi/LPP/tree/aed266c9cd28dde9f8b1744603dd37621472c0f7) concerns discrete models. Its lattice geodesic results have different hypotheses.
* [DirectedLandscapeDOV](https://github.com/scottnarmstrong/KPZ-directed-landscape/tree/48c6307aa2e2bf69ff05e8c5f919656dcc924e3f/contrib/DirectedLandscapeDOV) supplies the Brownian coupling, one-point tail, preliminary sheet formula and quadrangle inequality used in the limit. This route avoids using stationary horizon invariance as an input to its own proof through Dauvergne–Zhang.

The two Git submodules pin the source trees. Both upstreams use the same Lean and mathlib revisions and share many module names. [Upstream/lakefile.lean](Upstream/lakefile.lean) lists the modules of the DOV snapshot with Git and uses those sources for overlapping names. Other imports resolve to the KPZ checkout. This keeps the upstream source files unchanged. When changing either pin, use `lake -R build` to re-elaborate the Lake configuration.

The DOV dependency already includes auxiliary estimates from other papers, such as the [Brownian bridge estimates](https://github.com/scottnarmstrong/KPZ-directed-landscape/blob/48c6307aa2e2bf69ff05e8c5f919656dcc924e3f/contrib/DirectedLandscapeDOV/PathLaws/LastPassage/DVConditionedBridgeLogModulus.lean) used in the Airy construction. The BLPP proof bypasses the separate reflections of [Dauvergne–Virág, Proposition 1.23](https://arxiv.org/pdf/2104.08210#page=22) and the exponential convergence theorem.

## Notation checks

In dissertation Theorem 2.2.2 the second input is Z and the past residual should read R(Z,B). For standard Brownian inputs in the displayed normalization of the proof, the drift difference inside the standardized workload must be divided by σ before multiplying the workload by σ. The target retains arbitrary positive σ and includes independence from the future workload.

## Half-line Laplace argument

For a continuous exponent f with finite supremum M on the past half-line, write Z(b) for the integral of exp(b f). For b ≥ 1 the bound Z(b) ≤ exp((b − 1) M) Z(1) handles the entire noncompact tail. For each c < M, continuity gives a left interval of positive length L on which f ≥ c, so Z(b) ≥ L exp(b c). Taking logarithms and dividing by b proves the limit. This uses the integral guards already present in the KPZ queue definitions.

The deterministic queue module uses the order Z, B in the dissertation. The upstream input order is B, Z. The graph limit uses the KPZ theorem PathLaws.Queues.queue_integrals_of_domain to discharge every exponential-integrability condition from the input slopes. It gives convergence in the product topology, sufficient for finite evaluations. The stochastic law and independence are proved together in StationaryHorizon.brownian_burke.

The law-transfer theorem first takes limits of finite evaluations, using uniqueness of weak limits. The KPZ finite-evaluation and measurable-path lemmas then recover equality of laws on continuous paths with values in ℝ × ℝ. Keeping both coordinates in this state space preserves their dependence structure.

For independence at a fixed cut, the laws of each pair of finite projections converge weakly. Products of the marginal laws converge by continuity of the product of probability measures. Uniqueness of the weak limit implies independence for the projections, hence for the two full processes. The cut theorem reverses both increment signs and swaps the output coordinates to match the dissertation.

The positive-temperature joint and cut laws can supply different representatives. Uniqueness of the guarded queue graphs identifies both pairs almost surely for each integer inverse temperature. To handle a common variance rate d, divide the paths and drifts by √d. Multiplication by √d transports the unit-variance result back, including independence of the two processes. The theorem Burke.scale_by checks the required positive homogeneity of the workload, departure and residual.

## Finite lists of directions

The function horizon n applies the transform Φⁿ in Appendix D to a tuple of pinned paths indexed by Fin n. It uses the order of increasing drift. The formula queue_phi identifies its one-step departure with the running supremum expression. Measurability follows by taking limits of the positive-temperature output maps on the admissible domain, then extending by zero. For strictly increasing left slopes, horizon_order shows the extension is never used and the profiles are ordered by increments. The marginal law proof uses independence of the first input from the entire remaining tuple at each induction step. The construction below extends these finite lists to a càdlàg family.

## Intertwining

A multiline step feeds each queue residual into the next line. Applying the finite-direction transform afterwards gives exactly the same tuple as sending every transformed line through the common environment. The proof fixes the earlier jump time w. For f equal to the difference of the first two input paths and M its running maximum, the two energies f(x) and M(y) + M(w) + f(x) − 2M(x) have the same upper bounds over w ≤ x ≤ y. If the record stays constant the expressions agree pointwise. Otherwise the transformed energy attains M(y) at the first crossing of M(w). Comparing upper bounds avoids choosing simultaneous maximizers. Subtracting the values at zero gives the three-line identity. Induction then handles every prefix of the input tuple.


## Brownian Burke theorem

[Burke.lean](StationaryHorizon/Burke.lean) proves dissertation Theorem 2.2.2 for any two independent pinned two-sided Brownian motions with a common variance rate d > 0 and drifts a < b. The conclusion [Burke](StationaryHorizon/Scaling.lean) includes almost-sure admissibility, equality of the joint continuous-path laws of (R,D) and (B,Z), and independence of all past increments of (D,R) from the future workload at each deterministic cut. Burke.pinned_law recovers the product of the pinned path spaces for iteration. Use d = σ² in the dissertation conventions. The proof uses no directed landscape or stationary horizon invariance theorem.

Theorem brownian_horizon_marginal proves the Brownian marginal assertion of Remark D.2 for the finite-list construction with any common positive variance rate. For the paper use rate 2 and drifts 2ξ. The multiline product-law induction splits off the first two inputs, applies the two-line law, and sends the independent residual through the remaining lines. This is the zero-temperature version of the product decomposition in KPZHorizon.MultilineInvariantAux.

## Multi-type Brownian last-passage percolation

[blpp_invariance](StationaryHorizon/BLPPInvariance.lean) proves dissertation Lemma 3.3.2. The finite joint law is the image of independent unit-variance Brownian paths of strictly increasing positive drifts under the horizon transform. A fresh independent standard Brownian line preserves this law by intertwining and the joint Brownian Burke law. Iterating with independent lines preserves the entire tuple. This step uses no cut independence.

The first line has index 0 in Lean, corresponding to level m + 1 above the boundary. Take k = n − m steps. Each step appends one horizontal segment starting at any point to the left of or equal to the endpoint. The variational height is the supremum of the resulting scores. Theorem blpp_recursion proves attainment and identifies its recentered version with the iterated departures. This uses an actual positive left slope, which holds almost surely here. The more general positive liminf hypothesis of dissertation Lemma 3.3.1 remains outside this argument.

We represent a continuous vector process pinned at zero by one pinned continuous path per coordinate. The theorem supplies a realization with the original joint law that agrees almost surely with the recentered heights simultaneously at all spatial arguments. The input is a finite list of directions. No construction of a common process across all real directions is needed for this statement.

Theorem right_exit constructs the largest maximizing start by tracing the largest maximizing last jump backwards. Monotonicity of each last jump gives monotonicity of the start in the endpoint. Evaluating a maximizing path under a second boundary gives right_exit_compare and height_eq_of_agree.

## Localization by crossing

The limit argument in Chapter 3 needs tightness of the rescaled exits. The following alternative can avoid the exponential moment identity. For endpoints x < y, write H for the height with a boundary and L for the point-to-point value. If a maximizing path to x starts to the right of z, exchanging tails with a path from z to y gives

    L(z,y) − L(z,x) ≤ H(y) − H(x).

If a maximizing path to y starts to the left of z, the reverse inequality holds. Both comparisons survive a common positive rescaling and subtraction of a common deterministic increment. See [Crossing.lean](StationaryHorizon/Crossing.lean).

For a right exit let z tend to positive infinity in scaled coordinates. The limiting point-to-point increment tends to positive infinity if the error from the parabola is sublinear at both endpoints. For a left exit reverse the increment and take z to negative infinity. Theorem parabolic_increment proves both calculations. Theorem exit_tight_of_comparison bounds the exit probability by splitting at a large fixed threshold for the stationary increment, then using convergence in probability of the comparison increment for each fixed z. The argument needs no independence between those increments.

The target here is tightness in the order of limits used for KPZ invariance. The exponential rate of dissertation Theorem 3.4.1 remains open.

## Comparison with the Airy-sheet coupling

[Passage.lean](StationaryHorizon/Passage.lean) proves that the attainable weights of n + 1 horizontal segments coincide with the range of PathLaws.DL.pathLength on the weak jump simplex with n jumps. Splitting and gluing at the last jump uses the upstream adjacent-row identity. Taking the supremum gives equality with PathLaws.DL.lastPassage for every ordered pair of endpoints.

[SheetError.lean](StationaryHorizon/SheetError.lean) converts an exponential error moment converging to one into convergence in probability in the supremum distance on each compact set. It applies Markov's inequality to the weight minus one, which is nonnegative and has expectation tending to zero. The same bound controls two-point increments on that set.

The affine transform of a pinned path f at x is c times the increment from b to rx + b, plus dx. It transports variance rate v to c²rv and drift m to crm + d. [ProfileScaling.lean](StationaryHorizon/ProfileScaling.lean) proves the joint law for the finite horizon. For N Brownian rows, write s = N^(1/6). Take r = 2/s², c = s, d = −2s² and input drift s(ξ + s²). Recenter at 0 on the boundary and 1 at the output. Both scaled profiles have variance rate 2 and drift 2ξ. The construction in [Environment.lean](StationaryHorizon/Environment.lean) adjoins an independent horizon to the entire given sequence of coupled environments. It only needs independence of rows within each fixed size.

[SheetApproximation.lean](StationaryHorizon/SheetApproximation.lean) collects the precise hypotheses on the coupled sheets. Given these hypotheses, the error estimate controls increments at fixed endpoints. The one-point tail applied at threshold (m/a)^(2/3) gives a summable bound C exp(−m), so Borel–Cantelli supplies the sublinear error along each sequence of integer starting points. Together with the rescaled stationary law and crossing, this proves tightness of both exit tails.

## Passing to the variational limit

[Window.lean](StationaryHorizon/Window.lean) proves attainment of the limiting maximum directly from exit tightness and compact approximation. If a compact interval misses every global maximizer, some competitor outside it beats its maximum by a positive margin. Search for this competitor over increasing compact intervals with shrinking margins. Each such event has probability bounded by the localization and approximation errors. Continuity from below for outer measures gives the same bound for the union, without requiring a measurable choice of maximizer. This also rules out an infinite supremum almost surely at each fixed endpoint.

[SheetLimit.lean](StationaryHorizon/SheetLimit.lean) applies this argument to the Brownian variational value. [SheetStationarity.lean](StationaryHorizon/SheetStationarity.lean) passes the joint increment law to the limit for every finite list of direction and endpoint pairs. Each list uses the same Brownian environment. [DOV.lean](StationaryHorizon/DOV.lean) supplies the required coupling and tail estimates from the upstream theorems.

[LandscapeStationarity.lean](StationaryHorizon/LandscapeStationarity.lean) proves the invariance part of Theorem 2.1 with the directed landscape law, including the full distribution in the direction-indexed càdlàg path space. Independence is needed only for the collection of forward slices from time zero.

[Quadrangle.lean](StationaryHorizon/Quadrangle.lean) takes an almost surely convergent subsequence on each compact square. This transfers the quadrangle inequality to all ordered quadruples on one event. [SheetContinuity.lean](StationaryHorizon/SheetContinuity.lean) uses maximizers at the two ends of an interval to bound the search region throughout the interval. In particular it suffices to have maximizers at all integer endpoints. [SheetPaths.lean](StationaryHorizon/SheetPaths.lean) proves that, given the coupling and quadrangle hypotheses, the full vector of recentered continuous paths has the original law for every finite set of directions.

[SheetTransfer.lean](StationaryHorizon/SheetTransfer.lean) transports stationarity to any probability space on which the joint law of the initial paths and sheet agrees. The value of the supremum is measurable at each endpoint. The event that the maximum is attained is Borel by projecting closed sets with the maximizing coordinate restricted to compact intervals. This gives attainment at integer endpoints on the new space and the interval argument again gives the conclusion everywhere.

[TimeSlice.lean](StationaryHorizon/TimeSlice.lean) takes spatial factor r and height factor c with c²r = 1. The initial directions for the unit sheet are cξ, so that scaling yields variance rate 2 and drift 2ξ. This includes the factors t^(−2/3) and t^(1/3) at positive duration t.

## Direction limits

[SheetOrder.lean](StationaryHorizon/SheetOrder.lean) proves that if the increments of a profile lie between those of two bounding profiles, then maximizers of the two bounds confine the variational search to one compact interval. The argument permits ties. Compact-open convergence of initial profiles in this interval of the increment order therefore implies convergence of their variational values. [SheetDirection.lean](StationaryHorizon/SheetDirection.lean) uses the integer directions as bounds, so the same event gives maximizers for all real directions and controls one-sided limits, including left limits at jumps.

[Consistency.lean](StationaryHorizon/Consistency.lean) proves consistency under every ordered subselection of directions. When the lowest direction is deleted, its Brownian row updates the remaining profiles and leaves their joint law invariant. When retained, it is applied to the restricted independent family. [FamilyOrder.lean](StationaryHorizon/FamilyOrder.lean) states the variance-two finite-dimensional prescription and derives simultaneous increment order by passing from rational directions to the right-continuous paths.

[SheetCadlag.lean](StationaryHorizon/SheetCadlag.lean) uses the upstream PathLaws.Cadlag coordinate measurable space, pointwise criterion for càdlàg paths and uniqueness from finite rational evaluations. [AllDirections.lean](StationaryHorizon/AllDirections.lean) combines these facts into equality of laws on D(ℝ, C(ℝ, ℝ)) with variational identities holding simultaneously in direction and space. The theorem takes a càdlàg input with the prescribed finite laws, independent of a scaled sheet. Instantiating the sheet hypotheses and identifying the time slice of the directed landscape remain open.

## Construction of the stationary horizon

[Projective.lean](StationaryHorizon/Projective.lean) sorts each finite set of directions, applies the Brownian queue prescription and restores the indexing. Consistency gives a projective family. The upstream Kolmogorov extension theorem applies because pinned paths form a standard Borel space. It gives a coordinate process with the required joint laws.

[Construction.lean](StationaryHorizon/Construction.lean) restricts this process to its rational directions on one measurable event of full probability and uses the measurable càdlàg extension for monotone rational profiles. [RightLimit.lean](StationaryHorizon/RightLimit.lean) identifies its value at each deterministic direction. After correcting for drift, the approximating profiles share a common Brownian law. The correction tends to zero, so the limiting profile has the same law as the original coordinate. Increment order and pinning turn equality in law into almost sure equality at that direction. A finite intersection preserves every prescribed joint distribution. This construction does not prove the exponential LPP convergence in Theorem D.4.

[FixedDirection.lean](StationaryHorizon/FixedDirection.lean) gives continuity almost surely at each fixed direction. [Symmetry.lean](StationaryHorizon/Symmetry.lean) proves scaling and spatial stationarity on the whole path space. [Divergence.lean](StationaryHorizon/Divergence.lean) uses the common law of centered increments to show that increments on each fixed interval diverge in both directions. Every open interval contains a rational subinterval, and increment order bounds the two leftover pieces by their values at direction zero. This gives divergence simultaneously for every interval of positive length.

[Uniqueness.lean](StationaryHorizon/Uniqueness.lean) proves that any two càdlàg realizations of the Brownian queue prescription have the same law, even on different probability spaces. This is uniqueness for the prescribed finite distributions. Uniqueness among invariant measures for KPZ evolution requires the separate attractiveness argument.

### Distribution of the increment gap

The last exponential in Theorem D.5(iv) needs the denominator 16x. The [derivation and counterexample](PROGRESS.md#theorem-d5iv) explain how this agrees with the two earlier formulas. [BrownianGap.lean](StationaryHorizon/BrownianGap.lean) proves the corrected formula for two independent Wiener paths by combining finite-time reflection, an exponential past maximum and a Gaussian integral.

[HorizonGap.lean](StationaryHorizon/HorizonGap.lean) proves the corrected identity for the stationary horizon. The proof splits the difference of the independent inputs at the left endpoint of the spatial interval. After centering and a change of time, the resulting pair has product Wiener law.

### Supplementary work on exponential queues

For [Appendix C](PROGRESS.md#lattice-last-passage), [GridWeight.lean](StationaryHorizon/GridWeight.lean) defines paths one row at a time. [LatticeQueue.lean](StationaryHorizon/LatticeQueue.lean) proves that iterating the queue from boundary increments gives both types of passage increments.

[GridExponential.lean](StationaryHorizon/GridExponential.lean) and [GridCell.lean](StationaryHorizon/GridCell.lean) adapt the exponential law, density and one-cell Burke proofs from [Janjigian, Rassoul-Agha and Seppäläinen’s LPP project](https://github.com/cjanjigi/LPP/tree/aed266c9cd28dde9f8b1744603dd37621472c0f7/Martin2004/Probability). These files retain their authors’ [Apache 2.0 license](LICENSE-LPP). The upstream toolchain differs, so these selected proofs are checked locally against this project’s mathlib. The normalized cell proof retains the minimum of the two incoming increments. [GridCellRates.lean](StationaryHorizon/GridCellRates.lean) scales it to arbitrary rates.

[GridScan.lean](StationaryHorizon/GridScan.lean) visits finitely many sites ending at a fixed cut. Each visit preserves the joint product law on two entire rows and an independent sojourn time. The strong law in [GridMean.lean](StationaryHorizon/GridMean.lean) makes the initial contribution and all sufficiently distant candidates smaller than the final service time. This proves exact eventual agreement at every fixed site in [LatticeCut.lean](StationaryHorizon/LatticeCut.lean). [GridBurke.lean](StationaryHorizon/GridBurke.lean) passes to this limit, then moves the cut to the right to identify the full departure and residual service rows.

### Quadrant coupling

[GridLayer.lean](StationaryHorizon/GridLayer.lean) updates a boundary row using successive fresh bulk rows. The joint Burke law keeps the next input independent of all future rows. [GridRegular.lean](StationaryHorizon/GridRegular.lean) proves simultaneous attainment of the half-plane maxima and absence of ties between predecessor heights. For each site, the incoming vertical increment at the previous column and the horizontal increment into its column are independent, with atomless laws.

For Lemma C.3, [GridStack.lean](StationaryHorizon/GridStack.lean) uses the Burke law at a fixed cut. One auxiliary coordinate per row is replaced by the actual vertical increment on the cut. All weights strictly to its right remain unchanged. [QuadrantInput.lean](StationaryHorizon/QuadrantInput.lean) passes to the limit and removes the unused auxiliary inputs. [GridAxes.lean](StationaryHorizon/GridAxes.lean) identifies the partial sums on both axes. [QuadrantCoupling.lean](StationaryHorizon/QuadrantCoupling.lean) compares actual lists of sites, tracing each maximizing path back from its endpoint to the first boundary site.

### Exponential exit bounds

[Lemma C.4](PROGRESS.md#lemma-c4) needs a restriction on the displacement. The proof follows the moment method of [Emrah, Janjigian and Seppäläinen](https://arxiv.org/pdf/2105.09402#page=25). [MixedTilt.lean](StationaryHorizon/MixedTilt.lean) changes the horizontal rate on precisely the finite set of relevant weights. The density factor cancels the contribution from the bottom edge. [RainsIdentity.lean](StationaryHorizon/RainsIdentity.lean) evaluates the remaining moment by the vertical increment law of C.3.

[QuadCompare.lean](StationaryHorizon/QuadCompare.lean) couples boundary rates by scaling a common array of exponentials. On the specified exit event two mixed models have equal passage times. [OppositeMoments.lean](StationaryHorizon/OppositeMoments.lean) bounds the square of its probability by two moments with opposite exponents. [RateExponent.lean](StationaryHorizon/RateExponent.lean) bounds their product by elementary inequalities. [FloorCoordinates.lean](StationaryHorizon/FloorCoordinates.lean) accounts for rounding both lattice coordinates.

### Half-plane exit bounds

[GridWinner.lean](StationaryHorizon/GridWinner.lean) identifies the maximizing starting columns in the boundary variational formula. [GridProject.lean](StationaryHorizon/GridProject.lean) follows a winner through the corner recursion. A start strictly to the right of the cut corresponds to a horizontal exit. A start at the cut counts as vertical. [LineSides.lean](StationaryHorizon/LineSides.lean) bounds the two tails of the rightmost winner using cuts on opposite sides of zero.

In [LineGeometry.lean](StationaryHorizon/LineGeometry.lean) the cuts have magnitude approximately half the target displacement. Their effect dominates the centering error for sufficiently large M. [LineFinite.lean](StationaryHorizon/LineFinite.lean) handles the varying rates, integer parts and target offsets. [HalfplaneCubic.lean](StationaryHorizon/HalfplaneCubic.lean) enlarges the prefactor for small M and proves both the eventual uniform estimate and the limsup in C.5. No independence across scales is required.

### Long-time exit points

[MetricCrossing.lean](StationaryHorizon/MetricCrossing.lean) and [FoldedComparison.lean](StationaryHorizon/FoldedComparison.lean) check counterexamples to all three parts of [Lemma B.5](PROGRESS.md#lemma-b5). Continuous maximizing paths imply the quadrangle inequality. [ExitOrder.lean](StationaryHorizon/ExitOrder.lean) uses it to compare increments and order the outputs of profiles with distinct asymptotic speeds.

[LinearExit.lean](StationaryHorizon/LinearExit.lean) proves confinement to the prescribed asymptotic speed in either time direction, on the global parabolic bound event of Lemma B.2. The argument covers upper semicontinuous initial data that can be minus infinity. The [proof notes](PROGRESS.md#lemmas-b6-and-b7) describe the two competing slopes and the separate derivative estimate.

[Evolution.lean](StationaryHorizon/Evolution.lean) proves continuity and attainment on the same event by maximizing a continuous score on the closed hypograph. [Growth.lean](StationaryHorizon/Growth.lean) bounds the height and localizes every maximizing point. [Drift.lean](StationaryHorizon/Drift.lean) proves that evolution preserves the drift conditions of Theorem 2.1.

### Attractiveness

[UniqueLaw.lean](StationaryHorizon/UniqueLaw.lean) combines the directed landscape law and the global bound of B.2 to prove attractiveness and uniqueness for finite tuples. The proof constructs measurable versions and proves weak convergence in both the compact-open and local hypograph topologies. The [proof notes](PROGRESS.md#measurable-versions-and-invariant-law-uniqueness) explain why equality in law transfers between the two spaces.

[Attractiveness.lean](StationaryHorizon/Attractiveness.lean) proves the compact-interval equality in probability from invariance and the landscape estimates. The proof allows arbitrary dependence between the initial profiles, the horizon and the landscape, subject to the invariance hypothesis on the horizon evolution. The [proof notes](PROGRESS.md#local-agreement-in-theorem-21) describe how to choose the comparison directions and the observation time.

[PathConvergence.lean](StationaryHorizon/PathConvergence.lean) deduces weak convergence in the compact-open topology and identifies any stationary path law under these hypotheses. The [topology notes](PROGRESS.md#weak-convergence-in-theorem-21) explain the counterexample to the converse implication about hypograph convergence in Section 2.3.

### Reflection of the stationary horizon

[HorizonReflection.lean](StationaryHorizon/HorizonReflection.lean) verifies invariance of finite-dimensional horizon laws under simultaneous reversal of directions and spatial coordinates. The [proof](PROGRESS.md#reflection-of-the-stationary-horizon) uses the inverse of the Brownian queue and the triangular construction in Chapter 2 of the dissertation.

### Towards Busemann limits

[Cone.lean](StationaryHorizon/Cone.lean) controls all maximizing intermediate points uniformly in the final time. [ConeLimit.lean](StationaryHorizon/ConeLimit.lean) reduces exact stabilization of increments on a spatial window to an [endpoint comparison](PROGRESS.md#uniform-control-of-intermediate-points).

[RayLimit.lean](StationaryHorizon/RayLimit.lean) constructs the [fixed-direction limit on the time-zero line](PROGRESS.md#fixed-direction-limits-on-a-line) as a measurable continuous profile. The probability-one event can depend on the direction.

[RayAttraction.lean](StationaryHorizon/RayAttraction.lean) gives eventual exact agreement with the spatial limit for every admissible initial profile. [ReflectedRayLaw.lean](StationaryHorizon/ReflectedRayLaw.lean) identifies the finite-dimensional laws with the horizon in reflected coordinates.

[RayHorizon.lean](StationaryHorizon/RayHorizon.lean) removes the reflection and constructs a measurable càdlàg version of the spatial limits with the stationary horizon law. [LineLimit.lean](StationaryHorizon/LineLimit.lean) transfers the result to each deterministic time and translates the cone estimate into absolute coordinates. The direction must be fixed before taking the full-measure event for exact stabilization.

[LocalizesAt.lean](StationaryHorizon/LocalizesAt.lean) bounds all maximizing crossings at a cut separated from a bounded starting box. The proof combines a cone estimate at a later time with quadratic bounds for the two legs of the path. [PullFrom.lean](StationaryHorizon/PullFrom.lean) then expresses all the limiting differences in the box through one bounded interval of the cut. Integer cuts suffice for [uniform space-time stabilization](StationaryHorizon/RayGap.lean). [GapRegularity.lean](StationaryHorizon/GapRegularity.lean) proves continuity, additivity and order. [GapExits.lean](StationaryHorizon/GapExits.lean) proves the backward variational formula with an attained maximum and a common bound on candidate exits over bounded directions.

[Busemann.lean](StationaryHorizon/Busemann.lean) defines the two signed processes by measurable limits along rational directions. [RationalSteps.lean](StationaryHorizon/RationalSteps.lean) combines the pullback through integer cuts with the horizon step property on compact spatial intervals. On the resulting single full-measure event each signed value agrees locally with every sufficiently close rational ray on that side. This gives [continuity, additivity and order](StationaryHorizon/SignedRegularity.lean), [backward KPZ evolution](StationaryHorizon/SignedEvolution.lean) and [local constancy on compact sets](StationaryHorizon/SignedSteps.lean).

[SignedBracket.lean](StationaryHorizon/SignedBracket.lean) traps all nearby horizontal increments between the two signed values. [RegularDirections.lean](StationaryHorizon/RegularDirections.lean) identifies the nonexceptional directions with those having uniform cone stabilization. This proves exact agreement on compact sets, [bounds at exceptional directions](StationaryHorizon/HorizontalLimits.lean), and [attraction from every admissible profile](StationaryHorizon/GlobalAttraction.lean). These arguments construct the process directly from the landscape without first choosing semi-infinite geodesics.

### Exceptional directions

[DirectionJumps.lean](StationaryHorizon/DirectionJumps.lean) proves local finiteness uniformly over compact sets of endpoint pairs. [DenseJumps.lean](StationaryHorizon/DenseJumps.lean) separates rational directions by their Brownian slopes. [JumpSymmetries.lean](StationaryHorizon/JumpSymmetries.lean) compares the joint hitting indicators of all rational open intervals. [JumpDescription.lean](StationaryHorizon/JumpDescription.lean) proves that they determine the closed jump set.

The proof of Theorem 5.5(ii) bypasses Section 8. On a bounded direction interval, [CappedGrid.lean](StationaryHorizon/CappedGrid.lean) sums the increments on a dyadic grid with each increase capped at M, then takes the supremum over refinements. This costs at most M per jump. By D.5 the expected cost on a spatial interval of length n is O(√n). Removing a unit at either end leaves the expected cost for length n−1 by translation invariance.

If the gap between the two signs increases on a unit interval and remains bounded to the right, choose an integer cap larger than its total increase on that ray. Cutting off the unit interval saves at least its positive increase at every length. [PersistentGain.lean](StationaryHorizon/PersistentGain.lean) rules this out almost surely by summing expected differences. [GapTails.lean](StationaryHorizon/GapTails.lean) applies the argument at both ends. Only countably many intervals and caps are needed, even for a random direction. [EndpointEscape.lean](StationaryHorizon/EndpointEscape.lean) uses quadrangle comparison and the sublinear parabolic error to control every maximizing endpoint. [GapPropagation.lean](StationaryHorizon/GapPropagation.lean) transfers divergence from integer times to all earlier times by backward evolution.

[BusemannLine.lean](StationaryHorizon/BusemannLine.lean) identifies both signs with the stationary horizon and its left limits at a fixed time, including random jump directions. [IndependentCut.lean](StationaryHorizon/IndependentCut.lean) uses the upstream finite reconstruction from adjacent slabs to prove independence across a deterministic time cut. [FutureBusemann.lean](StationaryHorizon/FutureBusemann.lean) reads the signed process above the cut from the future landscape alone.

### Landscape symmetries

[BusemannShift.lean](StationaryHorizon/BusemannShift.lean) proves pathwise covariance for all translations of the signed process. [BusemannStationary.lean](StationaryHorizon/BusemannStationary.lean) gives the joint law on continuous function spaces. For shifts whose time component tends to infinity in absolute value, [LandscapeTimeMixing.lean](StationaryHorizon/LandscapeTimeMixing.lean) and [JointMixing.lean](StationaryHorizon/JointMixing.lean) prove mixing using independence across a time cut and the upstream extension theorem for measures on a generating family.

The horizontal case reduces to the two-window instance of [Dauvergne, Proposition 2.6](https://arxiv.org/pdf/2202.01700#page=8) in [MixingFromCoupling.lean](StationaryHorizon/MixingFromCoupling.lean). The Brownian approximation replaces the Poisson approximation in that reference. [WindowBarrier.lean](StationaryHorizon/WindowBarrier.lean) extends each time interval of length d by d/16 at each end. This keeps both comparison legs away from the time diagonal, so [ExcursionWitness.lean](StationaryHorizon/ExcursionWitness.lean) needs only convergence on time-separated rectangles. [CouplingReduction.lean](StationaryHorizon/CouplingReduction.lean) gives the sufficient conditions for the coupling.

For the finite model, [RowLPP.lean](StationaryHorizon/RowLPP.lean) uses the upstream common-row and adjacent-row cuts. [RowExcursion.lean](StationaryHorizon/RowExcursion.lean) follows a maximizing first jump by induction. If two passage values differ even though the increments agree in a strip of radius 3/8, one optimizer reaches a rescaled distance between 3/8 and 1/2. [ScaledRows.lean](StationaryHorizon/ScaledRows.lean) matches the DOV centered readout and absorbs the error from rounding both time coordinates.

[SupportApproximation.lean](StationaryHorizon/SupportApproximation.lean) uses the open-set inequality for weak convergence to approach each support point while avoiding countably many vanishing errors, each eventually. [RowError.lean](StationaryHorizon/RowError.lean) supplies these bounds from the upstream uniform approximation on each rectangle. [JointRowApproximation.lean](StationaryHorizon/JointRowApproximation.lean) and [SpatialRowCoupling.lean](StationaryHorizon/SpatialRowCoupling.lean) transfer the strip argument to a joint weak limit.

The unit-interval readout uses k transitions on k+1 rows. [UnitRows.lean](StationaryHorizon/UnitRows.lean) converts between the two normalizations exactly, and [UnitParameters.lean](StationaryHorizon/UnitParameters.lean) proves that the factors tend to one and the additive corrections vanish. [RowIdentification.lean](StationaryHorizon/RowIdentification.lean) combines the fixed-slab Airy-sheet limit with independence and attained metric composition along the same subsequence. Uniqueness then identifies the marginal law. [CoupledSubsequence.lean](StationaryHorizon/CoupledSubsequence.lean) preserves independence among the chosen copies in the joint limit. [SharedIncrements.lean](StationaryHorizon/SharedIncrements.lean) reduces B.3 to the construction of the Brownian input array.

[StitchRow.lean](StationaryHorizon/StitchRow.lean) joins independent two-sided Brownian paths at a deterministic cut and pins the result at zero. [SharedRows.lean](StationaryHorizon/SharedRows.lean) applies this operation on each row, switching copies halfway between adjacent window centers in rescaled coordinates. Each copy keeps its original increments throughout its own strip. [SpatialBrownian.lean](StationaryHorizon/SpatialBrownian.lean) proves B.3 for any finite number of copies, then applies the two-copy case to prove B.4 and joint mixing in Theorem 5.3(ii).

The [proofs for B.1](PROGRESS.md#lemma-b1) verify space-time shifts, skew stationarity, rescaling and simultaneous reversal of space and time as equalities of laws on the continuous function space. The proof of the Busemann law combines this reversal with [reflection of the stationary horizon](StationaryHorizon/HorizonReflection.lean). It requires no Poisson LPP limit or separate spatial or temporal reflection of the landscape.

### Evolution on the direction state space

[StateSpace.lean](StationaryHorizon/StateSpace.lean) proves that Y is Borel in the space of càdlàg paths of continuous profiles. [DirectionStationarity.lean](StationaryHorizon/DirectionStationarity.lean) establishes the Markov transition law for every finite observation history and uniqueness of the invariant law on Y. See the [proof of Lemma 3.1](PROGRESS.md#lemma-31).

### Ordering and uniqueness of geodesics

[RayStick.lean](StationaryHorizon/RayStick.lean) transfers local agreement of Busemann functions to the optimizing sets on bounded windows. [FiniteTrap.lean](StationaryHorizon/FiniteTrap.lean) compares all starting points in a box with two fixed rays at nearby directions. The uniform bounds yield Theorem 6.5 in [FiniteAgreement.lean](StationaryHorizon/FiniteAgreement.lean).

[UniqueBrownianMax.lean](StationaryHorizon/UniqueBrownianMax.lean) rules out ties after adding independent Brownian motion with drift to any continuous random profile. Two rational cuts between distinct maximizers would express an independent Gaussian increment as a measurable function of the background and the two exterior paths. [NoFork.lean](StationaryHorizon/NoFork.lean) applies this at countably many times and directions to prove uniqueness from a prescribed point for all signed directions.

[RayMeeting.lean](StationaryHorizon/RayMeeting.lean) inserts a rational point strictly between two paths before a meeting. Both continuations must maximize from this point, which forces agreement. [MaxesLimit.lean](StationaryHorizon/MaxesLimit.lean) and [StartLimits.lean](StationaryHorizon/StartLimits.lean) give the starting point limits from compactness and the closed graph of the optimizing sets away from the time diagonal. [CountableForks.lean](StationaryHorizon/CountableForks.lean) assigns a distinct rational to every disjoint open gap at a fixed time.

### Unbounded sets of nonunique starts

The proof of Theorem 6.1(ii) uses independent Brownian increments in place of the finiteness result for unique finite geodesics. [BrownianRough.lean](StationaryHorizon/BrownianRough.lean) bounds the chance of an increment of order h by a constant times √h, uniformly in a deterministic shift. Conditioning on an independent background preserves this estimate. [BoundedSlopes.lean](StationaryHorizon/BoundedSlopes.lean) uses Fubini and almost everywhere differentiability of monotone functions to rule out any interval of decrease.

[RoughEvent.lean](StationaryHorizon/RoughEvent.lean) transfers this result from rational to arbitrary signed directions. [EndpointHole.lean](StationaryHorizon/EndpointHole.lean) finds a missing open subinterval in every target interval. The quadrangle inequality propagates a strict increase in the score to all starts farther right. A start far enough to the left excludes the remaining paths by monotonicity. [UnboundedForks.lean](StationaryHorizon/UnboundedForks.lean) restarts at a rational time and uses Lemma 6.7 to produce nonunique starts arbitrarily far to either side.

### Coalescence

[EqualPrefixes.lean](StationaryHorizon/EqualPrefixes.lean) uses additivity and the two weight bounds to exchange signed directions when their increments agree. [SharedCoalescence.lean](StationaryHorizon/SharedCoalescence.lean) locates the first intersection of two rays with different speeds. Both pairs with the same direction then meet at exactly this point. [CompactCoalescence.lean](StationaryHorizon/CompactCoalescence.lean) chooses a nearby direction with the same increment and bounds every path from the compact set between two such rays.

[Rejoin.lean](StationaryHorizon/Rejoin.lean) shows that any meeting preceded by a separation is permanent, including for starts on different time slices. [SplitInterval.lean](StationaryHorizon/SplitInterval.lean) identifies the separation times as the open interval between their infimum and supremum.

[OppositeSigns.lean](StationaryHorizon/OppositeSigns.lean) shows that even arbitrarily late meetings of opposite signs identify every Busemann increment. [Classification.lean](StationaryHorizon/Classification.lean) proves the seven equivalent conditions of Theorem 7.3 and applies them to all directed geodesics. [FixedRays.lean](StationaryHorizon/FixedRays.lean) recovers Theorem 4.1. [OriginalDifference.lean](StationaryHorizon/OriginalDifference.lean) proves the representation at the earliest point of the common tail, using zero landscape weight from a point to itself.

[LeftSeam.lean](StationaryHorizon/LeftSeam.lean) selects the leftmost maximizing intermediate point at each time. The quadrangle inequality and metric composition show that these choices are compatible. [ThroughMaximizer.lean](StationaryHorizon/ThroughMaximizer.lean) extends the resulting segment through a prescribed maximizing point, so Theorem 4.3 covers all maximizers.

### Compactness and overlap of finite geodesics

[SegmentDeficit.lean](StationaryHorizon/SegmentDeficit.lean) subtracts the landscape weight from a fixed Busemann increment. This nonnegative quantity is additive along a geodesic. Bounding it at the endpoints controls every subsegment. The short-time parabolic bound then gives a common modulus of continuity in [SegmentSequence.lean](StationaryHorizon/SegmentSequence.lean). [GraphLimit.lean](StationaryHorizon/GraphLimit.lean) reconstructs the limiting path directly from its graph and passes the weight identities to the limit.

For B.12, [UniqueSegment.lean](StationaryHorizon/UniqueSegment.lean) proves that the overlap is an interval by splicing at two points of agreement. [Overlap.lean](StationaryHorizon/Overlap.lean) uses the meeting bound B.10 inside two fixed time intervals to prove convergence of the ends of that interval. The meeting bound remains an explicit hypothesis. [MeetingReduction.lean](StationaryHorizon/MeetingReduction.lean) reduces it to finiteness at rational times for all paths, including paths between endpoints admitting several geodesics.

The proof of B.14 in [FiniteSlice.lean](StationaryHorizon/FiniteSlice.lean) starts directly with infinitely many distinct crossing positions. It extracts converging endpoints and then converging graphs. Case (i) of B.12 makes the positions eventually identical. This avoids assuming uniqueness at the limiting endpoints as in the opening of the paper's contradiction argument. The terminal time in that paragraph should be u, with t the intermediate time.

### A Brownian reduction of the meeting estimate

At a fixed intermediate time, [IncidentHorizons.lean](StationaryHorizon/IncidentHorizons.lean) constructs independent stationary horizons for the two sides of the time cut. The past one uses joint space-time reversal and the reflection law D.6. The quadrangle inequalities in [SliceComparison.lean](StationaryHorizon/SliceComparison.lean) bound the increments of both kernels in a box by increments from two sufficiently extreme directions. Every geodesic crossing must then be a left record of the sum of the two upper profiles and a right record of the sum of the two lower profiles.

Write the independent input pairs as (a,b) and (c,d), with drifts increasing in each pair. The first upper profile differs from a by the running maximum of b−a, up to a constant. Where b−a attains its past maximum, increments into the record point are bounded above by the increments of b. Off this record set the difference is locally constant. Applying this observation to both pairs in [QueueSites.lean](StationaryHorizon/QueueSites.lean) leaves the following probability estimate. Exclude a point that is simultaneously a local left record of b−a, a local left record of b+c or b+d, and a local right record of a+c. Interchange the two pairs for the other case.

Excluding these records ensures that nearby candidate crossings maximize the same Brownian sum on a common interval with rational endpoints. Uniqueness and compactness then imply finiteness. [BrownianMeeting.lean](StationaryHorizon/BrownianMeeting.lean) proves the implication from the record estimate to B.10.

[WedgeRate.lean](StationaryHorizon/WedgeRate.lean) proves the first probability estimate for this approach. For independent standard Brownian paths X,Y, the probability of staying in X < a and |Y| ≤ c(a−X) until t is o(1/√t) for any a > 0 and c ≥ 0. Reflection gives conservation of the expected distance a−X for paths killed at X = a. Imposing the side conditions makes the corresponding expectation decrease. When the endpoint distance lies between ε√t and C√t, a fresh Brownian increment has a uniformly positive probability of leaving the wedge while staying in the half-plane. The drop in expectation between t and 2t tends to zero, so the probability of this middle band is o(1/√t). A Gaussian density bound handles smaller distances and the expectation bounds the far tail.

For a grid of n intervals, rescale one interval to [0,1] and test the preceding and following n time units. [CellTrial.lean](StationaryHorizon/CellTrial.lean) defines the necessary inequalities. In the reversed past increments A,B,C,D, put J = C or D. The two left constraints bound A−B and −B−J by the oscillation inside the cell. In orthogonal coordinates U = (A−2B−J)/√6 and V = (A+J)/√2 this forces survival in a wedge. To the right, the independent normalized sum of the two lower inputs must stay below a single barrier.

[TrialEstimate.lean](StationaryHorizon/TrialEstimate.lean) conditions on the four paths inside the cell. For fixed barrier height M > 0, the two survival bounds give a product of order o(1/n). This product times n is bounded by 4M². The reflection principle gives a finite second moment for the random height from the cell, so dominated convergence in [GridCost.lean](StationaryHorizon/GridCost.lean) still gives a vanishing bound after summation.

[RecordWindowNull.lean](StationaryHorizon/RecordWindowNull.lean) uses the grid on the middle third of a fixed window. On the window the event is the projection of a closed set over a compact set of possible record positions. Exponential tilting of each of four independent Wiener segments transfers the zero probability to arbitrary drifts. A countable family of translated and rescaled windows covers all possible local records. [RecordAvoidance.lean](StationaryHorizon/RecordAvoidance.lean) concludes the argument for B.10. The same estimate removes the hypotheses left in the proofs of B.12 and B.14.

For Theorem 8.2, [FiniteStarts.lean](StationaryHorizon/FiniteStarts.lean) uses a further consequence of the proof. At any fixed rational time after the start, the possible ray positions for starts in a bounded interval form a finite set. The one-sided limits in the starting position must therefore be attained throughout a one-sided neighborhood. If neither extreme splits immediately, choose a rational time in their common initial segments. The two one-sided equalities and Theorem 7.9 force the direction gap to be locally constant. This proves the converse inclusion. The gap diverges in both tails for every exceptional direction, giving Theorem 2.10(iv).

### Directions and splitting points

[EveryRay.lean](StationaryHorizon/EveryRay.lean) finds the direction of an arbitrary semi-infinite geodesic by a supremum of slopes. A single observation time bounds this supremum, and a comparison at arbitrarily late times gives the lower bound on the limiting speed. [PlanarNull.lean](StationaryHorizon/PlanarNull.lean) proves measurability by projecting the closed equality conditions for two distinct maximizers from a locally compact space. Countability on horizontal lines then yields the null set in [Theorem 2.5](StationaryHorizon/MainGeodesics.lean).

[SignEquivalence.lean](StationaryHorizon/SignEquivalence.lean) and [CommonPrefixes.lean](StationaryHorizon/CommonPrefixes.lean) relate coalescence points to equality of increments across a jump and across an interval of directions. [SplitSegment.lean](StationaryHorizon/SplitSegment.lean) brackets an extreme segment between the signs at a unique direction. The last common point of those paths is a splitting point. [SplitDense.lean](StationaryHorizon/SplitDense.lean) uses short pieces of a single ray for the density argument.

[SplitVariation.lean](StationaryHorizon/SplitVariation.lean) shows that local constancy of the difference profile gives agreement of both pairs of extreme paths on an initial interval. [FixedSplit.lean](StationaryHorizon/FixedSplit.lean) combines spatial translation, local agreement of the horizon and uniqueness from a prescribed start to prove Theorem 2.10(ii) independently of the cited disjointness estimate.

### Restarting the difference profile

For [Lemma 8.4](https://arxiv.org/pdf/2203.13242#page=40) the formula defining the law uses twice a standard Brownian motion plus linear drift. Its variance rate is four. [CapHit.lean](StationaryHorizon/CapHit.lean) invokes the Brownian strong Markov theorem at bounded stopping times. Increasing the cap gives the identity on finite hits. [PassageFactor.lean](StationaryHorizon/PassageFactor.lean) integrates over an independent starting level. The result is an identity on all measurable rectangles of times and paths. Equivalently, a version of the conditional law at every finite hit is the same running-maximum law.

Equation (8.10) requires almost sure hitting. With starting value −4 and drift −2, the event that the standard Brownian motion minus time stays below one has positive probability. On this event the process stays strictly negative forever. [DriftDriver.lean](StationaryHorizon/DriftDriver.lean) verifies the counterexample. [RestartLaw.lean](StationaryHorizon/RestartLaw.lean) proves the unconditional formula under almost sure hitting and proves this hypothesis for all nonnegative drifts.

In Corollary 8.5 the drift is strictly positive. [IncrementPathLaw.lean](StationaryHorizon/IncrementPathLaw.lean) identifies the whole forward difference path using two independent Brownian halves. The reversed past provides the independent exponential barrier. The fresh running maximum is positive at every positive time almost surely. Thus the first barrier hit agrees with the infimum of the times of strict separation. [DyadicRestart.lean](StationaryHorizon/DyadicRestart.lean) proves the corollary for arbitrary positive spacing and specializes to every cell of the paper's grid.

### Intensity of the separation points

[JumpPoints.lean](StationaryHorizon/JumpPoints.lean) sums a Dirac mass at the first separation and direction for each jump that separates to the right. A profile that stays zero contributes no mass. For a fixed positive t, separation strictly before t is equivalent to a jump in the spatial increment from zero to t. [ArrivalMean.lean](StationaryHorizon/ArrivalMean.lean) uses the expected count from Theorem D.5. [ArrivalDensity.lean](StationaryHorizon/ArrivalDensity.lean) integrates the density √(2/(πτ)) up to t, including the integrable singularity at zero. [ArrivalIntensity.lean](StationaryHorizon/ArrivalIntensity.lean) extends the expected count to all Borel sets using increasing windows of finite mean.

### The Palm law on one side

[MarkGrid.lean](StationaryHorizon/MarkGrid.lean) bisects the direction interval under study. This keeps the outer endpoints fixed and avoids errors from cells that cross the boundary. For the time coordinate, strict separation before t is detected by a positive difference at t. [FineCells.lean](StationaryHorizon/FineCells.lean) uses local finiteness in the direction interval. For any bounded spatial window, almost surely every sufficiently fine grid captures each relevant jump exactly on that window.

For Lemma 8.7 the generating tests are finite intersections of strict upper bounds on path evaluations. [MarkLimit.lean](StationaryHorizon/MarkLimit.lean) uses the fact that the running maxima decrease to their zero-drift values as the positive drift decreases to zero. This gives convergence of the probabilities on these tests without any assumption on atoms at their boundaries. The expected total number of jumps provides the integrable bound for passing to the limit in the marked counts.

[Campbell.lean](StationaryHorizon/Campbell.lean) proves that the mean measure of locations and marks factors into the intensity and the zero-drift running-maximum law. [ArrivalPalm.lean](StationaryHorizon/ArrivalPalm.lean) proves the constant-kernel formula and uniqueness for every version by restriction to windows of finite intensity. A null set of marks gives expected count zero, so almost surely no jump has a mark in that set. For Corollary 8.10, [JumpTails.lean](StationaryHorizon/JumpTails.lean) applies this to bounded marks, then shifts the spatial origin through the integers and reflects both space and direction.

### Dimension of the splitting set

[JumpControl.lean](StationaryHorizon/JumpControl.lean) bounds the increase of each jump in a direction interval by the total increase of the difference between the endpoint profiles. A countable family of such intervals covers the direction line. This permits a direct argument for Corollary 8.11 without a separate record-time dimension theorem.

For the upper bound, cover a unit spatial interval by cells of width δ and retain a cell if the endpoint difference changes on its enlargement by δ on each side. Enlarging the cell covers points of variation on grid boundaries. The expected jump count from D.5 gives a probability bound proportional to √δ. Each retained cell costs √δ in the Hausdorff measure of order one half. [MeshCost.lean](StationaryHorizon/MeshCost.lean) uses Fatou's lemma to obtain an almost surely finite lower limit of the total cost.

For the lower bound, [HorizonMoment.lean](StationaryHorizon/HorizonMoment.lean) uses Gaussian moments of arbitrarily high order on bounded windows. [HorizonHolder.lean](StationaryHorizon/HorizonHolder.lean) applies the metric Kolmogorov–Chentsov theorem from KPZ and identifies the modification with the given continuous path on a countable dense set and then everywhere. The jump inherits local Hölder bounds with exponents approaching one half. It maps its variation set onto the line because the first point of each level belongs to that set. The dimension inequality for Hölder maps gives the lower bound.

[SplittingDimension.lean](StationaryHorizon/SplittingDimension.lean) identifies this variation set with the support of the Stieltjes measure. The horizontal Busemann process and the countable remainder from Theorem 8.2 then give Theorem 2.10(iii).

### The two restarted paths

For Theorem 8.13, the Brownian input before zero determines the entire left increment, including its separation point. [PastRestart.lean](StationaryHorizon/PastRestart.lean) fixes this past and applies the hitting-time identity to the independent future. [PairFactor.lean](StationaryHorizon/PairFactor.lean) transfers the resulting independence to a pair of horizon profiles and then reflects them. This step does not require independence of the two separation times.

[PairedLimit.lean](StationaryHorizon/PairedLimit.lean) uses Corollary 8.10 to ensure both separations are finite for every jump seen in a bounded box. At a sufficiently fine resolution each relevant cell gives the correct two marks on any fixed compact window. [LeftArrivals.lean](StationaryHorizon/LeftArrivals.lean) reflects the resulting point measure so that its location is the backward separation and the marks are in the order used in the paper. [PairPalm.lean](StationaryHorizon/PairPalm.lean) identifies the product law and proves the null-set conclusion simultaneously in direction.

### Brownian local time

[BusemannPalm.lean](StationaryHorizon/BusemannPalm.lean) applies the two-sided Palm identity to a horizontal version of the Busemann process, simultaneously identifying both separation times and the exceptional set. The time slice can be any fixed real number.

[LevyIdentity.lean](StationaryHorizon/LevyIdentity.lean) proves the process law needed for Theorem 8.1. On each compact time interval the symmetric local time at zero of a standard Brownian motion is defined by Tanaka’s formula, the absolute value of the path minus the Itô integral of its sign. The normalization for the paper is twice this local time. [SignIntegral.lean](StationaryHorizon/SignIntegral.lean) constructs the integral of the negative sign using the KPZ stochastic integral. The value of the sign at zero does not affect the integral, as shown by a time and probability null-set argument.

[TanakaTransform.lean](StationaryHorizon/TanakaTransform.lean) reflects the increments of a partition cell according to the sign of the original path at the left endpoint. Processing the cells from right to left proves that the transformed path has Wiener law. [CrossingClose.lean](StationaryHorizon/CrossingClose.lean) bounds the distance between the discrete local time and the transformed running maximum by the largest oscillation from a cell’s left endpoint. Continuity makes this error vanish. A subsequence of the sign integrals converges uniformly almost surely, identifying the entire law on each compact interval.

### Direction jumps and spatial agreement

[ExpectedJumps.lean](StationaryHorizon/ExpectedJumps.lean) computes the expected number of jumps by differentiating the probability of a zero gap and counting changes on dyadic grids. [WindowSteps.lean](StationaryHorizon/WindowSteps.lean) and [WindowJumps.lean](StationaryHorizon/WindowJumps.lean) pass from increments to profiles restricted to compact intervals. [Separation.lean](StationaryHorizon/Separation.lean) identifies the interval where any two directions agree. [EdgeJumps.lean](StationaryHorizon/EdgeJumps.lean) finds jumps at both boundaries and proves density of the jump directions. See the [correspondence for D.5(ix)](PROGRESS.md#theorem-d5ix) for the left endpoint convention.
