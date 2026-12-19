# Theorem correspondence

The numbering follows arXiv 2203.13242, including shared counters for definitions and remarks. The **55 entries in the BLPP scope** comprise 54 full results, including the corrected statements of Lemmas 8.4 and B.5 and Theorem D.5, and the symmetries used from Lemma B.1. The two separate reflections in B.1(iii) are excluded. They do not enter any of the main theorems.

The ten rows marked **Outside scope** record the exponential LPP route for reference. The BLPP proof of Theorem 2.1 uses Chapter 3 of Sorensen's dissertation. It bypasses Lemma 3.2, all of Appendix C and Theorem D.4. Previously checked exponential results do not contribute to the BLPP count.

| Result | Source | Status | Lean declaration |
|---|---|---|---|
| theorem 2.1 | thm:invariance_of_SH | Verified for the directed landscape. Includes invariance in the direction path space, exact local agreement with probability tending to one, weak convergence in both spaces and uniqueness for arbitrary coupled initial data. | StationaryHorizon.stationary_horizon, landscape_invariance, landscape_attraction, horizon_invariant_UC, unique_Y |
| theorem 2.5 | thm:DLSIG_main | Verified. Every semi-infinite geodesic has a direction. Includes a single planar null set for uniqueness in all regular directions and two coalescing families that eventually separate for every exceptional direction. | StationaryHorizon.semi_infinite_geodesics, all_rays_directed, OrderedEvent.planar_null, OrderedEvent.classification, OrderedEvent.opposite_separation |
| theorem 2.10 | thm:Split_pts | Verified. For (iii) the event covers all exceptional directions on any fixed time slice. Unboundedness in (iv) holds simultaneously for all times. | StationaryHorizon.split_dense, fixed_no_split, split_dimension, variation_tails, split_unbounded |
| lemma 3.1 | lem:KPZ_preserve_Y | Verified. One full-measure event works for every initial state and time. The Markov identity gives the joint law at arbitrary finite sets of observation times. | StationaryHorizon.measurableSet_Y, landscape_regular, RegularLandscape.yFlow_apply, RegularLandscape.flow, landscape_markov |
| lemma 3.2 | goal46 | Outside scope. The exponential height limit is bypassed. The BLPP argument uses fixed-endpoint convergence and stationarity of joint increments. | BLPP alternative in StationaryHorizon.SheetApproximation.height_limit and stationary_horizon |
| theorem 4.1 | thm:RV-SIG-thm | Verified directly. For a prescribed point the set of nonunique directions is almost surely exactly the countable set of jumps. | StationaryHorizon.fixed_point_rays, fixed_direction_rays, fixed_point_direction, RayEvent.outer_rays |
| theorem 4.3 | thm:RV-Buse | Verified for fixed directions by identifying the signed cocycle with the original difference at coalescence. Equality in the variational formula characterizes all ray locations, including nonextreme maximizing points. | StationaryHorizon.nonexceptional_ae, OrderedEvent.original_difference, busemann_line, HorizonLaws.fixed_direction, BusemannEvent.add, BusemannEvent.backward, RayEvent.equality_iff_ray, BusemannEvent.continuous, BusemannEvent.compare |
| theorem 5.1 | thm:DL_Buse_summ | Verified. One full-measure event works for all eight parts. The limits in (vi)–(vii) allow arbitrary filters. In (viii) the initial profile is fixed before the time threshold is chosen. | StationaryHorizon.measurable_busemann, busemann_event, BusemannEvent.continuous, BusemannEvent.add, BusemannEvent.compare, BusemannEvent.backward, RationalSteps.compact_stick, BusemannEvent.compact_limit, BusemannEvent.horizontal_limits, BusemannEvent.attraction |
| theorem 5.3 | thm:Buse_dist_intro | Verified. Independence across a time cut, joint stationarity and mixing along every nonzero space-time direction, and identification of the horizontal process with the stationary horizon. | StationaryHorizon.busemann_independent, busemann_stationary, busemann_mixing, busemann_line, busemann_line_law |
| theorem 5.5 | thm:DLBusedc_description | Verified. Includes the simultaneous divergence criterion and union over arbitrary escaping sequences. The distributional equalities use the joint array of rational open-interval hitting events for closed discrete sets. | StationaryHorizon.BusemannEvent.jump_mono, exceptional_iff_tails, exceptional_union, exceptional_description, nonexceptional_ae, BusemannEvent.discrete_jumps, BusemannEvent.constant_off_jumps, horizontal_jumps_unbounded, jumpTests_injective, jump_symmetries |
| theorem 5.9 | thm:DL_SIG_cons_intro | Verified. Includes uniform boundedness, arbitrary sequences of maximizers and geodesics, continuity, prescribed direction, extremality and consistency. | StationaryHorizon.ray_event, BusemannEvent.maxes_bound, RayEvent.spliced_geodesic, RayEvent.signed_geodesic, GeodesicOn.partition |
| lemma 5.12 | lem:DL_horiz_Buse | Verified. The difference at the first point of the common tail agrees with both signs in every rational direction, including when the point is itself a start. | StationaryHorizon.BusemannEvent.eq_gap, OrderedEvent.coalescence_time, OrderedEvent.original_difference, BusemannEvent.add, RationalSteps.compact_stick, BusemannEvent.continuous, signed_drift |
| lemma 5.13 | lem:bounded_maxes | Verified, including compact bounds for all near maximizers with fixed tolerance. | StationaryHorizon.BusemannEvent.score_tails, BusemannEvent.near_maxes_bound, BusemannEvent.extreme |
| lemma 5.14 | lem:L_and_Buse_ineq | Verified | StationaryHorizon.BusemannEvent.weight_le, BusemannEvent.maxes_iff |
| lemma 5.15 | lem:RM_geod_SIG | Verified for both extremes. | StationaryHorizon.Calibrated.exchange, BusemannEvent.consistent, BusemannEvent.ray_restart |
| lemma 5.16 | Full probability of Ω₂ | Verified, including the inherited meeting and slice conditions. The first two additional clauses hold for every time. | StationaryHorizon.geometry_event, RationalSteps.compact_stick, RayEvent.exceptional_line, exceptional_description, all_direction_limits |
| theorem 6.1 | thm:DLNU | Verified. This includes both rational unions, uniqueness for a prescribed start and countably infinite sets unbounded in both directions on every time slice, simultaneously in the signed direction. | StationaryHorizon.BusemannEvent.rational_forks, fixed_no_fork, rough_event, RoughEvent.fork_counts, RoughEvent.fork_sequences |
| theorem 6.3 | thm:g_basic_prop | Verified. All five parts hold simultaneously, including coalescence after any meeting of two calibrated rays from distinct positions on a common time slice. | StationaryHorizon.ordered_event, BusemannEvent.ray_order, BusemannEvent.ray_stick, all_direction_limits, OrderedEvent.cross_order, OrderedEvent.meeting, OrderedEvent.start_limits, BusemannEvent.start_continuous, BusemannEvent.start_escape |
| theorem 6.5 | thm:all_SIG_thm_intro | Verified. Uniform trapping gives exact agreement on any common interval, with arbitrary filters of targets escaping in the prescribed direction. | StationaryHorizon.RayEvent.finite_trap, RayEvent.finite_limits, RayEvent.outer_rays, DirectedRay.between, RayEvent.finite_agreement, RayEvent.unique_agreement |
| lemma 6.7 | lem:NU_line | Verified for every starting time, with either choice of extreme at rational starts. | StationaryHorizon.OrderedEvent.gap_fork |
| theorem 7.1 | thm:DL_all_coal | Verified for every signed direction on one event. Includes uniform coalescence over compact sets, coalescence at first meeting after both starts and exactly one bounded open separation interval for distinct rays from a common start. | StationaryHorizon.ordered_event, OrderedEvent.coalescence, OrderedEvent.compact_coalescence, OrderedEvent.first_common, OrderedEvent.split_interval |
| theorem 7.3 | thm:DL_good_dir_classification | Verified. All seven equivalent conditions and calibration of every directed geodesic in the nonexceptional case. | StationaryHorizon.OrderedEvent.classification, OrderedEvent.regular_of_meetings, OrderedEvent.opposite_separation, DirectedRay.calibrated |
| lemma 7.5 | lem:Buse_equality_coal | Verified, including the two signs at the same direction. | StationaryHorizon.BusemannEvent.change_signs, BusemannEvent.equal_prefixes |
| lemma 7.6 | lem:DL_LR_coal | Verified, including equality of the first intersection times and positions. | StationaryHorizon.DirectedRay.first_crossing, OrderedEvent.shared_coalescence |
| theorem 7.8 | thm:DL_eq_Buse_cpt_paths | Verified. Equality of the increments is equivalent to a common coalescence point and common paths for both signs throughout the interval of directions. | StationaryHorizon.SharedPoint.same_increment, SharedPoint.common_prefixes, OrderedEvent.interval_equivalence |
| theorem 7.9 | thm:Buse_pm_equiv | Verified, including equivalence with intersection of the outer paths. | StationaryHorizon.OrderedEvent.outer_meeting, OrderedEvent.sign_equivalence |
| theorem 8.1 | thm:BusePalm | Verified at any fixed time. The product Palm law is that of two independent running maxima, equivalently two independent normalized local times by Lévy's identity. | StationaryHorizon.busemann_palm, BusemannPairVersion, NormalizedLocalTimeLaw, levy_record_law, signIntegral_exists, tanakaTransform_preserves, crossingSum_uniform |
| theorem 8.2 | thm:random_supp | Verified for every time and direction on a single event. Finiteness of crossing positions turns one-sided convergence into equality at a rational time. | StationaryHorizon.splitting_variation, FiniteCrossings.start_stick, FiniteCrossings.variation_side, OrderedEvent.side_variation, OrderedEvent.split_extra, OrderedEvent.countable_extra |
| lemma 8.4 | lem:WBSM | Verified (8.9) at finite hits for every drift. Verified (8.10) under almost sure hitting, including every nonnegative drift. A negative drift counterexample shows why the unrestricted statement needs this qualification. | StationaryHorizon.restart_at_passage, restart_unconditional, restart_nonnegative, negative_drift_no_hit |
| corollary 8.5 | cor:discrete_restart | Verified for all positive spacings. Includes strictly positive finite separation and the joint law of separation time and restarted profile. | StationaryHorizon.HorizonLaws.rightIncrement_law, positive_after_onset, delayed_restart, HorizonLaws.increment_restart, HorizonLaws.dyadic_restart |
| lemma 8.6 | lm:ac | Verified for all Borel sets, with the density and mutual absolute continuity on the positive half-plane. | StationaryHorizon.HorizonLaws.arrival_intensity, arrivalIntensity_density, arrivalIntensity_equivalent |
| lemma 8.7 | lm:SH5 | Verified on all Borel sets of locations and paths by bisection of the direction interval and eventual exact agreement on compact windows. | StationaryHorizon.HorizonLaws.marked_mean, HorizonLaws.campbell, HorizonLaws.grid_factor, HorizonLaws.box_factor, fine_cells_match, MarkTest.restart_limit |
| theorem 8.8 | thm:Lac | Verified. The constant kernel satisfies the disintegration identity and every Palm probability kernel agrees with it Lebesgue-almost everywhere. | StationaryHorizon.IsArrivalPalm, HorizonLaws.constant_palm, window_kernel_unique, HorizonLaws.palm_unique |
| theorem 8.9 | thm:Lac5 | Verified for arbitrary Borel null sets of the running-maximum law, simultaneously over the jump directions. | StationaryHorizon.HorizonLaws.no_null_marks, mark_excluded |
| corollary 8.10 | cor:dcLR | Verified for every càdlàg stationary horizon. Nonzero jumps diverge in both tails simultaneously in direction. | StationaryHorizon.HorizonLaws.jump_tails, HorizonLaws.jump_atTop, HorizonLaws.forward_unbounded, HorizonLaws.reflect_jumps |
| corollary 8.11 | cor:SHHaus1/2 | Verified simultaneously for all nonzero jumps. Uses the expected jump count for the upper bound and local Hölder continuity for the lower bound. | StationaryHorizon.HorizonLaws.jump_dimension, stieltjes_support, HorizonLaws.jump_upper, HorizonLaws.jump_lower, HorizonLaws.window_holder |
| theorem 8.13 | thm:indep_loc | Verified. Relative to the backward separation and direction, the two restarted profiles have product Palm law. Every nonzero jump simultaneously avoids a given null set. | StationaryHorizon.HorizonLaws.gapPair_law, HorizonLaws.past_factor, HorizonLaws.paired_campbell, HorizonLaws.left_campbell, IsPairPalm, HorizonLaws.pair_constant_palm, HorizonLaws.pair_palm_unique, HorizonLaws.no_null_pairs |
| lemma 8.15 | lem:rm_geod | Verified for both extremes. The intermediate values of an extreme segment are defined by extremality in metric composition. | StationaryHorizon.escape_event, EscapeEvent.bracket_direction, BusemannEvent.last_common, EscapeEvent.split_segment |
| lemma A.1 | lemma:max_monotonicity | Verified | StationaryHorizon.extremal_maximizers, StationaryHorizon.maximizer_order |
| lemma A.2 | lem:ext_mont | Verified | StationaryHorizon.increment_gap |
| lemma A.3 | lemma:convergence of maximizers from converging functions | Verified | StationaryHorizon.limit_maximizer |
| lemma B.1 | lm:landscape_symm | Verified in the agreed scope. Parts (i), (ii), (iv) and simultaneous space-time reversal. The separate reflections in (iii) are outside scope. | StationaryHorizon.move_value, move_law, flip_value, flip_law, dilate_value, dilate_law |
| lemma B.2 | lem:Landscape_global_bound | Verified with a measurable random constant and the Euclidean norm in the paper. | StationaryHorizon.landscape_parabolic_bound, parabolic_coordinates, landscape_bound_ae |
| lemma B.3 | lem:DL_erg_coup | Verified by a Brownian approximation with any finite number of independent copies. The time threshold is common to all windows. | StationaryHorizon.GlobalParabolicBound.window_barrier, scaledRows_comparison, joint_row_approximation, interpolantLaw_subseq, spatial_coupling_of_shared_increments, sharedRows_agree, landscape_spatial_coupling |
| lemma B.4 | lm:horiz_shift_mix | Verified for every nonzero shift direction, including both purely spatial directions. | StationaryHorizon.landscape_time_mixing, SpatialCoupling.horizontal, SpatialCoupling.mixing, landscape_mixing |
| lemma B.5 | lem:DL_crossing_facts | Verified with a corrected hypothesis. All three parts fail for metric composition alone. Continuous maximizing paths suffice for (i), and the quadrangle inequality and attained exits suffice for (ii) and (iii). | StationaryHorizon.folded_not_quadrangle, folded_comparison_counterexample, folded_has_exits, MetricComposition.quadrangle, Quadrangle.preserve_order, Quadrangle.exit_comparison |
| lemma B.6 | lem:unq | Verified in both time directions on the full-measure event of B.2, including the forward probability limit. | StationaryHorizon.GlobalParabolicBound.forward_exit, GlobalParabolicBound.backward_exit, forward_exit_probability, landscape_bound_ae |
| lemma B.7 | lem:dFbd | Verified with an explicit uniform bound | StationaryHorizon.exitEnvelope_deriv, StationaryHorizon.exitEnvelope_bound, StationaryHorizon.exitEnvelope_uniform |
| lemma B.8 | lem:max_restrict | Verified on the event in B.2. The estimates hold on every closed bounded interval of positive elapsed times. | StationaryHorizon.GlobalParabolicBound.evolve_continuous, growth, diagonal_lower, subpower_exit |
| lemma B.9 | lem:KPZ_preserve_lim | Verified on the event in B.2. The proof allows every initial condition in UC on both sides. | StationaryHorizon.GlobalParabolicBound.slope_limits, StationaryHorizon.GlobalParabolicBound.prescribed_drift |
| lemma B.10 | lm:BGH_disj | Verified. Independent stationary horizons and a Brownian wedge estimate imply finite crossing positions at rational times, then compactness gives the uniform meeting bound. | StationaryHorizon.geodesic_meeting, rational_crossings, record_avoidance, recordWindow_null, gridCost_limit, wedge_rate, RecordAvoidance.meeting |
| lemma B.11 | lem:precompact | Verified on the common Busemann event. Endpoints and both endpoint times may vary. | StationaryHorizon.busemann_event, SegmentSequence.precompact, SegmentSequence.subseq_limit, SegmentSequence.extract |
| lemma B.12 | lem:overlap | Verified. Both convergence statements hold on the event of B.10 and landscape regularity. | StationaryHorizon.geometry_event, UniqueSegment.interval, SegmentSequence.unique_limit, SegmentSequence.overlap_approximants, SegmentSequence.overlap_unique |
| lemma B.14 | lem:geod_pp | Verified on one event for every triple of times and every compact set of endpoint positions. | StationaryHorizon.geometry_event, finite_slice, MeetingBound.approximants |
| lemma C.1 | lem:output_of_queue | Outside scope. Verified at every cut. The product law also retains the residual services, and passing to the right limit gives two complete independent rows. | StationaryHorizon.exp_burke_cut, exp_burke_pair, exp_grid_stable, grid_scan_forget, grid_scan_law, grid_cell_law |
| lemma C.2 | lem:D_and_LPP_bd | Outside scope. Verified pathwise for arbitrary real weights and boundary values with finite passage suprema. | StationaryHorizon.lattice_queue, GridFinite.variational, GridFinite.departures, GridFinite.sojourn |
| lemma C.3 | lemma:LPP_coupling | Outside scope. Verified. The projected boundaries and interior have the joint product law. The unique maximizing paths agree inside the quadrant, simultaneously for all origins on the boundary and all interior endpoints. | StationaryHorizon.quadrant_coupling, quadrant_input_law, quadrant_axes, grid_regular_ae, GridRegular.coupled, GridWalk.crop |
| lemma C.4 | lemma:quad_exit_pt | Outside scope. Verified after correcting the range. Both estimates hold uniformly on compact rate intervals for each fixed positive b and sufficiently large N depending on b. The printed uniform claim fails even for (C.11). | StationaryHorizon.quadrant_cubic_eventually, quadrant_cubic, horizontal_cubic, vertical_cubic, mixed_mgf, vertical_not_uniform_cubic, vertical_lower_bound |
| lemma C.5 | lemma:line_exit_pt | Outside scope. Verified. For each fixed M the bound holds eventually, uniformly in the compact set of offsets, for arbitrary coupling across scales. | StationaryHorizon.halfplane_cubic, line_finite, line_large, line_two_sides, GridWinner.project |
| theorem C.6 | thm:conv_to_DL | Outside scope. No formalization claimed. | — |
| theorem C.7 | thm:mu_invariant | Outside scope. Verified in the optional supplement for any service rate above all input rates. | StationaryHorizon.exp_profile_invariant |
| theorem C.8 | thm:exp_Buse_dist | Outside scope. No formalization claimed. | — |
| theorem D.4 | thm:conv_to_SH | Outside scope. The Brownian construction gives the stationary horizon directly, without a limit of exponential Busemann processes. | BLPP alternative in StationaryHorizon.horizon_process_exists |
| theorem D.5 | thm:SH10 | Verified with [corrected (iv)](#theorem-d5iv) and [strengthened (ix)](#theorem-d5ix). The statements in (vi)–(ix) hold simultaneously by finite intersection of their full-measure events. | StationaryHorizon.HorizonLaws.fixed_direction, scaling, spatial_stationarity, gap_event, gap_cdf, expected_jumps, all_finite_windows, all_window_steps, all_window_jump_counts, no_fixed_window_jump, expected_window_jumps, all_increment_limits, all_jump_counts, all_equality_intervals, all_edge_jumps, dense_jumps |
| corollary D.6 | cor:SH_reflect | Verified on the càdlàg path space, with the left limit at the negated direction. | StationaryHorizon.HorizonLaws.reflect, HorizonLaws.reflection |

## Supporting results for the BLPP proof

| Target | Status | Lean declaration |
|---|---|---|
| Half-line Laplace limit for a continuous bounded-above exponent with finite positive exponential integrals | Verified | StationaryHorizon.laplace_Iic |
| Dissertation 2.2.2, joint Brownian output law and cut independence | Verified | StationaryHorizon.brownian_burke |
| Dissertation 3.3.2, multi-type BLPP invariance for every finite list on pinned product path space | Verified | StationaryHorizon.blpp_invariance |
| Dissertation 3.3.1, variational recursion and attainment | Verified for positive left slope, general liminf case open | StationaryHorizon.blpp_recursion, StationaryHorizon.last_jump |
| Joint profile law preserved by a fresh line and by independent iterations | Verified | StationaryHorizon.brownian_profile_preserving, StationaryHorizon.runLines_law |
| Rightmost exit existence and monotonicity in endpoint under positive left slope | Verified | StationaryHorizon.score_iff, StationaryHorizon.right_exit |
| Exit comparison under boundary increment order and height equality under agreement at both exits | Verified | StationaryHorizon.right_exit_compare, StationaryHorizon.height_eq_of_agree |
| Dissertation 3.4.1, exit localization | Two-sided tightness verified with the DOV coupling. The stronger exponential rate is unused and remains open. | StationaryHorizon.SheetApproximation.exit_tight, StationaryHorizon.sheet_approximation_exists |
| Actual Airy sheet and directed landscape time slices | Coupling, tails, simultaneous quadrangle inequalities and full càdlàg invariance verified | StationaryHorizon.preliminary_ordered, airySheet_ordered, airySheet_invariance, slab_law, landscape_quadrangle, landscape_invariance |
| Attainment and convergence of variational maxima from tightness and compact approximation | Verified | StationaryHorizon.maxWithin_tight, StationaryHorizon.variational_limit |
| Fixed-endpoint BLPP height convergence, then joint stationarity of all finite collections of increments | Verified under the sheet coupling hypotheses | StationaryHorizon.SheetApproximation.height_limit, StationaryHorizon.SheetApproximation.stationary_increments |
| Simultaneous quadrangle inequalities in the limit, localization on intervals, continuity and existence of maximizers | Verified under the indicated hypotheses | StationaryHorizon.coupled_quadrangle, StationaryHorizon.sheet_window, StationaryHorizon.sheet_regular |
| Full path law for finitely many directions with an independent horizon | Verified under sheet coupling and quadrangle hypotheses | StationaryHorizon.joint_path_law, StationaryHorizon.SheetApproximation.stationary_paths |
| Transfer to any probability space with the same input law, including the almost sure attainment statement | Verified | StationaryHorizon.measurable_attainment, StationaryHorizon.measurable_variational_value, StationaryHorizon.SheetStationary.transfer, StationaryHorizon.SheetApproximation.stationary_of_law |
| Scaling of the stationary variational problem, including construction of the variance-two input laws | Verified | StationaryHorizon.SheetStationary.scale, StationaryHorizon.variance_two_law, StationaryHorizon.SheetApproximation.stationary_scaled |
| Increment order, localization between bounding profiles, and continuity of one-point variational values on such families | Verified | StationaryHorizon.sheet_increment_order, StationaryHorizon.sheet_between, StationaryHorizon.sheetHeight_tendsto |
| Simultaneous attainment for every real direction from attainment at integer directions | Verified with ordered inputs | StationaryHorizon.OrderedFamily.attained |
| Preservation of càdlàg paths in the direction parameter, using compact-open convergence of spatial profiles | Verified for ordered families with the stated attainment hypotheses | StationaryHorizon.OrderedFamily.output_cadlag |
| Equality of full path laws and simultaneous variational identities from stationarity on ordered tuples | Verified for ordered càdlàg inputs with the quadrangle inequality | StationaryHorizon.cadlag_law, StationaryHorizon.cadlag_stationary |
| Consistency of the finite horizon laws under any increasing subselection of directions | Verified | StationaryHorizon.unit_profile_consistency, StationaryHorizon.profile_consistency |
| From the Brownian finite-dimensional laws to simultaneous ordering of all directions of a càdlàg version | Verified | StationaryHorizon.profileLaw_order, StationaryHorizon.HorizonLaws.order |
| Crossing and parabolic growth imply tightness for a stationary height with converging comparison increments | Verified | StationaryHorizon.exit_tight_of_comparison, StationaryHorizon.parabolic_increment, StationaryHorizon.scaled_exit_tight |
| Finite horizon scaling, joint stationarity of increments and drift shifts | Verified | StationaryHorizon.affine_horizon, StationaryHorizon.affine_brownian, StationaryHorizon.profile_scaling |
| Transform variance-two boundaries to the DOV input law and the resulting profiles back to variance two | Verified | StationaryHorizon.dov_boundary_scaling, StationaryHorizon.dov_profile_scaling, StationaryHorizon.scaled_variational, StationaryHorizon.scaled_blpp_law |
| Adjoin an independent horizon to finite Brownian rows and identify stationary increments | Verified | StationaryHorizon.drivers_law, StationaryHorizon.environment_stationary, StationaryHorizon.stationary_increment |
| DOV clock, errors and one-point tails imply the increment estimates used in localization | Verified under stated inputs | StationaryHorizon.start_sheetScale, StationaryHorizon.endpoint_sheetScale, StationaryHorizon.coupled_sheet_increment, StationaryHorizon.sheet_sublinear, StationaryHorizon.SheetApproximation.increment_limit |
| Path crossing, point-to-point variational identity and both deterministic exit bounds | Verified | StationaryHorizon.path_crossing, StationaryHorizon.passage_variational, StationaryHorizon.exit_right_bound, StationaryHorizon.exit_left_bound |
| DOV jump-simplex range and point-to-point value agree with the recursive model | Verified | StationaryHorizon.pathWeight_iff, StationaryHorizon.passage_eq_lastPassage |
| DOV error moment implies uniform convergence in probability on compact sets and convergence of increments | Verified | StationaryHorizon.convergence_of_error_weight, StationaryHorizon.sheet_convergence, StationaryHorizon.sheet_increment_convergence |
| Running supremum continuity and departure increment order | Verified | StationaryHorizon.pastMax_continuous, StationaryHorizon.departure_increment |
| Dissertation (2.2)–(2.4), convergence of the three positive-temperature graphs along any diverging sequence | Verified | StationaryHorizon.graph_limit |
| Joint path-law transfer given positive-temperature realizations and product laws | Verified | StationaryHorizon.transfer_product_law |
| Cut independence transfer for the full past and future, given the positive-temperature cut laws | Verified | StationaryHorizon.transfer_cut |
| Combining separate finite-temperature law and cut realizations by uniqueness | Verified | StationaryHorizon.burke_of_positive |
| Reduction from arbitrary common positive variance rate to rate one | Verified | StationaryHorizon.burke_of_unit |
| Measurable pinned queue and left slope preservation | Verified | StationaryHorizon.measurable_queue, StationaryHorizon.queue_slopes |
| Definition D.1, finite-dimensional transform and ordered increments | Verified | StationaryHorizon.queue_phi, StationaryHorizon.measurable_horizon, StationaryHorizon.horizon_order |
| Existence of the stationary horizon with the prescribed finite-dimensional distributions | Verified via projective extension and càdlàg modification | StationaryHorizon.horizon_projective, StationaryHorizon.horizon_process_exists, StationaryHorizon.HorizonLaws.cadlag_modification, StationaryHorizon.cadlag_horizon_exists |
| Uniqueness in law of the càdlàg realization, including on different probability spaces | Verified | StationaryHorizon.HorizonLaws.finite_unique, StationaryHorizon.HorizonLaws.unique |
| Brownian path law under a constant drift up to time T | Verified from the one-coordinate chamber kernel | StationaryHorizon.segment_tilt, StationaryHorizon.drift_event |
| D.5(v)–(vi), analytic rate and finite-range criterion | Verified, including the identification of the count with the jump set and the application to the stationary horizon | StationaryHorizon.zeroGap_rate, StationaryHorizon.grid_stabilizes, StationaryHorizon.expected_totalChanges, StationaryHorizon.finite_range_of_change_rate, StationaryHorizon.totalChanges_ncard, StationaryHorizon.HorizonLaws.expected_jumps |
| Identification at every fixed direction of the rational right limit with the original profile | Verified | StationaryHorizon.HorizonLaws.right_law, StationaryHorizon.HorizonLaws.right_eq |
| Marginal law reduction to pairwise Burke for independent inputs | Verified | StationaryHorizon.horizon_marginal |
| Three-line interchange and deterministic intertwining for all finite tuples | Verified | StationaryHorizon.interchange, StationaryHorizon.intertwining |
| Remark D.2, Brownian marginals of the finite-direction transform | Verified | StationaryHorizon.brownian_horizon_marginal |
| Product law preservation by the multiline update | Verified | StationaryHorizon.Burke.preserving, StationaryHorizon.multiline_preserving |

## Lemma 3.1

[StateSpace.lean](StationaryHorizon/StateSpace.lean) reduces the drift tests to rational directions. Pinning and increment order imply that the slopes are increasing in direction on both spatial half-lines. Squeezing between nearby rational directions gives the prescribed limits. Direction zero controls the strict inequalities on the opposite tails. [StateDrift.lean](StationaryHorizon/StateDrift.lean) also checks the finiteness conditions on the limsup and liminf.

[Update.lean](StationaryHorizon/Update.lean) defines a measurable update on Y using a single sheet. [StateUpdate.lean](StationaryHorizon/StateUpdate.lean) proves that it agrees with the centered KPZ formula on the regularity event simultaneously for all states. [Semigroup.lean](StationaryHorizon/Semigroup.lean) uses metric composition and attainment to cancel the centering at an intermediate time.

[History.lean](StationaryHorizon/History.lean) expresses the states at any finite set of ordered observation times as a measurable function of the intervening landscape slabs. Independence of the next slab gives the Markov identity in [Markov.lean](StationaryHorizon/Markov.lean). The joint law of the history and next state is obtained by retaining the history and updating its last state with an independent Airy sheet scaled to the elapsed time.

## Uniform control of intermediate points

[ConeNoise.lean](StationaryHorizon/ConeNoise.lean) and [ConeEnergy.lean](StationaryHorizon/ConeEnergy.lean) compare the quadratic cost of leaving the straight line to the error from B.2. For a target of speed v at elapsed time u between 2T and 4T, a maximizing intermediate point of speed v+w at T incurs an excess cost of at least T w². The three errors together are bounded by a constant times T^(5/6)(1+|w|). Thus |w| is at most a constant times T^(−1/12).

[Cone.lean](StationaryHorizon/Cone.lean) splits at elapsed time 2T and sums the speed errors geometrically. The estimate holds for every maximizing intermediate point, every u ≥ 2T and all starts and speeds in a fixed box. [ConeCut.lean](StationaryHorizon/ConeCut.lean) expresses the result in terms of slopes from the origin.

[ConeLimit.lean](StationaryHorizon/ConeLimit.lean) reduces exact stabilization to equality of two increments at the endpoints of a spatial window for arbitrarily large T. Every sufficiently distant target in a narrower cone has its maximizing intermediate points between the two comparison endpoints at T. The quadrangle inequality traps all its increments between those of the two reference profiles. Equality at the ends of the window forces equality everywhere in it.

## Reflection of the stationary horizon

[CadlagReflection.lean](StationaryHorizon/CadlagReflection.lean) takes a càdlàg modification of the reflected finite-dimensional process. Agreement on the rational directions extends by right continuity to the reflection of the original left limits on one full-measure event.

[QueueInverse.lean](StationaryHorizon/QueueInverse.lean) reflects the two outputs of a queue and swaps their order. Running the queue again recovers the reflected inputs in reverse order. At the first future crossing of the old maximum, the reflected gap attains its maximum. This gives the inverse formula directly.

[Sweep.lean](StationaryHorizon/Sweep.lean) computes the triangular array of [Sorensen, Chapter 2](https://arxiv.org/abs/2306.09584) by columns. [SweepLaw.lean](StationaryHorizon/SweepLaw.lean) retains the final residual in the product law. [Recover.lean](StationaryHorizon/Recover.lean) reverses the last row with the queue inverse, and [ReverseTriangle.lean](StationaryHorizon/ReverseTriangle.lean) identifies the diagonal by the multiline intertwining. [ProfileReflection.lean](StationaryHorizon/ProfileReflection.lean) combines these identities on a common full-measure event. [HorizonReflection.lean](StationaryHorizon/HorizonReflection.lean) shows that evaluating the horizon at direction −d and position −x preserves its finite-dimensional laws. At a jump direction reflection interchanges the left and right versions.

## Fixed-direction limits on a line

[Frequent.lean](StationaryHorizon/Frequent.lean) shows that if a sequence of tests succeeds eventually almost surely on one sample, then along identically distributed observations, some fixed test succeeds arbitrarily late almost surely. For a given test the probability of its success at unbounded times is at least its marginal success probability, by continuity from above on unions of tail events.

[FrequentMatching.lean](StationaryHorizon/FrequentMatching.lean) uses the horizon in the jointly reversed landscape. The test compares the increments at the ends of a window for two directions bracketing the reflected target direction. The spatial window steps and absence of a jump at a fixed direction give eventual success on a stationary sample. Invariance gives identical marginals over slabs from time −T to zero. By B.6 the two maximizing exits eventually straddle the narrower cone. [Matching.lean](StationaryHorizon/Matching.lean) transfers equality to the original landscape. Taking a product with the independent horizon and integrating it out gives a conclusion on the landscape law alone.

[RayLimit.lean](StationaryHorizon/RayLimit.lean) constructs a measurable continuous profile for each deterministic direction. On every compact spatial window it agrees exactly with all centered point-to-point profiles whose destinations are sufficiently far away and lie in a sufficiently narrow random cone. The proof makes no assertion about uniqueness simultaneously for all directions.

[RayAttraction.lean](StationaryHorizon/RayAttraction.lean) uses the backward exit estimate to place every maximizing exit in the cone. Evaluating the two maxima at each other's exits proves exact equality with the limit profile after centering. This argument works simultaneously for all admissible profiles once the direction and the good landscape are fixed. [ReflectedRayLaw.lean](StationaryHorizon/ReflectedRayLaw.lean) applies the result to an independent stationary horizon. For a finite list of deterministic directions d, the limiting profiles evaluated at −x have the joint law of the horizon in directions −d at x.

## Lemma 8.4

The step from (8.9) to (8.10) in [Lemma 8.4](https://arxiv.org/pdf/2203.13242#page=40) needs almost sure hitting. [PassageFactor.lean](StationaryHorizon/PassageFactor.lean) gives the conditional restart law as a factorization on finite hits for every drift. [DriftDriver.lean](StationaryHorizon/DriftDriver.lean) proves that starting at −4 with drift −2 gives positive probability of never hitting zero. On this event there is no finite time at which to restart.

[RestartLaw.lean](StationaryHorizon/RestartLaw.lean) proves (8.10) under almost sure hitting, and proves that nonnegative drift suffices. The application in [Corollary 8.5](StationaryHorizon/DyadicRestart.lean) has strictly positive drift 2^(1−N).

## Lemma B.1

[LandscapeTransport.lean](StationaryHorizon/LandscapeTransport.lean) checks the three defining properties of the transformed law. Slab marginals follow from sheet symmetries. Disjoint intervals have disjoint images, so their transformed slabs remain independent. Attained composition is transported on a single event. Uniqueness identifies the full landscape law.

[MoveLaw.lean](StationaryHorizon/MoveLaw.lean) takes (x,s) to (x+a+cs,s+b), with the additive correction 2c(y−x)+c²(t−s). [DilateLaw.lean](StationaryHorizon/DilateLaw.lean) rescales space by 1/q², time by 1/q³ and heights by q for q positive. [Flip.lean](StationaryHorizon/Flip.lean) uses the sheet symmetry (x,y) ↦ (−y,−x). This only yields the composition of the two reflections in (iii).

The separate reflection laws in [Dauvergne–Virág, Proposition 1.23](https://arxiv.org/pdf/2104.08210#page=22) are outside scope. [ReflectedRayLaw.lean](StationaryHorizon/ReflectedRayLaw.lean) applies the combined transformation (x,s;y,t) ↦ (−y,−t;−x,−s) to the landscape. It identifies the reflected spatial limits in opposite directions with the stationary horizon. [RayHorizon.lean](StationaryHorizon/RayHorizon.lean) removes this reflection using [HorizonLaws.reflect](StationaryHorizon/HorizonReflection.lean), proved by Brownian queue identities. This avoids the Poisson approximation used in [Proposition 14.1](https://arxiv.org/pdf/2104.08210#page=108). The BLPP coupling from Dauvergne–Ortmann–Virág is still used.

## Lemma B.2 and Theorem 2.1

The DOV construction supplies a box estimate for its dyadic extension. [LandscapeBound.lean](StationaryHorizon/LandscapeBound.lean) uses uniqueness of the continuous landscape law to transfer this estimate to any directed landscape. The upstream global estimate then provides a single measurable constant. [ParabolicCoordinates.lean](StationaryHorizon/ParabolicCoordinates.lean) converts the order of the four coordinates, keeps the Euclidean norm in the logarithms, and increases the constant by one to ensure positivity.

[Main.lean](StationaryHorizon/Main.lean) combines this bound with landscape composition and the quadrangle inequality. Its theorem `stationary_horizon` takes the landscape and horizon laws, independence of the horizon from forward sheets, and the initial drift conditions. Initial data may depend on both processes. The proof allows repeated and unordered directions. [DirectionStationarity.lean](StationaryHorizon/DirectionStationarity.lean) deduces uniqueness on Y from finite-dimensional convergence and determination of the càdlàg law by rational evaluations.

## Lemmas B.6 and B.7

[Basin.lean](StationaryHorizon/Basin.lean) represents initial data by extended real values. Upper semicontinuity, a finite linear upper bound and one finite point give the class UC. The drift conditions are expressed through eventual inequalities, reversing the slope comparison on the negative half-line. [ExitSpeed.lean](StationaryHorizon/ExitSpeed.lean) tests all finite competitors, so a value of minus infinity cannot be a maximizer.

The proof of B.6 treats both signs of the drift together. The two tails admit a common upper bound given by the larger of two lines, with arbitrarily small linear error and a constant. Their slopes are 2ξ and 2w, where either w = ξ or w² < ξ². With elapsed time T and v = x/T, the leading score divided by T is bounded by the larger of ξ² − (v−ξ)² and w² − (v−w)². [ExitEnergy.lean](StationaryHorizon/ExitEnergy.lean) proves a uniform strict gap outside any prescribed neighborhood of ξ even with small errors growing linearly in |v|. For the matching lower bound use x = ξT when ξ ≠ 0 and any fixed point of the finite domain when ξ = 0.

[LandscapeNoise.lean](StationaryHorizon/LandscapeNoise.lean) obtains the needed uniform error estimate from the deterministic inequality of B.2. [LinearExit.lean](StationaryHorizon/LinearExit.lean) treats both choices of fixed time endpoint. Continuity of measures from below gives the probability limit without an independence requirement on the input data.

[ExitEnvelope.lean](StationaryHorizon/ExitEnvelope.lean) proves B.7 independently. In the displayed estimate after the derivative, the factor multiplying |x| should be the reciprocal of the square root. With R = √(a²+x²+s²+t²), the proof uses |x|/R ≤ 1. The resulting uniform derivative bound is 8C(t−s)^(−1/6). The B.6 argument above avoids differentiating the envelope.

## Invariance in Theorem 2.1

[DOV.lean](StationaryHorizon/DOV.lean) identifies all inputs to the compact approximation using the pinned DOV formalization. The fixed-time proof uses its Brownian coupling, absolute one-point tail and the quadrangle inequality for the approximating sheets. [LandscapeSlab.lean](StationaryHorizon/LandscapeSlab.lean) identifies the rescaling and extends the quadrangle inequality from a countable dense set of time pairs to every strict time pair. [LandscapeStationarity.lean](StationaryHorizon/LandscapeStationarity.lean) takes the two constituents of the upstream definition of IsDirectedLandscapeLaw, namely a law σ with IsAirySheet σ and IsContinuumLandscapeLaw σ P. For any random field with that law, independence of the collection of forward sheets from G gives invariance at every fixed positive time. The output is a measurable càdlàg path and the recentered formula holds for all directions and spatial points on one full-measure event at each time.

## Local agreement in Theorem 2.1

[HorizonBasin.lean](StationaryHorizon/HorizonBasin.lean) applies the two-sided Brownian growth theorem to show that each fixed direction satisfies the initial condition hypotheses almost surely. [WindowComparison.lean](StationaryHorizon/WindowComparison.lean) uses the compact step property and continuity at each fixed direction. For any finite list of directions, almost surely each pair of sufficiently close bracketing directions has identical increments over the chosen interval.

[Attractiveness.lean](StationaryHorizon/Attractiveness.lean) applies B.6 and the comparison from B.5 to trap both the given initial profile and its reference horizon between the same two evolutions. When the endpoint increments agree, all centered values agree throughout the interval. [ComparisonProbability.lean](StationaryHorizon/ComparisonProbability.lean) first fixes the bracket width so that the probability of endpoint agreement is high by invariance, then sends time to infinity. The time at which trapping begins can depend on the sample and the width. No independence between the initial profiles and the environment is used.

## Weak convergence in Theorem 2.1

[WindowLaw.lean](StationaryHorizon/WindowLaw.lean) takes a closed set of tuples of continuous paths and enlarges it to all tuples agreeing with some member on the window of radius n+1. The closures of these enlargements decrease to the original set by compact-open convergence. This gives the closed-set inequality for weak convergence even though the comparison process varies with time. [PathConvergence.lean](StationaryHorizon/PathConvergence.lean) applies it to any measurable continuous version of the evolved tuple and identifies any time-independent law with the limit.

The equivalence of topologies stated after (2.2) in [Section 2.3](https://arxiv.org/pdf/2203.13242#page=6) fails even for bounded continuous profiles. [HypographTopology.lean](StationaryHorizon/HypographTopology.lean) takes fₙ(x) = min(0, (n+1)|x| − 1). Its hypograph in any window of radius M ≥ 1 is within Hausdorff distance 1/(n+1) of that of zero, including in the exponential vertical coordinate of [Matetski–Quastel–Remenik §3.1](https://arxiv.org/pdf/1701.00018#page=14). Yet fₙ(0) = −1 for every n. For Theorem 2.1 we obtained the stronger compact-open convergence directly from local agreement.

[UCVector.lean](StationaryHorizon/UCVector.lean) gives finite tuples of upper semicontinuous profiles the topology induced by the Hausdorff distances of the closed hypographs on every interval [−M,M] with M ≥ 1. It uses the exponential height coordinate. Compact-open convergence of continuous profiles implies this convergence. The closed-set criterion then transfers weak convergence to measurable versions in UC.

## Measurable versions and invariant-law uniqueness

[MeasurableScore.lean](StationaryHorizon/MeasurableScore.lean) makes the strict superlevel event for a variational score open. An initial competitor above a threshold has a neighborhood of points that still beat the threshold. Every sufficiently close hypograph intersects the neighborhood. Taking the extended supremum keeps the map measurable without assumptions on attainment. On the event of B.2 it agrees with the real maximum from B.8.

[EvolutionVersion.lean](StationaryHorizon/EvolutionVersion.lean) and [UCVersion.lean](StationaryHorizon/UCVersion.lean) construct measurable continuous and UC versions on a common full-measure event. [PathEvent.lean](StationaryHorizon/PathEvent.lean) represents every continuous path event by a Borel event of the hypographs. Indeed a continuous path has height at least a at x exactly when its closed hypograph contains (x, exp a) on a window containing x. Hence identical UC laws give identical path laws for continuous versions.

[UniqueLaw.lean](StationaryHorizon/UniqueLaw.lean) compares the law at each positive time to the one at time 1. For a stationary tuple they agree in UC, so their continuous versions have the same law. By weak convergence this law must be that of the horizon. Transporting back to UC identifies the initial law. The same module checks that the reference horizon satisfies the drift conditions and is invariant as a tuple. The common probability space may couple the initial tuple arbitrarily with the horizon and field, while the horizon is independent of the forward sheets.

## Lattice last passage

[GridWeight.lean](StationaryHorizon/GridWeight.lean) describes a path by its last upward step and its remaining horizontal segment. Each visited bulk vertex contributes once. The set of path scores between given endpoints is finite, and taking the supremum over all boundary paths agrees with first maximizing between fixed endpoints. [LatticeQueue.lean](StationaryHorizon/LatticeQueue.lean) subtracts the arrival time from each candidate score in (202). This cancels the arbitrary additive constant in the potential. Extending paths by a final row gives one inequality for the supremum, and splitting paths at the same row gives the other. No choice of maximizing path is needed in C.2.

## Lemma C.4

[The printed quantifiers](https://arxiv.org/pdf/2203.13242#page=60) allow arbitrarily large b at fixed N. In (C.10) the resulting horizontal coordinate can be negative. In (C.11) the endpoint remains in the quadrant, but the claimed bound still fails. [QuadValue.lean](StationaryHorizon/QuadValue.lean) traces the maximizing predecessors to an axis. In [TallBoundary.lean](StationaryHorizon/TallBoundary.lean) take rate 1/2 in a rectangle of width m and height n. Require all horizontal and bulk weights to be between zero and four and each vertical boundary weight to exceed 4(m+n). This event has probability at least exp(−2n²−(3n+1)m). [VerticalLower.lean](StationaryHorizon/VerticalLower.lean) shows that every horizontal start then loses. At fixed N the width in (C.11) grows only linearly in b. [NoCubic.lean](StationaryHorizon/NoCubic.lean) checks the contradiction for every integer N ≥ 4 and every positive C with the floors intact.

[Emrah, Janjigian and Seppäläinen, Proposition 3.3](https://arxiv.org/pdf/2105.09402#page=17) give bounds in terms of the distance from the characteristic parameter in a fixed cone of endpoint directions. The fixed-displacement limit in C.5 only needs the corresponding estimate for sufficiently large N depending on the displacement.

More explicitly, let κ > 0 be a lower bound on both z and 1−z, and take c = κ²/4. The proof in [QuadrantCubic.lean](StationaryHorizon/QuadrantCubic.lean) gives the two bounds with C = c⁴/1728 throughout the simultaneous range cN ≥ 1 and 1/(cN^(2/3)) ≤ b ≤ cN^(1/3). This includes every fixed positive b eventually. These are sufficient conditions. The counterexample concerns arbitrarily large b at fixed N.

## Theorem C.6

The quoted error estimate differs from [Dauvergne and Virág, Theorem 1.7, equation (1.5)](https://arxiv.org/pdf/2104.08210#page=10). For exponential LPP their conclusion is that the expectation of exp(c sup over K of [(o⁻)^(3/2) + o⁺]) tends to one. The exponential is absent in the paper and the power is printed as 3. The cubic power belongs to (1.4), a uniform moment bound on the centered passage values. The Brownian proof of Theorem 2.1 bypasses this input. C.6 is outside the BLPP project.

## Theorem C.7

The optional [GridInvariant.lean](StationaryHorizon/GridInvariant.lean) states invariance directly for independent input rows with decreasing positive exponential rates and a service rate larger than all of them. [GridMean.lean](StationaryHorizon/GridMean.lean) uses the mean over the last n sites as n tends to positive infinity. This avoids the inconsistent signs and limit directions in the definition of the sequence space preceding C.7. Both averages there should run into the past and use a positive count of sites.

## Lemma B.5

[MetricCrossing.lean](StationaryHorizon/MetricCrossing.lean) checks a counterexample to [B.5(i)](https://arxiv.org/pdf/2203.13242#page=51). The kernel −(x²−y²)²/(t−s) is continuous for s < t and satisfies metric composition with attained maxima. Interpolate the squared coordinates linearly and take a square root to find an intermediate maximizer. Between times 0 and 1, the ordered start points −1, 0 and endpoints 0, 1 give the false inequality 1 ≤ −1. Continuous maximizing paths suffice to recover the conclusion by the intermediate value theorem.

[FoldedComparison.lean](StationaryHorizon/FoldedComparison.lean) checks that (ii) and (iii) fail for the same kernel. The initial profiles −2(x+1)² and −2x² have ordered increments and attained exits at every positive time. The rightmost exits for the first profile at 1 and the second at 0 at time one are −1 and 0. Yet the evolved increment on [0,1] is nonnegative for the first profile and −1 for the second.

[ExitOrder.lean](StationaryHorizon/ExitOrder.lean) derives the two comparison results using the quadrangle inequality, including initial values of minus infinity. Any ordered pair of maximizing exits suffices. Together with B.6 this gives eventual ordering of all increments on a fixed compact interval for distinct drift parameters.

## Lemmas B.8 and B.9

[Hypograph.lean](StationaryHorizon/Hypograph.lean) takes the supremum over the closed set of real pairs (x,z) with z ≤ f(x). This excludes points with f(x) = −∞ and makes the score z + L continuous. The upper growth bound and a common quadratic penalty cut this set down to one compact region for all parameters in a bounded window. [Evolution.lean](StationaryHorizon/Evolution.lean) proves joint continuity and attainment for every initial condition in UC.

[Sublinear.lean](StationaryHorizon/Sublinear.lean) controls the centered landscape by A + ε(|x|+|y|) for every ε > 0 when the elapsed time stays between d and D with 0 < d ≤ D. Every nonempty compact set of positive elapsed times fits in such an interval. [Growth.lean](StationaryHorizon/Growth.lean) gives the linear upper and lower bounds in B.8(ii). Comparing to the diagonal competitor yields a bound M(1+|y|) for the squared distance from every maximizing point to y, implying B.8(iii).

[TailTransfer.lean](StationaryHorizon/TailTransfer.lean) transfers eventual affine upper and lower bounds at each end with arbitrarily small loss in the slope. The diagonal supplies the lower estimate. For the upper estimate, a point on the opposite tail incurs a quadratic penalty in its distance to the endpoint. [TailLimits.lean](StationaryHorizon/TailLimits.lean) gives all four inequalities of B.9 and preservation of every existing slope limit. [Drift.lean](StationaryHorizon/Drift.lean) verifies that the eventual inequalities in `Basin` are equivalent to the original limit hypotheses and shows that the evolution preserves them.

## Theorem D.5(iv)

The first equality reduces the supremum of absolute differences of increments to an increment between the two endpoints. This follows from the order of increments. See `gapRange_sup` and `HorizonLaws.gap_event` in [Gap.lean](StationaryHorizon/Gap.lean).

[GapRepresentation.lean](StationaryHorizon/GapRepresentation.lean) shifts the interval to [0,2x] and uses the two-direction queue law. For independent Brownian inputs B and Z with drift difference 2ξ and variance rate 2 each, write U = Z − B. The gap has the distribution of the positive part of the maximum of U on [0,2x] minus its supremum on the negative half-line. See `HorizonLaws.gap_representation`.

The last exponential in [the paper, page 64](https://arxiv.org/pdf/2203.13242#page=64) has denominator 8√x. Set x = 1/16, ξ = 16 and z = 0. The printed expression becomes

$$66\,\Phi(-4\sqrt 2)-\frac{8}{\sqrt\pi}e^{-8} < 0.$$

The Gaussian Chernoff bound gives Φ(−4√2) ≤ exp(−16). The displayed strict inequality follows from π < 4 and exp(8) ≥ 25. The probability of any event is nonnegative. [D5Formula.lean](StationaryHorizon/D5Formula.lean) proves this contradiction in `printedIncrementCDF_negative` and `printedIncrementCDF_not_probability`.

In [Seppäläinen–Sorensen, Theorem 3.11, equation (3.14)](https://arxiv.org/pdf/2112.10729#page=14), substituting t = 4x and λ = ξ gives the same expression with denominator **16x**. [Sorensen, Theorem 2.4.1](https://arxiv.org/pdf/2306.09584) uses t = σ²d, with σ = √2 and d = 2x here. The declarations `correctedIncrementCDF_eq` and `correctedIncrementCDF_dissertation` verify both substitutions.

The analytic convolution is verified in [GaussianConvolution.lean](StationaryHorizon/GaussianConvolution.lean). Write H for the reflection formula for the maximum of a Brownian motion with variance rate 2 and drift ξ on [0,t], and F for the expression in (3.14). Using the Gaussian density identity in [GaussianPrimitive.lean](StationaryHorizon/GaussianPrimitive.lean), `weightedIncrement_deriv` gives

$$\frac{d}{dz}\big(e^{-\xi z}F(z)\big)=-\xi e^{-\xi z}H(z).$$

The Gaussian tail bound gives a zero limit at infinity. Integrating from z to infinity gives `incrementFormula_convolution` for all t, ξ > 0 and z ≥ 0. The Brownian reflection and past-maximum distribution inputs are separate from this analytic calculation.

[ExponentialGap.lean](StationaryHorizon/ExponentialGap.lean) turns this integral into a probability. The theorem `independent_gap_cdf` assumes a variable M with the maximum distribution H and an independent rate-ξ exponential E. It proves that the positive part of M − E has distribution function F on the nonnegative half-line, including the atom at zero.

[Reflection.lean](StationaryHorizon/Reflection.lean) weights Brownian reflection by the likelihood of the endpoint under a change of drift. [Endpoints.lean](StationaryHorizon/Endpoints.lean) integrates the resulting normal tails in `strictMaximumFormula` and passes to weak inequalities in `weakMaximumFormula`, including a zero barrier. [NegativeMaximum.lean](StationaryHorizon/NegativeMaximum.lean) lets the time horizon tend to infinity for negative drift. [ExponentialPast.lean](StationaryHorizon/ExponentialPast.lean) identifies the law of the past maximum as exponential in `maximumPast_law`.

[BrownianGap.lean](StationaryHorizon/BrownianGap.lean) combines these laws in `brownian_gap_corrected` for a pair of independent Wiener paths. [Halves.lean](StationaryHorizon/Halves.lean) and [InputHalves.lean](StationaryHorizon/InputHalves.lean) identify this pair with the centered halves of U at quarter speed. The two input paths each have variance rate 2, so U has variance rate 4. Under this time change the finite window has length 8x, and the future and reversed past drifts are ξ/2 and −ξ/2. [HorizonGap.lean](StationaryHorizon/HorizonGap.lean) proves both changes of variables for the suprema. The theorem `HorizonLaws.gap_cdf` gives the corrected probability identity, including z = 0.

## Theorem D.5(v)–(vi)

For a monotone right-continuous process X, suppose the probability of different values at the endpoints of an interval of length h is q(h). On a dyadic subdivision into n cells of length h, the expected number of cells that change is n q(h). No independence of these events is needed. [GridCounts.lean](StationaryHorizon/GridCounts.lean) identifies that count with the number of distinct sampled values minus one. Right continuity implies that bounded counts force the whole range to coincide with a finite grid's range. [GridExpectation.lean](StationaryHorizon/GridExpectation.lean) applies monotone convergence to get a finite range almost surely when q(h)/h has a finite right limit at zero.

[JumpRate.lean](StationaryHorizon/JumpRate.lean) verifies that this limit is 2√(t/π) for q(h) = 1 − F(0;h,t). For the interval [x,y], t = 2(y − x), which gives the constant in item (v).

[JumpLocations.lean](StationaryHorizon/JumpLocations.lean) proves that each value of a nondecreasing right-continuous function after the first is attained first at a distinct rise. For finite range these rises are precisely the strict jumps from the left limit, and their number equals the limiting grid count. [StepFunctions.lean](StationaryHorizon/StepFunctions.lean) gives local constancy on both sides of any point of a càdlàg function with finite range on compact intervals.

[HorizonChanges.lean](StationaryHorizon/HorizonChanges.lean) applies the criterion using spatial stationarity and the zero-gap probability in (iv). [ExpectedJumps.lean](StationaryHorizon/ExpectedJumps.lean) proves the expected cardinality on the open direction interval. The dyadic count includes its right endpoint, where (i) ensures there is almost surely no jump.

## Theorem D.5(vi)–(vii)

[WindowSteps.lean](StationaryHorizon/WindowSteps.lean) restricts the paths to each centered compact window. Ordered increments and pinning show that the endpoint increment determines the restricted profile within this family. Countably many integer windows and direction intervals therefore suffice to prove finiteness of the range on all compact intervals on one event. The left and right profiles are each attained throughout a one-sided neighborhood, uniformly on each spatial compact.

[JumpStats.lean](StationaryHorizon/JumpStats.lean) and [WindowJumps.lean](StationaryHorizon/WindowJumps.lean) identify the jumps of the restricted path with those of its endpoint increment. This transfers (v) and yields local finiteness and countability. Divergence gives infinitely many jumps. The exceptional null set for the absence of a jump at a fixed direction can depend on that direction.

## Theorem D.5(viii)

[SomeScale.lean](StationaryHorizon/SomeScale.lean) converts a statement that holds eventually for a sequence of direction spacings on a fixed spatial window into existence of a spatial scale at a fixed direction spacing. Only equality in law at each scale is needed. [Separation.lean](StationaryHorizon/Separation.lean) applies this twice. Local constancy near direction zero gives agreement on a neighborhood of the origin. Divergence gives strict separation at some point on either side. Outer rational direction pairs transfer agreement to every real pair, and inner pairs transfer separation. The zero set of the continuous monotone difference is then a closed bounded interval containing zero in its interior.

## Theorem D.5(ix)

The left-hand equality in the preprint uses [−S₁,0] with S₁ < 0, so the interval is empty. [EdgeJumps.lean](StationaryHorizon/EdgeJumps.lean) proves the stronger assertion on [S₁,0]. Both witnessing directions lie in (α,β].

By [JumpCover.lean](StationaryHorizon/JumpCover.lean), strict separation outside the interval forces a jump in the corresponding increment between α and β. Take a window extending one unit beyond an endpoint. There are only finitely many jump directions in this window, so one of them witnesses separation arbitrarily close to the endpoint. Monotonicity propagates this strict inequality to every point farther out on that side. The jump vanishes throughout the interval of agreement. Applying this to a smaller direction interval inside any given open interval proves density.
