# Main results in the v09 draft

These are navigation links to Lean declarations. Read the definitions in their types for the hypotheses and quantifier order. Several rows use more than one declaration. The correspondence is a human interpretation of the manuscript. Lean checks the formal statements and their proofs.

The reference is `Ritz_Strong_Instability.tex`, v09, SHA-256 `b90fe805bfc54398dd5f58fb1955f839d801dc959a27343fd1fd24949e433042`. The paper is separate from this source distribution.

## Numbered results

v09 | Topic | Lean entry points
--- | --- | ---
1.1 | Full affine Dirichlet Ritz projection for arbitrary fixed degree, all log powers on one family | [`RitzPk.strongInstability`](RitzPk/StrongInstability.lean#L25)<br>[`RitzPk.meshRitz_variational`](RitzPk/Completion/Public/ExactAffineExplicit.lean#L25)<br>[`RitzPk.V09Audit.optimal_constants`](V09Audit/Best.lean#L69)
2.1 | Stationary response, capped iteration and comparison at the same trace | [`RitzPk.PhysicalFrameGeometry.lemma_2_1`](RitzPk/CapV9Fields.lean#L32)<br>[`RitzPk.PhysicalFrameGeometry.ordinary_minimum_v09`](RitzPk/CapV9Fields.lean#L14)<br>[`RitzPk.PhysicalFrameGeometry.arbitrary_second_v09`](RitzPk/ReviewV9Fields.lean#L14)
2.2 | From the spectral condition to a finite amplifier | [`RitzPk.PhysicalFrameGeometry.spectral_criterion_v09`](RitzPk/RadiusV9Seed.lean#L9)<br>[`RitzPk.Completion.EnclosedSeed.proposition_2_2`](RitzPk/CapV9Seed.lean#L9)<br>[`RitzPk.expanding_iff_radius_v09`](RitzPk/RadiusV9Equiv.lean#L29)
4.1 | Planar seed and mixed mode | [`RitzPk.Completion.Planar.proposition_4_1`](RitzPk/ValueV9Plane.lean#L8)<br>[`RitzPk.Completion.Planar.mixed_mode_v09`](RitzPk/ReviewV9Mixed.lean#L9)
5.1 | Seed in dimensions at least three | [`RitzPk.Completion.HighDim.proposition_5_1`](RitzPk/ValueV9Higher.lean#L10)<br>[`RitzPk.matrix_radius_v09`](RitzPk/RadiusV9Equiv.lean#L10)
7.1 | Fitted realization with an affine interior region, including Appendix B | [`RitzPk.Completion.Public.ChartsV09.lemma_7_1`](RitzPk/ChartV9Mesh.lean#L9)<br>[`RitzPk.V09Audit.appendix_B`](V09Audit/Alternatives.lean#L37)
7.2 | Refinement within one fixed realization | [`RitzPk.DomainV5.FixedV09.nested`](RitzPk/FixedV9Nested.lean#L23)<br>[`RitzPk.V09Audit.nested_and_common`](V09Audit/Restrictions.lean#L78)
7.3 | Common input before choosing the degree, in dimensions at least three | [`RitzPk.DomainV5.FixedV09.common`](RitzPk/FixedV9Common.lean#L30)<br>[`RitzPk.V09Audit.nested_and_common`](V09Audit/Restrictions.lean#L78)
8.1 | A boundary layer on a one-sided Lipschitz domain | [`RitzPk.DomainV5.lipschitzLayer`](RitzPk/DomainV5Common.lean#L108)
8.2 | Common preparation, transported inclusions and regularity branches | [`RitzPk.PreparedV09.CenterRun.prepared_all`](RitzPk/TangentV9Prepared.lean#L78)<br>[`RitzPk.PreparedV09.CenterRun.prepared_common`](RitzPk/UnionV9Prepared.lean#L196)<br>[`RitzPk.MotionV09.same`](RitzPk/MotionV9Series.lean#L35)<br>[`RitzPk.MotionV09.smooth`](RitzPk/MotionV9Family.lean#L70)
9.1 | Polynomial boundary approximation with a preselected physical background | [`RitzPk.Completion.Public.PolynomialHistory.V09.theorem_9_1`](RitzPk/PreselectV9Main.lean#L17)<br>[`RitzPk.Completion.Public.PolynomialHistory.V09.boundary_preselection`](RitzPk/TraceLawV9Main.lean#L115)<br>[`RitzPk.Completion.Public.PolynomialHistory.V09.smooth_preselection`](RitzPk/PreselectV9Smooth.lean#L18)<br>[`RitzPk.V09Audit.one_projection`](V09Audit/Projection.lean#L19)
9.2 | Criterion on a supplied family and inherited boundary estimates | [`RitzPk.RawSupply.Background.family_boundary`](RitzPk/TraceLawV9Main.lean#L54)<br>[`RitzPk.Completion.Public.PolynomialHistory.V09.boundary_law`](RitzPk/TraceLawV9Cells.lean#L28)
9.3 | Common input for a countable collection | [`RitzPk.RawSupply.Background.countable_boundary`](RitzPk/TraceLawV9Main.lean#L74)
9.4 | Exact nodes, first-order geometry and full pullback spaces on the same family | [`RitzPk.FitV9.Tube.Fold.Match.every_layer`](RitzPk/EveryV9Main.lean#L43)<br>[`RitzPk.FitV9.Tube.Fold.Route.c1_uniform`](RitzPk/UniformV9Main.lean#L159)
9.5 | Piecewise regular patches and fixed seams, including the shell example | [`RitzPk.FitV9.Tube.Fold.Route.boundary`](RitzPk/RouteV9Main.lean#L38)<br>[`RitzPk.FitV9.Tube.Fold.Route.shell`](RitzPk/SphereV9Main.lean#L41)
9.6 | Order of the input, degree and geometry choices | [`RitzPk.FitV9.Tube.Fold.Match.every_layer`](RitzPk/EveryV9Main.lean#L43)<br>[`RitzPk.FitV9.Tube.Fold.Route.orders`](RitzPk/OrdersV9Main.lean#L46)<br>[`RitzPk.Completion.Public.PolynomialHistory.Twin.Scheduled.joint`](RitzPk/OrdersV9Joint.lean#L50)
10.1 | Strict inner exhaustion and connectedness variants | [`RitzPk.Completion.Public.everyOpenStrict`](RitzPk/ExhaustV5Strict.lean#L11)<br>[`RitzPk.Completion.Public.boundedLimit`](RitzPk/ExhaustV5Bounded.lean#L22)<br>[`RitzPk.Completion.Public.connectedStrict`](RitzPk/ExhaustV5Strict.lean#L56)<br>[`RitzPk.Completion.Public.finiteStrict`](RitzPk/ExhaustV5Strict.lean#L79)
10.2 | Topology-preserving inner approximation | [`RitzPk.V09Audit.inner_lipschitz`](V09Audit/Background.lean#L130)<br>[`RitzPk.V09Audit.theorem_10_2_C1`](V09Audit/Charts.lean#L22)<br>[`RitzPk.V09Audit.inner_holder`](V09Audit/Background.lean#L178)
A.1 | Convex polygon estimate, effective edge list and area variant | [`RitzPk.PlanarV5.Regular.Reduce.extract`](RitzPk/EdgesV9Main.lean#L14)<br>[`RitzPk.PlanarV5.Regular.Reduce.appendix_A1`](RitzPk/EdgesV9Main.lean#L26)<br>[`RitzPk.PlanarV5.Regular.Reduce.appendix_A1_area`](RitzPk/EdgesV9Main.lean#L38)<br>[`RitzPk.PlanarV5.appendix_A1_normalized`](RitzPk/RatioV5Main.lean#L86)
A.2 | Higher-dimensional cube example with varying data | [`RitzPk.CornerV5.Placing.appendix_A2_A4`](RitzPk/TileV5Main.lean#L28)
A.3 | Perturbed simplex geometry | [`RitzPk.CornerV5.Placing.appendix_A3`](RitzPk/EndsV5Joint.lean#L35)
A.4 | Fixed nonnegative input on a subsequence of the same construction | [`RitzPk.CornerV5.Placing.appendix_A2_A4`](RitzPk/TileV5Main.lean#L28)
C.1 | Single interior replacement on a given background | [`RitzPk.Completion.Public.G20_single_host`](RitzPk/PreservedHost.lean#L60)<br>[`RitzPk.Completion.PreservingBackgroundSupply.boundary_geometry`](RitzPk/Completion/Core/BackgroundConstruction.lean#L36)
C.2 | Strictly interior background for a one-sided smooth boundary | [`RitzPk.Completion.Public.G21_single_host`](RitzPk/PreservedHost.lean#L96)
D.1 | Local refinement with prescribed element maps | [`RitzPk.Resolution.V09.theorem_D1`](RitzPk/HostV9Depth.lean#L12)
D.2 | Transfer of a finite construction into the host | [`RitzPk.Resolution.V09.lemma_D2`](RitzPk/HostV9Transfer.lean#L21)
D.3 | Single-host size windows and sparse scales | [`RitzPk.Resolution.V09.Window.corollary_D3`](V09Audit/Windows.lean#L111)<br>[`RitzPk.Completion.Public.SuppliedCofinal.sparse_iff`](RitzPk/SparseV5Local.lean#L88)
D.4 | Global reference refinement and catalogue estimates | [`RitzPk.V09Audit.standard_catalogue`](V09Audit/Standard.lean#L10)<br>[`RitzPk.Completion.Public.corollary_D4`](RitzPk/CatalogV9Power.lean#L26)<br>[`RitzPk.Completion.Public.consecutive_v09`](RitzPk/CatalogV9Positive.lean#L65)
D.5 | Finite list of fixed realizations, with equality required only on closed reference cells | [`RitzPk.Completion.Public.CatalogV09.closed_subdivisions`](V09Audit/ClosedSubdivision.lean#L180)<br>[`RitzPk.Completion.Public.CatalogV09.corollary_D5`](RitzPk/CatalogV9Main.lean#L17)<br>[`RitzPk.DomainV5.FixedV09.uniform`](RitzPk/FixedV9Uniform.lean#L21)
E.1 | Coordinate criterion and neighboring mesh sizes | [`RitzPk.LocalDefect.proposition_E1`](V09Audit/Coordinate.lean#L11)<br>[`RitzPk.LocalDefect.M14_ritz_iff`](RitzPk/LocalDefect.lean#L81)<br>[`RitzPk.LocalDefect.M14_global_inverse_neighbor`](RitzPk/LocalDefect.lean#L91)
E.2 | Exceptional vertex clusters and exclusion of earlier neighborhoods | [`RitzPk.Completion.IntrinsicApproximation.M13_intrinsic_clusters`](RitzPk/IntrinsicApproximation.lean#L31)<br>[`RitzPk.AffineInterior.Harmonic.application_E2`](V09Audit/Alternatives.lean#L80)
G.1 | Ordered triangulation with two preserved simplices | [`RitzPk.FitV8.Step.lemma_G1_frame`](RitzPk/FitV8Frame.lean#L43)

## Additional appendix sections

v09 | Topic | Lean entry points
--- | --- | ---
E.1, after the proof | Interior vertex neighbors on shape-regular affine meshes in dimension at least two. No quasi-uniformity is required. | [`RitzPk.LocalDefect.affine_star`](V09Audit/AffineNeighbors.lean#L250)<br>[`RitzPk.LocalDefect.affine_neighborControl`](V09Audit/AffineNeighbors.lean#L277)<br>[`RitzPk.LocalDefect.proposition_E1_affine`](V09Audit/AffineNeighbors.lean#L307)
D.4, after the proof | One refinement per supplied mesh, chosen before grading. Every grading holds eventually on this same sequence, with logarithmic growth and energy convergence. | [`RitzPk.Completion.Public.D4_before_grading`](V09Audit/BeforeGrading.lean#L186)
Introduction, line 136 | One smooth unit bump of radius s for all meshes and degrees. Best error at most one and two-sided bounds for the scaled full second-order norm. | [`RitzPk.V09Audit.narrow_bump`](V09Audit/NarrowBump.lean#L20)
E.3, upper density | Matched normals under boundary correspondences alone. The proof derives an incident edge without regular openness of the approximate domains. | [`RitzPk.Obstacle.Sparse.boundary_obstruction`](V09Audit/BoundaryOnly.lean#L118)
9.2, before 9.3 | Choose the physical family before any bounded signed coefficients. Stage J starts at one. The lower bound uses the original signal and growth constants. | [`RitzPk.RawSupply.Background.family_series`](V09Audit/BackgroundSeries.lean#L181)
C.1, optional charts | The selected open set is the original one at that level. Any supplied chart constants are preserved. Only the smooth background in C.2 requires uniform charts. | [`RitzPk.Completion.Public.selected_background_charts`](V09Audit/BackgroundCharts.lean#L9)
10.1, quantitative boundary control | The actual unstable family has a fixed ratio of consecutive maxima. With interior corkscrews, the same tail has linear boundary error and every boundary-contact cell has maximal diameter. | [`RitzPk.Completion.Public.coarse_stages`](V09Audit/CoarseStages.lean#L42)
A, opening paragraph | Dirichlet piecewise affine Ritz projection on an arbitrary interval partition. The nodal identity uses only the first weak derivative. The error bound uses the essential supremum of the second weak derivative and the factor 1/8. | [`RitzPk.IntervalV8.weak_nodal`](RitzPk/IntervalV8Trace.lean#L49)<br>[`RitzPk.IntervalV8.interval_bound`](RitzPk/IntervalV8Bound.lean#L29)
E.3 | Favorable scales and sparse windows | [`RitzPk.FitV8.Weak.History.appendix_E3`](V09Audit/Supplied.lean#L12)<br>[`RitzPk.Completion.Public.P09`](RitzPk/Completion/Public/PolynomialSchedules.lean#L29)
F.1 | Prisms, refinement histories and closed patches | [`RitzPk.FitV9.Tube.Fold.plain_history`](RitzPk/FoldV9Main.lean#L38)<br>[`RitzPk.FitV9.Tube.Fold.mixed_history`](RitzPk/FoldV9Main.lean#L55)<br>[`RitzPk.FitV9.Tube.Fold.mixed_lifted`](RitzPk/TideV9Main.lean#L73)
F.2 | Interpolation and the global geometric map | [`RitzPk.FitV9.Tube.Fold.Foot.nodes`](RitzPk/MassV9Node.lean#L57)<br>[`RitzPk.Completion.Public.QualitativeFlow.factored_glue`](RitzPk/PrismV9Factor.lean#L27)
F.3 | First-order refinement and the moving edge | [`RitzPk.FitV9.Tube.Fold.Route.c1_uniform`](RitzPk/UniformV9Main.lean#L159)<br>[`RitzPk.FitV8.Edge.Global.moving_edge`](RitzPk/WedgeV9Main.lean#L20)
G.2 | Successive physical refinements with common preparation | [`RitzPk.FitV9.Tube.Fold.plain_G2`](RitzPk/TrackV9Main.lean#L52)<br>[`RitzPk.FitV9.Tube.Fold.mixed_G2`](RitzPk/TrackV9Main.lean#L69)<br>[`RitzPk.PreparedV09.CenterRun.prepared_common`](RitzPk/UnionV9Prepared.lean#L196)
G.3 | Lower regularity and grading variants | [`RitzPk.FitV8.Weak.History.pieces_lower`](RitzPk/UnionV9Branches.lean#L265)<br>[`RitzPk.FitV8.Weak.History.pieces_continuous_or_holder`](RitzPk/UnionV9Branches.lean#L281)<br>[`RitzPk.Completion.Public.PersistentPolynomialExtras.affine_minimum`](RitzPk/HistoryV9Minimum.lean#L104)

## Reading the declarations

Dimensions are often written as `n + 2` and positive degrees as `s + 1`. The order of choosing geometry, input and polynomial degree depends on the branch. See also [the planar energy estimates](RitzPk/PlanarEnergy.lean) for the distinction between dimension two and higher-dimensional fixed-input statements.

Appendix B uses a construction via fiber maps and affine approximation. For the application of E.2, see [the enlarged-ball exclusion proof](V09Audit/Exclusion.lean). The intermediate constructions need not coincide line by line with the manuscript.

## Additional results

Section | Statement | Declaration
--- | --- | ---
1 | Weak Dirichlet solution for continuous loads | [`RitzPk.V09Audit.poisson_solution`](V09Audit/Poisson.lean#L12)
1 | Galerkin identity for the same solution at every degree | [`RitzPk.V09Audit.poisson_galerkin`](V09Audit/Poisson.lean#L33)
2 | Minimum energy pairing under attainment | [`RitzPk.V09Audit.attained_pairing`](V09Audit/MinPair.lean#L9)
2 | Nonnegative tests on a connected triangulated domain | [`RitzPk.V09Audit.harmonic_detector`](V09Audit/HarmonicDetector.lean#L17)
7 | Lipschitz interpolation on shrinking shape-regular subdivisions | [`RitzPk.CompactInterpolation.lipschitz_subdivisions`](V09Audit/LipschitzInterpolation.lean#L76)
9.2 | Weak normalized curvature under affine restriction | [`RitzPk.Completion.Public.WeakCurvature.child`](V09Audit/WeakCurvature.lean#L45)
9.2 | Approximation after replacement with vanishing normalized curvature | [`RitzPk.Completion.Public.WeakCurvature.original_approximation_on_replacements`](V09Audit/WeakCurvature.lean#L268)
9.2 | Ambient Ritz convergence for the same replacements | [`RitzPk.Completion.Public.WeakCurvature.converges_on_replacements`](V09Audit/WeakCurvature.lean#L314)
D.2 | Transfer from the data simplex to a distinct prescribed reference simplex | [`RitzPk.Resolution.V09.transfer_to_host`](V09Audit/DistinctSimplex.lean#L16)
E.3 | Favorable scales from an identity ball with no supplied affine cell | [`RitzPk.FitV8.Weak.History.interior_ball_E3`](V09Audit/InteriorBall.lean#L78)

## Planar band expansion and closed parameter simplices

Section | Statement | Declaration
--- | --- | ---
3 | Stationary response at every sufficiently small width with automatic compactness | [`RitzPk.Completion.Planar.Material.stationary_width`](V09Audit/StationaryBand.lean#L21)
3 | Common pointwise bound for the stationary forms | [`RitzPk.Completion.Planar.Material.envelope`](V09Audit/StationaryEnvelope.lean#L14)
3 | Compactness of the order interval of forms | [`RitzPk.Completion.Planar.Material.order_compact`](V09Audit/CompactOrder.lean#L11)
3 | Uniform quadratic remainder and both transfers at each physical width | [`RitzPk.Completion.Planar.Material.moving_width`](V09Audit/MovingBand.lean#L73)
3 | Common minimizer on ten strip cells and eight receiver cells | [`RitzPk.Completion.Planar.Material.band_expansion`](V09Audit/SectionThree.lean#L13)
3 | Every admissible field and its residual in material coordinates | [`RitzPk.Completion.Planar.Material.admissible_iff`](V09Audit/ConformingResidual.lean#L99)
3 | Physical energy identity on the ten retained triangles | [`RitzPk.BandPerturb.physical_ten_cells`](V09Audit/CellIntegral.lean#L291)
3 | Uniform condensed energy and interior trace on the receiver | [`RitzPk.Completion.Planar.receiverUniform`](V09Audit/ReceiverUniform.lean#L47)
3 | Stationary affine and corner-source decomposition | [`RitzPk.Completion.Planar.PhysicalModel.cornerLift_split`](V09Audit/CornerExpansion.lean#L150)
3 | Trace of the affine term in the original variables | [`RitzPk.Completion.Planar.PhysicalModel.cornerAffine_trace`](V09Audit/CornerExpansion.lean#L187)
3 | Geometric signs on the entire interval for u | [`RitzPk.Completion.Planar.full_sign_parameters_fixed_u`](V09Audit/FixedSigns.lean#L172)
9.5, G.3 | Interior derivatives continuous up to a closed simplex | [`RitzPk.Presentation.face_interiorJets_iff`](V09Audit/InteriorJet.lean#L49)
9.5, G.3 | Finite-order extension from a closed parameter simplex | [`RitzPk.Presentation.face_extension`](V09Audit/SimplexExt.lean#L122)
9.5, G.3 | Preservation of the presentation, modulus, exponents and seams | [`RitzPk.Presentation.IntrinsicData.extend_incident`](V09Audit/IntrinsicData.lean#L34)
