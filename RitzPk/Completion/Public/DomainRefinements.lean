import RitzPk.Completion.Public.LipschitzR65Assembly
import RitzPk.Completion.Public.RegularFilteredFamilies
import RitzPk.Completion.Public.RegularMovingEndpoints
import RitzPk.Completion.Core.FullSpaceCertificate
import RitzPk.Completion.Public.WeakSecond
import RitzPk.Completion.Public.RegularFrozenIncidence
import RitzPk.Completion.Public.IntrinsicFlowCases

/-!
Source-scoped refinements G05 and G13--G15.  All open sets and operators
are physical.  The cube side used for clearance differs from the actual
maximum simplex diameter.  A freely chosen nested proxy map and a changing
boundary-incident proxy family are distinct constructions.  Faithful
inner domains preserve topology by actual ambient homeomorphisms; their
isotropic Ritz operators are not identified by change of coordinates.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric MeasureTheory
open RitzPk.Completion.Geometry
open scoped Topology ENNReal Classical

variable {d : ℕ} {Ω D : TopologicalSpace.Opens (E d)}

/-! ## G13: exact clearance clock and intrinsic thickness -/

structure ClearanceClockExtras (k : ℕ) (hd : 2 ≤ d) (C : StructuralConstants d Ω)
    (ell Λ ν A : ℝ) (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
    extends BoundedInnerExtras k hd C ell Λ ν F where
  fixedBoundaryConstant : boundaryConstant ≤ A
  cubeSide : ℕ → ℝ
  cubeSide_pos : ∀ J, 0 < cubeSide J
  cubeSide_tends : Tendsto cubeSide atTop (𝓝 0)
  actualMaximum : ∀ J, (F.stage J).maximum = Real.sqrt (d : ℝ)*cubeSide J
  strictClearance : ∀ J, closure ((F.stage J).trial.D : Set (E d)) ⊆
    deepInterior (Ω : Set (E d)) (cubeSide J)
  deepCore : ∀ J, deepInterior (Ω : Set (E d))
    ((1+Real.sqrt (d : ℝ))*cubeSide J) ⊆ (F.stage J).trial.D
  strictNested : ∀ J, closure ((F.stage J).trial.D : Set (E d)) ⊆
    ((F.stage (J+1)).trial.D : Set (E d))
  gauge : ∀ J, 1 ≤ J →
    thicknessGauge Ω (cubeSide J) ≤ hausdorffDist
      (frontier ((F.stage J).trial.D : Set (E d))) (frontier (Ω : Set (E d))) ∧
    hausdorffDist (frontier ((F.stage J).trial.D : Set (E d)))
      (frontier (Ω : Set (E d))) ≤
        thicknessGauge Ω ((1+Real.sqrt (d : ℝ))*cubeSide J)

/-- The exact conversion absent from an unscaled use of the actual
maximum as the cube-clearance length. -/
theorem clearance_cubeSide_eq {k : ℕ} {hd : 2 ≤ d}
    {C : StructuralConstants d Ω} {ell Λ ν A : ℝ}
    {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
    (X : ClearanceClockExtras k hd C ell Λ ν A F) (J : ℕ) :
    X.cubeSide J = (F.stage J).maximum/Real.sqrt (d : ℝ) := by
  have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  rw [X.actualMaximum]
  field_simp [ne_of_gt (Real.sqrt_pos.2 hdpos)] <;> ring

theorem G13 (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (Ω : TopologicalSpace.Opens (E d))
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (ell : ℝ) (hell : 0 < ell) :
    ∃ A : ℝ, 0 < A ∧ StrongTheorem Ω k hd .nonnegative ell
      (fun C Λ ν F => Nonempty (ClearanceClockExtras k hd C ell Λ ν A F)) := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d=n+1 := ⟨d-1,by omega⟩
  have hkp : 0 < k := by omega
  obtain ⟨I⟩ := S.canonicalInputs hkp hd
  obtain ⟨Q⟩ := exactClearanceHierarchy_exists (by omega : 0 < n+1) hΩ hne
  obtain ⟨P⟩ := S.canonical_exact_clearance_supply hkp I hd Ω Q
  refine ⟨exactBoundaryConstant (n+1),exactBoundaryConstant_pos Q.dimension_pos,P.constants,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨A⟩ := P.select hd ell Λ ν hell hΛ hν
  exact ⟨A.family,⟨{
    toBoundedInnerExtras := A.boundedExtras hk
    fixedBoundaryConstant := le_rfl
    cubeSide := A.side
    cubeSide_pos := A.side_pos
    cubeSide_tends := A.side_tends
    actualMaximum := A.actual_maximum
    strictClearance := A.strictClearance
    deepCore := A.deepCore
    strictNested := A.strictNested
    gauge := fun J _ => A.boundary_gauge J
  }⟩⟩

/-- A completely arbitrary error gauge retains its rescaled argument.
Replacing eta((1+sqrt d)*h) by eta(h) needs a separate comparison. -/
theorem clearance_rate_from_gauge {k : ℕ} {hd : 2 ≤ d}
    {C : StructuralConstants d Ω} {ell Λ ν A : ℝ}
    {F : StrongFamily Ω k hd .nonnegative C ell Λ ν}
    (X : ClearanceClockExtras k hd C ell Λ ν A F)
    (η : ℝ → ℝ) (Cg r : ℝ) (hr : 0 < r)
    (hη : ∀ t, 0 < t → t < r → thicknessGauge Ω t ≤ Cg*η t) :
    ∀ᶠ J in atTop,
      hausdorffDist (frontier ((F.stage J).trial.D : Set (E d)))
        (frontier (Ω : Set (E d))) ≤
          Cg*η ((1+Real.sqrt (d : ℝ))*X.cubeSide J) := by
  have ht : Tendsto (fun J => (1+Real.sqrt (d : ℝ))*X.cubeSide J)
      atTop (𝓝 0) := by simpa using X.cubeSide_tends.const_mul (1+Real.sqrt (d : ℝ))
  have hsmall : ∀ᶠ J in atTop, (1+Real.sqrt (d : ℝ))*X.cubeSide J < r :=
    ht.eventually (gt_mem_nhds hr)
  filter_upwards [hsmall, eventually_ge_atTop 1] with J hJ hj
  exact (X.gauge J hj).2.trans (hη _ (mul_pos (by positivity) (X.cubeSide_pos J)) hJ)

/-- Pure geometric existence class used by the corkscrew converse.
H_m is the ACTUAL maximum; the ratio is a physical-scale ratio.  A
boundary-contacting top cell includes contact only at an edge/vertex. -/
structure CoarseBoundaryInnerMeshes (Ω : TopologicalSpace.Opens (E d)) where
  domain : ℕ → TopologicalSpace.Opens (E d)
  mesh : ∀ m, BoundaryFittedMesh (domain m)
  compact : ∀ m, IsCompact (closure (domain m : Set (E d)))
  inside : ∀ m, closure (domain m : Set (E d)) ⊆ (Ω : Set (E d))
  (shape a ratio error : ℝ)
  shape_pos : 0 < shape
  a_pos : 0 < a
  ratio_ge_one : 1 ≤ ratio
  error_pos : 0 < error
  shapeBound : ∀ m, (mesh m).ShapeBound shape
  maximum_pos : ∀ m, 0 < (mesh m).maxDiameter
  maximum_antitone : Antitone (fun m => (mesh m).maxDiameter)
  maximum_tends : Tendsto (fun m => (mesh m).maxDiameter) atTop (𝓝 0)
  scaleRatio : ∀ m, (mesh m).maxDiameter ≤ ratio*(mesh (m+1)).maxDiameter
  boundaryCoarse : ∀ m (s : simplicialTopCells (mesh m).complex),
    (simplicialTopCellHull (mesh m).complex s ∩ frontier (domain m : Set (E d))).Nonempty →
      a*(mesh m).maxDiameter ≤ Metric.diam (simplicialTopCellHull (mesh m).complex s)
  boundaryError : ∀ m, hausdorffDist (frontier (domain m : Set (E d)))
    (frontier (Ω : Set (E d))) ≤ error*(mesh m).maxDiameter

/-- Construct the original coarse-mesh class using actual full simplices
from one accepted enclosing dyadic grid. The fixed skip is chosen from
the geometric diameter envelopes, before later source/grading choices.
This construction proves the coarse existence class only; it does not
assert the separate exact cube clock or interstage domain nesting. -/
theorem coarse_meshes_of_corkscrews (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hthick : UniformInteriorCorkscrews Ω) : Nonempty (CoarseBoundaryInnerMeshes Ω) := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨B, hB⟩ := RitzMain.Geometry.Collar.exists_simplex_enclosing_bounded
    (Ω : Set (E d)) hΩ
  obtain ⟨a, b, κ, ha, hb, hκ, hgrid⟩ :=
    RitzMain.Geometry.Collar.exists_enclosingDyadicGrid_physical_bounds B
  obtain ⟨c, r₀, hc, hr₀, hballs⟩ := hthick
  have hfront := bounded_open_frontier_nonempty (by omega : 0 < d) Ω hΩ hne
  let Q : ℝ := 2*(b+1)/c
  let E₀ : ℝ := max (b+1) Q
  have hQ : 0 < Q := div_pos (by linarith) hc
  have hE : 0 < E₀ := (by linarith : 0 < b+1).trans_le (le_max_left _ _)
  have hsmall : ∀ᶠ n : ℕ in atTop,
      Q*RitzMain.Analysis.ScaleSelection.dyadic n < r₀ := by
    have ht : Tendsto (fun n => Q*RitzMain.Analysis.ScaleSelection.dyadic n)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using RitzMain.Analysis.ScaleSelection.dyadic_tendsto_zero.const_mul Q
    exact ht.eventually (Iio_mem_nhds hr₀)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp hsmall
  have hgood (n : ℕ) (hn : m₀ ≤ n) := dyadicClearanceDomain_corkscrew_bound B Ω
    (fun x hx => interior_subset (hB hx)) hfront hc hr₀ hb hballs n
    (fun i => (dyadicClearanceBases_bounds B n (hgrid n).1 (hgrid n).2 i).2.1)
    (hm₀ n hn)
  obtain ⟨L, hL, _, hclock⟩ := dyadic_envelope_clock ha hb
  let lev := linearLevel m₀ L
  let Dm := fun m => dyadicClearanceDomain B Ω (lev m)
  let M := fun m => dyadicClearanceMesh B Ω (lev m)
  have hlev (m : ℕ) : m₀ ≤ lev m := Nat.le_add_right _ _
  have hcells (m : ℕ) := dyadicClearanceMesh_bounds B Ω (lev m)
    (hgrid (lev m)).1 (hgrid (lev m)).2
  have hmax (m : ℕ) :
      a*RitzMain.Analysis.ScaleSelection.dyadic (lev m) ≤ (M m).maxDiameter ∧
        (M m).maxDiameter ≤ b*RitzMain.Analysis.ScaleSelection.dyadic (lev m) := by
    have he := (M m).diameter_extrema_bounds (hgood (lev m) (hlev m)).1
      (a*RitzMain.Analysis.ScaleSelection.dyadic (lev m))
      (b*RitzMain.Analysis.ScaleSelection.dyadic (lev m)) (hcells m).1
    exact ⟨he.2.1.trans he.1, he.2.2⟩
  have hclock' := hclock m₀ (fun m => (M m).maxDiameter) hmax
  refine ⟨{
    domain := Dm
    mesh := M
    compact := fun m => dyadicClearanceDomain_compact B Ω (lev m)
    inside := fun m => dyadicClearanceDomain_inside B Ω (lev m)
    shape := κ
    a := a/b
    ratio := max 1 (b/(a*RitzMain.Analysis.ScaleSelection.dyadic L))
    error := E₀/a
    shape_pos := hκ
    a_pos := div_pos ha hb
    ratio_ge_one := le_max_left _ _
    error_pos := div_pos hE ha
    shapeBound := fun m => (hcells m).2
    maximum_pos := fun m =>
      (mul_pos ha (RitzMain.Analysis.ScaleSelection.dyadic_pos _)).trans_le (hmax m).1
    maximum_antitone := hclock'.1
    maximum_tends := hclock'.2.1
    scaleRatio := hclock'.2.2
    boundaryCoarse := ?_
    boundaryError := ?_
  }⟩
  · intro m s _
    calc
      (a/b)*(M m).maxDiameter ≤
          (a/b)*(b*RitzMain.Analysis.ScaleSelection.dyadic (lev m)) :=
        mul_le_mul_of_nonneg_left (hmax m).2 (div_pos ha hb).le
      _ = a*RitzMain.Analysis.ScaleSelection.dyadic (lev m) := by
        field_simp [hb.ne'] <;> ring
      _ ≤ _ := ((hcells m).1 s).1
  · intro m
    calc
      _ ≤ E₀*RitzMain.Analysis.ScaleSelection.dyadic (lev m) :=
        (hgood (lev m) (hlev m)).2
      _ = (E₀/a)*(a*RitzMain.Analysis.ScaleSelection.dyadic (lev m)) := by
        field_simp [ha.ne'] <;> ring
      _ ≤ (E₀/a)*(M m).maxDiameter :=
        mul_le_mul_of_nonneg_left (hmax m).1 (div_pos hE ha).le

/-- The seed-free converse uses the first ACTUAL mesh maximum below the
requested radius. The supplied successor ratio gives a positive physical
inball of comparable size, including edge-only or vertex-only contact. -/
theorem CoarseBoundaryInnerMeshes.corkscrews (M : CoarseBoundaryInnerMeshes Ω)
    (hd : 0 < d) (hΩ : Bornology.IsBounded (Ω : Set (E d))) :
    UniformInteriorCorkscrews Ω := by
  have hshape := M.shape_pos
  have ha := M.a_pos
  let K : ℝ := M.error+1
  have hK : 0 < K := by dsimp [K]; linarith [M.error_pos]
  have hR : 0 < M.ratio := by linarith [M.ratio_ge_one]
  let c : ℝ := M.a/(2*M.shape*K*M.ratio)
  have hc : 0 < c := by
    dsimp [c]
    exact div_pos M.a_pos (by positivity)
  refine ⟨c, K*(M.mesh 0).maxDiameter, hc,
    mul_pos hK (M.maximum_pos 0), ?_⟩
  intro y hy r hr hsmall
  have ht : 0 < r/K := div_pos hr hK
  have ht0 : r/K ≤ (M.mesh 0).maxDiameter :=
    (div_le_iff₀ hK).mpr (by simpa only [mul_comm] using hsmall.le)
  obtain ⟨m, hlo, hhi⟩ := exists_physical_scale_between
    (fun n => (M.mesh n).maxDiameter) M.maximum_tends hR ht ht0 M.scaleRatio
  obtain ⟨z, hz⟩ := boundary_coarse_mesh_ball hd (M.mesh m) (M.compact m)
    (M.inside m) hΩ M.shape_pos M.a_pos (M.shapeBound m) (M.maximum_pos m)
    (M.boundaryCoarse m) (M.boundaryError m) hy
  have hrad : c*r ≤ M.a*(M.mesh m).maxDiameter/(2*M.shape) := by
    calc
      c*r = (M.a/(2*M.shape))*(r/K/M.ratio) := by
        dsimp [c]
        field_simp [ne_of_gt hK, ne_of_gt hR, ne_of_gt M.shape_pos] <;> ring
      _ ≤ (M.a/(2*M.shape))*(M.mesh m).maxDiameter :=
        mul_le_mul_of_nonneg_left hlo (div_nonneg M.a_pos.le (by positivity))
      _ = M.a*(M.mesh m).maxDiameter/(2*M.shape) := by ring
  have hnear : K*(M.mesh m).maxDiameter < r := by
    simpa only [mul_comm] using (lt_div_iff₀ hK).mp hhi
  refine ⟨z, ?_⟩
  intro x hx
  have h := hz (ball_subset_ball hrad hx)
  exact ⟨h.1, h.2.trans_lt hnear⟩

theorem G13_corkscrew_iff_coarse_meshes (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty) :
    UniformInteriorCorkscrews Ω ↔ Nonempty (CoarseBoundaryInnerMeshes Ω) := by
  constructor
  · intro hthick
    exact coarse_meshes_of_corkscrews hd hΩ hne hthick
  · rintro ⟨M⟩
    exact M.corkscrews (by omega) hΩ

theorem G13_power_thickness (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (p : ℝ) (hp : 1 ≤ p) (hpower : PowerInteriorThickness Ω p)
    (ell : ℝ) (hell : 0 < ell) :
    ∃ A Cg : ℝ, 0 < A ∧ 0 < Cg ∧
      StrongTheorem Ω k hd .nonnegative ell (fun C Λ ν F =>
        ∃ X : ClearanceClockExtras k hd C ell Λ ν A F, ∀ᶠ J in atTop,
          hausdorffDist (frontier ((F.stage J).trial.D : Set (E d)))
            (frontier (Ω : Set (E d))) ≤
              Cg*((1+Real.sqrt (d : ℝ))*X.cubeSide J)^(1/p)) := by
  obtain ⟨Cg,r,hCg,hr,hg⟩ := (G13_power_thickness_iff_gauge hd hΩ hne p hp).mp hpower
  obtain ⟨A,hA,C,hfamily⟩ := G13 hd k hk Ω hΩ hne ell hell
  refine ⟨A,Cg,hA,hCg,C,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,⟨X⟩⟩ := hfamily Λ ν hΛ hν
  exact ⟨F,X,clearance_rate_from_gauge X (fun t => t^(1/p)) Cg r hr hg⟩

/-- This is the initial realization and core required in the order-two
case. No estimates on later regular transports are asserted here. -/
theorem intrinsic_C2_reservoir (hd : 2 ≤ d)
    (hD : Bornology.IsBounded (D : Set (E d))) (hne : (D : Set (E d)).Nonempty)
    (hreg : HasOneSidedRegularBoundary (D : Set (E d)) 2) :
    ∃ R : BoundaryRegularRealization D 2, CellwiseLift.Volume2 R ∧
      Nonempty (AffineRealizationReservoir R.toRegularRealization.toFixedRealization) := by
  obtain ⟨R,hR,i,hi⟩ := intrinsic_C2_identity_host hd hD hne hreg
  obtain ⟨x,hx⟩ := R.mesh.interiorsNonempty i
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_interior.mem_nhds hx)
  refine ⟨R,hR,⟨{
    reservoir := closedBall x r
    compact := isCompact_closedBall x r
    interior_nonempty := ⟨x,interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hr)⟩
    inside := hball.trans (R.mesh.interiorsFit i)
    host := i
    affine := ⟨AffineMap.id ℝ (E d),hi⟩
    hostInside := hball }⟩⟩

theorem faithful_lipschitz_from_flow (hd : 2 ≤ d) (P : FixedFlowHeight Ω)
    (k : ℕ) (hk : 1 ≤ k) (ell : ℝ) (hell : 0 < ell) :
    ∃ B : FaithfulGeometryBounds, StrongTheorem Ω k hd .nonnegative ell
      (fun C Λ ν F => ∃ X : FaithfulInnerExtras P heightScale B k hd C ell Λ ν F,
        StrictMono X.level) := by
  -- Realize this prescribed proxy directly, before choosing a surface hierarchy.
  obtain ⟨Q,_⟩ := P.prescribed_hierarchy hd
  exact faithful_linear_rate hd P Q (surplus_families hd P Q) k hk ell hell

end RitzPk.Completion.Public
