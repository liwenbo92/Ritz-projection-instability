import RitzPk.Completion.Public.SuppliedFamilyConstructionData
import RitzPk.Completion.Geometry.UniformFixedGridPreparation
import RitzPk.Completion.Core.IntrinsicStages

/-!
# A fixed inner realization with free boundary probes

This is the local part of the incompatible-partition construction.
Keep the actual free-probe inequality returned by the signed insertion.
The output of a Dirichlet Ritz solve on the inner region alone would
not suffice to control arbitrary traces inherited from the exterior.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Intrinsic
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open FixedGrid Set Metric MeasureTheory Filter
open scoped Classical ENNReal Distributions Topology

variable {d k : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

theorem finite_shape (hd : 0 < d) (M : MappedMesh D) :
    ∃ κ : ℝ, 0 < κ ∧ M.ShapeBound κ := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  let q := fun i => diam (M.T i).cell / physicalInradius (M.T i).cell
  obtain ⟨C,hC⟩ := (finite_range q).bddAbove
  exact ⟨max 1 C,one_pos.trans_le (le_max_left _ _),fun i =>
    ⟨physicalInradius_pos_of_nonempty_interior (M.T i).compactCell.isBounded
      (M.interiorsNonempty i),(hC (mem_range_self i)).trans (le_max_right _ _)⟩⟩

/-- All numerical data precede the exterior clock and the requested
grading pair. The two independent indices allow the exterior to be
filled at level m while the local source has exact depth n. -/
structure LocalSupply (R : FixedRealization D) (k : ℕ) where
  C : StructuralConstants d D
  reaction : ℝ
  a : ℝ
  b : ℝ
  rho : ℝ
  beta : ℝ
  start : ℕ
  reaction_pos : 0 < reaction
  a_pos : 0 < a
  b_pos : 0 < b
  rho_pos : 0 < rho
  rho_lt : rho < 1
  beta_pos : 0 < beta
  mesh : ∀ m : ℕ, start ≤ m → ℕ → MappedMesh D
  refines : ∀ m h n, FixedRefinement R (mesh m h n)
  shape : ∀ m h n, (mesh m h n).ShapeBound C.shape
  minimum : ∀ m h n, a*dyadic m*rho^n ≤ (mesh m h n).minDiameter
  maximum : ∀ m h n, (mesh m h n).maxDiameter ≤ b*dyadic m
  cert : ∀ m h n, SignedStageCertificate ((mesh m h n).pkStage k) C.support
    (C.signal*C.growth^n*reaction) reaction
  energy : ∀ m h n, 3 ≤ d → ‖H01_gradient D (H01_test D (cert m h n).input)‖^2 ≤
    C.sourceEnergy^2*dyadic m*beta^n
  free : ∀ m h n, ∀ v : FreeMappedProbe (mesh m h n) (fun _ => k), freeMappedSup v ≠ ⊤ →
    |freeMappedPair v ((cert m h n).dual.val : H01 D)| ≤ reaction*(freeMappedSup v).toReal

theorem local_supply (hd : 2 ≤ d) (R : FixedRealization D)
    (hk : 1 ≤ k) (S : EnclosedSeed d k) : Nonempty (LocalSupply R k) := by
  have hd' : 0 < d := by omega
  have hD : (D : Set (E d)).Nonempty :=
    (R.mesh.interiorsNonempty ⟨0,R.mesh.nPos⟩).mono (R.mesh.interiorsFit _)
  have hmetric := FixedChart.metricBounds hd' R
  obtain ⟨κ,hκ,hshape⟩ := finite_shape hd' R.mesh
  obtain ⟨a,b,κp,Lp,ha,hb,hκp,hLp,hprep⟩ :=
    exists_uniform_dyadic_refinements hd' _ κ hmetric.1 hκ
  obtain ⟨I⟩ := S.canonicalInputs (by omega : 0 < k) hd
  obtain ⟨Lhost,hLhost,hhosts⟩ :=
    SuppliedFamily.uniform_canonical_localized_signed_hosts hd' S _ κ hmetric.1 hκ
  obtain ⟨A,ρ,E₀,B,c,κr,hA,hρ,hρ1,hE,hB,hc,hκr,_,_,hinsert⟩ :=
    SuppliedFamily.uniform_placed_canonical_certificates S (by omega) I hd Lhost hLhost
  obtain ⟨x,hx⟩ := hD
  obtain ⟨r,hr,hrD⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (D.isOpen.mem_nhds hx)
  obtain ⟨start,hstart⟩ := hhosts D R hmetric hshape (ball x r) isOpen_ball
    ⟨x,mem_ball_self hr⟩ (ball_subset_closedBall.trans hrD)
  let α := min 1 (a * min 1 (A/Lp))
  let C : StructuralConstants d D := {
    support := closedBall x r
    compact := isCompact_closedBall _ _
    inside := hrD
    signal := I.signal / (2*c)
    growth := I.growth
    shape := max κp (2*Lp^2*κr)
    sourceEnergy := Real.sqrt ((b*R.mesh.maxDiameter)^(d-2)*E₀^2)
    signal_pos := div_pos I.signal_pos (by positivity)
    growth_gt_one := I.growth_gt_one
    shape_pos := hκp.trans_le (le_max_left _ _)
    sourceEnergy_nonneg := Real.sqrt_nonneg _ }
  have hdiam := FixedChart.diameters_pos hd' R.mesh
  have hall (m : ℕ) (hm : start ≤ m) (n : ℕ) :
      ∃ M : MappedMesh D, ∃ T : FixedRefinement R M,
      ∃ Z : SignedStageCertificate (M.pkStage k) C.support (C.signal*C.growth^n*c) c,
      M.ShapeBound C.shape ∧ (α*R.mesh.minDiameter)*dyadic m*ρ^n ≤ M.minDiameter ∧
      M.maxDiameter ≤ (b*R.mesh.maxDiameter)*dyadic m ∧
      (3 ≤ d → ‖H01_gradient D (H01_test D Z.input)‖^2 ≤ C.sourceEnergy^2*dyadic m*(B^2)^n) ∧
      (∀ v : FreeMappedProbe M (fun _ => k), freeMappedSup v ≠ ⊤ →
        |freeMappedPair v (Z.dual.val : H01 D)| ≤ c*(freeMappedSup v).toReal) := by
    obtain ⟨host,center,H,_,hinside,hchart,hphysical⟩ := hstart m hm
    obtain ⟨_,hsh,hmet,hmin,hmax⟩ := hprep D R hmetric hshape m
    have hdy : (2 : ℝ)⁻¹ ^ m = dyadic m := by simp [dyadic]
    rw [hdy] at hmin hmax
    let Rm := SuppliedFamily.dyadicRealization hd' R m
    obtain ⟨N,hbd,hNmin,hNshape,Z,hZe,hZfree⟩ :=
      hinsert D Rm host H center hchart hphysical n
    let M := FixedHost.mesh Rm host N
    let P : SignedStageCertificate (M.pkStage k) C.support (C.signal*C.growth^n*c) c := {
      input := Z.input
      support := Z.support.trans (hinside.trans ball_subset_closedBall)
      unit := Z.unit
      dual := Z.dual
      signal_bound := by
        have heq : C.signal*C.growth^n*c = (I.signal*I.growth^n)/2 := by
          dsimp only [C]
          field_simp [hc.ne'] <;> ring
        rw [heq]
        exact Z.signal_bound
      allProbe := Z.allProbe }
    refine ⟨M,Public.SuppliedFamily.finalRefinement hd R m host N hbd,P,
      SuppliedFamily.replacement_shape Rm host N hd' hmet hsh hκr hNshape,?_,?_,?_,hZfree⟩
    · rw [mul_right_comm α]
      exact Public.SuppliedFamily.prepared_replacement_minimum hd R m host N
        ha hLp hA hρ hρ1 n hmet hmin hNmin
    · rw [mul_right_comm b]
      exact (FixedHost.maximumUpper Rm host N).trans hmax
    · intro hd3
      exact Public.SuppliedFamily.prepared_host_energy_bound hd3 b R.mesh.maxDiameter E₀ B
        _ _ hb.le hdiam.2.le hE.le (zero_lt_one.trans hB).le diam_nonneg m n
        ((FixedChart.cell_diameter_bounds Rm.mesh host).2.trans hmax) hZe
  choose M T Z hsh hmin hmax he hf using hall
  have hα : 0 < α := lt_min one_pos (mul_pos ha (lt_min one_pos (div_pos hA hLp)))
  exact ⟨⟨C,c,α*R.mesh.minDiameter,b*R.mesh.maxDiameter,ρ,B^2,start,hc,
    mul_pos hα hdiam.1,mul_pos hb hdiam.2,hρ,hρ1,sq_pos_of_pos (zero_lt_one.trans hB),
    M,T,hsh,hmin,hmax,Z,he,hf⟩⟩

end RitzPk.Completion.Geometry.Intrinsic
