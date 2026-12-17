import RitzPk.Completion.Core.ExactClearanceCompletions

/-!
# The actual maximum after interior replacement

Every filled face is contained in the host simplex. Conversely a
boundary point of the actual domain belongs to a retained top cell.
Its diameter gives the matching lower bound for every source depth.
All scalar data use the same selected completion, before grading.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar RitzPk.Completion.Geometry Set
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure MovingSupply (Q : MovingGrid Ω) (k : ℕ) where
  K : Set (E d)
  compact : IsCompact K
  inAmbient : K ⊆ (Ω : Set (E d))
  start : ℕ
  a : ℝ
  b : ℝ
  rho : ℝ
  B : ℝ
  c : ℝ
  gamma : ℝ
  reaction : ℝ
  shape : ℝ
  energy : ℝ
  a_pos : 0 < a
  a_le_one : a ≤ 1
  b_pos : 0 < b
  b_eq : b = Q.b
  rho_pos : 0 < rho
  rho_lt_one : rho < 1
  B_nonneg : 0 ≤ B
  c_pos : 0 < c
  gamma_gt_one : 1 < gamma
  reaction_pos : 0 < reaction
  shape_pos : 0 < shape
  energy_nonneg : 0 ≤ energy
  complete : ∀ m, start ≤ m → ∀ J : ℕ,
    AffineCompletion (Q.domain m) (Q.domain_bounded m) k K (c*gamma^J) reaction shape
  minmax : ∀ m (hm : start ≤ m) J,
    let M := (complete m hm J).mesh
    M.minDiameter ≤ M.maxDiameter ∧ a*Q.scale m*rho^J ≤ M.minDiameter ∧
      M.maxDiameter ≤ b*Q.scale m
  sourceEnergy : 3 ≤ d → ∀ m (hm : start ≤ m) J,
    ‖H01_gradient (Q.domain m) (H01_test _ (complete m hm J).certificate.input)‖^2 ≤
      energy^2*Q.scale m*B^J
  boundaryContact : ∀ m (hm : start ≤ m) J,
    topCellBoundaryContactFaces d (Q.domain m : Set (E d)) (complete m hm J).mesh.complex =
      topCellBoundaryContactFaces d (Q.domain m : Set (E d)) (Q.mesh m).complex

namespace MovingSupply
variable {Q : MovingGrid Ω} {k : ℕ} (P : MovingSupply Q k)

def constants : StructuralConstants d Ω where
  support := P.K
  compact := P.compact
  inside := P.inAmbient
  signal := P.c/P.reaction
  growth := P.gamma
  shape := P.shape
  sourceEnergy := P.energy
  signal_pos := div_pos P.c_pos P.reaction_pos
  growth_gt_one := P.gamma_gt_one
  shape_pos := P.shape_pos
  sourceEnergy_nonneg := P.energy_nonneg

/-- Any top cell meeting the frontier, even at just a vertex, has its
exact original vertex set. Its convex hull is independent of the mesh. -/
theorem completed_maximum_lower (m : ℕ) (hm : P.start ≤ m) (J : ℕ) :
    Q.a*Q.scale m ≤ (P.complete m hm J).mesh.maxDiameter := by
  let N := (P.complete m hm J).mesh
  obtain ⟨x, hx⟩ := Q.domain_frontier_nonempty m
  obtain ⟨s, hs⟩ := N.exists_top_cell_of_closure (frontier_subset_closure hx)
  have hcontact : s.val ∈ topCellBoundaryContactFaces d (Q.domain m : Set (E d))
      (P.complete m hm J).mesh.complex :=
    ⟨⟨s.property.1, ⟨x, hs, hx⟩⟩, s.property.2⟩
  rw [P.boundaryContact m hm J] at hcontact
  let t : simplicialTopCells (Q.mesh m).complex := ⟨s.val, hcontact.1.1, hcontact.2⟩
  have hlo : Q.a*Q.scale m ≤ Metric.diam (simplicialTopCellHull N.complex s) :=
    ((Q.mesh_bounds m).1 t).1
  exact hlo.trans ((N.maxDiameter_isGreatest (Q.domain_nonempty m)).2 ⟨s, rfl⟩)

theorem boundary_lower (m : ℕ) (hm : P.start ≤ m) (J : ℕ)
    (s : simplicialTopCells (P.complete m hm J).mesh.complex)
    (hs : (simplicialTopCellHull _ s ∩ frontier (Q.domain m : Set (E d))).Nonempty) :
    Q.a * Q.scale m ≤ Metric.diam (simplicialTopCellHull _ s) := by
  have hc : s.val ∈ topCellBoundaryContactFaces d (Q.domain m : Set (E d))
      (P.complete m hm J).mesh.complex := ⟨⟨s.property.1,hs⟩,s.property.2⟩
  rw [P.boundaryContact m hm J] at hc
  exact ((Q.mesh_bounds m).1 ⟨s.val,hc.1.1,hc.2⟩).1

end MovingSupply

namespace EnclosedSeed
variable {n k : ℕ}

/-- The seed and its canonical inputs are explicit arguments. The
construction uses the literal moving exterior level in both the
minimum and energy calibrations. -/
theorem canonical_moving_supply
    (S : EnclosedSeed (n+1) k) (hk : 0 < k) (I : S.CanonicalInputs hk)
    (hd : 2 ≤ n+1) (Ω : TopologicalSpace.Opens (E (n+1)))
    (Q : MovingGrid Ω) :
    Nonempty (MovingSupply Q k) := by
  obtain ⟨K, start, η, a, κ, C, hK, hKΩ, hη, ha, ha1, hκ, hcomplete⟩ :=
    S.canonical_moving_completions hk I hd Ω Q
  obtain ⟨ha', ha1', hρ, hρ1, hB, hE, hminimum, henergy⟩ :=
    AffineInsertionScale.calibration C I.intercept I.slope (n+1)
      ha ha1 I.ratio_pos I.ratio_lt_one hη I.slope_pos
  let complete : ∀ m, start ≤ m → ∀ J,
      AffineCompletion (Q.domain m) (Q.domain_bounded m)
        k K (I.signal*I.growth^J) I.reaction κ :=
    fun m hm J => (hcomplete m hm J).choose
  refine ⟨{
    K := K
    compact := hK
    inAmbient := hKΩ
    start := start
    a := AffineInsertionScale.minConstant a I.ratio I.intercept
    b := Q.b
    rho := AffineInsertionScale.ratio I.ratio I.slope
    B := AffineInsertionScale.energyBase I.ratio I.slope
    c := I.signal
    gamma := I.growth
    reaction := I.reaction
    shape := κ
    energy := AffineInsertionScale.energyConstant η C I.ratio I.intercept (n+1)
    a_pos := ha'
    a_le_one := ha1'
    b_pos := Q.b_pos
    b_eq := rfl
    rho_pos := hρ
    rho_lt_one := hρ1
    B_nonneg := hB
    c_pos := I.signal_pos
    gamma_gt_one := I.growth_gt_one
    reaction_pos := I.reaction_pos
    shape_pos := hκ
    energy_nonneg := hE
    complete := complete
    minmax := ?_
    sourceEnergy := ?_
    boundaryContact := ?_
  }⟩
  · intro m hm J
    have hp := (hcomplete m hm J).choose_spec
    exact ⟨hp.1, (hminimum (Q.level m) J).le.trans hp.2.1, hp.2.2.1⟩
  · intro hd3 m hm J
    have hp := (hcomplete m hm J).choose_spec
    exact hp.2.2.2.1.trans (henergy hd3 (Q.level m) J)
  · intro m hm J
    exact (hcomplete m hm J).choose_spec.2.2.2.2

end EnclosedSeed
structure ExactClearanceSupplyData (Q : ExactClearanceHierarchy Ω) (k : ℕ) where
  K : Set (E d)
  compact : IsCompact K
  inAmbient : K ⊆ (Ω : Set (E d))
  start : ℕ
  a : ℝ
  b : ℝ
  rho : ℝ
  B : ℝ
  c : ℝ
  gamma : ℝ
  reaction : ℝ
  shape : ℝ
  energy : ℝ
  a_pos : 0 < a
  a_le_one : a ≤ 1
  b_pos : 0 < b
  b_eq : b = Q.b
  rho_pos : 0 < rho
  rho_lt_one : rho < 1
  B_nonneg : 0 ≤ B
  c_pos : 0 < c
  gamma_gt_one : 1 < gamma
  reaction_pos : 0 < reaction
  shape_pos : 0 < shape
  energy_nonneg : 0 ≤ energy
  complete : ∀ m, start ≤ m → ∀ J : ℕ,
    AffineCompletion (Q.domain m) (Q.domain_bounded m) k K (c*gamma^J) reaction shape
  minmax : ∀ m (hm : start ≤ m) J,
    let M := (complete m hm J).mesh
    M.minDiameter ≤ M.maxDiameter ∧ a*Q.scale m*rho^J ≤ M.minDiameter ∧
      M.maxDiameter ≤ b*Q.scale m
  sourceEnergy : 3 ≤ d → ∀ m (hm : start ≤ m) J,
    ‖H01_gradient (Q.domain m) (H01_test _ (complete m hm J).certificate.input)‖^2 ≤
      energy^2*Q.scale m*B^J
  boundaryContact : ∀ m (hm : start ≤ m) J,
    topCellBoundaryContactFaces d (Q.domain m : Set (E d)) (complete m hm J).mesh.complex =
      topCellBoundaryContactFaces d (Q.domain m : Set (E d)) (Q.mesh m).complex

namespace ExactClearanceSupplyData
variable {Q : ExactClearanceHierarchy Ω} {k : ℕ} (P : ExactClearanceSupplyData Q k)

def constants : StructuralConstants d Ω where
  support := P.K
  compact := P.compact
  inside := P.inAmbient
  signal := P.c/P.reaction
  growth := P.gamma
  shape := P.shape
  sourceEnergy := P.energy
  signal_pos := div_pos P.c_pos P.reaction_pos
  growth_gt_one := P.gamma_gt_one
  shape_pos := P.shape_pos
  sourceEnergy_nonneg := P.energy_nonneg

/-- Any top cell meeting the frontier, even at just a vertex, has its
exact original vertex set. Its convex hull is independent of the mesh. -/
theorem completed_maximum_lower (m : ℕ) (hm : P.start ≤ m) (J : ℕ) :
    Q.a*Q.scale m ≤ (P.complete m hm J).mesh.maxDiameter := by
  let N := (P.complete m hm J).mesh
  obtain ⟨x, hx⟩ := Q.domain_frontier_nonempty m
  obtain ⟨s, hs⟩ := N.exists_top_cell_of_closure (frontier_subset_closure hx)
  have hcontact : s.val ∈ topCellBoundaryContactFaces d (Q.domain m : Set (E d))
      (P.complete m hm J).mesh.complex :=
    ⟨⟨s.property.1, ⟨x, hs, hx⟩⟩, s.property.2⟩
  rw [P.boundaryContact m hm J] at hcontact
  let t : simplicialTopCells (Q.mesh m).complex := ⟨s.val, hcontact.1.1, hcontact.2⟩
  have hlo : Q.a*Q.scale m ≤ Metric.diam (simplicialTopCellHull N.complex s) :=
    ((Q.mesh_bounds m).1 t).1
  exact hlo.trans ((N.maxDiameter_isGreatest (Q.domain_nonempty m)).2 ⟨s, rfl⟩)

theorem exact_maximum (m : ℕ) (hm : P.start ≤ m) (J : ℕ) :
    (P.complete m hm J).mesh.maxDiameter = Real.sqrt (d : ℝ) * Q.scale m := by
  have hmax := (P.minmax m hm J).2.2
  rw [P.b_eq] at hmax
  exact le_antisymm hmax (P.completed_maximum_lower m hm J)

end ExactClearanceSupplyData

namespace EnclosedSeed
variable {n k : ℕ}

/-- The seed and its canonical inputs are explicit arguments. The
construction uses the literal fixed-skip exterior level in both the
minimum and energy calibrations. -/
theorem canonical_exact_clearance_supply
    (S : EnclosedSeed (n+1) k) (hk : 0 < k) (I : S.CanonicalInputs hk)
    (hd : 2 ≤ n+1) (Ω : TopologicalSpace.Opens (E (n+1)))
    (Q : ExactClearanceHierarchy Ω) :
    Nonempty (ExactClearanceSupplyData Q k) := by
  obtain ⟨D⟩ := S.canonical_moving_supply hk I hd Ω Q.moving
  exact ⟨{
    K := D.K
    compact := D.compact
    inAmbient := D.inAmbient
    start := D.start
    a := D.a
    b := D.b
    rho := D.rho
    B := D.B
    c := D.c
    gamma := D.gamma
    reaction := D.reaction
    shape := D.shape
    energy := D.energy
    a_pos := D.a_pos
    a_le_one := D.a_le_one
    b_pos := D.b_pos
    b_eq := D.b_eq
    rho_pos := D.rho_pos
    rho_lt_one := D.rho_lt_one
    B_nonneg := D.B_nonneg
    c_pos := D.c_pos
    gamma_gt_one := D.gamma_gt_one
    reaction_pos := D.reaction_pos
    shape_pos := D.shape_pos
    energy_nonneg := D.energy_nonneg
    complete := D.complete
    minmax := D.minmax
    sourceEnergy := D.sourceEnergy
    boundaryContact := D.boundaryContact
  }⟩

end EnclosedSeed
end RitzPk.Completion
