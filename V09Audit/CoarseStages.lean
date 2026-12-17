import RitzPk.Completion.Public.DomainRefinements

/-! Section 10.1. Coarse boundary cells on the actual unstable family. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open RitzMain.Geometry RitzMain.Geometry.Collar Geometry Set Filter Metric
open scoped Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {Q : ExactClearanceHierarchy Ω} {P : ExactClearanceSupplyData Q k}
  {hd : 2 ≤ d} {ell Λ ν : ℝ}

private theorem contact (m : ℕ) (hm : P.start ≤ m) (j : ℕ)
    (s : simplicialTopCells (P.complete m hm j).mesh.complex)
    (hs : (simplicialTopCellHull _ s ∩ frontier (Q.domain m : Set (E d))).Nonempty) :
    Metric.diam (simplicialTopCellHull _ s) = (P.complete m hm j).mesh.maxDiameter := by
  have hc : s.val ∈ topCellBoundaryContactFaces d (Q.domain m : Set (E d))
      (P.complete m hm j).mesh.complex := ⟨⟨s.property.1,hs⟩,s.property.2⟩
  rw [P.boundaryContact m hm j] at hc
  let t : simplicialTopCells (Q.mesh m).complex := ⟨s.val,hc.1.1,hc.2⟩
  rw [P.exact_maximum]
  exact le_antisymm ((Q.mesh_bounds m).1 t).2 ((Q.mesh_bounds m).1 t).1

private theorem step (A : SelectedExactClearanceFamily P hd ell Λ ν) :
    ∃ r : ℝ, 1 < r ∧ ∀ j, (A.family.stage j).maximum =
        r * (A.family.stage (j+1)).maximum := by
  let m := Q.skip * A.slope
  have hm : 0 < m := Nat.mul_pos Q.skip_pos (by have := A.slope_ge_two; omega)
  refine ⟨(2:ℝ)^m,one_lt_pow₀ (by norm_num) hm.ne',?_⟩
  intro j
  rw [A.actual_maximum,A.actual_maximum]
  have he : Q.level (linearLevel A.n0 A.slope (j+1)) =
      Q.level (linearLevel A.n0 A.slope j) + m := by
    simp [ExactClearanceHierarchy.level,linearLevel,m,Nat.mul_add,Nat.add_assoc]
  unfold SelectedExactClearanceFamily.side ExactClearanceHierarchy.scale dyadic
  rw [he,pow_add]; simp only [one_div,inv_pow]
  field_simp

/-- The exact clearance family and a geometric tail of that very family. -/
theorem coarse_stages (hd : 2 ≤ d) (k : ℕ) (hk : 1 ≤ k)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hthick : UniformInteriorCorkscrews Ω) (ell : ℝ) (hell : 0 < ell) :
    ∃ err : ℝ, 0 < err ∧ StrongTheorem Ω k hd .nonnegative ell
      (fun C Λ ν F => Nonempty (ClearanceClockExtras k hd C ell Λ ν (exactBoundaryConstant d) F) ∧
        ∃ (N : ℕ) (B : CoarseBoundaryInnerMeshes Ω), B.error = err ∧ 1 < B.ratio ∧
          ∀ i, F.stage (N+i) = PhysicalStage.affine (B.domain i)
              ((B.compact i).isBounded.subset subset_closure) (B.mesh i) ∧
            (B.mesh i).maxDiameter = B.ratio * (B.mesh (i+1)).maxDiameter ∧
            ∀ s : simplicialTopCells (B.mesh i).complex,
              (simplicialTopCellHull _ s ∩ frontier (B.domain i : Set (E d))).Nonempty →
              Metric.diam (simplicialTopCellHull _ s) = (B.mesh i).maxDiameter) := by
  obtain ⟨L,t,hL,ht,hg⟩ := (G13_corkscrew_iff_gauge hd hΩ hne).mp hthick
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, d=n+1 := ⟨d-1,by omega⟩
  have hkp : 0 < k := by omega
  obtain ⟨I⟩ := S.canonicalInputs hkp hd
  obtain ⟨Q⟩ := exactClearanceHierarchy_exists (by omega : 0 < n+1) hΩ hne
  obtain ⟨P⟩ := S.canonical_exact_clearance_supply hkp I hd Ω Q
  let E₀ := L * exactBoundaryConstant (n+1)
  have hE := mul_pos hL (exactBoundaryConstant_pos Q.dimension_pos)
  refine ⟨E₀,hE,P.constants,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨A⟩ := P.select hd ell Λ ν hell hΛ hν
  let X : ClearanceClockExtras k hd P.constants ell Λ ν (exactBoundaryConstant (n+1)) A.family :=
    ⟨A.boundedExtras hk,le_rfl,A.side,A.side_pos,A.side_tends,A.actual_maximum,
      A.strictClearance,A.deepCore,A.strictNested,fun j _ => A.boundary_gauge j⟩
  refine ⟨A.family,⟨X⟩,?_⟩
  obtain ⟨r,hr,hs⟩ := step A
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (clearance_rate_from_gauge X id L t ht hg)
  let m (i : ℕ) := linearLevel A.n0 A.slope (N+i)
  let M (i : ℕ) := (P.complete (m i) (A.ready (N+i)) (N+i)).mesh
  have he (i : ℕ) : A.family.stage (N+i) = PhysicalStage.affine
      (Q.domain (m i)) (Q.domain_bounded _) (M i) := A.stage_eq _
  have hm (i : ℕ) : (A.family.stage (N+i)).maximum = (M i).maxDiameter := by
    rw [he]; rfl
  have hp (i : ℕ) : 0 < (M i).maxDiameter := by
    rw [← hm,A.actual_maximum]
    exact mul_pos (Real.sqrt_pos.mpr (by positivity)) (A.side_pos _)
  have hstep (i : ℕ) : (M i).maxDiameter = r * (M (i+1)).maxDiameter := by
    rw [← hm,← hm,← Nat.add_assoc]
    exact hs _
  have ha : Antitone (fun i => (M i).maxDiameter) := by
    apply antitone_nat_of_succ_le
    intro i
    rw [hstep i]
    exact le_mul_of_one_le_left (hp _).le hr.le
  have herror (i : ℕ) : hausdorffDist (frontier (Q.domain (m i) : Set (E (n+1))))
      (frontier (Ω : Set (E (n+1)))) ≤ E₀*(M i).maxDiameter := by
    have h := hN (N+i) (Nat.le_add_right _ _)
    rw [he] at h
    refine h.trans_eq ?_
    change L * ((1+Real.sqrt ((n+1:ℕ):ℝ)) * A.side (N+i)) = _
    rw [← hm,A.actual_maximum]
    have hp : 0 < Real.sqrt ((n+1:ℕ):ℝ) := by positivity
    unfold E₀ exactBoundaryConstant
    field_simp
  let B : CoarseBoundaryInnerMeshes Ω := {
    domain i := Q.domain (m i)
    mesh := M
    compact i := Q.compact _
    inside i := by have h := A.strictInner (N+i); rw [he] at h; exact h
    shape := P.shape
    a := 1
    ratio := r
    error := E₀
    shape_pos := P.shape_pos
    a_pos := one_pos
    ratio_ge_one := hr.le
    error_pos := hE
    shapeBound i := by have h := A.family.shape (N+i); rw [he] at h; exact h
    maximum_pos := hp
    maximum_antitone := ha
    maximum_tends := by
      simp_rw [← hm]
      exact A.family.maximumTendsToZero.comp (show Tendsto (fun i : ℕ => N+i) atTop atTop from
        tendsto_atTop_mono (fun i => Nat.le_add_left i N) tendsto_id)
    scaleRatio i := (hstep i).le
    boundaryCoarse i s h := by rw [one_mul]; exact (contact _ (A.ready (N+i)) _ s h).ge
    boundaryError := herror }
  exact ⟨N,B,rfl,hr,fun i => ⟨he i,hstep i,contact _ (A.ready (N+i)) _⟩⟩

end RitzPk.Completion.Public
