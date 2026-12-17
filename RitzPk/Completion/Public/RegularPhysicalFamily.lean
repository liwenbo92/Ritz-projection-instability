import RitzPk.Completion.Public.RegularPhysicalGrid
import RitzPk.Completion.Core.AllDegree

/-!
# Select one transported hierarchy after fixing the affine reservoir

The initial index ensures smallness right from stage zero.  The analytic
schedule still pays every earlier source depth.  Neither the reservoir nor
the output constants are chosen using the requested grading pair.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzPk.Completion.Geometry Set Metric MeasureTheory Filter
open PolynomialHistory PolynomialHistory.ClosedFaces
open scoped Classical NNReal Topology

variable {d m k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def readStep {M N : MappedMesh Ω} (hf : M.FaceToFace) (D : Between k M N) :
    ChartRestrictions M N id :=
  let T := TransportedMeshRefinement.ofMapped (N := N) hf D
  ⟨T.parent,T.reference,T.referenceInto,T.forwardIdentity⟩

theorem size_fraction {l u h t r : ℝ} (hu : 0 < u) (hl : 0 < l)
    (hmax : h ≤ u*r) (hmin : l*r ≤ t) : l/u*h ≤ t := by
  calc
    _ ≤ l/u*(u*r) := mul_le_mul_of_nonneg_left hmax (div_pos hl hu).le
    _ = l*r := by field_simp [hu.ne']
    _ ≤ _ := hmin

theorem rate_start (P : ClosedFaces Ω m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (κ up : ℝ) :
    ∃ first : ℕ, 1 ≤ first ∧ ∀ p : ℕ, first ≤ p → ∀ t : ℝ, 0 < t →
      t ≤ up*dyadic p → P.rate κ t ≤ 1/2 := by
  obtain ⟨δ,hδ,hsmall⟩ := Metric.tendsto_nhds_nhds.mp (P.rate_limit reg κ)
    (1/2) (by norm_num)
  have ht : Tendsto (fun p => up*dyadic p) atTop (𝓝 0) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul up
  obtain ⟨a,ha⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hδ))
  refine ⟨max a 1,le_max_right _ _,?_⟩
  intro p hp t ht' hh
  have he : dist t 0 < δ := by
    rw [Real.dist_eq,sub_zero,abs_of_pos ht']
    exact hh.trans_lt (ha p ((le_max_left _ _).trans hp))
  have he' := hsmall he
  rw [Real.dist_eq,sub_zero] at he'
  exact (le_abs_self _).trans he'.le

section ActiveFamily
variable {n s g : ℕ} {D : TopologicalSpace.Opens (E (n+1))}
  {P : ClosedFaces D m} {H : PersistentHistoryConstants (n+1) k}
  {A : Calibration H D} {W : Levels 1 (fun t => t^1) s g} {κ : ℝ}
  {ell Λ ν : ℝ}

set_option maxHeartbeats 3000000 in
theorem assembleAt {t : ℝ} (ht : 0 < t) (hd : 2 ≤ n+1) (hm : 1 ≤ m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (K : AffineRealizationReservoir P.realization) (hs : A.support ⊆ K.reservoir)
    (hκ : 0 < κ) (he : W.r = W.m)
    (X : SeedGrid.ReferenceRun P.realization A W.m W.r)
    (sz : Active.Sizes (P := P) (W := W) X κ)
    (Z : ∀ j, ProjectionAt P (X.raw j) (P.rate t (X.raw j).mesh.maxDiameter))
    (ready : Ready H (Calibration.base H) s g)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν)
    (paid : W.Paid (charge H Λ ν) ν H.rho) :
    ∃ F : StrongFamily D k hd .nonnegative A.structural ell Λ ν,
      ∃ Y : Stages P.realization m F (ProjectionAt.multiplier P t)
        (H.boundaryLower/H.coarseUpper), (∀ j, Y.mesh j = (Z j).output hd hm) ∧ Y.Preserves K ∧
        (P.GlobalSmooth → ∀ j i, Nonempty (SmoothCellGeometry ((Y.mesh j).T i))) := by
  let J := Active.runAt (t := t) (W := W) (P := P) hd hm hκ X sz Z
  let F := (J.history hd).family ready hd hell hΛ hν paid
  let Y := fun j => (Z j).image hd
  have hc (j : ℕ) := ProjectionAt.compare_rate reg ht (Z j) hd
  let Q : Stages P.realization m F (ProjectionAt.multiplier P t)
      (H.boundaryLower/H.coarseUpper) := {
    mesh := fun j => (Z j).output hd hm
    stage := fun _ => rfl
    compatible := fun j => ⟨(Y j).rawRealization.faceToFace,(Y j).rawRealization.compatible,
      (Y j).rawRealization.boundaryFitted⟩
    regular := fun j => (Z j).forward hd hm
    inverse := fun j => (Z j).backward hd hm
    small := by
      intro j
      have hle : s ≤ W.m j := W.ready.trans (W.m_mono (Nat.zero_le _))
      exact (J.maximum j).2.trans
        ((mul_le_mul_of_nonneg_left (dyadic_le_of_le hle) H.coarseUpper_pos.le).trans ready.small)
    chartBound := fun j => (Y j).rawRealization.chartBound
    chartBiLipschitz := fun j => (Y j).rawRealization.chartBiLipschitz
    vertex := by
      intro j i hi
      obtain ⟨a,ha,_⟩ := (Z j).incidence hd i hi
      exact ⟨a,ha⟩
    size := by
      intro j _ i hi
      obtain ⟨a,ha,_⟩ := (Z j).incidence hd i hi
      have hf := (J.boundary j i ⟨_,CompatibleNodal.physicalVertex_mem (Y j).raw i a,ha⟩).1
      rw [congrFun he j] at hf
      exact size_fraction H.coarseUpper_pos H.boundaryLower_pos (J.maximum j).2 hf
    changeMap := fun j => (Z j).motion
    start := (Z 0).firstCover hd hm
    step := fun j => (Z j).nextCover hd hm (Z (j+1))
      (readStep (M := (X.raw j).mesh) (N := (X.raw (j+1)).mesh)
        (X.raw j).faceToFace (X.transitions.step j))
    positive := ProjectionAt.multiplier_pos P ht
    value := fun j => (hc j).1
    lip := fun j => (hc j).2 }
  exact ⟨F,Q,fun _ => rfl,⟨hs,fun j _ hx => (Z j).fixed_core K hx⟩,
    fun h j i => ⟨(Z j).smooth hd hm h i⟩⟩

set_option maxHeartbeats 3000000 in
theorem assemble (hd : 2 ≤ n+1) (hm : 1 ≤ m)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (K : AffineRealizationReservoir P.realization) (hs : A.support ⊆ K.reservoir)
    (hκ : 0 < κ) (he : W.r = W.m)
    (X : SeedGrid.ReferenceRun P.realization A W.m W.r)
    (sz : Active.Sizes (P := P) (W := W) X κ)
    (Z : ∀ j, ProjectionAt P (X.raw j) (P.rate κ (X.raw j).mesh.maxDiameter))
    (ready : Ready H (Calibration.base H) s g)
    (hell : 0 < ell) (hΛ : 0 < Λ) (hν : 1 < ν)
    (paid : W.Paid (charge H Λ ν) ν H.rho) :
    ∃ F : StrongFamily D k hd .nonnegative A.structural ell Λ ν,
      ∃ Y : Stages P.realization m F (ProjectionAt.multiplier P κ)
        (H.boundaryLower/H.coarseUpper), (∀ j, Y.mesh j = (Z j).output hd hm) ∧ Y.Preserves K ∧
        (P.GlobalSmooth → ∀ j i, Nonempty (SmoothCellGeometry ((Y.mesh j).T i))) :=
  assembleAt (P := P) (W := W) hκ hd hm reg K hs hκ he X sz Z ready hell hΛ hν paid

set_option maxHeartbeats 2400000 in
theorem scheduled_small (hd : 2 ≤ n+1)
    (P : ClosedFaces D m) (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (K : AffineRealizationReservoir P.realization) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (H : PersistentHistoryConstants (n+1) k) (A : Calibration H D) (κ : ℝ) (s g : ℕ),
      A.support ⊆ K.reservoir ∧ 0 < κ ∧ Ready H (Calibration.base H) s g ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ W : Levels 1 (fun t => t^1) s g, W.Paid (charge H Λ ν) ν H.rho ∧ W.r = W.m ∧
      ∃ X : SeedGrid.ReferenceRun P.realization A W.m W.r,
        Active.Sizes (P := P) (W := W) X κ ∧
        ∀ j, P.rate κ (X.raw j).mesh.maxDiameter ≤ 1/2 := by
  obtain ⟨seed⟩ := enclosedSeedExists (n+1) k hd hk
  obtain ⟨H,A,κ,lo,up,hs,hκ,_,_,grid⟩ := Active.calibrated P K hd hk seed
  obtain ⟨f,hf,hsmall⟩ := rate_start P reg κ up
  obtain ⟨s,g,hfs,hready⟩ := ready_exists H (Calibration.base_nonneg H) f
  have hs0 := hf.trans hfs
  refine ⟨H,A,κ,s,g,hs,hκ,hready,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨W,paid,_,_,_,_,he⟩ := single_levels (charge_pos (ν := ν) H hΛ)
    H.rho_pos H.rho_lt_one.le hν 1 s g
  obtain ⟨X,sz,hmx⟩ := grid W he (H.minimumClockGap_pos.trans_le hready.separated) hs0
  refine ⟨W,paid,he,X,sz,?_⟩
  intro j
  have hj := (FixedChart.diameters_pos (by omega : 0 < n+1) (X.raw j).mesh).2
  have hf' : f ≤ W.m j := (hfs.trans W.ready).trans (W.m_mono (Nat.zero_le _))
  exact hsmall (W.m j) hf' _ hj (hmx j).2

set_option maxHeartbeats 2400000 in
theorem scheduled (hd : 2 ≤ n+1)
    (P : ClosedFaces D m) (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (K : AffineRealizationReservoir P.realization) (k : ℕ) (hk : 1 ≤ k) :
    ∃ (H : PersistentHistoryConstants (n+1) k) (A : Calibration H D) (κ : ℝ) (s g : ℕ),
      A.support ⊆ K.reservoir ∧ 0 < κ ∧ Ready H (Calibration.base H) s g ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ W : Levels 1 (fun t => t^1) s g, W.Paid (charge H Λ ν) ν H.rho ∧ W.r = W.m ∧
      ∃ X : SeedGrid.ReferenceRun P.realization A W.m W.r,
        Active.Sizes (P := P) (W := W) X κ ∧
        ∀ j, Nonempty (ProjectionAt P (X.raw j) (P.rate κ (X.raw j).mesh.maxDiameter)) := by
  obtain ⟨H,A,κ,s,g,hs,hκ,hready,h⟩ := scheduled_small hd P reg K k hk
  refine ⟨H,A,κ,s,g,hs,hκ,hready,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨W,paid,he,X,sz,hsmall⟩ := h Λ ν hΛ hν
  refine ⟨W,paid,he,X,sz,?_⟩
  intro j
  have hj := (FixedChart.diameters_pos (by omega : 0 < n+1) (X.raw j).mesh).2
  exact P.project_at (X.raw j) reg hκ (sz.shape j) hj le_rfl (hsmall j)

end ActiveFamily

set_option maxHeartbeats 3200000 in
theorem physical_stages (hd : 2 ≤ d) (hm : 1 ≤ m)
    (P : ClosedFaces Ω m) (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    (K : AffineRealizationReservoir P.realization) (k : ℕ) (hk : 1 ≤ k) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ C : StructuralConstants d Ω,
      ∀ ell : ℝ, 0 < ell → ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
        ∃ Y : Stages P.realization m F a b, Y.Preserves K ∧
        (P.GlobalSmooth → ∀ j i, Nonempty (SmoothCellGeometry ((Y.mesh j).T i))) := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨H,A,κ,s,g,hs,hκ,hready,h⟩ := scheduled hd P reg K k hk
    refine ⟨ProjectionAt.multiplier P κ,H.boundaryLower/H.coarseUpper,
      ProjectionAt.multiplier_pos P hκ,div_pos H.boundaryLower_pos H.coarseUpper_pos,A.structural,?_⟩
    intro ell hell Λ ν hΛ hν
    obtain ⟨W,paid,he,X,sz,hz⟩ := h Λ ν hΛ hν
    obtain ⟨F,Y,_,hY⟩ := assemble (P := P) (W := W) hd hm reg K hs hκ he X sz
      (fun j => Classical.choice (hz j)) hready hell hΛ hν paid
    exact ⟨F,Y,hY⟩

end RitzPk.Completion.Public.RegularPhysical
