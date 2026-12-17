import RitzPk.Completion.Geometry.FixedChartBounds

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.NormalizedReference
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open FixedChart

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem image_diameter_bounds_of_two_constants (T : MappedCell d)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hmetric : ∀ x ∈ T.refCell, ∀ y ∈ T.refCell,
      a * dist x y ≤ dist (T.forward x) (T.forward y) ∧
      dist (T.forward x) (T.forward y) ≤ b * dist x y)
    {S : Set (E d)} (hS : S ⊆ T.refCell) (hc : IsCompact S) :
    a * diam S ≤ diam (T.forward '' S) ∧
      diam (T.forward '' S) ≤ b * diam S := by
  have hImage := hc.image_of_continuousOn (T.forwardCont.mono hS)
  have hback : diam S ≤ diam (T.forward '' S) / a := by
    apply Metric.diam_le_of_forall_dist_le (div_nonneg diam_nonneg ha.le)
    intro x hx y hy
    have h := (hmetric x (hS hx) y (hS hy)).1.trans
      (Metric.dist_le_diam_of_mem hImage.isBounded
        (mem_image_of_mem T.forward hx) (mem_image_of_mem T.forward hy))
    exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using h)
  refine ⟨by simpa only [mul_comm] using (le_div_iff₀ ha).mp hback,?_⟩
  apply Metric.diam_le_of_forall_dist_le (mul_nonneg hb.le diam_nonneg)
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact (hmetric x (hS hx) y (hS hy)).2.trans
    (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hc.isBounded hx hy) hb.le)

/-- A reference ball is transported using only the actual lower metric
constant. The ambient ball cannot cross the image frontier. -/
theorem image_closedBall_subset_of_lower
    (R : FixedRealization D) (i : Fin R.mesh.n) {a : ℝ} (ha : 0 < a)
    (hlower : ∀ x ∈ (R.mesh.T i).refCell, ∀ y ∈ (R.mesh.T i).refCell,
      a * dist x y ≤ dist ((R.mesh.T i).forward x) ((R.mesh.T i).forward y))
    {S : Set (E d)} (hS : S ⊆ (R.mesh.T i).refCell) (hc : IsCompact S)
    {c : E d} {r : ℝ} (hr : 0 < r) (hball : closedBall c r ⊆ S) :
    closedBall ((R.mesh.T i).forward c) (a*r/2) ⊆ (R.mesh.T i).forward '' S := by
  let T := R.mesh.T i
  let P := T.forward '' S
  have hcS : c ∈ S := hball (mem_closedBall_self hr.le)
  have hcInt : c ∈ interior S :=
    interior_maximal (ball_subset_closedBall.trans hball) isOpen_ball (mem_ball_self hr)
  have hcenter : T.forward c ∈ interior P :=
    image_interior_subset R.mesh R.faceToFace R.boundaryFitted i hS
      (mem_image_of_mem T.forward hcInt)
  have hPc : IsCompact P := hc.image_of_continuousOn (T.forwardCont.mono hS)
  have hfront : ∀ y ∈ frontier P, a*r ≤ dist y (T.forward c) := by
    intro y hy
    obtain ⟨x,hx,hxy⟩ := image_frontier_subset R.mesh R.faceToFace R.boundaryFitted i hS hc hy
    have hxS : x ∈ S := by
      have h := frontier_subset_closure hx
      rwa [hc.isClosed.closure_eq] at h
    have hxr : r ≤ dist x c := by
      apply le_of_not_gt
      intro hlt
      exact hx.2 (interior_maximal (ball_subset_closedBall.trans hball) isOpen_ball hlt)
    have h := (mul_le_mul_of_nonneg_left hxr ha.le).trans
      (hlower x (hS hxS) c (hS hcS))
    simpa only [hxy] using h
  have hcover : ball (T.forward c) (a*r) ⊆ interior P ∪ Pᶜ := by
    intro y hy
    by_cases hyP : y ∈ P
    · left
      by_contra hyInt
      have hyFront : y ∈ frontier P := by
        rw [frontier,hPc.isClosed.closure_eq]
        exact ⟨hyP,hyInt⟩
      exact (not_lt_of_ge (hfront y hyFront)) hy
    · exact Or.inr hyP
  have hmiss : Disjoint (interior P) Pᶜ :=
    Set.disjoint_left.mpr (fun _ hy hyc => hyc (interior_subset hy))
  have hsmall : ball (T.forward c) (a*r) ⊆ interior P :=
    IsPreconnected.subset_left_of_subset_union isOpen_interior hPc.isClosed.isOpen_compl
      hmiss hcover ⟨T.forward c,mem_ball_self (mul_pos ha hr),hcenter⟩
      (convex_ball _ _).isPreconnected
  intro y hy
  exact interior_subset (hsmall (hy.trans_lt (half_lt_self (mul_pos ha hr))))

theorem image_inradius_lower_of_lower (hd : 0 < d)
    (R : FixedRealization D) (i : Fin R.mesh.n) {a : ℝ} (ha : 0 < a)
    (hlower : ∀ x ∈ (R.mesh.T i).refCell, ∀ y ∈ (R.mesh.T i).refCell,
      a * dist x y ≤ dist ((R.mesh.T i).forward x) ((R.mesh.T i).forward y))
    {S : Set (E d)} (hS : S ⊆ (R.mesh.T i).refCell) (hc : IsCompact S)
    (hne : S.Nonempty) :
    (a/2) * physicalInradius S ≤ physicalInradius ((R.mesh.T i).forward '' S) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  have hhalf : 0 < a/2 := half_pos ha
  have hImage := hc.image_of_continuousOn ((R.mesh.T i).forwardCont.mono hS)
  have hImageRadius := physicalInradius_nonneg (hne.image _) hImage.isBounded
  have hb : physicalInradius S ≤
      physicalInradius ((R.mesh.T i).forward '' S) / (a/2) := by
    apply csSup_le (inscribedRadii_nonempty hne)
    intro r hr
    obtain ⟨hr0,c,hball⟩ := hr
    by_cases hrpos : 0 < r
    · have hballImage := image_closedBall_subset_of_lower R i ha hlower hS hc hrpos hball
      have h := le_physicalInradius_of_closedBall hImage.isBounded
        (by positivity : 0 ≤ a*r/2) hballImage
      exact (le_div_iff₀ hhalf).mpr (by rw [show r*(a/2) = a*r/2 by ring]; exact h)
    · have hrzero : r = 0 := le_antisymm (le_of_not_gt hrpos) hr0
      rw [hrzero]
      exact div_nonneg hImageRadius hhalf.le
  simpa only [mul_comm] using (le_div_iff₀ hhalf).mp hb

/-- Physical shape depends only on the distortion ratio b/a. The
physical scale of a normalized parent cancels from that ratio. -/
theorem image_shape_bound_of_two_constants (hd : 0 < d)
    (R : FixedRealization D) (i : Fin R.mesh.n) {a b κ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hκ : 0 < κ)
    (hmetric : ∀ x ∈ (R.mesh.T i).refCell, ∀ y ∈ (R.mesh.T i).refCell,
      a * dist x y ≤ dist ((R.mesh.T i).forward x) ((R.mesh.T i).forward y) ∧
      dist ((R.mesh.T i).forward x) ((R.mesh.T i).forward y) ≤ b * dist x y)
    {S : Set (E d)} (hS : S ⊆ (R.mesh.T i).refCell) (hc : IsCompact S)
    (hne : S.Nonempty) (hin : 0 < physicalInradius S)
    (hshape : diam S / physicalInradius S ≤ κ) :
    0 < physicalInradius ((R.mesh.T i).forward '' S) ∧
      diam ((R.mesh.T i).forward '' S) /
        physicalInradius ((R.mesh.T i).forward '' S) ≤ (2*b/a)*κ := by
  have hr := image_inradius_lower_of_lower hd R i ha
    (fun x hx y hy => (hmetric x hx y hy).1) hS hc hne
  have hsmall : 0 < (a/2)*physicalInradius S := mul_pos (half_pos ha) hin
  have hpos := hsmall.trans_le hr
  have hdia := (image_diameter_bounds_of_two_constants (R.mesh.T i) ha hb hmetric hS hc).2
  refine ⟨hpos,?_⟩
  calc
    _ ≤ (b*diam S)/physicalInradius ((R.mesh.T i).forward '' S) :=
      div_le_div_of_nonneg_right hdia hpos.le
    _ ≤ (b*diam S)/((a/2)*physicalInradius S) :=
      div_le_div_of_nonneg_left (mul_nonneg hb.le diam_nonneg) hsmall hr
    _ = (2*b/a)*(diam S/physicalInradius S) := by field_simp [ha.ne',hin.ne']
    _ ≤ (2*b/a)*κ := mul_le_mul_of_nonneg_left hshape (by positivity)

end RitzPk.Completion.Geometry.NormalizedReference
