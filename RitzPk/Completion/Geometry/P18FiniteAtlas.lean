import RitzPk.Completion.Geometry.P18ChartCones
import RitzMain.Realization.AdmissibleRitzBackground

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.P18
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped Classical Topology NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- Only finitely many actual local charts and their cover are stored.
The occupied-side cone consequences are proved below from these charts. -/
structure FiniteAtlas (Ω : TopologicalSpace.Opens (E d)) where
  radius : ℝ
  radius_pos : 0<radius
  slope : ℝ≥0
  centers : Finset (frontier (Ω:Set (E d)))
  centers_nonempty : centers.Nonempty
  chart : ∀z : frontier (Ω:Set (E d)),z∈centers → BoundaryGraph (Ω:Set (E d)) (z:E d)
  chart_radius : ∀z (hz : z∈centers),(chart z hz).radius=radius
  chart_lipschitz : ∀z (hz : z∈centers),LipschitzWith slope (chart z hz).height
  cover : frontier (Ω:Set (E d))⊆⋃z∈centers,ball (z:E d) (radius/8)

/-- This finite atlas is constructed from the original P18 hypotheses.
No finite atlas or uniform chart constant is a new admission premise. -/
theorem finiteAtlas_exists (hd : 0<d)
    (hΩ : Bornology.IsBounded (Ω:Set (E d))) (hne : (Ω:Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω:Set (E d))) :
    Nonempty (FiniteAtlas Ω) := by
  classical
  have hcompact : IsCompact (frontier (Ω:Set (E d))) :=
    hΩ.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hnonempty := bounded_open_frontier_nonempty hd Ω hΩ hne
  obtain ⟨R,M,hR,hcharts⟩ :=
    PieceNormal.exists_uniform_lipschitz_boundaryGraphs hLip hcompact
  choose G hGr hG using fun z : frontier (Ω:Set (E d))=>hcharts z z.property
  let U (z : frontier (Ω:Set (E d))) := ball (z:E d) (R/8)
  have hcover : frontier (Ω:Set (E d))⊆⋃z,U z := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (by positivity)⟩
  obtain ⟨s,hs⟩ := hcompact.elim_finite_subcover U (fun _=>isOpen_ball) hcover
  have hsnonempty : s.Nonempty := by
    obtain ⟨x,hx⟩ := hnonempty
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hs hx)
    exact ⟨z,hz⟩
  exact ⟨{
    radius:=R,radius_pos:=hR,slope:=M,centers:=s,centers_nonempty:=hsnonempty,
    chart:=fun z _=>G z,chart_radius:=fun z _=>hGr z,
    chart_lipschitz:=fun z _=>hG z,cover:=hs }⟩

namespace FiniteAtlas
variable (A : FiniteAtlas Ω)

def neighborhood : Set (E d) := ⋃z∈A.centers,ball (z:E d) (A.radius/4)

theorem neighborhood_open : IsOpen A.neighborhood :=
  isOpen_iUnion (fun _=>isOpen_iUnion (fun _=>isOpen_ball))

theorem boundary_subset_neighborhood : frontier (Ω:Set (E d))⊆A.neighborhood := by
  intro x hx
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (A.cover hx)
  exact mem_iUnion₂.mpr ⟨z,hz,
    (ball_subset_ball (by linarith [A.radius_pos])) hxz⟩

/-- One selected chart has room for a fixed ball around the arbitrary
boundary point. The center choice precedes any later ray time. -/
theorem buffered_cover {x : E d} (hx : x∈frontier (Ω:Set (E d))) :
    ∃z : frontier (Ω:Set (E d)),∃hz : z∈A.centers,
      x∈ball (z:E d) (A.radius/8) ∧
      closedBall x (A.radius/16)⊆ball (z:E d) (A.radius/4) := by
  obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (A.cover hx)
  refine ⟨z,hz,hxz,?_⟩
  intro y hy
  have ht:=dist_triangle y x (z:E d)
  change dist x (z:E d)<A.radius/8 at hxz
  change dist y x≤A.radius/16 at hy
  change dist y (z:E d)<A.radius/4
  linarith [A.radius_pos]

theorem interior_cone (z : frontier (Ω:Set (E d))) (hz : z∈A.centers)
    {x : E d} (hx : x∈frontier (Ω:Set (E d))) (hxball : x∈ball (z:E d) (A.radius/4))
    (t : ℝ) (ht : 0<t) (htsmall : t≤A.radius/4) :
    closedBall (x-t • (A.chart z hz).axis) (coneAperture A.slope*t)⊆(Ω:Set (E d)) :=
  chart_interior_cone (A.chart z hz) (A.chart_lipschitz z hz) hx
    (by simpa only [A.chart_radius] using hxball) t ht
    (by simpa only [A.chart_radius] using htsmall)

theorem exterior_cone (z : frontier (Ω:Set (E d))) (hz : z∈A.centers)
    {x : E d} (hx : x∈frontier (Ω:Set (E d))) (hxball : x∈ball (z:E d) (A.radius/4))
    (t : ℝ) (ht : 0<t) (htsmall : t≤A.radius/4) :
    closedBall (x+t • (A.chart z hz).axis) (coneAperture A.slope*t)⊆
      (closure (Ω:Set (E d)))ᶜ :=
  chart_exterior_cone (A.chart z hz) (A.chart_lipschitz z hz) hx
    (by simpa only [A.chart_radius] using hxball) t ht
    (by simpa only [A.chart_radius] using htsmall)

/-- Every boundary point uses one of the finite chosen unit directions,
with the same positive cone aperture and time bound. The points and
balls are on the literal two sides of the original open set. -/
theorem twoSided_cones {x : E d} (hx : x∈frontier (Ω:Set (E d))) :
    ∃z : frontier (Ω:Set (E d)),∃hz : z∈A.centers,
      ‖(A.chart z hz).axis‖=1 ∧ ∀t : ℝ,0<t → t≤A.radius/4 →
        closedBall (x-t • (A.chart z hz).axis) (coneAperture A.slope*t)⊆(Ω:Set (E d)) ∧
        closedBall (x+t • (A.chart z hz).axis) (coneAperture A.slope*t)⊆
          (closure (Ω:Set (E d)))ᶜ := by
  obtain ⟨z,hz,hxz,hbuffer⟩ := A.buffered_cover hx
  have hxball : x∈ball (z:E d) (A.radius/4) :=
    (ball_subset_ball (by linarith [A.radius_pos])) hxz
  exact ⟨z,hz,(A.chart z hz).axis_unit,fun t ht hsmall=>
    ⟨A.interior_cone z hz hx hxball t ht hsmall,
      A.exterior_cone z hz hx hxball t ht hsmall⟩⟩

end FiniteAtlas

/-- A concrete consequence at the original domain prefix, suitable for
later field/flow constructions without importing a completed P18 mesh. -/
theorem finite_axes_twoSided_cones (hd : 0<d)
    (hΩ : Bornology.IsBounded (Ω:Set (E d))) (hne : (Ω:Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω:Set (E d))) :
    ∃A : FiniteAtlas Ω,0<coneAperture A.slope ∧
      ∀x∈frontier (Ω:Set (E d)),∃z : frontier (Ω:Set (E d)),∃hz : z∈A.centers,
        ‖(A.chart z hz).axis‖=1 ∧ ∀t : ℝ,0<t → t≤A.radius/4 →
          closedBall (x-t • (A.chart z hz).axis) (coneAperture A.slope*t)⊆(Ω:Set (E d)) ∧
          closedBall (x+t • (A.chart z hz).axis) (coneAperture A.slope*t)⊆
            (closure (Ω:Set (E d)))ᶜ := by
  obtain ⟨A⟩ := finiteAtlas_exists hd hΩ hne hLip
  exact ⟨A,coneAperture_pos A.slope,fun _ hx=>A.twoSided_cones hx⟩

end RitzPk.Completion.Geometry.P18
