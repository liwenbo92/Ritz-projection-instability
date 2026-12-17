import RitzPk.Completion.Geometry.ConnectedComponents
import RitzPk.Completion.Geometry.ClearanceBoundaryComparison

/-!
# The actual upper-speed John path estimates

The original path hypothesis gives both connectedness and a quantitative
core inclusion for the component containing the John center.  The initial
clearance is retained: c*delta(x) <= (1+c)*delta(path(t)).  The increasing
bound c*t alone would not suffice near t=0.

Actual corkscrew balls, and hence the existing linear thickness-gauge
criterion, are also derived.  No boundary chart, regular-open identity,
arclength equality or implicit upper bound on the supplied c is assumed.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzPk.Completion.Public Set Metric Filter
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure JohnPathData (Ω : TopologicalSpace.Opens (E d)) where
  center : E d
  centerInside : center ∈ (Ω : Set (E d))
  constant : ℝ
  positive : 0 < constant
  curves : ∀ x ∈ (Ω : Set (E d)), ∃ length : ℝ, 0 ≤ length ∧
    ∃ path : ℝ → E d, path 0=x ∧ path length=center ∧
      LipschitzOnWith 1 path (Icc 0 length) ∧
      ∀ t ∈ Icc 0 length, path t ∈ (Ω : Set (E d)) ∧
        constant*t ≤ infDist (path t) (Ω : Set (E d))ᶜ

namespace JohnPathData
variable (D : JohnPathData Ω)

include D in
theorem connected : IsConnected (Ω : Set (E d)) := by
  refine ⟨⟨D.center,D.centerInside⟩,isPreconnected_of_forall D.center ?_⟩
  intro x hx
  obtain ⟨L,hL,path,h0,hend,hLip,hpath⟩ := D.curves x hx
  refine ⟨path '' Icc 0 L,?_,?_,?_,isPreconnected_Icc.image path hLip.continuousOn⟩
  · rintro y ⟨t,ht,rfl⟩
    exact (hpath t ht).1
  · exact ⟨L,⟨hL,le_rfl⟩,hend⟩
  · exact ⟨0,⟨le_rfl,hL⟩,h0⟩

/-- This is the multiplication form of the sharp initial-clearance
estimate.  It uses the full Lipschitz path, including the initial point. -/
theorem path_clearance
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    {x : E d} (hx : x ∈ (Ω : Set (E d)))
    {L : ℝ} (hL : 0 ≤ L) {path : ℝ → E d} (h0 : path 0=x)
    (hLip : LipschitzOnWith 1 path (Icc 0 L))
    (hpath : ∀ t ∈ Icc 0 L, path t ∈ (Ω : Set (E d)) ∧
      D.constant*t ≤ infDist (path t) (Ω : Set (E d))ᶜ)
    {t : ℝ} (ht : t ∈ Icc 0 L) :
    D.constant*infDist x (frontier (Ω : Set (E d))) ≤
      (1+D.constant)*infDist (path t) (frontier (Ω : Set (E d))) := by
  have hdist : dist (path t) x ≤ t := by
    have h := hLip.dist_le_mul t ht 0 ⟨le_rfl,hL⟩
    simpa only [h0,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg ht.1] using h
  have hδ := (lipschitz_infDist_pt (frontier (Ω : Set (E d)))).dist_le_mul x (path t)
  simp only [NNReal.coe_one,one_mul,Real.dist_eq] at hδ
  have hfirst : infDist x (frontier (Ω : Set (E d))) -
      infDist (path t) (frontier (Ω : Set (E d))) ≤ t :=
    (le_abs_self _).trans (hδ.trans (by simpa only [dist_comm] using hdist))
  have hsecond := (hpath t ht).2
  rw [← interior_frontier_infDist_eq_compl hfront (hpath t ht).1] at hsecond
  have hmul := mul_le_mul_of_nonneg_left hfirst D.positive.le
  nlinarith

def coreFactor : ℝ := (1+D.constant)/D.constant

theorem coreFactor_pos : 0 < D.coreFactor :=
  div_pos (by linarith [D.positive]) D.positive

/-- A complete strict core, with the required John factor, belongs to
the actual component containing the fixed center. -/
theorem deepCore_subset_component
    (hfront : (frontier (Ω : Set (E d))).Nonempty)
    (U : TopologicalSpace.Opens (E d)) (T : ℝ)
    (hdeep : deepInterior (Ω : Set (E d)) T ⊆ (U : Set (E d))) :
    deepInterior (Ω : Set (E d)) (D.coreFactor*T) ⊆
      (openComponent U D.center : Set (E d)) := by
  intro x hx
  obtain ⟨L,hL,path,h0,hend,hLip,hpath⟩ := D.curves x hx.1
  have hcurve : path '' Icc 0 L ⊆ (U : Set (E d)) := by
    rintro y ⟨t,ht,rfl⟩
    apply hdeep
    refine ⟨(hpath t ht).1,?_⟩
    have hδ := D.path_clearance hfront hx.1 hL h0 hLip hpath ht
    have hm := mul_lt_mul_of_pos_left hx.2 D.positive
    have heq : D.constant*(D.coreFactor*T)=(1+D.constant)*T := by
      dsimp only [coreFactor]
      field_simp [D.positive.ne'] <;> ring
    rw [heq] at hm
    nlinarith [D.positive]
  have hconn := isPreconnected_Icc.image path hLip.continuousOn
  exact hconn.subset_connectedComponentIn
    ⟨L,⟨hL,le_rfl⟩,hend⟩ hcurve ⟨0,⟨le_rfl,hL⟩,h0⟩

include D in
/-- Concrete boundary balls.  The supplied constant may exceed one;
min(c,1) is used only to choose a smaller valid ball radius. -/
theorem interior_corkscrews
    (hfront : (frontier (Ω : Set (E d))).Nonempty) :
    UniformInteriorCorkscrews Ω := by
  let c : ℝ := min D.constant 1
  have hc : 0 < c := lt_min D.positive (by norm_num)
  have hcD : c ≤ D.constant := min_le_left _ _
  have hc1 : c ≤ 1 := min_le_right _ _
  let δ : ℝ := infDist D.center (frontier (Ω : Set (E d)))
  have hδ : 0 < δ := interior_clearance_pos hfront D.centerInside
  refine ⟨c/8,δ/4,by positivity,by positivity,?_⟩
  intro y hy r hr hsmall
  obtain ⟨x,hx,hxy⟩ := Metric.mem_closure_iff.mp (frontier_subset_closure hy)
    (r/8) (by positivity)
  obtain ⟨L,hL,path,h0,hend,hLip,hpath⟩ := D.curves x hx
  have hendpoint : dist D.center x ≤ L := by
    have h := hLip.dist_le_mul L ⟨hL,le_rfl⟩ 0 ⟨le_rfl,hL⟩
    simpa only [hend,h0,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,abs_of_nonneg hL] using h
  have hcenter : δ ≤ dist D.center y := infDist_le_dist_of_mem hy
  have htriangle := dist_triangle D.center x y
  have hxy' : dist x y < r/8 := by simpa only [dist_comm] using hxy
  have htime : r/4 ≤ L := by nlinarith
  have ht : r/4 ∈ Icc 0 L := ⟨by positivity,htime⟩
  let z := path (r/4)
  have hz := (hpath (r/4) ht).1
  have hclear : c*(r/4) ≤ infDist z (frontier (Ω : Set (E d))) := by
    rw [interior_frontier_infDist_eq_compl hfront hz]
    exact (mul_le_mul_of_nonneg_right hcD (by positivity)).trans (hpath (r/4) ht).2
  have hzx : dist z x ≤ r/4 := by
    have h := hLip.dist_le_mul (r/4) ht 0 ⟨le_rfl,hL⟩
    simpa only [h0,NNReal.coe_one,one_mul,Real.dist_eq,sub_zero,
      abs_of_nonneg (show 0 ≤ r/4 by positivity)] using h
  have hball : ball z ((c/8)*r) ⊆ (Ω : Set (E d)) :=
    ball_subset_of_clearance hfront hz (by nlinarith [mul_pos hc hr])
  refine ⟨z,?_⟩
  intro w hw
  refine ⟨hball hw,?_⟩
  have hwz : dist w z < (c/8)*r := hw
  have hzy := dist_triangle z x y
  have hwy := dist_triangle w z y
  have hcr := mul_le_mul_of_nonneg_right hc1 hr.le
  change dist w y < r
  nlinarith

include D in
theorem linear_thickness_gauge (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) : LinearThicknessGauge Ω := by
  have hfront := bounded_open_frontier_nonempty (by omega : 0<d) Ω hΩ
    ⟨D.center,D.centerInside⟩
  exact (G13_corkscrew_iff_gauge hd hΩ ⟨D.center,D.centerInside⟩).mp
    (D.interior_corkscrews hfront)

end JohnPathData
end RitzPk.Completion.Geometry
