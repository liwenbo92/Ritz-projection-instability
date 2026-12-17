import RitzPk.HatV5Replace
import RitzPk.V05Transfer
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Completion.Geometry.Cut
open scoped Classical NNReal ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

variable (hΩ : Bornology.IsBounded (Ω : Set (E d))) (M : BoundaryFittedMesh Ω)
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex

def region (u : H01 Ω) (K : Set (E d)) : ℝ :=
  ∫ x in K, ‖H01_gradient Ω u x‖^2

theorem region_sub (u : H01 Ω) {K L : Set (E d)} (hl : MeasurableSet L) (hs : L ⊆ K) :
    region u (K \ L) = region u K - region u L := by
  exact setIntegral_sdiff hl (Lp.memLp (H01_gradient Ω u)).norm.integrable_sq.integrableOn hs

theorem region_whole (u : H01 Ω) :
    region u Ω = H01_dirichlet Ω u u := by
  rw [H01_dirichlet_eq_setIntegral]
  simp only [region,real_inner_self_eq_norm_sq]

theorem region_change {S U : Set (E d)} (hu : MeasurableSet U) (hi : U ⊆ Ω)
    (hl : ∀ t : T, ¬ Disjoint (t.val : Set (E d)) S → interior (cell t) ⊆ U)
    (v w : F)
    (he : ∀ t : T, Disjoint (t.val : Set (E d)) S →
      H01_gradient Ω w.val =ᵐ[volume.restrict (interior (cell t))] H01_gradient Ω v.val) :
    H01_dirichlet Ω w.val w.val - H01_dirichlet Ω v.val v.val =
      region w.val U - region v.val U := by
  letI : Fintype T := (simplicialTopCells_finite _ M.finite_faces).fintype
  have hp (t : T) : ∀ᵐ x ∂volume, x ∈ cell t →
      x ∉ U → H01_gradient Ω w.val x = H01_gradient Ω v.val x := by
    rw [← ae_restrict_iff' (simplicialTopCellHull_measurableSet _ t),
      convex_restrictVolume_eq_interior (cell t) (convex_convexHull ℝ _)]
    by_cases ht : Disjoint (t.val : Set (E d)) S
    · exact (he t ht).mono fun _ hx _ => hx
    filter_upwards [ae_restrict_mem (μ:=volume) (isOpen_interior (s:=cell t)).measurableSet]
      with x hx hn
    exact (hn (hl t ht hx)).elim
  have hh : region w.val ((Ω : Set (E d)) \ U) = region v.val ((Ω : Set (E d)) \ U) := by
    apply integral_congr_ae
    apply (ae_restrict_iff' (Ω.isOpen.measurableSet.diff hu)).mpr
    filter_upwards [ae_all_iff.mpr hp] with x hx h
    obtain ⟨t,ht⟩ := mem_iUnion.mp
      (simplicialTopCellHull_cover Ω M.complex M.finite_faces M.carrier_eq h.1)
    rw [hx t ht h.2]
  rw [region_sub _ hu hi,region_sub _ hu hi,region_whole,region_whole] at hh
  linarith

end RitzPk.CornerV5
