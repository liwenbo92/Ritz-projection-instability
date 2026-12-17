import RitzPk.OrdersV9Glue
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace RitzPk.FitV9.Orders
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public Presentation
open RitzMain.Geometry.AffineInterpolation FixedChart
open scoped Classical Topology RealInnerProductSpace NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
variable (M : MappedMesh Ω)

variable (P : BoundaryPresentation Ω 1)
local notation "R" => P.realization.mesh

def tag (i : Fin P.count) := labels R (P.cell i) (P.face i)
def family := Finset.univ.image (tag P)
def chart (i : Fin P.count) := (P.realization.mesh.T (P.cell i)).forward ∘ back R (P.cell i)
def value (t : U R) := if h : ∃ i, t ∈ face (tag P i) then chart P h.choose t else 0

theorem agrees (i : Fin P.count) {t : U R} (h : t ∈ face (tag P i)) :
    value P t = chart P i t := by
  have he : ∃ i, t ∈ face (tag P i) := ⟨i,h⟩
  rw [value,dif_pos he]
  exact value_unique P.realization.toRegularRealization.toFixedRealization.faceToFace P.realization.toRegularRealization.toFixedRealization.compatible he.choose_spec h

theorem inverse (i : Fin P.count) {t : U R} (h : t ∈ face (tag P i)) :
    back R (P.cell i) t ∈ (P.realization.mesh.T (P.cell i)).refCell ∧
    lift R (P.cell i) (back R (P.cell i) t) = t := by
  rw [tag,← up_image] at h
  obtain ⟨x,hx,rfl⟩ := h
  rw [recover _ _ _ hx]
  exact ⟨referenceFace_subset _ _ _ hx,rfl⟩

theorem read (i : Fin P.count) {t : U R} (h : t ∈ face (tag P i)) :
    value P t ∈ (P.realization.mesh.T (P.cell i)).cell ∧
      lift R (P.cell i) ((P.realization.mesh.T (P.cell i)).inverse (value P t)) = t := by
  obtain ⟨hm,he⟩ := inverse P i h
  rw [agrees P i h,chart,Function.comp_apply,(P.realization.mesh.T (P.cell i)).leftInverse hm]
  exact ⟨(P.realization.mesh.T _).mapsForward hm,he⟩

theorem mem {t : U R} (h : t ∈ carrier (family P)) : ∃ i, t ∈ face (tag P i) := by
  obtain ⟨s,hs,ht⟩ := mem_iUnion₂.mp h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
  exact ⟨i,ht⟩

theorem inj : InjOn (value P) (carrier (family P)) := by
  intro t ht u hu he
  obtain ⟨i,hi⟩ := mem P ht
  obtain ⟨j,hj⟩ := mem P hu
  obtain ⟨ha,ha'⟩ := read P i hi
  obtain ⟨hb,hb'⟩ := read P j hj
  rw [he] at ha ha'
  exact ha'.symm.trans ((agree R P.realization.toRegularRealization.toFixedRealization.faceToFace P.realization.toRegularRealization.toFixedRealization.compatible _ _ ha hb).trans hb')

theorem onto : value P '' carrier (family P) = frontier (Ω : Set (E d)) := by
  rw [← P.cover]
  have eq (i : Fin P.count) : value P '' face (tag P i) = P.realization.mesh.physicalFace (P.cell i) (P.face i) := by
    rw [Set.image_congr (fun _ h => agrees P i h : EqOn _ _ _),tag,← up_image,image_image]
    apply Set.image_congr
    intro x hx
    change (P.realization.mesh.T _).forward (back R _ (lift R _ x)) = _
    rw [recover _ _ _ hx]
  refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
  · rintro _ ⟨t,ht,rfl⟩
    obtain ⟨i,h⟩ := mem P ht
    exact mem_iUnion.mpr ⟨i,(eq i).subset (mem_image_of_mem _ h)⟩
  rw [← eq]
  exact image_mono (face_subset (Finset.mem_image_of_mem _ (Finset.mem_univ _)))

theorem lower (i : Fin P.count) : ∃ L : ℝ≥0, ∀ x ∈ face (tag P i), ∀ y ∈ face (tag P i),
    dist x y ≤ L * dist (value P x) (value P y) := by
  let c := P.cell i
  obtain ⟨L,hL⟩ := Closed.lip (f := lift R c) (Host.chart_ref_compact (P.realization.mesh.T c))
    (fun x _ => (aff_smooth _).contDiffAt)
  obtain ⟨hp,h⟩ := P.realization.toRegularRealization.toFixedRealization.chartBiLipschitz c
  refine ⟨L * ⟨P.realization.toRegularRealization.toFixedRealization.chartBound c,hp.le⟩,fun x hx y hy => ?_⟩
  obtain ⟨ha,ha'⟩ := inverse P i hx
  obtain ⟨hb,hb'⟩ := inverse P i hy
  have hl := hL.dist_le_mul _ ha _ hb
  change dist (lift R (P.cell i) _) (lift R (P.cell i) _) ≤ _ at hl
  rw [ha',hb'] at hl
  rw [agrees P i hx,agrees P i hy,NNReal.coe_mul,mul_assoc]
  refine hl.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
  exact (div_le_iff₀ hp).mp (h _ ha _ hb).1 |>.trans_eq (mul_comm _ _)

end RitzPk.FitV9.Orders
end
