import RitzPk.IntrinsicApproximation
import RitzPk.IntrinsicVertex
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.Completion.IntrinsicApproximation
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Geometry.AffineInterpolation Set Metric MeasureTheory Filter
open Public CompatibleNodal Geometry.ExceptionalClusters
open scoped Classical BigOperators NNReal ENNReal Distributions Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem touches_inside (R : Frame Ω) (i j : Fin R.mesh.n)
    (hi : (R.mesh.T i).cell ⊆ Ω)
    (h : ((R.mesh.T i).cell ∩ (R.mesh.T j).cell).Nonempty) :
    VertexNeighbors R.mesh i j := by
  by_cases he : i = j
  · subst j; exact vertexNeighbors_refl _ _
  obtain ⟨s,t,hs,_⟩ := R.faceToFace i j he
  obtain ⟨x,hx⟩ := h
  have hp : ∃ b, (referenceBasis R.mesh i).coord b ((R.mesh.T i).inverse x) ≠ 0 := by
    by_contra! hn
    have hsum := (referenceBasis R.mesh i).sum_coord_apply_eq_one ((R.mesh.T i).inverse x)
    simp [hn] at hsum
  obtain ⟨b,hb⟩ := hp
  rw [hs] at hx
  have hbs : b ∈ s := by
    by_contra hn
    exact hb (physical_coord_zero _ _ s hx hn)
  have hv : physicalVertex R.mesh i b ∈ R.mesh.physicalFace i s :=
    ⟨_,subset_convexHull ℝ _ (mem_image_of_mem _ hbs),rfl⟩
  rw [← hs] at hv
  obtain ⟨a,ha⟩ := vertex_alignment R i b (hi hv.1) j hv.2
  exact ⟨b,a,ha⟩

theorem influence_small (hd : 0 < d) (B : Sequence Ω)
    (neighbors : LocalNeighborComparability B) (bad : VanishingBadVolume B)
    (K : Set (E d)) (hK : IsCompact K) (hk : K ⊆ Ω) {v : ℝ≥0∞} (hv : 0 < v) :
    ∀ᶠ j in atTop, volume (influenceRegion (B.realization j).mesh K) < v := by
  obtain ⟨Q,hQ,hr⟩ := neighbors K hK hk
  have ht := ENNReal.Tendsto.const_mul (a:=starVolumeFactor d B.shape Q)
    (bad K hK hk) (Or.inr (starVolumeFactor_ne_top _ _ _))
  rw [mul_zero] at ht
  filter_upwards [hr,ht.eventually (Iio_mem_nhds hv)] with j hj hm
  exact (influenceRegion_volume_le hd _ K B.shape_pos hQ (B.shapes j)
    (fun i t h he => (hj i t h he).2)).trans_lt hm

end RitzPk.Completion.IntrinsicApproximation
