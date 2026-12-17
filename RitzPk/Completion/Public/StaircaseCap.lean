import RitzPk.Completion.Public.StaircaseTile
import RitzPk.Completion.Geometry.ExtremalTileFace

/-!
# Horizontal sections of one physical staircase tile

The affine time coordinate is recovered before applying the nonlinear
flow. Injectivity holds on the entire normalized cylinder, so a point
of the tile cannot belong to a second time slice over any other base.
Both extremal sections are whole physical faces, including empty faces.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
open RitzMain.Analysis.Sobolev Set
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.Prism
open scoped NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
  {m : ℕ} {u : E d → ℝ} {L : ℝ≥0}
  {F : SurfaceFacet (P := P) Q m} {p : F.Idx} {j : Fin (2^m)}
  {b : AffineBasis (Fin (d+1)) ℝ (E d)} {X : Tile d}

def tileTime (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) : E d →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ _ (dyadicTime m j.val) +
    heightScale m • ((LinearMap.snd ℝ (E d) ℝ).toAffineMap.comp (F.param p b))

theorem tileTime_eq (F : SurfaceFacet (P := P) Q m) (j : Fin (2^m)) (p : F.Idx)
    (b : AffineBasis (Fin (d+1)) ℝ (E d)) (x : E d) :
    F.tileTime j p b x = (F.place j (F.param p b x)).2 := by
  change dyadicTime m j.val + heightScale m * (F.param p b x).2 =
    dyadicTime m j.val + (F.param p b x).2 * heightScale m
  rw [mul_comm]

theorem Models.in_cylinder (h : F.Models u j p b X)
    {x : E d} (hx : x ∈ X.T.refCell) :
    F.place j (F.param p b x) ∈ P.normalizedCylinder := by
  rw [h.ref_eq] at hx
  exact P.normalized_layer_subset m j (F.layer j (F.param_mem p b hx))

theorem Models.time_range (h : F.Models u j p b X)
    {x : E d} (hx : x ∈ X.T.refCell) :
    F.tileTime j p b x ∈ Icc (0 : ℝ) 1 := by
  rw [tileTime_eq]
  exact (h.in_cylinder hx).2

theorem Models.horizontal (h : F.Models u j p b X) (H : P.ShortHeight u L)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    X.T.forward '' {x | x ∈ X.T.refCell ∧ F.tileTime j p b x = t} =
      X.T.cell ∩ ((fun z => P.normalizedFlow u (z,t)) '' frontier (P.proxy : Set (E d))) := by
  have he (x : E d) (hx : x ∈ X.T.refCell) :
      X.T.forward x = P.normalizedFlow u (F.place j (F.param p b x)) := by
    rw [h.ref_eq] at hx
    exact h.eq hx
  apply Subset.antisymm
  · rintro _ ⟨x,⟨hx,hxt⟩,rfl⟩
    rw [tileTime_eq] at hxt
    let z := F.place j (F.param p b x)
    have hz : (z.1,t) = z := Prod.ext rfl hxt.symm
    refine ⟨X.T.mapsForward hx,z.1,(h.in_cylinder hx).1,?_⟩
    exact (congrArg (P.normalizedFlow u) hz).trans (he x hx).symm
  · rintro y ⟨hy,q,hq,hqy⟩
    let x := X.T.inverse y
    have hx : x ∈ X.T.refCell := X.T.mapsInverse hy
    have hqt : (q,t) ∈ P.normalizedCylinder := ⟨hq,ht⟩
    have hp : F.place j (F.param p b x) = (q,t) :=
      H.normalized_injective (h.in_cylinder hx) hqt
        ((he x hx).symm.trans ((X.T.rightInverse hy).trans hqy.symm))
    exact ⟨x,⟨hx,(F.tileTime_eq j p b x).trans (congrArg Prod.snd hp)⟩,
      X.T.rightInverse hy⟩

/-- The positive outer graph meets every tile in a named vertex face. -/
theorem Models.cap_face (h : F.Models u j p b X) (H : P.ShortHeight u L) :
    ∃ s, X.face s = X.T.cell ∩ (P.cap u '' frontier (P.proxy : Set (E d))) := by
  obtain ⟨s,hs⟩ := X.face_of_max (F.tileTime j p b) 1 (fun _ hx => (h.time_range hx).2)
  have htop : (fun z => P.normalizedFlow u (z,1)) = P.cap u := funext (P.normalized_one u)
  refine ⟨s,?_⟩
  rw [hs,h.horizontal H 1 ⟨zero_le_one,le_rfl⟩,htop]

/-- The same statement at the old proxy, before identifying the old
cell and its affine reference transition. -/
theorem Models.bottom_face (h : F.Models u j p b X) (H : P.ShortHeight u L) :
    ∃ s, X.face s = X.T.cell ∩ closure (P.proxy : Set (E d)) := by
  obtain ⟨s,hs⟩ := X.face_of_min (F.tileTime j p b) 0 (fun _ hx => (h.time_range hx).1)
  have hzero : (fun z => P.normalizedFlow u (z,0)) '' frontier (P.proxy : Set (E d)) =
      frontier (P.proxy : Set (E d)) := by
    apply Subset.antisymm
    · rintro _ ⟨q,hq,rfl⟩
      change P.normalizedFlow u (q,0) ∈ frontier (P.proxy : Set (E d))
      rwa [P.normalized_zero u q hq]
    · exact fun q hq => ⟨q,hq,P.normalized_zero u q hq⟩
  have hsub : X.T.cell ⊆ P.closedStrip u := by
    rw [h.cell_eq,← H.normalized_image]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨F.place j x,P.normalized_layer_subset m j (F.layer j (F.sub p hx)),rfl⟩
  refine ⟨s,?_⟩
  rw [hs,h.horizontal H 0 ⟨le_rfl,zero_le_one⟩,hzero,← H.normalized_seam]
  exact Subset.antisymm (fun _ hx => ⟨hx.1,hx.2.2⟩) (fun _ hx => ⟨hx.1,hsub hx.1,hx.2⟩)

end RitzPk.Completion.Public.FixedFlowHeight.SurfaceFacet
