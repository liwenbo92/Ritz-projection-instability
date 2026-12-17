import RitzPk.Completion.HighDim.PacketTrialEntrances
import RitzPk.Completion.HighDim.PacketCommonMaterialMesh
import RitzPk.Completion.HighDim.ResolvedPolytopeRestrictions

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzMain.Analysis.Sobolev RitzPk.AffineExpressions
open scoped Classical

variable {n k : ℕ} {ι : Type*}

/-- Literal physical cells, with no replacement of their entire hulls. -/
def physicalSourceCells (S : ι → Set (Ambient n)) (i : ι) : Set (E (n+2)) :=
  splitCoord n ⁻¹' S i

theorem physicalSourceCells_image (S : ι → Set (Ambient n)) (i : ι) :
    physicalSourceCells S i=joinCoord n '' S i := by
  ext x
  constructor
  · intro hx
    exact ⟨splitCoord n x,hx,join_split n x⟩
  · rintro ⟨y,hy,rfl⟩
    simpa only [physicalSourceCells,mem_preimage,split_join] using hy

/-- Only full-dimensional source simplices index the physical field.
The scalar trial is affine on lower faces as well, but they are not
added as extra polynomial cells of the physical tuple. -/
abbrev SourceTopFace (K : _root_.Geometry.SimplicialComplex ℝ (Ambient n)) :=
  {s : Finset (Ambient n) // s ∈ K.faces ∧ s.card=n+3}

def physicalSourceTopCells (K : _root_.Geometry.SimplicialComplex ℝ (Ambient n)) :
    SourceTopFace K → Set (E (n+2)) :=
  physicalSourceCells (fun s : SourceTopFace K => convexHull ℝ (s.val : Set (Ambient n)))

def sourcePhysicalComplex (K : _root_.Geometry.SimplicialComplex ℝ (Ambient n)) :
    _root_.Geometry.SimplicialComplex ℝ (E (n+2)) :=
  RitzMain.Geometry.simplicialComplexAffineImage K
    (joinCoordinateAffine n) (joinCoordinateAffine_injective n)

/-- A literal bijection onto all actual top cells of the physical image. -/
def sourceTopFacePhysicalEquiv (K : _root_.Geometry.SimplicialComplex ℝ (Ambient n)) :
    SourceTopFace K ≃ simplicialTopCells (sourcePhysicalComplex K) := by
  letI : DecidableEq (E (n+2)) := fun a b => Classical.propDecidable (a = b)
  let g (s : SourceTopFace K) : simplicialTopCells (sourcePhysicalComplex K) :=
    ⟨s.val.image (joinCoordinateAffine n),
      RitzMain.Geometry.simplicialComplexAffineImage_image_face K (joinCoordinateAffine n)
        (joinCoordinateAffine_injective n) s.property.1,
      (Finset.card_image_of_injective _ (joinCoordinateAffine_injective n)).trans
        s.property.2⟩
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro s t h
    exact Subtype.ext (Finset.image_injective (joinCoordinateAffine_injective n)
      (congrArg Subtype.val h))
  · intro t
    obtain ⟨s,hs,he⟩ :=
      (RitzMain.Geometry.simplicialComplexAffineImage_mem_faces K
        (joinCoordinateAffine n) (joinCoordinateAffine_injective n) t.val).mp t.property.1
    have hc := t.property.2
    rw [he,Finset.card_image_of_injective _ (joinCoordinateAffine_injective n)] at hc
    exact ⟨⟨s,hs,hc⟩,Subtype.ext he.symm⟩

theorem sourceTopFacePhysicalEquiv_hull
    (K : _root_.Geometry.SimplicialComplex ℝ (Ambient n)) (s : SourceTopFace K) :
    simplicialTopCellHull (sourcePhysicalComplex K) (sourceTopFacePhysicalEquiv K s)=
      physicalSourceTopCells K s := by
  letI : DecidableEq (E (n+2)) := fun a b => Classical.propDecidable (a = b)
  change convexHull ℝ (s.val.image (joinCoordinateAffine n) : Set (E (n+2)))=
    physicalSourceCells (fun s : SourceTopFace K => convexHull ℝ (s.val : Set (Ambient n))) s
  rw [RitzMain.Geometry.convexHull_finset_affineImage,physicalSourceCells_image] <;> rfl

/-- A real affine formula embeds in the complete polynomial space. -/
def physicalFormPolynomial (hk : 1 ≤ k) (f : Form (Ambient n)) :
    totalDegreeSpace (n+2) k := by
  refine ⟨fun x => f.eval (splitCoord n x),?_⟩
  let l : E (n+2) →L[ℝ] ℝ :=
    f.lin.comp (coordLinearEquiv n).toLinearMap.toContinuousLinearMap
  have h := totalDegreeSpace_mono hk (affine_mem_totalDegree_one f.c l)
  convert h using 1
  funext x
  change f.lin (splitCoord n x)+f.c=f.c+f.lin (splitCoord n x)
  ring

theorem exists_exprPhysicalMatchedField (hk : 1 ≤ k)
    (e : Expr (Ambient n)) (S : ι → Set (Ambient n))
    (hpiece : ∀ i, ∃ f : Form (Ambient n), ∀ x ∈ S i,e.eval x=f.eval x) :
    ∃ u : matchedLocalPk (fun _ : ι => k) (physicalSourceCells S),
      ∀ i x, x ∈ physicalSourceCells S i → (u.val i).val x=e.eval (splitCoord n x) := by
  choose f hf using hpiece
  let v : ∀ _ : ι,totalDegreeSpace (n+2) k := fun i => physicalFormPolynomial hk (f i)
  have hvalue (i : ι) (x : E (n+2)) (hx : x ∈ physicalSourceCells S i) :
      (v i).val x=e.eval (splitCoord n x) := (hf i (splitCoord n x) hx).symm
  refine ⟨⟨v,?_⟩,hvalue⟩
  intro i j x hi hj
  exact (hvalue i x hi).trans (hvalue j x hj).symm

/-- The constructor uses the original full-field common-anchor split. -/
theorem exists_exprPhysicalGaugeField [Fintype ι] (hk : 1 ≤ k)
    (e : Expr (Ambient n)) (S : ι → Set (Ambient n))
    (hpiece : ∀ i, ∃ f : Form (Ambient n), ∀ x ∈ S i,e.eval x=f.eval x)
    (i₀ : ι) (a : E (n+2)) (ha : a ∈ physicalSourceCells S i₀) :
    ∃ u : fieldGauge (fun _ : ι => k) (physicalSourceCells S) i₀ a,
      ∀ i x, x ∈ physicalSourceCells S i →
        (u.val.val i).val x=e.eval (splitCoord n x)-e.eval (splitCoord n a) := by
  obtain ⟨v,hv⟩ := exists_exprPhysicalMatchedField hk e S hpiece
  refine ⟨gaugeSplit (fun _ : ι => k) (physicalSourceCells S) i₀ a v,?_⟩
  intro i x hx
  change (v.val i).val x-(v.val i₀).val a=_
  rw [hv i x hx,hv i₀ a ha]

end RitzPk.PacketPacking

namespace RitzPk.Completion.HighDim
open Set RitzMain.Analysis.Sobolev RitzPk.AffineExpressions
open scoped Classical

namespace PacketParameters
variable {n k : ℕ} (p : PacketParameters (n+2) k)

def physicalFullTrial (x : E (n+2)) : ℝ :=
  PacketPacking.fullTrial p.packing_dimension p.M p.packingStage
    ((PacketPacking.coordHomeomorph n) x)

def physicalTrialProfile (z : E (n+1)) : ℝ :=
  PacketPacking.slabTrialValue p.packing_dimension p.M p.packingStage (fun j => z j)

theorem physicalFullTrial_continuous : Continuous p.physicalFullTrial :=
  (PacketPacking.fullTrial_continuous p.packing_dimension p.M p.packingStage).comp
    (PacketPacking.coordHomeomorph n).continuous

theorem physicalFullTrial_moving_slab {a₀ : ℝ} (ha : a₀ ≤ p.ratio)
    {x : E (n+2)} (hx : |p.normalCoordinate x| ≤ 2*a₀) :
    p.physicalFullTrial x=p.physicalTrialProfile (p.tangentialProjection x) := by
  have hs : |((PacketPacking.coordHomeomorph n) x).2| ≤ 2*a₀ := by
    simpa [normalCoordinate,packing_normalIndex,PacketPacking.coordHomeomorph,
      PacketPacking.splitCoord] using hx
  have h := PacketPacking.fullTrial_on_moving_slab p.packing_dimension p.packing_large
    p.packingStage (show a₀ ≤ PacketPacking.scale p.M from ha) hs
  simpa [physicalFullTrial,physicalTrialProfile,tangentialProjection,
    packing_tangentialIndex,PacketPacking.coordHomeomorph,PacketPacking.splitCoord] using h

end PacketParameters

namespace PacketGeometry
variable {n k : ℕ} {p : PacketParameters (n+2) k} (P : PacketGeometry p)

theorem frontier_split_mem {x : E (n+2)}
    (hx : x ∈ frontier (P.parent : Set (E (n+2)))) :
    (PacketPacking.coordHomeomorph n) x ∈ frontier (PacketPacking.rootOpen n p.M) := by
  rw [← P.parent_split_image,← (PacketPacking.coordHomeomorph n).image_frontier]
  exact mem_image_of_mem _ hx

/-- Literal whole-root value in the unchanged physical packet. -/
theorem physicalFullTrial_root {x : E (n+2)}
    (hx : x ∈ frontier (P.parent : Set (E (n+2)))) :
    p.physicalFullTrial x=PacketParameters.ridge (x (0 : Fin (n+2))) := by
  have h := PacketPacking.fullTrial_on_root_frontier p.packing_dimension p.packing_large
    p.packingStage (P.frontier_split_mem hx)
  simpa [PacketParameters.physicalFullTrial,PacketPacking.coordHomeomorph,
    PacketPacking.splitCoord] using h

/-- The original full child map, including its common stage-two half. -/
theorem physicalFullTrial_child (j : Fin p.childCount) {x : E (n+2)}
    (hx : x ∈ frontier (P.parent : Set (E (n+2)))) :
    p.physicalFullTrial ((P.child j).apply x)=
      (1/2 : ℝ)*PacketParameters.ridge (x (0 : Fin (n+2)))+
        (if p.stage j then 1/2 else 0) := by
  unfold PacketParameters.physicalFullTrial
  rw [P.child_split_apply]
  have h := PacketPacking.fullTrial_on_child_frontier p.packing_dimension p.packing_large
    p.packingStage (p.packingChildEquiv j) (P.frontier_split_mem hx)
  simpa [p.packingStage_eq,PacketPacking.coordHomeomorph,PacketPacking.splitCoord] using h

end PacketGeometry

namespace PacketParameters
variable {n k : ℕ} (p : PacketParameters (n+2) k)

/-- Consume the whole-cell affine formulas on any of the already produced
common source complexes. Every full-dimensional cell carries a real Pk
polynomial and all overlap values agree. The complete Pk space itself is
not restricted and lower-dimensional faces are not extra tuple cells. -/
theorem physicalFullTrial_matched_on_top_cells
    (K : _root_.Geometry.SimplicialComplex ℝ (PacketPacking.Ambient n))
    (hpiece : ∀ s ∈ K.faces, ∃ f : Form (PacketPacking.Ambient n),
      ∀ x ∈ convexHull ℝ (s : Set (PacketPacking.Ambient n)),
        PacketPacking.fullTrial p.packing_dimension p.M p.packingStage x=f.eval x) :
    ∃ u : matchedLocalPk (fun _ : PacketPacking.SourceTopFace K => k)
        (PacketPacking.physicalSourceTopCells K),
      ∀ (s : PacketPacking.SourceTopFace K) x,
        x ∈ PacketPacking.physicalSourceTopCells K s →
        (u.val s).val x=p.physicalFullTrial x := by
  exact PacketPacking.exists_exprPhysicalMatchedField p.degree
    (PacketPacking.fullTrialExpr p.packing_dimension p.M p.packingStage)
    (fun s : PacketPacking.SourceTopFace K =>
      convexHull ℝ (s.val : Set (PacketPacking.Ambient n)))
    (fun s => hpiece s.val s.property.1)

/-- The same physical field in the original one-anchor gauge.  If the
anchor is on the true root boundary, the removed scalar is exactly the
original root ridge at that anchor, on root and on every child alike. -/
theorem physicalFullTrial_gauge_on_top_cells
    (P : PacketGeometry p)
    (K : _root_.Geometry.SimplicialComplex ℝ (PacketPacking.Ambient n))
    [Fintype (PacketPacking.SourceTopFace K)]
    (hpiece : ∀ s ∈ K.faces, ∃ f : Form (PacketPacking.Ambient n),
      ∀ x ∈ convexHull ℝ (s : Set (PacketPacking.Ambient n)),
        PacketPacking.fullTrial p.packing_dimension p.M p.packingStage x=f.eval x)
    (s₀ : PacketPacking.SourceTopFace K) (a : E (n+2))
    (ha : a ∈ PacketPacking.physicalSourceTopCells K s₀)
    (haRoot : a ∈ frontier (P.parent : Set (E (n+2)))) :
    ∃ u : fieldGauge (fun _ : PacketPacking.SourceTopFace K => k)
        (PacketPacking.physicalSourceTopCells K) s₀ a,
      ∀ (s : PacketPacking.SourceTopFace K) x,
        x ∈ PacketPacking.physicalSourceTopCells K s →
        (u.val.val s).val x=p.physicalFullTrial x-
          PacketParameters.ridge (a (0 : Fin (n+2))) := by
  obtain ⟨u,hu⟩ := PacketPacking.exists_exprPhysicalGaugeField p.degree
    (PacketPacking.fullTrialExpr p.packing_dimension p.M p.packingStage)
    (fun s : PacketPacking.SourceTopFace K =>
      convexHull ℝ (s.val : Set (PacketPacking.Ambient n)))
    (fun s => hpiece s.val s.property.1) s₀ a ha
  refine ⟨u,?_⟩
  intro s x hx
  have h := hu s x hx
  change (u.val.val s).val x=p.physicalFullTrial x-p.physicalFullTrial a at h
  rwa [P.physicalFullTrial_root haRoot] at h

/-- Reindex onto every actual top cell of the actual Euclidean image
complex.  The field is not left on a duplicate source-cell index type. -/
theorem physicalFullTrial_matched_on_physical_mesh
    (K : _root_.Geometry.SimplicialComplex ℝ (PacketPacking.Ambient n))
    (hpiece : ∀ s ∈ K.faces, ∃ f : Form (PacketPacking.Ambient n),
      ∀ x ∈ convexHull ℝ (s : Set (PacketPacking.Ambient n)),
        PacketPacking.fullTrial p.packing_dimension p.M p.packingStage x=f.eval x) :
    ∃ u : matchedLocalPk
        (fun _ : simplicialTopCells (PacketPacking.sourcePhysicalComplex K) => k)
        (simplicialTopCellHull (PacketPacking.sourcePhysicalComplex K)),
      ∀ s x, x ∈ simplicialTopCellHull (PacketPacking.sourcePhysicalComplex K) s →
        (u.val s).val x=p.physicalFullTrial x := by
  obtain ⟨v,hv⟩ := p.physicalFullTrial_matched_on_top_cells K hpiece
  let e := PacketPacking.sourceTopFacePhysicalEquiv K
  have hcell (s : simplicialTopCells (PacketPacking.sourcePhysicalComplex K)) :
      PacketPacking.physicalSourceTopCells K (e.symm s)=
        simplicialTopCellHull (PacketPacking.sourcePhysicalComplex K) s := by
    have he := (PacketPacking.sourceTopFacePhysicalEquiv_hull K (e.symm s)).symm
    change PacketPacking.physicalSourceTopCells K (e.symm s)=
      simplicialTopCellHull (PacketPacking.sourcePhysicalComplex K) (e (e.symm s)) at he
    simpa only [e.apply_symm_apply] using he
  have hvalue (s : simplicialTopCells (PacketPacking.sourcePhysicalComplex K)) (x : E (n+2))
      (hx : x ∈ simplicialTopCellHull (PacketPacking.sourcePhysicalComplex K) s) :
      (v.val (e.symm s)).val x=p.physicalFullTrial x := hv (e.symm s) x (by rwa [hcell])
  refine ⟨⟨fun s => v.val (e.symm s),?_⟩,hvalue⟩
  intro i j x hi hj
  exact (hvalue i x hi).trans (hvalue j x hj).symm

/-- The actual physical top-cell field in exactly one common-anchor
gauge. The complete whole-boundary identities follow at every cell point
from `PacketGeometry.physicalFullTrial_root` and `_child`. -/
theorem physicalFullTrial_gauge_on_physical_mesh
    (P : PacketGeometry p)
    (K : _root_.Geometry.SimplicialComplex ℝ (PacketPacking.Ambient n))
    [Fintype (simplicialTopCells (PacketPacking.sourcePhysicalComplex K))]
    (hpiece : ∀ s ∈ K.faces, ∃ f : Form (PacketPacking.Ambient n),
      ∀ x ∈ convexHull ℝ (s : Set (PacketPacking.Ambient n)),
        PacketPacking.fullTrial p.packing_dimension p.M p.packingStage x=f.eval x)
    (s₀ : simplicialTopCells (PacketPacking.sourcePhysicalComplex K)) (a : E (n+2))
    (ha : a ∈ simplicialTopCellHull (PacketPacking.sourcePhysicalComplex K) s₀)
    (haRoot : a ∈ frontier (P.parent : Set (E (n+2)))) :
    ∃ u : fieldGauge
        (fun _ : simplicialTopCells (PacketPacking.sourcePhysicalComplex K) => k)
        (simplicialTopCellHull (PacketPacking.sourcePhysicalComplex K)) s₀ a,
      ∀ s x, x ∈ simplicialTopCellHull (PacketPacking.sourcePhysicalComplex K) s →
        (u.val.val s).val x=p.physicalFullTrial x-
          PacketParameters.ridge (a (0 : Fin (n+2))) := by
  obtain ⟨v,hv⟩ := p.physicalFullTrial_matched_on_physical_mesh K hpiece
  refine ⟨gaugeSplit _ _ s₀ a v,?_⟩
  intro s x hx
  change (v.val s).val x-(v.val s₀).val a=_
  rw [hv s x hx,hv s₀ a ha,P.physicalFullTrial_root haRoot]

end PacketParameters
end RitzPk.Completion.HighDim
