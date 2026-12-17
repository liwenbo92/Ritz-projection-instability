import RitzPk.Completion.Planar.ReceiverReplacement
import RitzPk.Completion.Planar.CollarAsymptotics

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

variable {k : ℕ} {alpha : ℝ} {p : Parameters}

def retainedMaterialCell (alpha : ℝ) (p : Parameters) (i : Fin 10) : Set (E 2) :=
  convexHull ℝ (range (retainedMaterialVertex alpha p i))

def retainedMaterialMap (alpha : ℝ) (p : Parameters) (i : Fin 10) : E 2 →ᵃ[ℝ] E 2 :=
  collarCellMap (literalCollarStart p (retainedCollarEdgeIndex i))
    (literalCollarEdge p (retainedCollarEdgeIndex i))
    (literalCollarDisplacement alpha p (retainedCollarEdgeIndex i)) p.epsilon
    (retainedCollarCellIndex i)

def retainedMaterialInverse (alpha : ℝ) (p : Parameters) (i : Fin 10) : E 2 →ᵃ[ℝ] E 2 :=
  collarCellInverse (literalCollarStart p (retainedCollarEdgeIndex i))
    (literalCollarEdge p (retainedCollarEdgeIndex i))
    (literalCollarDisplacement alpha p (retainedCollarEdgeIndex i)) p.epsilon
    (retainedCollarCellIndex i)

theorem retainedMaterialCell_compact (alpha : ℝ) (p : Parameters) (i : Fin 10) :
    IsCompact (retainedMaterialCell alpha p i) :=
  (finite_range (retainedMaterialVertex alpha p i)).isCompact_convexHull ℝ

theorem retainedMaterialCell_subset (hp : Positive alpha p) (he : p.epsilon ≤ 1/4)
    (i : Fin 10) : retainedMaterialCell alpha p i ⊆ stripCell (retainedCollarCellIndex i) :=
  convexHull_min (by
    rintro x ⟨j,rfl⟩
    exact retainedMaterialVertex_mem hp he i j) (stripCell_convex _)

/-- Equality, not merely containment, with the literal source-cut cell. -/
theorem retainedMaterialCell_image (hp : Positive alpha p) (i : Fin 10) :
    retainedMaterialMap alpha p i '' retainedMaterialCell alpha p i =
      frameTriangle alpha p (retainedFrameIndex i) := by
  rw [retainedMaterialCell,(retainedMaterialMap alpha p i).image_convexHull,← Set.range_comp']
  unfold frameTriangle
  have hv : (fun j : Fin 3 => retainedMaterialMap alpha p i (retainedMaterialVertex alpha p i j))=
      fun j : Fin 3 => ofPoint (RitzPk.PlanarGeometry.frameVertices alpha p.u p.eta p.zeta p.epsilon
        (RitzPk.PlanarGeometry.frameFaces (retainedFrameIndex i) j)) :=
    funext (retainedMaterialVertex_map hp i)
  rw [hv]

theorem retainedMaterialInverse_map (hp : Positive alpha p) (i : Fin 10) (x : E 2) :
    retainedMaterialInverse alpha p i (retainedMaterialMap alpha p i x)=x :=
  collarCellInverse_map _ _ _ (literalCollar_cross_nonzero hp _) hp.epsilon_pos hp.epsilon_lt _ x

theorem retainedMaterialMap_inverse (hp : Positive alpha p) (i : Fin 10) (x : E 2) :
    retainedMaterialMap alpha p i (retainedMaterialInverse alpha p i x)=x :=
  collarCellMap_inverse _ _ _ (literalCollar_cross_nonzero hp _) hp.epsilon_pos hp.epsilon_lt _ x

theorem retainedMaterialMap_mem (hp : Positive alpha p) (i : Fin 10)
    {x : E 2} (hx : x ∈ retainedMaterialCell alpha p i) :
    retainedMaterialMap alpha p i x ∈ frameTriangle alpha p (retainedFrameIndex i) := by
  rw [← retainedMaterialCell_image hp i]
  exact ⟨x,hx,rfl⟩

theorem retainedMaterialInverse_mem (hp : Positive alpha p) (i : Fin 10)
    {x : E 2} (hx : x ∈ frameTriangle alpha p (retainedFrameIndex i)) :
    retainedMaterialInverse alpha p i x ∈ retainedMaterialCell alpha p i := by
  rw [← retainedMaterialCell_image hp i] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  rwa [retainedMaterialInverse_map hp]

abbrev RetainedPhysicalFields (k : ℕ) (alpha : ℝ) (p : Parameters) :=
  matchedLocalPk (fun _ : Fin 10 => k)
    (fun i => frameTriangle alpha p (retainedFrameIndex i))

/-- Entire matching relation transported to material coordinates. The
different collar charts need not give the same coordinate to a shared
physical point. Retaining this relation avoids losing radial constants. -/
def retainedMaterialSubmodule (k : ℕ) (alpha : ℝ) (p : Parameters) :
    Submodule ℝ (Fin 10 → totalDegreeSpace 2 k) where
  carrier := {W | ∀ i j x y, x ∈ retainedMaterialCell alpha p i →
    y ∈ retainedMaterialCell alpha p j →
    retainedMaterialMap alpha p i x=retainedMaterialMap alpha p j y →
    (W i).val x=(W j).val y}
  zero_mem' := by intro i j x y hx hy hxy; rfl
  add_mem' := by
    intro U V hU hV i j x y hx hy hxy
    change (U i).val x+(V i).val x=(U j).val y+(V j).val y
    rw [hU i j x y hx hy hxy,hV i j x y hx hy hxy]
  smul_mem' := by
    intro c U hU i j x y hx hy hxy
    change c*(U i).val x=c*(U j).val y
    rw [hU i j x y hx hy hxy]

abbrev RetainedMaterialFields (k : ℕ) (alpha : ℝ) (p : Parameters) :=
  retainedMaterialSubmodule k alpha p

def retainedToMaterial (hp : Positive alpha p) :
    RetainedPhysicalFields k alpha p →ₗ[ℝ] RetainedMaterialFields k alpha p where
  toFun U := ⟨fun i => ⟨fun x => (U.val i).val (retainedMaterialMap alpha p i x),
    totalDegree_comp_affine (U.val i).property (retainedMaterialMap alpha p i)⟩,by
      intro i j x y hx hy hxy
      change (U.val i).val (retainedMaterialMap alpha p i x)=
        (U.val j).val (retainedMaterialMap alpha p j y)
      rw [← hxy]
      exact U.property i j _ (retainedMaterialMap_mem hp i hx)
        (hxy.symm ▸ retainedMaterialMap_mem hp j hy)⟩
  map_add' U V := rfl
  map_smul' c U := rfl

def retainedFromMaterial (hp : Positive alpha p) :
    RetainedMaterialFields k alpha p →ₗ[ℝ] RetainedPhysicalFields k alpha p where
  toFun W := ⟨fun i => ⟨fun x => (W.val i).val (retainedMaterialInverse alpha p i x),
    totalDegree_comp_affine (W.val i).property (retainedMaterialInverse alpha p i)⟩,by
      intro i j x hi hj
      exact W.property i j _ _ (retainedMaterialInverse_mem hp i hi)
        (retainedMaterialInverse_mem hp j hj) (by
          rw [retainedMaterialMap_inverse hp,retainedMaterialMap_inverse hp])⟩
  map_add' U V := rfl
  map_smul' c U := rfl

theorem retainedFromMaterial_toMaterial (hp : Positive alpha p)
    (U : RetainedPhysicalFields k alpha p) :
    retainedFromMaterial hp (retainedToMaterial hp U)=U := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext x
  change (U.val i).val
    (retainedMaterialMap alpha p i (retainedMaterialInverse alpha p i x))=(U.val i).val x
  rw [retainedMaterialMap_inverse hp]

theorem retainedToMaterial_fromMaterial (hp : Positive alpha p)
    (W : RetainedMaterialFields k alpha p) :
    retainedToMaterial hp (retainedFromMaterial hp W)=W := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext x
  change (W.val i).val
    (retainedMaterialInverse alpha p i (retainedMaterialMap alpha p i x))=(W.val i).val x
  rw [retainedMaterialInverse_map hp]

/-- No coefficients or cut-cell modes are removed by this equivalence. -/
def retainedMaterialEquiv (hp : Positive alpha p) :
    RetainedPhysicalFields k alpha p ≃ₗ[ℝ] RetainedMaterialFields k alpha p :=
  { retainedToMaterial hp with
    invFun := retainedFromMaterial hp
    left_inv := retainedFromMaterial_toMaterial hp
    right_inv := retainedToMaterial_fromMaterial hp }

def retainedMaterialEnergy (alpha : ℝ) (p : Parameters)
    (W : Fin 10 → totalDegreeSpace 2 k) : ℝ :=
  ∑ i : Fin 10,
    |LinearMap.det (collarCellLinear (literalCollarEdge p (retainedCollarEdgeIndex i))
      (literalCollarDisplacement alpha p (retainedCollarEdgeIndex i)) p.epsilon
      (retainedCollarCellIndex i))| *
      ∫ x in retainedMaterialCell alpha p i,
        collarCofactorDensity (literalCollarEdge p (retainedCollarEdgeIndex i))
          (literalCollarDisplacement alpha p (retainedCollarEdgeIndex i)) p.epsilon
          (retainedCollarCellIndex i) (W i).val x

theorem retainedFromMaterial_energy (hp : Positive alpha p)
    (W : RetainedMaterialFields k alpha p) :
    matchedEnergy (retainedFromMaterial hp W) (retainedFromMaterial hp W)=
      retainedMaterialEnergy alpha p W.val := by
  unfold matchedEnergy retainedMaterialEnergy
  apply Finset.sum_congr rfl
  intro i hi
  dsimp only
  rw [← retainedMaterialCell_image hp i,retainedMaterialMap]
  rw [collarCell_integral_image _ _ _ (literalCollar_cross_nonzero hp _)
    hp.epsilon_pos hp.epsilon_lt _ (retainedMaterialCell_compact alpha p i).measurableSet]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun x => collarPullback_energy_density
    (literalCollarStart p (retainedCollarEdgeIndex i)) _ _
    (literalCollar_cross_nonzero hp (retainedCollarEdgeIndex i)) hp.epsilon_pos hp.epsilon_lt
      (retainedCollarCellIndex i) ((totalDegree_contDiff (W.val i).property).differentiable (by simp)) x)

theorem retainedToMaterial_energy (hp : Positive alpha p)
    (U : RetainedPhysicalFields k alpha p) :
    matchedEnergy U U=retainedMaterialEnergy alpha p (retainedToMaterial hp U).val := by
  have h := retainedFromMaterial_energy hp (retainedToMaterial hp U)
  rwa [retainedFromMaterial_toMaterial hp] at h

namespace PhysicalModel
variable (R : PhysicalModel alpha p)

/-- Literal restriction of every original physical field, with the
entire polynomial on every retained cell and the old matching proof. -/
def retainedRestriction (k : ℕ) :
    R.geometry.Gauge R.traceGeometry k →ₗ[ℝ] RetainedPhysicalFields k alpha p where
  toFun U := ⟨fun i => U.val.val (R.frameIndex (retainedFrameIndex i)),by
    intro i j x hi hj
    apply U.val.property
    · rwa [R.frameCells_eq]
    · rwa [R.frameCells_eq]⟩
  map_add' U V := rfl
  map_smul' c U := rfl

def retainedMaterialRestriction (k : ℕ) :
    R.geometry.Gauge R.traceGeometry k →ₗ[ℝ] RetainedMaterialFields k alpha p :=
  (retainedToMaterial R.positive).comp (R.retainedRestriction k)

@[simp] theorem retainedMaterialRestriction_value
    (U : R.geometry.Gauge R.traceGeometry k) (i : Fin 10) (x : E 2) :
    ((R.retainedMaterialRestriction k U).val i).val x=
      (U.val.val (R.frameIndex (retainedFrameIndex i))).val (retainedMaterialMap alpha p i x) := rfl

theorem retainedRestriction_energy (U : R.geometry.Gauge R.traceGeometry k) :
    matchedEnergy (R.retainedRestriction k U) (R.retainedRestriction k U)=
      R.receiverRetainedEnergy U := by
  simp only [matchedEnergy,real_inner_self_eq_norm_sq,receiverRetainedEnergy]
  rfl

/-- The exact cut-cell energy of an arbitrary original gauge field. -/
theorem retainedMaterialRestriction_energy (U : R.geometry.Gauge R.traceGeometry k) :
    R.receiverRetainedEnergy U=
      retainedMaterialEnergy alpha p (R.retainedMaterialRestriction k U).val := by
  rw [← R.retainedRestriction_energy U]
  exact retainedToMaterial_energy R.positive (R.retainedRestriction k U)

/-- Exact split into ten independently pulled-back retained cells and
the original eight-cell receiver. No cap energy is added here. -/
theorem bare_retainedMaterial_receiver (hk : 0 < k)
    (U : R.geometry.Gauge R.traceGeometry k) :
    (R.response k hk).bare U U=
      retainedMaterialEnergy alpha p (R.retainedMaterialRestriction k U).val+
        matchedEnergy (R.receiverRestriction k U) (R.receiverRestriction k U) := by
  rw [R.bare_receiver_split hk,R.retainedMaterialRestriction_energy]

end PhysicalModel
end RitzPk.Completion.Planar
