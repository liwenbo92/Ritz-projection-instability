import RitzPk.Completion.Public.QualitativeR64Transport
import RitzPk.Completion.Public.PolynomialPhysicalMesh
import RitzPk.Completion.Geometry.PrismLipCover
import RitzPk.Completion.Geometry.SecantAmbient

/-!
# Gluing the polynomial residual on the intermediate domain

The cellwise comparison is made in the physical coordinates of the
true domain. Pull the residual to the intermediate domain, use its
uniform charts for the closed cover estimate and extend just this
small residual. The constants controlling the resulting homeomorphism
precede the raw mesh bounds. Only the first usable level depends on
the raw bounds.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open RitzPk.Completion.Geometry PolynomialHistory.NodalImage
open scoped Classical NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {U : FixedRealization Ω} {W : E d ≃ₜ E d} {B C H T R : ℝ}

structure CellComparison (U : FixedRealization Ω) (q : ℕ) (W : E d ≃ₜ E d) (C H : ℝ) :
    Prop where
  nodes : ∀ i (a : BaryIndex d q), W (PolynomialNodal.physicalNode U.mesh i a) =
    PolynomialNodal.physicalNode U.mesh i a
  secant : ∀ i, ∀ x ∈ (U.mesh.T i).cell, ∀ y ∈ (U.mesh.T i).cell,
    dist (nodal U.mesh q x - W x) (nodal U.mesh q y - W y) ≤ C*H*dist x y

/-- A single node controls the whole physical cell. No inverse
regularity of the new polynomial chart is needed for this step. -/
theorem CellComparison.value (D : CellComparison U q W C H)
    (hq : 0 < q) (hC : 0 < C) (hH : 0 ≤ H) (hmax : U.mesh.maxDiameter ≤ B*H)
    (x : E d) (hx : x ∈ closure (Ω : Set (E d))) :
    ‖nodal U.mesh q x - W x‖ ≤ C*B*H^2 := by
  rw [U.mesh.cover] at hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  let a : BaryIndex d q := (massExponentEquiv d q).symm ⟨fun _ => 0,by simp⟩
  have hy := PolynomialNodal.physicalNode_mem U.mesh i hq a
  have hz : nodal U.mesh q (PolynomialNodal.physicalNode U.mesh i a) =
      PolynomialNodal.physicalNode U.mesh i a := by
    have hm : latticeNode (CompatibleNodal.referenceBasis U.mesh i) a ∈
        (U.mesh.T i).refCell := (CompatibleNodal.referenceBasis_hull U.mesh i).subset
          (latticeNode_mem _ hq a)
    exact (nodal_chart U hq i hm).trans (poly_node U.mesh hq i a)
  have hv := D.secant i x hi _ hy
  rw [hz,D.nodes i a,sub_self,dist_zero_right] at hv
  have hδ := (dist_le_diam_of_mem (U.mesh.T i).compactCell.isBounded hi hy).trans
    ((CompatibleNodal.cell_diameter_le_maximum U.mesh i).trans hmax)
  exact hv.trans ((mul_le_mul_of_nonneg_left hδ (mul_nonneg hC.le hH)).trans_eq (by ring))

set_option maxHeartbeats 1200000 in
/-- Work on the W-images of the raw cells. The globally single-valued
map on their union is the actual nodal field composed with W inverse. -/
theorem residual_on_image (Ω : TopologicalSpace.Opens (E d)) (hq : 0 < q)
    (hB : 0 < B) (hC : 0 < C) (hT : 0 < T) (hR : 0 < R) (L : ℝ≥0) :
    ∃ A : ℝ, 0 < A ∧ ∀ H : ℝ, 0 ≤ H → H ≤ 1 →
      ∀ (U : FixedRealization Ω) (W : E d ≃ₜ E d),
      U.mesh.maxDiameter ≤ B*H → CellComparison U q W C H →
      (∀ x y, dist (W.symm x) (W.symm y) ≤ T*dist x y) →
      HasUniformLipschitzBoundary (W '' (Ω : Set (E d))) R L →
      (∀ x ∈ closure (W '' (Ω : Set (E d))), dist (nodal U.mesh q (W.symm x)) x ≤ A*H^2) ∧
      (∀ x ∈ closure (W '' (Ω : Set (E d))), ∀ y ∈ closure (W '' (Ω : Set (E d))),
        dist (nodal U.mesh q (W.symm x) - x) (nodal U.mesh q (W.symm y) - y) ≤
          A*H*dist x y) := by
  let M : ℝ≥0 := ⟨C*T,(mul_pos hC hT).le⟩
  let V : ℝ≥0 := ⟨C*B,(mul_pos hC hB).le⟩
  obtain ⟨J,hJ⟩ := Prism.uniform_lip_cover (d := d) R hR L M V
  let A := max (C*B) (J:ℝ)
  have hA : C*B ≤ A := le_max_left _ _
  refine ⟨A,(mul_pos hC hB).trans_le hA,?_⟩
  intro H hH hH' U W hmax D hb hcharts
  let S := W '' (Ω : Set (E d))
  let cells := fun i : Fin U.mesh.n => W '' (U.mesh.T i).cell
  let g := fun x => nodal U.mesh q (W.symm x) - x
  let r : ℝ≥0 := ⟨H,hH⟩
  have hval (x : E d) (hx : x ∈ closure S) : ‖g x‖ ≤ C*B*H^2 := by
    unfold S at hx
    rw [← W.image_closure] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    unfold g
    rw [W.symm_apply_apply]
    exact D.value hq hC hH hmax y hy
  have hcover : closure S ⊆ ⋃ i, cells i := by
    unfold S
    rw [← W.image_closure,U.mesh.cover]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,x,hi,rfl⟩
  have hpiece (i : Fin U.mesh.n) : LipschitzOnWith (M*r) g (cells i) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    have hxy := hb (W x) (W y)
    rw [W.symm_apply_apply,W.symm_apply_apply] at hxy
    unfold g
    rw [W.symm_apply_apply,W.symm_apply_apply,NNReal.coe_mul]
    change dist (nodal U.mesh q x - W x) (nodal U.mesh q y - W y) ≤
      C*T*H*dist (W x) (W y)
    exact (D.secant i x hx y hy).trans
      ((mul_le_mul_of_nonneg_left hxy (mul_nonneg hC.le hH)).trans_eq (by ring))
  have hglobal : LipschitzOnWith (J*r) g (closure S) := by
    refine hJ (show r ≤ 1 from hH') (W.isOpenMap _ Ω.isOpen) hcharts cells g
      (fun i => ((U.mesh.T i).compactCell.image W.continuous).isClosed) hcover hpiece ?_
    intro x hx
    rw [NNReal.coe_mul,NNReal.coe_pow]
    exact hval x hx
  constructor
  · intro x hx
    rw [dist_eq_norm]
    exact (hval x hx).trans (mul_le_mul_of_nonneg_right hA (sq_nonneg _))
  · intro x hx y hy
    have he := hglobal.dist_le_mul x hx y hy
    rw [NNReal.coe_mul] at he
    exact he.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hH) dist_nonneg)

set_option maxHeartbeats 1800000 in
/-- The eventual quantifier comes after B and C. The final displacement,
metric and chart constants are independent of both. -/
theorem global_glue (P : FixedFlowHeight Ω) (Q : SurfaceP1Hierarchy P.proxy)
    (hd : 2 ≤ d) (hq : 0 < q) :
    ∃ (A K R : ℝ) (L : ℝ≥0), 0 < A ∧ 0 < K ∧ 0 < R ∧
      ∀ {B C : ℝ}, 0 < B → 0 < C → ∀ᶠ m : ℕ in atTop,
      ∀ U : FixedRealization Ω, U.mesh.maxDiameter ≤ B*heightScale m →
      (∀ (T : ℝ) (W : E d ≃ₜ E d), GraphTransport P (globalHeight P Q m q) T (heightScale m) W →
        CellComparison U q W C (heightScale m)) →
      ∃ Z : E d ≃ₜ E d, EqOn Z (nodal U.mesh q) (closure (Ω : Set (E d))) ∧
        (∀ x, dist (Z x) x ≤ A*heightScale m) ∧
        (∀ x y, dist (Z x) (Z y) ≤ K*dist x y) ∧
        (∀ x y, dist (Z.symm x) (Z.symm y) ≤ K*dist x y) ∧
        HasUniformLipschitzBoundary (Z '' (Ω : Set (E d))) R L := by
  obtain ⟨T,hT,hgraph⟩ := global_transport P Q hd hq
  obtain ⟨R,L,hR,hchart⟩ := global_charts P Q hd hq
  refine ⟨1+T,2*T,R/2,4*graphParameterFactor L,by positivity,by positivity,half_pos hR,?_⟩
  intro B C hB hC
  obtain ⟨A,hA,hres⟩ := residual_on_image Ω hq hB hC hT hR L
  obtain ⟨J,δ,hJ,hδ,extend⟩ := SecantAmbient.exists_uniform (d := d) (by omega) A hA.le L
  have hlim : Tendsto (fun m => J*heightScale m) atTop (𝓝 0) := by
    simpa only [mul_zero] using heightScale_tendsto_zero.const_mul J
  filter_upwards [hgraph,hchart,heightScale_tendsto_zero.eventually
    (Iio_mem_nhds (lt_min hδ zero_lt_one)),hlim.eventually (Iio_mem_nhds zero_lt_one)]
    with m hg hc hs hsmall
  obtain ⟨W,hW⟩ := hg
  rw [← hW.image] at hc
  let H := heightScale m
  have hH : 0 ≤ H := (heightScale_pos m).le
  have hδ' : H ≤ min δ 1 := le_of_lt hs
  intro U hmax hdif
  obtain ⟨hv,hl⟩ := hres H hH (hδ'.trans (min_le_right _ _)) U W hmax
    (hdif T W hW) hW.back hc
  let S := W '' (Ω : Set (E d))
  let Y := fun x => nodal U.mesh q (W.symm x)
  obtain ⟨X⟩ := extend H hH (hδ'.trans (min_le_left _ _)) (closure S) Y hv hl
  refine ⟨W.trans X.map,?_,?_,?_,?_,?_⟩
  · intro x hx
    have hz : W x ∈ closure S := by
      unfold S
      rw [← W.image_closure]
      exact ⟨x,hx,rfl⟩
    change X.map (W x) = nodal U.mesh q x
    rw [X.agrees hz]
    unfold Y
    rw [W.symm_apply_apply]
  · intro x
    have hle : J*H ≤ 1 := le_of_lt hsmall
    calc
      _ ≤ dist (X.map (W x)) (W x) + dist (W x) x := dist_triangle _ _ _
      _ ≤ J*H^2 + T*H := add_le_add (X.displacement _) (hW.move _)
      _ = (J*H)*H + T*H := by ring
      _ ≤ 1*H + T*H := add_le_add (mul_le_mul_of_nonneg_right hle hH) le_rfl
      _ = _ := (add_mul _ _ _).symm
  · intro x y
    apply (X.forward (W x) (W y)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hW.forward x y) (by norm_num)
  · intro x y
    apply (hW.back (X.map.symm x) (X.map.symm y)).trans
    rw [mul_comm (2:ℝ) T,mul_assoc]
    exact mul_le_mul_of_nonneg_left (X.backward x y) hT.le
  · have him : (W.trans X.map) '' (Ω : Set (E d)) = X.map '' S := by
      unfold S
      rw [Set.image_image] <;> rfl
    rw [him]
    exact X.charts hc

end RitzPk.Completion.Public.QualitativeFlow
