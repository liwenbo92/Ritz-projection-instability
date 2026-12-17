import RitzPk.Completion.HighDim.PacketConstantRoutedMesh

noncomputable section
set_option autoImplicit false
open scoped NNReal

namespace RitzPk.PacketPacking
open RitzMain.Analysis.Sobolev

def physicalShearVectorLinear (n : ℕ) : Z n →L[ℝ] E (n+2) :=
  ((coordLinearEquiv n).symm.toLinearMap.comp
    (LinearMap.inl ℝ (Z n) ℝ)).toContinuousLinearMap

@[simp] theorem physicalShearVectorLinear_apply (n : ℕ) (v : Z n) :
    physicalShearVectorLinear n v=physicalShearVector v := rfl

end RitzPk.PacketPacking

namespace RitzPk.Completion.HighDim
open Set Metric RitzMain.Analysis.Sobolev RitzMain.Geometry.Collar
open RitzPk.PacketPacking
open scoped Classical

variable {n k : ℕ} {p : PacketParameters (n+2) k} (G : PacketGeometry p)
  {P : NetworkTrialPatches p.packing_dimension p.packing_large p.packingStage}
  {Q : CubicalRoutingSeed p.packing_dimension p.packing_large p.packingStage}
  {A : Z n} {a₀ r₀ ε : ℝ}
  {extra : Finset (AffineExpressions.Form (Ambient n) × AffineExpressions.Form (Ambient n))}
  (T : ConstantNetworkMesh P Q A a₀ r₀ extra ε)

/-- Purity of the actual finite network complex extends any face to an
actual full cell.  Every vertex of that cell is marked, so the coefficient
is the original normal coordinate on the whole closed network carrier. -/
theorem constantNetwork_coefficient_on_original_network
    (R : RoutedNetworks p G) (N : RoutedNetworkMesh p G R)
    (hambient : N.ambientComplex=T.physicalFrame)
    (hclosure : ∀ a, closure (R.region a : Set (E (n+2)))=T.physicalCarrier a)
    (a : Fin 3) :
    EqOn (NodalShear.coefficient T.physicalFrame (sourcePhysicalNormal n)
      (⋃ b, T.physicalCarrier b)) (sourcePhysicalNormal n) (N.networkComplex a).space := by
  intro x hx
  obtain ⟨s,hs,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp hx
  obtain ⟨t,ht,hst,hcard⟩ := N.face_contained_full_cell a hs
  have htF : t ∈ T.physicalFrame.faces := by
    rw [← hambient]
    exact N.network_le a ht
  let tF : simplicialTopCells T.physicalFrame := ⟨t,htF,hcard⟩
  have hmarked : ∀ z ∈ t, z ∈ ⋃ b, T.physicalCarrier b := by
    intro z hz
    apply mem_iUnion.mpr
    refine ⟨a,?_⟩
    rw [← hclosure a,← N.network_space a]
    exact (N.networkComplex a).convexHull_subset_space ht (subset_convexHull ℝ _ hz)
  exact NodalShear.coefficient_eq_normal_on_cell T.physicalFrame
    (sourcePhysicalNormal n) (⋃ b, T.physicalCarrier b) tF hmarked
    (convexHull_mono hst hxs)

/-- A genuine finite-facet shear and the same original routed/image
meshes.  The only numerical input is an arbitrary positive requested
Euclidean vector budget.  All Lipschitz, full-contact, projected-facet,
normal-coordinate and complete-trial facts are outputs.  No positive
compression width occurs in the construction. -/
theorem constantNetwork_actual_facet_shear
    (hQ : ∀ a, Prod.fst '' Q.carrier a ⊆ P.flat a) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ L : ℝ≥0,
    ∃ hLip : LipschitzWith L (NodalShear.coefficient T.physicalFrame
      (sourcePhysicalNormal n) (⋃ a, T.physicalCarrier a)),
    ∃ v : Z n, ‖physicalShearVector v‖ < ρ ∧
    ∃ hsmall : L*‖physicalShearVector v‖₊ < 1,
      let F := LocalizedShear.homeomorph
        (NodalShear.coefficient T.physicalFrame (sourcePhysicalNormal n)
          (⋃ a, T.physicalCarrier a)) (physicalShearVector v) hLip hsmall
      ∃ ha : IsFaceAffine T.physicalFrame F,
        EqOn F id T.physicalBoundary.space ∧
        F '' (T.physicalDomain : Set (E (n+2)))=(T.physicalDomain : Set (E (n+2))) ∧
        (∀ x, p.normalCoordinate (F x)=p.normalCoordinate x) ∧
        (∀ a, F '' P.physicalConstantOpen a=P.physicalConstantOpen a) ∧
        P.physicalFull ∘ F=P.physicalFull ∧ P.physicalFull ∘ F.symm=P.physicalFull ∧
        ∃ S : RoutedNetworks p G, ∃ N' : RoutedNetworkMesh p G S,
          N'.ambientComplex=piecewiseAffineComplexImage T.physicalFrame F F.injective ha ∧
          (∀ a, (S.region a : Set (E (n+2)))=F '' interior (T.physicalCarrier a)) ∧
          (∀ a f, f ∈ (N'.networkComplex a).faces → f.card=n+2 →
            (interior (p.tangentialProjection ''
              convexHull ℝ (f : Set (E (n+2))))).Nonempty) := by
  obtain ⟨R,N,hambient,hclosure,_hnetwork⟩ := constantNetwork_original_routed_mesh G T
  obtain ⟨L,hLip,hfamily⟩ := T.physical_shear_family
  let U : Set (Z n) := {v | (L : ℝ)*‖physicalShearVector v‖ < 1 ∧
    ‖physicalShearVector v‖ < ρ}
  have hcontinuous : Continuous (fun v : Z n => ‖physicalShearVector v‖) :=
    (physicalShearVectorLinear n).continuous.norm
  have hU : IsOpen U :=
    (isOpen_lt (continuous_const.mul hcontinuous) continuous_const).inter
      (isOpen_lt hcontinuous continuous_const)
  have hzero : (0 : Z n) ∈ U := by
    change (L : ℝ)*‖physicalShearVector (0 : Z n)‖ < 1 ∧
      ‖physicalShearVector (0 : Z n)‖ < ρ
    simpa only [← physicalShearVectorLinear_apply,map_zero,norm_zero,mul_zero] using
      (show (0 : ℝ) < 1 ∧ 0 < ρ from ⟨by norm_num,hρ⟩)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hzero)
  obtain ⟨v,hv,hfacets⟩ := exists_small_complexFacet_shear p T.physicalFrame
    T.physicalFrame_finite hδ
  have hvU : v ∈ U := hball (by simpa only [mem_ball,dist_zero_right] using hv)
  have hsmall : L*‖physicalShearVector v‖₊ < 1 := by exact_mod_cast hvU.1
  let F := LocalizedShear.homeomorph
    (NodalShear.coefficient T.physicalFrame (sourcePhysicalNormal n)
      (⋃ a, T.physicalCarrier a)) (physicalShearVector v) hLip hsmall
  obtain ⟨ha,hfix,hframe,hnormal,_hthin,hUimage,hforward,hinverse⟩ :=
    hfamily (physicalShearVector v) hsmall
  have hnv : sourcePhysicalNormal n (physicalShearVector v)=0 := by
    rw [constantNetwork_original_normal (p := p)]
    exact physicalShearVector_normal p v
  have hn : ∀ x, sourcePhysicalNormal n (F x)=sourcePhysicalNormal n x := hnormal hnv
  obtain ⟨S,_hslab,hS⟩ := constantNetwork_sheared_routed_exists G T hQ R hclosure F
    hframe hfix hn hUimage
  have haN : IsFaceAffine N.ambientComplex F := by simpa only [hambient] using ha
  let N' := N.transport F S hS haN
  refine ⟨L,hLip,v,hvU.2,hsmall,ha,hfix,hframe,?_,hUimage,hforward,hinverse,S,N',?_,?_,?_⟩
  · intro x
    simpa only [constantNetwork_original_normal (p := p)] using hn x
  · change piecewiseAffineComplexImage N.ambientComplex F F.injective haN=
      piecewiseAffineComplexImage T.physicalFrame F F.injective ha
    simp only [hambient]
  · intro a
    rw [hS a,← hclosure a,N.region_regularOpen a]
  · intro a f hf hc
    change f ∈ (piecewiseAffineComplexImage (N.networkComplex a) F F.injective
      (haN.mono (N.network_le a))).faces at hf
    obtain ⟨g,hg,rfl⟩ := hf
    rw [Finset.card_image_of_injective _ F.injective] at hc
    have hgF : g ∈ T.physicalFrame.faces := by
      rw [← hambient]
      exact N.network_le a hg
    have heq : EqOn F (physicalThinShearLinearEquiv v)
        (convexHull ℝ (g : Set (E (n+2)))) := by
      apply localizedShear_eq_physicalThinShear_on p _ hLip v hsmall
      intro x hx
      have he := constantNetwork_coefficient_on_original_network G T R N hambient hclosure a
        ((N.networkComplex a).convexHull_subset_space hg hx)
      exact he.trans (constantNetwork_original_normal (p := p) x)
    rw [(haN.mono (N.network_le a)).hull_image hg,heq.image_eq]
    exact hfacets g hgF hc

end RitzPk.Completion.HighDim
