import RitzPk.Completion.Public.RegularTransportData
import RitzPk.Completion.Geometry.HostChartTransport

/-! The H01 operator stays fixed when the degree changes. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal Classical
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {M N Q : MappedMesh Ω}

namespace TransportedMeshRefinement
variable {f g : E d → E d}

def refl (M : MappedMesh Ω) : TransportedMeshRefinement M M id where
  parent := id
  reference _ := AffineMap.id ℝ (E d)
  referenceInto _ := fun _ hx => hx
  forwardIdentity _ := fun _ _ => rfl
  parentCover j := by simp

def trans (S : TransportedMeshRefinement M N f)
    (T : TransportedMeshRefinement N Q g) :
    TransportedMeshRefinement M Q (g ∘ f) where
  parent i := S.parent (T.parent i)
  reference i := (S.reference (T.parent i)).comp (T.reference i)
  referenceInto i := (S.referenceInto (T.parent i)).comp (T.referenceInto i)
  forwardIdentity i := by
    intro x hx
    exact (T.forwardIdentity i hx).trans
      (congrArg g (S.forwardIdentity (T.parent i) (T.referenceInto i hx)))
  parentCover j := by
    rw [Set.image_comp,S.parentCover]
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hy
      obtain ⟨hij,hyi⟩ := mem_iUnion.mp hi
      have hy' : g y ∈ g '' (N.T i).cell := mem_image_of_mem _ hyi
      rw [T.parentCover] at hy'
      obtain ⟨l,hl⟩ := mem_iUnion.mp hy'
      obtain ⟨hli,hyl⟩ := mem_iUnion.mp hl
      exact mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨(congrArg S.parent hli).trans hij,hyl⟩⟩
    · intro hx
      obtain ⟨l,hl⟩ := mem_iUnion.mp hx
      obtain ⟨hlj,hxl⟩ := mem_iUnion.mp hl
      have ht : x ∈ g '' (N.T (T.parent l)).cell := by
        rw [T.parentCover]
        exact mem_iUnion.mpr ⟨l,mem_iUnion.mpr ⟨rfl,hxl⟩⟩
      obtain ⟨y,hy,rfl⟩ := ht
      exact ⟨y,mem_iUnion.mpr ⟨T.parent l,mem_iUnion.mpr ⟨hlj,hy⟩⟩,rfl⟩

theorem inverse_coordinates (S : TransportedMeshRefinement M N f)
    (h : Function.LeftInverse g f) (j : Fin N.n) {x : E d} (hx : x ∈ (N.T j).cell) :
    g x ∈ (M.T (S.parent j)).cell ∧
      (M.T (S.parent j)).inverse (g x) = S.reference j ((N.T j).inverse x) := by
  have hy := (N.T j).mapsInverse hx
  have he : (N.T j).forward ((N.T j).inverse x) =
      f ((M.T (S.parent j)).forward (S.reference j ((N.T j).inverse x))) :=
    S.forwardIdentity j hy
  rw [(N.T j).rightInverse hx] at he
  have he' : g x = (M.T (S.parent j)).forward (S.reference j ((N.T j).inverse x)) :=
    (congrArg g he).trans (h _)
  rw [he']
  have hz := S.referenceInto j hy
  exact ⟨(M.T (S.parent j)).mapsForward hz,(M.T (S.parent j)).leftInverse hz⟩

end TransportedMeshRefinement

namespace RegularTransfer
variable {k : ℕ} {L : ℝ≥0}

theorem ae_inverse (T : FullSpaceTransport M N k) (hL : LipschitzWith L T.forward)
    {p : E d → Prop} (h : ∀ᵐ x ∂volume, p x) : ∀ᵐ y ∂volume, p (T.inverse y) := by
  apply ae_iff.mpr
  apply measure_mono_null _ (Geometry.Host.lipschitzOn_image_null hL.lipschitzOnWith (ae_iff.mp h))
  exact fun y hy => ⟨T.inverse y,hy,T.forward_inverse y⟩

def changeDegree (T : FullSpaceTransport M N k)
    (S : TransportedMeshRefinement M N T.forward) (hL : LipschitzWith L T.forward)
    (r : ℕ) : FullSpaceTransport M N r where
  map := T.map
  forward := T.forward
  inverse := T.inverse
  forward_inverse := T.forward_inverse
  inverse_forward := T.inverse_forward
  representation := T.representation
  full_inclusion := by
    intro u
    apply (mem_fullMappedP_iff Ω (fun _ => r) N.T (T.map u.val)).mpr
    intro j
    obtain ⟨a,ha⟩ := (mem_fullMappedP_iff Ω (fun _ => r) M.T u.val).mp u.property (S.parent j)
    have hp : (fun y => evalPolynomial a (S.reference j y)) ∈ totalDegreeSpace d r :=
      totalDegree_comp_affine ⟨a,rfl⟩ (S.reference j)
    obtain ⟨b,hb⟩ := (mem_totalDegreeSpace_iff _).mp hp
    refine ⟨b,(ae_restrict_iff' (N.T j).compactCell.measurableSet).mpr ?_⟩
    have hc := (ae_restrict_iff' (M.T (S.parent j)).compactCell.measurableSet).mp ha
    filter_upwards [T.representation u.val,ae_inverse T hL hc] with x hx hxc
    intro hxj
    obtain ⟨hi,he⟩ := S.inverse_coordinates T.inverse_forward j hxj
    -- The parent representative is evaluated at the inverse point.
    -- Only the final coordinate substitution is a pointwise identity.
    refine (hx.trans (hxc hi)).trans ?_
    change evalPolynomial a ((M.T (S.parent j)).inverse (T.inverse x)) =
      evalPolynomial b ((N.T j).inverse x)
    rw [he]
    exact (congrFun hb ((N.T j).inverse x)).symm

def comp (T : FullSpaceTransport N Q k) (S : FullSpaceTransport M N k)
    (hL : LipschitzWith L T.forward) : FullSpaceTransport M Q k where
  map := T.map.comp S.map
  forward := T.forward ∘ S.forward
  inverse := S.inverse ∘ T.inverse
  forward_inverse x := by simp only [Function.comp_apply,S.forward_inverse,T.forward_inverse]
  inverse_forward x := by simp only [Function.comp_apply,T.inverse_forward,S.inverse_forward]
  representation u := by
    filter_upwards [T.representation (S.map u),ae_inverse T hL (S.representation u)] with x h₁ h₂
    exact h₁.trans h₂
  full_inclusion u := T.full_inclusion ⟨S.map u.val,S.full_inclusion u⟩

def ambient (T : FullSpaceTransport M N k) (hL : LipschitzWith L T.forward)
    (hI : LipschitzWith L T.inverse) : E d ≃ₜ E d where
  toFun := T.forward
  invFun := T.inverse
  left_inv := T.inverse_forward
  right_inv := T.forward_inverse
  continuous_toFun := hL.continuous
  continuous_invFun := hI.continuous

end RegularTransfer
end RitzPk.Completion.Public
