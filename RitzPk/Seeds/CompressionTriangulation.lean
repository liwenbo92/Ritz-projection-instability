import RitzPk.Seeds.CompressionPartition
import RitzPk.Geometry.AffineExpressionTriangulation

noncomputable section
set_option autoImplicit false
namespace RitzPk.PacketPacking
open Set AffineExpressions RitzMain.Geometry.Collar
open scoped Classical

/-- The root first-coordinate projection together with the selected
second-coordinate affine expression yields an actual affine map. -/
def compressionPiece (p : ℕ) (a : Form (Ambient p)) : Ambient p →ᵃ[ℝ] Ambient p where
  toFun x := (x.1,a.eval x)
  linear := (LinearMap.fst ℝ (Z p) ℝ).prod a.lin.toLinearMap
  map_vadd' x v := by
    ext j <;> simp [Form.eval,add_assoc,add_left_comm,add_comm]

@[simp] theorem compressionPiece_apply (p : ℕ) (a : Form (Ambient p)) (x : Ambient p) :
    compressionPiece p a x=(x.1,a.eval x) := rfl

theorem ambientCompression_triangulation (p M : ℕ) (A : Z p) (a₀ r₀ : ℝ)
    (extra : Finset (Form (Ambient p) × Form (Ambient p))) {P : Set (Ambient p)}
    (hP : ∃ V : Finset (Ambient p),convexHull ℝ (V:Set (Ambient p))=P) :
    ∃ C : Set (Set (Ambient p)), C.Finite ∧ ⋃₀ C=P ∧
      ∃ L : _root_.Geometry.SimplicialComplex ℝ (Ambient p),
        L.space=P ∧ L.faces.Finite ∧
        (∀ F∈C,(restrictComplex L F).space=F) ∧
        (∀ s∈L.faces,∃ F∈C,convexHull ℝ (s:Set (Ambient p))⊆F) ∧
        (∀ s∈L.faces,∀ h : ℝ,∃ g : Ambient p →ᵃ[ℝ] Ambient p,
          ∀ x∈convexHull ℝ (s:Set (Ambient p)),
            (x.1,ScaleCompression.phi (ambientRadius p M A a₀ r₀ x.1) h x.2)=g x) ∧
        (∀ s∈L.faces,∀ q∈extra,UniformComparison (convexHull ℝ (s:Set (Ambient p))) q) := by
  obtain ⟨C,hC,hcov,hcells,hinter,hpieces,hextra⟩ := ambientCompression_partition p M A a₀ r₀ extra hP
  obtain ⟨L,hL,hLf,hLcell,hLsub⟩ := exists_arrangement_triangulation C hC
    (fun F hF=>(hcells F hF).1) (fun F hF=>(hcells F hF).2.2.2) hinter
  refine ⟨C,hC,hcov,L,hL.trans hcov,hLf,hLcell,hLsub,?_,?_⟩
  · intro s hs h
    obtain ⟨F,hF,hsF⟩:=hLsub s hs
    obtain ⟨a,ha⟩:=hpieces F hF h
    refine ⟨compressionPiece p a,?_⟩
    intro x hx
    rw [compressionPiece_apply,ha x (hsF hx)]
  · intro s hs q hq
    obtain ⟨F,hF,hsF⟩:=hLsub s hs
    rcases hextra F hF q hq with h|h
    · exact Or.inl (fun x hx=>h x (hsF hx))
    · exact Or.inr (fun x hx=>h x (hsF hx))

end RitzPk.PacketPacking
