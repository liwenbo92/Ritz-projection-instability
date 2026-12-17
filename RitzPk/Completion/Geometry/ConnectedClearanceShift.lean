import RitzPk.Completion.Geometry.UnboundedClearanceHierarchy

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

namespace UnboundedClearanceHierarchy
variable (Q : UnboundedClearanceHierarchy Ω)

def finiteShift (N : ℕ) : UnboundedClearanceHierarchy Ω where
  reference := Q.reference
  center := Q.center
  centerInside := Q.centerInside
  start := Q.start+Q.skip*N
  skip := Q.skip
  skip_pos := Q.skip_pos
  skipMaximum := Q.skipMaximum
  skipCore := Q.skipCore
  domainNonempty := by
    intro n
    have h := Q.domainNonempty (N+n)
    simpa only [linearLevel,Nat.mul_add,Nat.add_assoc] using h

theorem finiteShift_level (N n : ℕ) : (Q.finiteShift N).level n=Q.level (N+n) := by
  simp only [level,finiteShift,linearLevel,Nat.mul_add,Nat.add_assoc]

theorem finiteShift_domain (N n : ℕ) :
    (Q.finiteShift N).domain n=Q.domain (N+n) := by
  change Q.reference.domain Ω Q.center ((Q.finiteShift N).level n)=_
  rw [Q.finiteShift_level]
  rfl

theorem finiteShift_scale (N n : ℕ) :
    (Q.finiteShift N).scale n=Q.scale (N+n) := by
  change dyadic ((Q.finiteShift N).level n)=_
  rw [Q.finiteShift_level]
  rfl

theorem finiteShift_shape (N : ℕ) : (Q.finiteShift N).shape=Q.shape := rfl

end UnboundedClearanceHierarchy
end RitzPk.Completion.Geometry
