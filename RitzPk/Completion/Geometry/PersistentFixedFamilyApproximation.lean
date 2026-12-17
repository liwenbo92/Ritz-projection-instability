import RitzPk.Completion.Core.PersistentFixedFamily
import RitzPk.Completion.Geometry.PersistentFixedApproximation

/-!
# Same-family approximation and convergence for a selected history

The raw geometric realization and selected returned mesh are identified
literally. Uniform shape of its actual reference simplices and the already
proved physical fineness feed the genuine interpolation producer. This
closes the analytic assembly for any constructed persistent raw history;
it does not manufacture the history or its fresh certificates.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.PersistentFixed.Selected
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open scoped Topology

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {R : FixedRealization Ω} {C : Constants Ω} {start : ℕ}
  {hd : 2≤d} {ell Λ ν : ℝ}

/-- The actual returned maximum diameter is also the raw geometric
maximum; no independent or unrelated background mesh is substituted. -/
theorem raw_maximum_tends (S : Selected R k C start hd ell Λ ν)
    (raw : ℕ→Geometry.PersistentFixed.RawSubdivision R)
    (sameMesh : ∀J,(raw J).mesh=S.history.mesh J) :
    Tendsto (fun J=>(raw J).mesh.maxDiameter) atTop (𝓝 0) := by
  have he : (fun J=>(raw J).mesh.maxDiameter)=
      (fun J=>(S.family.stage J).maximum) := by
    funext J
    rw [S.stage_eq J,sameMesh J]
    rfl
  rw [he]
  exact S.family.maximumTendsToZero

/-- A produced raw history with a genuine uniform reference shape bound
has all-later approximation and both convergences on the same sequence.
The derivative and dominated-convergence proofs are invoked here, so no
approximation conclusion is an extra premise of this assembler. -/
theorem convergence_of_raw (S : Selected R k C start hd ell Λ ν)
    (raw : ℕ→Geometry.PersistentFixed.RawSubdivision R)
    (sameMesh : ∀J,(raw J).mesh=S.history.mesh J)
    {κ : ℝ} (hκ : 0<κ)
    (hshape : ∀J a,0<physicalInradius ((raw J).mesh.T a).refCell ∧
      diam ((raw J).mesh.T a).refCell /
        physicalInradius ((raw J).mesh.T a).refCell≤κ)
    (hk : 1≤k) :
    S.family.H01Approximation ∧ S.family.GradientConverges ∧ S.family.H01Converges := by
  apply S.convergence_of_allLater
  intro u ε hε
  filter_upwards [Geometry.PersistentFixed.allLater_H01Approximation
    (by omega : 0<d) R raw hκ hshape (S.raw_maximum_tends raw sameMesh) k hk u ε hε]
    with J hJ
  rw [← sameMesh J]
  exact hJ

/-- Optional final affine reference reparametrization or further full
subdivision retains the same actual approximants. This does not assert
that an independently selected canonical dyadic mesh is included. -/
theorem convergence_of_raw_subdivision (S : Selected R k C start hd ell Λ ν)
    (raw : ℕ→Geometry.PersistentFixed.RawSubdivision R)
    {κ : ℝ} (hκ : 0<κ)
    (hshape : ∀J a,0<physicalInradius ((raw J).mesh.T a).refCell ∧
      diam ((raw J).mesh.T a).refCell /
        physicalInradius ((raw J).mesh.T a).refCell≤κ)
    (hfine : Tendsto (fun J=>(raw J).mesh.maxDiameter) atTop (𝓝 0))
    (refinement : ∀J,MappedSubdivision (fun _=>k) (raw J).mesh.T
      (fun _=>k) (S.history.mesh J).T) (hk : 1≤k) :
    S.family.H01Approximation ∧ S.family.GradientConverges ∧ S.family.H01Converges :=
  S.convergence_of_allLater (Geometry.PersistentFixed.allLater_H01Approximation_of_subdivision
    (by omega : 0<d) R raw hκ hshape hfine S.history.mesh k hk refinement)

end RitzPk.Completion.PersistentFixed.Selected
