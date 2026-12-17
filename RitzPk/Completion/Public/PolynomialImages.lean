import RitzPk.Completion.Core.PolynomialGeometry
import RitzPk.Completion.Geometry.HostNullTransport

/-! Two consequences of the same physical ambient map on moving domains. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev Set Metric MeasureTheory
open scoped NNReal

variable {d : ℕ}

/-- Null exceptional sets for pullback by the inverse are contained in
forward images. The residual bound gives the required forward Lipschitz
constant for the map already carried by the full-space transport. -/
theorem pullback_of_residual {D D' : TopologicalSpace.Opens (E d)}
    {M : MappedMesh D} {N : MappedMesh D'} {k : ℕ} (T : FullSpaceTransport M N k)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x y, dist (T.forward x-x) (T.forward y-y) ≤ b * dist x y)
    (f g : E d → ℝ) (he : f =ᵐ[volume] g) :
    f ∘ T.inverse =ᵐ[volume] g ∘ T.inverse := by
  let K : ℝ≥0 := ⟨b,hb⟩
  have hr : LipschitzWith K (fun x => T.forward x - x) := by
    apply LipschitzWith.of_dist_le_mul
    exact h
  have hF : LipschitzWith (K+1) T.forward := by
    have hsum : LipschitzWith (K+1) (fun x => (T.forward x - x) + x) :=
      hr.add LipschitzWith.id
    simpa only [sub_add_cancel] using hsum
  have hbad : volume {x | ¬ f x = g x} = 0 := ae_iff.mp he
  have him := Geometry.Host.lipschitzOn_image_null hF.lipschitzOnWith hbad
  apply ae_iff.mpr
  apply measure_mono_null _ him
  exact fun y hy => ⟨T.inverse y,hy,T.forward_inverse y⟩

/-- The two directed distances use the same paired points x and F x.
The proof also covers the empty set. -/
theorem boundary_closure_rates {D D' : TopologicalSpace.Opens (E d)}
    (F : E d ≃ₜ E d) (hF : F '' (D : Set (E d)) = (D' : Set (E d)))
    {b : ℝ} (hb : 0 ≤ b) (h : ∀ x, dist (F x) x ≤ b) :
    hausdorffDist (frontier (D' : Set (E d))) (frontier (D : Set (E d))) ≤ b ∧
    hausdorffDist (closure (D' : Set (E d))) (closure (D : Set (E d))) ≤ b := by
  have him (S : Set (E d)) : hausdorffDist (F '' S) S ≤ b := by
    apply hausdorffDist_le_of_infDist hb
    · rintro _ ⟨x,hx,rfl⟩
      exact (infDist_le_dist_of_mem hx).trans (h x)
    · intro x hx
      have hd : dist x (F x) ≤ b := (dist_comm x (F x)).trans_le (h x)
      exact (infDist_le_dist_of_mem (mem_image_of_mem F hx)).trans hd
  rw [← hF,← F.image_frontier,← F.image_closure]
  exact ⟨him _,him _⟩

end RitzPk.Completion.Public.PolynomialHistory
