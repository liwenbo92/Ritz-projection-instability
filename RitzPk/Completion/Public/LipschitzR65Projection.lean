import RitzPk.Completion.Public.LipschitzR65Cut

/-! The projection proof shared with the moving result also retains the
pivot. No second physical order is chosen. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry FixedFlowHeight QualitativeFlow

theorem cut_chain {n m : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
    {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}
    {b c : AffineBasis (Fin (n+2)) ℝ (E (n+1))} {f : E (n+1) → E (n+1)}
    (s : InitialStair P Q 0 b f) (h : Chain b m c) :
    ∃ e : Cut P Q m, e.Represents c f := by
  obtain ⟨b₀,u,g,p,h₀,ht,hf⟩ := s
  have full : Chain b₀ m c := by simpa only [Nat.zero_add] using h₀.append h
  obtain ⟨N,hN,⟨⟨v,σ⟩,had⟩,he,rfl⟩ := full.product
  subst N
  obtain ⟨F,M,j,r,htime,heq⟩ := InitialStair.projection_data ht b₀ p hf v σ had
  exact ⟨⟨F,M,j,r,htime⟩,heq⟩

end RitzPk.Completion.Public.Annular
