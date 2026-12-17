import RitzPk.ChartV9Ambient
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.ChartsV09
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzPk.Completion.Geometry
open scoped Classical

theorem lemma_7_1 {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    ∃ (W : Ambient Ω) (R : FixedRealization Ω)
      (e : Fin R.mesh.n ≃ simplicialTopCells W.mesh.complex),
      ∀ i, (R.mesh.T i).refCell = simplicialTopCellHull W.mesh.complex (e i) ∧
        (R.mesh.T i).forward = W.F ∧ (R.mesh.T i).cell = W.F '' (R.mesh.T i).refCell := by
  obtain ⟨W⟩ := lipschitz hd hΩ hne hLip
  obtain ⟨z,r,hr,hz,_⟩ := W.fixed
  have hn : (W.D : Set (E d)).Nonempty := ⟨z,hz (mem_ball_self hr)⟩
  let P : ∀ s : simplicialTopCells W.mesh.complex,
      CellwiseLift.Chart 0 W.F (simplicialTopCellHull W.mesh.complex s) :=
    fun _ => ⟨W.F,univ,isOpen_univ,subset_univ _,
      contDiffOn_zero.mpr W.F.continuous.continuousOn,fun _ _ => rfl⟩
  exact ⟨W,CellwiseLift.fixed W.mesh hn W.F W.onto W.lip W.back P,
    (CellwiseLift.enumeration W.mesh).2,fun _ => ⟨rfl,rfl,rfl⟩⟩

end RitzPk.Completion.Public.ChartsV09
