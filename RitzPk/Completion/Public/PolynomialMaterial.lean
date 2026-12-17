import RitzPk.Completion.Public.PolynomialTwoClocks
import RitzPk.Completion.Public.PolynomialReconstruction
import RitzPk.Completion.Public.PolynomialConstruction
import RitzPk.Completion.Public.PolynomialVolumeConstruction
/-! P10. One reference, one dilation, and one geometry clock, selected
before solution degree and grading. Both public options depend on the
same fixed-domain grid theorem. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set Filter Metric MeasureTheory
open scoped Topology Classical ENNReal Distributions NNReal

variable {d k q start gap : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
  {err : ℝ → ℝ} {H : PersistentHistoryConstants d k} {C : StructuralConstants d B}
  {W : Levels q err start gap} {β : ℝ}

/-- A sufficient common construction for P04, P06, P09 and
both P10 consumers. The three derivatives-to-clock deductions are in
PolynomialCommonVolume. The volume and jet transfer use the
projected reconstruction. Twin supplies the balanced histories. -/
theorem common_volume_exists (hd : 2 ≤ d) (hq : 1 ≤ q) (P : BoundaryPresentation Ω q)
    (joins : P.MixedJoins q) (hne : (Ω : Set (E d)).Nonempty)
    (seeds : ∀ k : ℕ, 1 ≤ k → Nonempty (EnclosedSeed d k)) :
    Nonempty (CommonVolume P joins) := by
  cases d with
  | zero => omega
  | succ n =>
    obtain ⟨B,hΩ,hb,hbuf⟩ := NodalImage.buffer_exists P.realization.mesh.bounded
    obtain ⟨T,reg,⟨tr⟩⟩ := projected_reconstruction hd hq P hne
    exact common_volume_of_grids (D := 1) hd hq joins T (fun i => Classical.choice (reg i))
      tr hΩ hb hbuf le_rfl (realized_grids T hd hΩ _ seeds)

/-- Retain the original P10 interface. The geometry is shared, the
pre-grading clock still requires every exponent on this single P. -/
theorem persistent_material_exists (hd : 2 ≤ d) (hq : 1 ≤ q) (P : BoundaryPresentation Ω q)
    (hP : P.HolderBelowOne) (joins : P.MixedJoins q) (hne : (Ω : Set (E d)).Nonempty)
    (seeds : ∀ k : ℕ, 1 ≤ k → Nonempty (EnclosedSeed d k)) :
    Nonempty (Prepared P joins) := by
  obtain ⟨U⟩ := common_volume_exists hd hq P joins hne seeds
  exact ⟨U.prepare hP⟩

end RitzPk.Completion.Public.PolynomialHistory
