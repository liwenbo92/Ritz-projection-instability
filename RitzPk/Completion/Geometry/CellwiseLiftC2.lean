import RitzPk.Completion.Geometry.CellwiseLift

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.CellwiseLift
open RitzMain.Analysis.Sobolev Set
open scoped NNReal Classical Topology

variable {d : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

/-- Preserve an ambient second-order extension on each entire reference
simplex. The public boundary realization itself records only C¹ inside. -/
def Chart2 (T : MappedCell d) : Prop :=
  ∃ g : E d → E d, (∀ x ∈ T.refCell, ContDiffAt ℝ 2 g x) ∧ EqOn g T.forward T.refCell

theorem open_C2 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → E d} {S : Set X} (h : ∀ x ∈ S, ContDiffAt ℝ 2 g x) :
    ∃ V : Set X, IsOpen V ∧ S ⊆ V ∧ ContDiffOn ℝ 2 g V := by
  let V := {x | ContDiffAt ℝ 2 g x}
  have hopen : IsOpen V := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    exact (show ContDiffAt ℝ 2 g x from hx).eventually
      (fun heq => ENat.ofNat_ne_top 2 (WithTop.coe_injective heq))
  exact ⟨V,hopen,fun x hx => h x hx,fun x hx =>
    (show ContDiffAt ℝ 2 g x from hx).contDiffWithinAt⟩

theorem affine_C2 (a : E d →ᵃ[ℝ] E d) : ContDiff ℝ 2 (a : E d → E d) := by
  have eq : (a : E d → E d) = fun x => a.linear.toContinuousLinearMap x + a 0 := a.decomp
  rw [eq]
  exact a.linear.toContinuousLinearMap.contDiff.add contDiff_const

/-- Preserve the actual order-two volume field on these very same cells. -/
def Volume2 (R : BoundaryRegularRealization Ω 2) : Prop :=
  ∀ i, Nonempty (RegularCellExtension (R.mesh.T i) 2)

theorem Volume2.charts {R : BoundaryRegularRealization Ω 2} (h : Volume2 R)
    (i : Fin R.mesh.n) : Chart2 (R.mesh.T i) := by
  obtain ⟨e⟩ := h i
  have hf : ContDiffOn ℝ 2 (R.mesh.T i).forward e.neighborhood := by simpa using e.regular
  exact ⟨(R.mesh.T i).forward,fun _ hx => hf.contDiffAt (e.neighborhood_open.mem_nhds (e.contains hx)),fun _ _ => rfl⟩

/-- The reference correspondence is explicit even after hiding the construction. -/
structure RealizedBy (R : BoundaryRegularRealization Ω 2) (M : BoundaryFittedMesh D)
    (F : E d ≃ₜ E d) : Prop where
  volume2 : Volume2 R
  forward : ∀ i, EqOn (R.mesh.T i).forward F (R.mesh.T i).refCell
  hits : ∀ s, ∃ i, (R.mesh.T i).refCell = simplicialTopCellHull M.complex s

/-- The protected neighborhood is in physical space. Its preimages lie
on the exact identity parts of the charts. -/
def ProtectedBall (R : BoundaryRegularRealization Ω 2) : Prop :=
  ∃ (p : E d) (r : ℝ), 0 < r ∧ Metric.ball p r ⊆ (Ω : Set (E d)) ∧
    ∀ i, ∀ x ∈ (R.mesh.T i).refCell, (R.mesh.T i).forward x ∈ Metric.ball p r →
      (R.mesh.T i).forward x = x

theorem boundary_realization_C2 (M : BoundaryFittedMesh D)
    (hne : (D : Set (E d)).Nonempty)
    (hreg : (D : Set (E d)) = interior (closure (D : Set (E d))))
    (F : E d ≃ₜ E d) (hF : F '' (D : Set (E d)) = (Ω : Set (E d)))
    {K J : ℝ≥0} (hK : LipschitzWith K F) (hJ : LipschitzWith J F.symm)
    (hext : ∀ s : simplicialTopCells M.complex, ∃ (g : E d → E d) (U : Set (E d)),
      IsOpen U ∧ simplicialTopCellHull M.complex s ⊆ U ∧
      ContDiffOn ℝ 2 g U ∧ EqOn g F (simplicialTopCellHull M.complex s)) :
    ∃ R : BoundaryRegularRealization Ω 2, RealizedBy R M F := by
  choose g U ho hu hg he using hext
  let P : ∀ s : simplicialTopCells M.complex, Chart 2 F (simplicialTopCellHull M.complex s) :=
    fun s => ⟨g s,U s,ho s,hu s,by simpa using hg s,he s⟩
  refine ⟨build M hne F hF hK hJ P (by norm_num) (regular_image F hF hreg),?_⟩
  refine ⟨fun i => ⟨(volume M hne F hF hK hJ P (by norm_num)).regularCell i⟩,
    agrees M hne F hF hK P,?_⟩
  intro s
  refine ⟨(enumeration M).2.symm s,?_⟩
  change simplicialTopCellHull M.complex ((enumeration M).2 ((enumeration M).2.symm s)) = _
  rw [Equiv.apply_symm_apply]

end RitzPk.Completion.Geometry.CellwiseLift
