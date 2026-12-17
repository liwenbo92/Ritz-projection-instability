import RitzPk.Completion.Geometry.FaithfulLiftMesh

/-!
# Exact equality of the lifted and computed full spaces

The same polynomial coefficients work on each pair of corresponding
closed cells in either direction. No statement identifies the two
isotropic Ritz operators. This construction works for all k at once.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.FaithfulLift
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped NNReal Classical

variable {d n : ℕ} {Ω D : TopologicalSpace.Opens (E d)}

theorem tile_iff (M : BoundaryFittedMesh D) (s : simplicialTopCells M.complex)
    (e : E d ≃ₜ E d) {K : ℝ≥0} (hf : LipschitzWith K e) (hg : LipschitzWith K e.symm)
    (u : H01 Ω) (v : H01 D)
    (hv : H01_value D v =ᵐ[volume] (H01_value Ω u) ∘ (e.symm : E d → E d))
    {k : ℕ} (c : Coefficients d k) :
    (H01_value Ω u =ᵐ[volume.restrict (tile M e s).cell] (tile M e s).physicalPolynomial c) ↔
    (H01_value D v =ᵐ[volume.restrict (simplicialTopCellHull M.complex s)] evalPolynomial c) := by
  constructor
  · intro h
    have h' := Host.chart_ae_forward (tile M e s)
      (show LipschitzOnWith K (tile M e s).inverse (tile M e s).cell from hf.lipschitzOnWith) h
    filter_upwards [ae_restrict_of_ae hv,h'] with x hx hx'
    change H01_value Ω u (e.symm x) = evalPolynomial c (e (e.symm x)) at hx'
    rw [e.apply_symm_apply] at hx'
    exact hx.trans hx'
  · intro h
    have h' := Host.chart_ae_inverse (tile M e s)
      (show LipschitzOnWith K (tile M e s).forward (tile M e s).refCell from hg.lipschitzOnWith) h
    filter_upwards [ae_restrict_of_ae (ae_symm e.symm hg hv),h'] with x hx hx'
    change H01_value D v (e x) = H01_value Ω u (e.symm (e x)) at hx
    rw [e.symm_apply_apply] at hx
    exact hx.symm.trans hx'

theorem mesh_iff (M : BoundaryFittedMesh D) (q : Fin n ≃ simplicialTopCells M.complex)
    (hn : 0 < n) (hΩ : Bornology.IsBounded (Ω : Set (E d)))
    (e : E d ≃ₜ E d) (he : e '' (Ω : Set (E d)) = (D : Set (E d)))
    {K : ℝ≥0} (hf : LipschitzWith K e) (hg : LipschitzWith K e.symm)
    (k : ℕ) (u : H01 Ω) :
    u ∈ ((mesh M q hn hΩ e he hg).pkStage k).V ↔
      equiv e he hf hg u ∈ simplicialFullPk D k M.complex := by
  change (u ∈ fullMappedP Ω (fun _ => k) (fun i : Fin n => tile M e (q i))) ↔
    equiv e he hf hg u ∈ fullAffineP D (fun _ => k) (simplicialTopCellHull M.complex)
      (simplicialTopCellHull_measurableSet M.complex) (simplicialTopCellHull_isBounded M.complex)
  rw [mem_fullMappedP_iff,mem_fullAffineP_iff]
  constructor
  · intro hu s
    obtain ⟨i,rfl⟩ := q.surjective s
    obtain ⟨c,hc⟩ := hu i
    exact ⟨c,(tile_iff M (q i) e hf hg u _ (equiv_value e he hf hg u) c).mp hc⟩
  · intro hu i
    obtain ⟨c,hc⟩ := hu (q i)
    exact ⟨c,(tile_iff M (q i) e hf hg u _ (equiv_value e he hf hg u) c).mpr hc⟩

theorem exists_lift_compatible (M : BoundaryFittedMesh D)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (D : Set (E d)).Nonempty)
    (e : E d ≃ₜ E d) (he : e '' (Ω : Set (E d)) = (D : Set (E d))) {L : ℝ}
    (hL : 0 < L) (hf : ∀ x y, dist (e x) (e y) ≤ L*dist x y)
    (hg : ∀ x y, dist (e.symm x) (e.symm y) ≤ L*dist x y) :
    ∃ N : MappedMesh Ω, ∃ A : H01 Ω ≃L[ℝ] H01 D,
      N.FaceToFace ∧ N.CompatibleMaps ∧ N.BoundaryFitted ∧
      (∀ u, H01_value D (A u) =ᵐ[volume] (H01_value Ω u) ∘ (e.symm : E d → E d)) ∧
      (∀ v, H01_value Ω (A.symm v) =ᵐ[volume] (H01_value D v) ∘ (e : E d → E d)) ∧
      ∀ (k : ℕ) (u : H01 Ω), u ∈ (N.pkStage k).V ↔ A u ∈ simplicialFullPk D k M.complex := by
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite _ M.finite_faces).fintype
  let q := (Fintype.equivFin (simplicialTopCells M.complex)).symm
  obtain ⟨x,hx⟩ := hne
  obtain ⟨s,_⟩ := mem_iUnion.mp
    (simplicialTopCellHull_cover D M.complex M.finite_faces M.carrier_eq hx)
  have hn : 0 < Fintype.card (simplicialTopCells M.complex) := Fintype.card_pos_iff.mpr ⟨s⟩
  have hf' : LipschitzWith ⟨L,hL.le⟩ e := LipschitzWith.of_dist_le_mul hf
  have hg' : LipschitzWith ⟨L,hL.le⟩ e.symm := LipschitzWith.of_dist_le_mul hg
  exact ⟨mesh M q hn hΩ e he hg',equiv e he hf' hg',face_to_face M q hn hΩ e he hg',
    compatible M q hn hΩ e he hg',boundary_fitted M q hn hΩ e he hg',
    equiv_value e he hf' hg',equiv_inverse_value e he hf' hg',mesh_iff M q hn hΩ e he hf' hg'⟩

theorem exists_lift (M : BoundaryFittedMesh D)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (D : Set (E d)).Nonempty)
    (e : E d ≃ₜ E d) (he : e '' (Ω : Set (E d)) = (D : Set (E d))) {L : ℝ}
    (hL : 0 < L) (hf : ∀ x y, dist (e x) (e y) ≤ L*dist x y)
    (hg : ∀ x y, dist (e.symm x) (e.symm y) ≤ L*dist x y) :
    ∃ N : MappedMesh Ω, ∃ A : H01 Ω ≃L[ℝ] H01 D,
      (∀ u, H01_value D (A u) =ᵐ[volume] (H01_value Ω u) ∘ (e.symm : E d → E d)) ∧
      ∀ (k : ℕ) (u : H01 Ω), u ∈ (N.pkStage k).V ↔ A u ∈ simplicialFullPk D k M.complex := by
  obtain ⟨N,A,_,_,_,hv,_,hmem⟩ := exists_lift_compatible M hΩ hne e he hL hf hg
  exact ⟨N,A,hv,hmem⟩

/-- Both graph estimates use the same constant, independent of the mesh. -/
theorem equiv_bounds (e : E d ≃ₜ E d) (he : e '' (Ω : Set (E d)) = (D : Set (E d)))
    {K : ℝ≥0} (hf : LipschitzWith K e) (hg : LipschitzWith K e.symm) :
    (∀ u, ‖equiv e he hf hg u‖ ≤ graphCost d K * ‖u‖) ∧
    (∀ v, ‖(equiv e he hf hg).symm v‖ ≤ graphCost d K * ‖v‖) :=
  ⟨fun u => (push_exists e he hf hg u).choose_spec.2,
    fun v => (push_exists e.symm (image_symm e he) hg hf v).choose_spec.2⟩

/-- For any computed stage and exact correspondence of full spaces,
the returned field belongs to the lifted trial space. Its Galerkin
identity uses the image Dirichlet form evaluated after transport. -/
theorem pullback_ritz (hd : 2 ≤ d) (k : ℕ) (N : MappedMesh Ω) (T : TrialStage d)
    (A : H01 Ω ≃L[ℝ] H01 T.D)
    (hspace : ∀ u, u ∈ (N.pkStage k).V ↔ A u ∈ T.V)
    (u : H01 Ω) :
    let w := A.symm (T.ritz hd (A u))
    w ∈ (N.pkStage k).V ∧ ∀ v : (N.pkStage k).V,
      H01_dirichlet T.D (A w) (A v.val) = H01_dirichlet T.D (A u) (A v.val) := by
  dsimp only
  constructor
  · apply (hspace _).mpr
    rw [A.apply_symm_apply]
    exact T.ritz_mem hd (A u)
  · intro v
    rw [A.apply_symm_apply]
    exact T.ritz_variational hd (A u) ⟨A v.val,(hspace _).mp v.property⟩

end RitzPk.Completion.Geometry.FaithfulLift
