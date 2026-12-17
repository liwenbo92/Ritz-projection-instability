import RitzPk.HatV5Space
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace RitzPk.CornerV5
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open Set MeasureTheory Filter Completion.Geometry.Cut
open scoped Classical NNReal ENNReal Distributions Topology ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

variable (hΩ : Bornology.IsBounded (Ω : Set (E d))) (M : BoundaryFittedMesh Ω)
local notation "F" => simplicialFullPk Ω 1 M.complex
local notation "T" => simplicialTopCells M.complex
local notation "cell" => simplicialTopCellHull M.complex

theorem cell_affine (u : F) (s : T) :
    ∃ p : E d →ᵃ[ℝ] ℝ, EqOn (rep hΩ M u) p (cell s) := by
  have ht : (interior (cell s)).Nonempty := by
    have ha := M.complex.indep s.property.1
    have hn : Nonempty ↥s.val := Finset.Nonempty.to_subtype
      (Finset.card_pos.mp (by rw [s.property.2]; omega))
    unfold simplicialTopCellHull
    rw [(convex_convexHull ℝ _).interior_nonempty_iff_affineSpan_eq_top,affineSpan_convexHull]
    have h := ha.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by simp [E,s.property.2])
    simpa using h
  have hm : u.val ∈ simplicialFullP1 Ω M.complex := by
    rw [← simplicialFullPk_one_eq]
    exact u.property
  rw [mem_simplicialFullP1_iff] at hm
  obtain ⟨p,hp⟩ := hm _ s.property.1 s.property.2
  obtain ⟨hc,hv⟩ := (rep_exists M u hΩ).choose_spec
  refine ⟨p,Measure.eqOn_of_ae_eq
    ((hv.symm.filter_mono (ae_mono Measure.restrict_le_self)).trans hp)
    hc.continuousOn p.continuous_of_finiteDimensional.continuousOn ?_⟩
  have hc' : Convex ℝ (cell s) := convex_convexHull _ _
  rw [hc'.closure_interior_eq_closure_of_nonempty_interior ht]
  exact subset_closure

theorem eq_cell_of_nodal (u v : F) (s : T)
    (he : ∀ x ∈ s.val, rep hΩ M u x = rep hΩ M v x) :
    EqOn (rep hΩ M u) (rep hΩ M v) (cell s) := by
  obtain ⟨p,hp⟩ := cell_affine hΩ M u s
  obtain ⟨q,hq⟩ := cell_affine hΩ M v s
  have hpq : p = q := by
    apply AffineMap.ext_on (s := (s.val : Set (E d)))
    · have hn : Nonempty ↥s.val := Finset.Nonempty.to_subtype
        (Finset.card_pos.mp (by rw [s.property.2]; omega))
      have h := (M.complex.indep s.property.1).affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
        (by simp [E,s.property.2])
      simpa using h
    · intro x hx
      have hn : x ∈ cell s := subset_convexHull ℝ _ hx
      exact (hp hn).symm.trans ((he x hx).trans (hq hn))
  exact hp.trans (hpq ▸ hq.symm)

end RitzPk.CornerV5
