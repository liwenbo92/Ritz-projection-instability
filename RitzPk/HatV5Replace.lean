import RitzPk.HatV5Trace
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

theorem rep_add (u v : F) :
    rep hΩ M (u+v) = rep hΩ M u + rep hΩ M v := by
  obtain ⟨hu,hu'⟩ := (rep_exists M u hΩ).choose_spec
  obtain ⟨hv,hv'⟩ := (rep_exists M v hΩ).choose_spec
  obtain ⟨hw,hw'⟩ := (rep_exists M (u+v) hΩ).choose_spec
  refine Measure.eq_of_ae_eq (μ:=volume) ?_ hw (hu.add hv)
  apply hw'.symm.trans
  change ⇑(H01_value Ω (u.val + v.val)) =ᵐ[volume] _
  rw [map_add]
  exact (Lp.coeFn_add _ _).trans (hu'.add hv')

theorem rep_grad (v : F) :
    H01_gradient Ω v.val =ᵐ[volume] gradient (rep hΩ M v) := by
  obtain ⟨_,g,_,hl,_,_,he,hg,_⟩ :=
    Completion.Geometry.Host.exists_fullPk_compactRepresentative M hΩ v
  obtain ⟨hc,hv⟩ := (rep_exists M v hΩ).choose_spec
  have h : rep hΩ M v = g := Measure.eq_of_ae_eq (hv.symm.trans he) hc hl.continuous
  rw [h]
  exact hg

theorem replace_nodes (v : F) (S : Set (E d)) (hs : S ⊆ Ω) (a : E d → ℝ) :
    ∃ w : F, (∀ t : T, ∀ x ∈ t.val,
      rep hΩ M w x = if x ∈ S then a x else rep hΩ M v x) ∧
      ∀ t : T, Disjoint (t.val : Set (E d)) S →
        EqOn (rep hΩ M w) (rep hΩ M v) (cell t) ∧
        H01_gradient Ω w.val =ᵐ[volume.restrict (interior (cell t))] H01_gradient Ω v.val := by
  let b := fun x => if x ∈ S then a x - rep hΩ M v x else 0
  have hb (x) (hx : x ∈ frontier (Ω : Set (E d))) : b x = 0 := by
    apply if_neg
    intro h
    exact hx.2 (Ω.isOpen.interior_eq.symm ▸ hs h)
  obtain ⟨u,_,_,hu⟩ := nodal_space hΩ M b hb
  let w := u + v
  have he (t : T) (x) (h : x ∈ t.val) :
      rep hΩ M w x = if x ∈ S then a x else rep hΩ M v x := by
    rw [show w = u+v from rfl,rep_add,Pi.add_apply,hu t x h]
    unfold b
    split <;> ring
  refine ⟨w,he,fun t ht => ?_⟩
  have hh := eq_cell_of_nodal hΩ M w v t (fun x hx =>
    (he t x hx).trans (if_neg (Set.disjoint_left.mp ht hx)))
  refine ⟨hh,?_⟩
  filter_upwards [(rep_grad hΩ M w).filter_mono (ae_mono Measure.restrict_le_self),
    (rep_grad hΩ M v).filter_mono (ae_mono Measure.restrict_le_self),
    ae_restrict_mem (μ:=volume) (isOpen_interior (s:=cell t)).measurableSet] with x hw hv hx
  have heq : rep hΩ M w =ᶠ[𝓝 x] rep hΩ M v :=
    Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) (fun y hy => hh hy)
  rw [hw,hv]
  unfold gradient
  rw [heq.fderiv_eq]

end RitzPk.CornerV5
