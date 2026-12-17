import RitzPk.Completion.Geometry.FixedChartBounds
import Mathlib.Topology.Order.Compact

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.CompactFrontier
open RitzMain.Analysis.Sobolev Set Metric
open scoped Topology

variable {d : ℕ}

theorem farthest_mem_frontier {S : Set (E d)} (hclosed : IsClosed S)
    {x y : E d} (hx : x∈S) (hxy : 0<dist x y)
    (hmax : ∀ z∈S,dist z y≤dist x y) : x∈frontier S := by
  refine ⟨hclosed.closure_eq.symm ▸ hx,?_⟩
  intro hxint
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hxint)
  let t : ℝ := r/(2*dist x y)
  have ht : 0<t := div_pos hr (mul_pos (by norm_num) hxy)
  let z : E d := x+t•(x-y)
  have hzx : dist z x=t*dist x y := by
    calc
      dist z x=‖t•(x-y)‖ := by rw [dist_eq_norm];congr 1;dsimp [z];abel
      _=t*dist x y := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,dist_eq_norm]
  have hprod : t*dist x y=r/2 := by
    dsimp [t]
    field_simp [ne_of_gt hxy]
    <;> ring
  have hz : z∈S := hball (show z∈ball x r from by
    rw [mem_ball,hzx,hprod]
    linarith)
  have hzy : dist z y=(1+t)*dist x y := by
    calc
      dist z y=‖(1+t)•(x-y)‖ := by
        rw [dist_eq_norm]
        congr 1
        rw [add_smul,one_smul]
        dsimp [z]
        abel
      _=(1+t)*dist x y := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith),dist_eq_norm]
  have hh := hmax z hz
  rw [hzy] at hh
  nlinarith [mul_pos ht hxy]

/-- The maximizing pair retains both actual endpoints and multiplicity
of their roles; no assumed convex hull or boundary-diameter identity is used. -/
theorem exists_frontier_pair {S : Set (E d)} (hc : IsCompact S)
    (hne : S.Nonempty) (hd : 0<diam S) :
    ∃ x∈frontier S,∃ y∈frontier S,dist x y=diam S := by
  have hcont : Continuous (fun p : E d × E d => dist p.1 p.2) :=
    continuous_fst.dist continuous_snd
  obtain ⟨p,hp,hmax⟩ := (hc.prod hc).exists_isMaxOn (hne.prod hne) hcont.continuousOn
  have hbound : ∀ x∈S,∀ y∈S,dist x y≤dist p.1 p.2 := by
    intro x hx y hy
    exact isMaxOn_iff.mp hmax (x,y) ⟨hx,hy⟩
  have he : dist p.1 p.2=diam S := le_antisymm
    (dist_le_diam_of_mem hc.isBounded hp.1 hp.2)
    (diam_le_of_forall_dist_le dist_nonneg hbound)
  have hpos : 0<dist p.1 p.2 := he.symm ▸ hd
  have hfrontx : p.1∈frontier S := farthest_mem_frontier hc.isClosed hp.1 hpos
    (fun z hz => hbound z hz p.2 hp.2)
  have hfronty : p.2∈frontier S := farthest_mem_frontier hc.isClosed hp.2
    (by simpa only [dist_comm] using hpos)
    (fun z hz => by simpa only [dist_comm] using hbound p.1 hp.1 z hz)
  exact ⟨p.1,hfrontx,p.2,hfronty,he⟩

end RitzPk.Completion.Geometry.CompactFrontier
