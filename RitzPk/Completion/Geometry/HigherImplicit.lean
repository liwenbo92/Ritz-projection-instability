import RitzPk.Completion.Geometry.HigherHolder

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology
variable {d q : ℕ} {α : ℝ} {x : E d} {t : ℝ} {F : E d × ℝ → ℝ} {g : E d → ℝ}

theorem implicit_higherHolder (hq : 1 ≤ q) (ha : 0 < α) (hb : α ≤ 1)
    (hF : HigherHolder q α F (x,t)) (hd : deriv (fun s => F (x,s)) t ≠ 0)
    (hg : ContDiffAt ℝ q g x) (he : g x = t) (hz : ∀ᶠ y in 𝓝 x, F (y,g y) = 0) :
    HigherHolder q α g x := by
  subst t
  cases q with
  | zero => omega
  | succ n =>
    let p := fun y : E d => (y,g y)
    let H := ContinuousLinearMap.inl ℝ (E d) ℝ
    let v : E d × ℝ := (0,1)
    let R := fun L : (E d × ℝ) →L[ℝ] ℝ => (-(L v)⁻¹) • (L.comp H)
    have hp : ContDiffAt ℝ (↑(n+1 : ℕ)) p x := contDiffAt_id.prodMk hg
    obtain ⟨b,hb',hvert⟩ := implicit_vertical_bound (HigherHolder.low hF.1) hd
    have hn : fderiv ℝ F (p x) v ≠ 0 :=
      norm_pos_iff.mp (hb'.trans_le hvert.self_of_nhds.2)
    have hr : ContDiffAt ℝ (↑(n+1 : ℕ)) R (fderiv ℝ F (p x)) := by
      have heval : ContDiff ℝ (↑(n+1 : ℕ))
          (fun L : (E d × ℝ) →L[ℝ] ℝ => L v) :=
        contDiff_id.clm_apply contDiff_const
      have hrest : ContDiff ℝ (↑(n+1 : ℕ))
          (fun L : (E d × ℝ) →L[ℝ] ℝ => L.comp H) :=
        contDiff_id.clm_comp contDiff_const
      exact (heval.contDiffAt.inv hn).neg.smul hrest.contDiffAt
    refine HigherHolder.step.mpr ⟨hg,?_⟩
    have hu := ((HigherHolder.step.mp hF).2.pre (f := p) hp ha hb).post (g := R) hr ha hb
    apply hu.congr
    have hnear : ∀ᶠ y in 𝓝 x, y ∈ interior {z | F (z,g z) = 0} :=
      isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hz)
    filter_upwards [hp.continuousAt.eventually hvert,HigherHolder.diff hg,
      hnear] with y hy hy' hmem
    have hey : ∀ᶠ z in 𝓝 y, F (z,g z) = 0 := mem_interior_iff_mem_nhds.mp hmem
    let L := fderiv ℝ F (p y)
    have hL : L v ≠ 0 := norm_pos_iff.mp (hb'.trans_le hy.2)
    apply ContinuousLinearMap.ext
    intro w
    have hh : H w + (fderiv ℝ g y w) • v = (w,fderiv ℝ g y w) := by
      ext <;> simp [H,v]
    have hs : L (H w) + fderiv ℝ g y w * L v = 0 := by
      rw [← smul_eq_mul,← map_smul,← map_add,hh]
      exact implicit_tangent_zero hy.1 hy' hey w
    change fderiv ℝ g y w = (-(L v)⁻¹) * L (H w)
    field_simp
    linarith

end RitzPk.Completion.Geometry
