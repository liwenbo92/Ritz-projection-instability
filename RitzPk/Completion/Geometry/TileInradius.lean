import RitzPk.Completion.Geometry.PrismTile
import RitzMain.Geometry.LinearPerturbation

/-!
# Lower metric bounds give inscribed physical balls before mesh assembly

For a target y in the predicted open ball, minimize the distance to y
plus a small penalty for moving away from the reference center. Comparison
at the center puts the minimizer strictly inside the reference simplex.
There a direction solving the linearized equation decreases the objective
unless the target is attained. Closedness recovers the entire closed ball.
No inverse differentiation or global mesh hypothesis enters.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Prism.Tile
open RitzMain.Analysis.Sobolev RitzMain.Geometry Metric Set Filter
open scoped Topology

variable {d : ℕ} (X : Tile d)

/-- A positive step small enough for both the reference domain and
the directional remainder, with arbitrary positive tolerance. -/
theorem small_step {x : E d} (hx : x ∈ interior X.T.refCell)
    (hf : DifferentiableAt ℝ X.T.forward x) (v : E d) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ x + t • v ∈ X.T.refCell ∧
      ‖X.T.forward (x + t • v) - X.T.forward x -
        t • (fderiv ℝ X.T.forward x v)‖ ≤ η * (t * ‖v‖) := by
  have ht : Tendsto (fun t : ℝ => x + t • v) (𝓝[>] 0) (𝓝 x) := by
    have hc : ContinuousAt (fun t : ℝ => x + t • v) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    simpa only [zero_smul,add_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  have hin := ht.eventually (mem_interior_iff_mem_nhds.mp hx)
  have hrem := ht.eventually (hf.hasFDerivAt.isLittleO.def hη)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht₀,ht₁,htx,he⟩ :=
    (hpos.and (hsmall.and (hin.and hrem))).exists
  have ht' : 0 < t := ht₀
  refine ⟨t,ht',ht₁,htx,?_⟩
  change ‖X.T.forward (x + t • v) - X.T.forward x -
    fderiv ℝ X.T.forward x (x + t • v - x)‖ ≤ η * ‖x + t • v - x‖ at he
  simpa only [add_sub_cancel_left,map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos ht'] using he

/-- Any strict lower margin on distances also bounds the differential
at an interior point. -/
theorem derivative_lower {x : E d} (hx : x ∈ interior X.T.refCell)
    (hf : DifferentiableAt ℝ X.T.forward x) {b k : ℝ} (hb : b < k)
    (hl : ∀ u ∈ X.T.refCell, ∀ v ∈ X.T.refCell,
      k * dist u v ≤ dist (X.T.forward u) (X.T.forward v)) (v : E d) :
    b * ‖v‖ ≤ ‖fderiv ℝ X.T.forward x v‖ := by
  obtain ⟨t,ht,_,htx,he⟩ := X.small_step hx hf v (sub_pos.mpr hb)
  let z := X.T.forward (x + t • v) - X.T.forward x
  let w := fderiv ℝ X.T.forward x v
  have hlow : k * (t * ‖v‖) ≤ ‖z‖ := by
    simpa only [z,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos ht] using hl _ htx x (interior_subset hx)
  have hupp : ‖z‖ ≤ (k-b) * (t * ‖v‖) + t * ‖w‖ := by
    have hs : ‖z‖ ≤ ‖z - t • w‖ + ‖t • w‖ := by
      simpa only [sub_add_cancel] using norm_add_le (z - t • w) (t • w)
    exact hs.trans (add_le_add he (by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht]))
  change b * ‖v‖ ≤ ‖w‖
  apply le_of_mul_le_mul_left _ ht
  calc
    t * (b * ‖v‖) = k * (t * ‖v‖) - (k-b) * (t * ‖v‖) := by ring
    _ ≤ t * ‖w‖ := by
      rw [sub_le_iff_le_add,add_comm]
      exact hlow.trans hupp

/-- The penalty has slope strictly below the differential lower margin.
At a nonzero residual, a short motion towards the target saves more
distance than it costs in penalty. -/
theorem minimizer_hits {x y c : E d} (hx : x ∈ interior X.T.refCell)
    (hf : DifferentiableAt ℝ X.T.forward x) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hb : ∀ v, b * ‖v‖ ≤ ‖fderiv ℝ X.T.forward x v‖)
    (hmin : ∀ z ∈ X.T.refCell,
      dist (X.T.forward x) y + a * dist x c ≤ dist (X.T.forward z) y + a * dist z c) :
    X.T.forward x = y := by
  obtain ⟨A,hA,_⟩ := exists_linearEquiv_of_lower_bound
    (ContinuousLinearEquiv.refl ℝ (E d)) (fderiv ℝ X.T.forward x) (ha.trans hab) hb
  let v := A.symm (y - X.T.forward x)
  have hdir : fderiv ℝ X.T.forward x v = y - X.T.forward x := by
    rw [← hA]
    exact A.apply_symm_apply _
  by_contra hne
  have hv : 0 < ‖v‖ := by
    apply norm_pos_iff.mpr
    intro hv
    rw [hv,map_zero] at hdir
    exact hne (sub_eq_zero.mp hdir.symm).symm
  let η := (b-a)/2
  have hη : 0 < η := half_pos (sub_pos.mpr hab)
  have hgap : η + a < b := by unfold η; linarith
  obtain ⟨t,ht,ht₁,htx,he⟩ := X.small_step hx hf v hη
  rw [hdir] at he
  let z := x + t • v
  let w := X.T.forward x - y
  let e := X.T.forward z - X.T.forward x - t • (y - X.T.forward x)
  have hid : X.T.forward z - y = e + (1-t) • w := by
    simp only [e,w,sub_smul,one_smul,smul_sub]
    abel
  have hnew : dist (X.T.forward z) y ≤ η * (t * ‖v‖) + (1-t) * ‖w‖ := by
    rw [dist_eq_norm,hid]
    apply (norm_add_le _ _).trans
    exact add_le_add he (by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (sub_pos.mpr ht₁)])
  have hmove : dist z c ≤ t * ‖v‖ + dist x c := by
    have hzx : dist z x = t * ‖v‖ := by
      rw [dist_eq_norm,show z - x = t • v from add_sub_cancel_left _ _,
        norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact (dist_triangle z x c).trans_eq (by rw [hzx])
  have hgain : (η + a) * ‖v‖ < ‖w‖ := by
    apply (mul_lt_mul_of_pos_right hgap hv).trans_le
    have hv' := hb v
    rw [hdir,norm_sub_rev] at hv'
    exact hv'
  have hlo : ‖w‖ + a * dist x c ≤ dist (X.T.forward z) y + a * dist z c := by
    have h := hmin z htx
    rwa [dist_eq_norm (X.T.forward x) y] at h
  have hupper := hlo.trans (add_le_add hnew (mul_le_mul_of_nonneg_left hmove ha.le))
  have hcost : η * (t * ‖v‖) + (1-t) * ‖w‖ + a * (t * ‖v‖ + dist x c) =
      ‖w‖ + a * dist x c + (t * ((η + a) * ‖v‖) - t * ‖w‖) := by ring
  rw [hcost] at hupper
  exact (not_le_of_gt (add_lt_of_neg_right _ (sub_neg.mpr
    (mul_lt_mul_of_pos_left hgain ht)))) hupper

/-- The exact ball transport only needs differentiability at interior
points of the reference simplex. -/
theorem ball_of_differentiable {c : E d} {r k : ℝ} (hr : 0 < r)
    (hball : closedBall c r ⊆ X.T.refCell) (hk : 0 < k)
    (hl : ∀ x ∈ X.T.refCell, ∀ y ∈ X.T.refCell,
      k * dist x y ≤ dist (X.T.forward x) (X.T.forward y))
    (hs : ∀ x ∈ interior X.T.refCell, DifferentiableAt ℝ X.T.forward x) :
    closedBall (X.T.forward c) (k*r) ⊆ X.T.cell := by
  have hc : c ∈ X.T.refCell := hball (mem_closedBall_self hr.le)
  have hopen : ball (X.T.forward c) (k*r) ⊆ X.T.cell := by
    intro y hy
    have hy' : dist (X.T.forward c) y / r < k := by
      rw [div_lt_iff₀ hr,dist_comm]
      exact hy
    obtain ⟨a,hay,hak⟩ := exists_between hy'
    obtain ⟨b,hab,hbk⟩ := exists_between hak
    have ha : 0 < a := (div_nonneg dist_nonneg hr.le).trans_lt hay
    let f := fun z => dist (X.T.forward z) y + a * dist z c
    have hf : ContinuousOn f X.T.refCell := by
      simp only [f,dist_eq_norm]
      exact (X.T.forwardCont.sub continuousOn_const).norm.add
        (continuousOn_const.mul (continuousOn_id.sub continuousOn_const).norm)
    obtain ⟨x,hx,hmin⟩ := (Host.chart_ref_compact X.T).exists_isMinOn ⟨c,hc⟩ hf
    have hxc : dist x c < r := by
      have hm : dist (X.T.forward x) y + a * dist x c ≤ dist (X.T.forward c) y := by
        simpa only [f,dist_self,mul_zero,add_zero] using (show f x ≤ f c from hmin hc)
      by_contra! h
      exact (not_le_of_gt ((div_lt_iff₀ hr).mp hay))
        ((mul_le_mul_of_nonneg_left h ha.le).trans ((le_add_of_nonneg_left dist_nonneg).trans hm))
    have hxi : x ∈ interior X.T.refCell :=
      interior_maximal (ball_subset_closedBall.trans hball) isOpen_ball hxc
    have hxy := X.minimizer_hits (c := c) (y := y) hxi (hs x hxi) ha hab
      (X.derivative_lower hxi (hs x hxi) hbk hl) (fun _ hz => hmin hz)
    exact hxy ▸ X.T.mapsForward hx
  have hc' := closure_minimal hopen X.T.compactCell.isClosed
  rwa [closure_ball _ (mul_pos hk hr).ne'] at hc'

theorem image_closedBall {c : E d} {r k : ℝ} (hr : 0 < r)
    (hball : closedBall c r ⊆ X.T.refCell) (hk : 0 < k)
    (hl : ∀ x ∈ X.T.refCell, ∀ y ∈ X.T.refCell,
      k * dist x y ≤ dist (X.T.forward x) (X.T.forward y))
    (hs : ∀ x ∈ interior X.T.refCell, ContDiffAt ℝ 1 X.T.forward x) :
    closedBall (X.T.forward c) (k*r) ⊆ X.T.cell :=
  X.ball_of_differentiable hr hball hk hl
    (fun x hx => (hs x hx).differentiableAt one_ne_zero)

theorem inradius_lower (hd : 0 < d) {c : E d} {r k : ℝ} (hr : 0 < r)
    (hball : closedBall c r ⊆ X.T.refCell) (hk : 0 < k)
    (hl : ∀ x ∈ X.T.refCell, ∀ y ∈ X.T.refCell,
      k * dist x y ≤ dist (X.T.forward x) (X.T.forward y))
    (hs : ∀ x ∈ interior X.T.refCell, ContDiffAt ℝ 1 X.T.forward x) :
    k * r ≤ physicalInradius X.T.cell := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  exact le_physicalInradius_of_closedBall X.T.compactCell.isBounded (mul_pos hk hr).le
    (X.image_closedBall hr hball hk hl hs)

/-- Transfer the genuine supremum without choosing an optimal center. -/
theorem inradius_scaled (hd : 0 < d) {k : ℝ} (hk : 0 < k)
    (hl : ∀ x ∈ X.T.refCell, ∀ y ∈ X.T.refCell,
      k * dist x y ≤ dist (X.T.forward x) (X.T.forward y))
    (hs : ∀ x ∈ interior X.T.refCell, ContDiffAt ℝ 1 X.T.forward x) :
    k * physicalInradius X.T.refCell ≤ physicalInradius X.T.cell := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  have hv : X.basis 0 ∈ X.T.refCell := by
    rw [← X.hull]
    exact subset_convexHull ℝ _ (mem_range_self _)
  have hnn := physicalInradius_nonneg (show X.T.cell.Nonempty from
    ⟨_,X.T.mapsForward hv⟩) X.T.compactCell.isBounded
  rw [mul_comm,← le_div_iff₀ hk]
  change sSup (inscribedRadii X.T.refCell) ≤ _
  apply csSup_le (inscribedRadii_nonempty ⟨_,hv⟩)
  rintro r ⟨_,c,hball⟩
  by_cases hr : 0 < r
  · rw [le_div_iff₀ hk,mul_comm]
    exact X.inradius_lower hd hr hball hk hl hs
  · exact (le_of_not_gt hr).trans (div_nonneg hnn hk.le)

end RitzPk.Completion.Geometry.Prism.Tile
