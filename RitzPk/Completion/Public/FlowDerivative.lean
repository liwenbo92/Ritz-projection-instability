import RitzPk.Completion.Public.FlowContracts
import RitzMain.Geometry.BoundaryNormal
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Vertical flow increments on the compact cylinder

The proxy frontier may be nonconvex or disconnected. Globalize the local
derivative estimate by compactness there. Apply the mean-value inequality
only in the single real time variable at the two fixed starting points.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped NNReal Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (P : FixedFlowHeight Ω)

def lowerCylinder : Set (E d × ℝ) :=
  frontier (P.proxy : Set (E d)) ×ˢ Icc (0:ℝ) P.upper

theorem lowerCylinder_inside :
    P.lowerCylinder ⊆ frontier (P.proxy : Set (E d)) ×ˢ Icc (-P.a) P.R := by
  rintro x ⟨hp,h₀,h₁⟩
  exact ⟨hp,(neg_nonpos.mpr P.a_pos.le).trans h₀,h₁.trans P.upper_R.le⟩

theorem lowerCylinder_drop {x : E d × ℝ} (hx : x ∈ P.lowerCylinder)
    {t : ℝ} (ht : 0 ≤ t) (htu : t ≤ x.2) :
    (x.1,x.2-t) ∈ P.lowerCylinder :=
  ⟨hx.1,sub_nonneg.mpr htu,(sub_le_self _ ht).trans hx.2.2⟩

theorem lowerCylinder_derivative :
    ∃ L : ℝ≥0, LipschitzOnWith L (fderiv ℝ P.flow) P.lowerCylinder := by
  have hc : IsCompact (frontier (P.proxy : Set (E d))) :=
    P.proxyBounded.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure
  have hS : IsCompact P.lowerCylinder := hc.prod isCompact_Icc
  have hD : ContDiffOn ℝ 1 (fderiv ℝ P.flow) P.smoothNeighborhood :=
    P.smooth.fderiv_of_isOpen P.smoothNeighborhood_open
      (WithTop.coe_le_coe.mpr (show (1+1 : ℕ∞) ≤ ⊤ from le_top))
  have hlocal : LocallyLipschitzOn P.lowerCylinder (fderiv ℝ P.flow) := by
    intro x hx
    have hx' := P.smoothNeighborhood_contains (P.lowerCylinder_inside hx)
    obtain ⟨L,U,hU,hL⟩ :=
      (hD.contDiffAt (P.smoothNeighborhood_open.mem_nhds hx')).exists_lipschitzOnWith
    exact ⟨L,U,mem_nhdsWithin_of_mem_nhds hU,hL⟩
  exact hlocal.exists_lipschitzOnWith_of_compact hS

/-- Move both starting points down by exactly the same amount. -/
theorem common_drop {L : ℝ≥0}
    (hL : LipschitzOnWith L (fderiv ℝ P.flow) P.lowerCylinder)
    {x y : E d × ℝ} (hx : x ∈ P.lowerCylinder) (hy : y ∈ P.lowerCylinder)
    {a : ℝ} (ha : 0 ≤ a) (hax : a ≤ x.2) (hay : a ≤ y.2) :
    dist (P.flow (x.1,x.2-a)-P.flow x) (P.flow (y.1,y.2-a)-P.flow y) ≤
      (L:ℝ) * (a * dist x y) := by
  let w : E d × ℝ := (0,-1)
  have hw : ‖w‖ = 1 := by simp [w,Prod.norm_def]
  let γ := fun (z : E d × ℝ) (t : ℝ) => z + t • w
  have hγ (z : E d × ℝ) (t : ℝ) : γ z t = (z.1,z.2-t) := by
    apply Prod.ext <;> simp [γ,w,sub_eq_add_neg]
  have hmem {z : E d × ℝ} (hz : z ∈ P.lowerCylinder) (ha' : a ≤ z.2)
      {t : ℝ} (ht : t ∈ Icc (0:ℝ) a) : γ z t ∈ P.lowerCylinder := by
    rw [hγ]
    exact P.lowerCylinder_drop hz ht.1 (ht.2.trans ha')
  let V := fun (z : E d × ℝ) (t : ℝ) => fderiv ℝ P.flow (γ z t) w
  have hdiff {z : E d × ℝ} (hz : z ∈ P.lowerCylinder) (ha' : a ≤ z.2)
      {t : ℝ} (ht : t ∈ Icc (0:ℝ) a) : HasDerivAt (P.flow ∘ γ z) (V z t) t := by
    have hin := P.smoothNeighborhood_contains (P.lowerCylinder_inside (hmem hz ha' ht))
    have hF := (P.smooth.contDiffAt
      (P.smoothNeighborhood_open.mem_nhds hin)).differentiableAt (by simp)
    have hline : HasDerivAt (γ z) w t := by
      simpa only [γ,one_smul] using ((hasDerivAt_id' t).smul_const w).const_add z
    exact hF.hasFDerivAt.comp_hasDerivAt t hline
  let f := fun t => P.flow (γ x t) - P.flow (γ y t)
  have hdiff' (t : ℝ) (ht : t ∈ Icc (0:ℝ) a) :
      HasDerivWithinAt f (V x t - V y t) (Icc (0:ℝ) a) t :=
    ((hdiff hx hax ht).sub (hdiff hy hay ht)).hasDerivWithinAt
  have hbound (t : ℝ) (ht : t ∈ Icc (0:ℝ) a) :
      ‖V x t - V y t‖ ≤ (L:ℝ) * dist x y := by
    let B := fderiv ℝ P.flow (γ x t) - fderiv ℝ P.flow (γ y t)
    have hB : ‖B‖ ≤ (L:ℝ) * dist x y := by
      have h := hL.dist_le_mul _ (hmem hx hax ht) _ (hmem hy hay ht)
      have htxy : dist (γ x t) (γ y t) = dist x y := by simp only [γ,dist_add_right]
      rw [dist_eq_norm,htxy] at h
      exact h
    change ‖B w‖ ≤ _
    exact (B.le_opNorm w).trans (by rw [hw,mul_one]; exact hB)
  have hm := (convex_Icc (0:ℝ) a).norm_image_sub_le_of_norm_hasDerivWithin_le
    hdiff' hbound (left_mem_Icc.mpr ha) (right_mem_Icc.mpr ha)
  have heq : P.flow (x.1,x.2-a)-P.flow x - (P.flow (y.1,y.2-a)-P.flow y) =
      f a - f 0 := by
    simp only [f,hγ,sub_zero]
    change _ = (P.flow (x.1,x.2-a) - P.flow (y.1,y.2-a)) - (P.flow x - P.flow y)
    abel
  rw [dist_eq_norm,heq]
  refine hm.trans_eq ?_
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg ha]
  ring

theorem drop_time {x : E d × ℝ} (hx : x ∈ P.lowerCylinder)
    {a b : ℝ} (ha : 0 ≤ a) (hax : a ≤ x.2) (hb : 0 ≤ b) (hbx : b ≤ x.2) :
    dist (P.flow (x.1,x.2-a)-P.flow x) (P.flow (x.1,x.2-b)-P.flow x) ≤
      P.metricConstant * dist a b := by
  have h := (P.metric _ (P.lowerCylinder_inside (P.lowerCylinder_drop hx ha hax))
    _ (P.lowerCylinder_inside (P.lowerCylinder_drop hx hb hbx))).2
  have hd : dist (x.1,x.2-a) (x.1,x.2-b) = dist a b := by
    rw [Prod.dist_eq]
    change max (dist x.1 x.1) (dist (x.2-a) (x.2-b)) = _
    rw [dist_self,max_eq_right dist_nonneg,Real.dist_eq,Real.dist_eq]
    rw [show x.2-a-(x.2-b) = -(a-b) by ring,abs_neg]
  rw [dist_sub_right]
  exact h.trans_eq (congrArg (fun t => P.metricConstant * t) hd)

/-- The coefficient of the spatial distance uses the first requested
drop. The unmatched part is paid for by the Lipschitz constant in time. -/
theorem cylinder_increment :
    ∃ K : ℝ, 0 < K ∧ ∀ (x y : E d × ℝ),
      x ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (0:ℝ) P.upper →
      y ∈ frontier (P.proxy : Set (E d)) ×ˢ Icc (0:ℝ) P.upper →
      ∀ a b : ℝ, 0 ≤ a → a ≤ x.2 → 0 ≤ b → b ≤ y.2 →
        dist (P.flow (x.1,x.2-a)-P.flow x) (P.flow (y.1,y.2-b)-P.flow y) ≤
          K*(a*dist x y + dist a b) := by
  obtain ⟨L,hL⟩ := P.lowerCylinder_derivative
  let K := max (L:ℝ) P.metricConstant
  refine ⟨K,P.metricConstant_pos.trans_le (le_max_right _ _),?_⟩
  intro x y hx hy a b ha hax hb hby
  let Δ := fun (z : E d × ℝ) (t : ℝ) => P.flow (z.1,z.2-t) - P.flow z
  let m := min a b
  have hm : 0 ≤ m := le_min ha hb
  have hm₁ : m ≤ a := min_le_left _ _
  have hm₂ : m ≤ b := min_le_right _ _
  have hmx := hm₁.trans hax
  have hmy := hm₂.trans hby
  have ht : dist a m + dist m b = dist a b := by
    rcases le_total a b with h|h
    · simp [m,min_eq_left h]
    · simp [m,min_eq_right h]
  calc
    dist (Δ x a) (Δ y b) ≤ dist (Δ x a) (Δ x m) +
        (dist (Δ x m) (Δ y m) + dist (Δ y m) (Δ y b)) :=
      (dist_triangle _ (Δ x m) _).trans
        (add_le_add le_rfl (dist_triangle _ (Δ y m) _))
    _ ≤ P.metricConstant * dist a m +
        ((L:ℝ) * (m * dist x y) + P.metricConstant * dist m b) :=
      add_le_add (P.drop_time hx ha hax hm hmx) (add_le_add
        (P.common_drop hL hx hy hm hmx hmy) (P.drop_time hy hm hmy hb hby))
    _ = (L:ℝ) * (m * dist x y) + P.metricConstant * dist a b := by
      rw [← ht]
      ring
    _ ≤ K * (a * dist x y) + K * dist a b :=
      add_le_add (mul_le_mul (le_max_left _ _) (mul_le_mul_of_nonneg_right hm₁ dist_nonneg)
        (mul_nonneg hm dist_nonneg) (L.coe_nonneg.trans (le_max_left _ _)))
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    _ = _ := (mul_add K _ _).symm

end RitzPk.Completion.Public.FixedFlowHeight
