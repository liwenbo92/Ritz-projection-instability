import RitzPk.ClosedV9Mapping
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Closed
open Completion.Geometry Set Filter
open scoped Topology NNReal ContDiff
variable {X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {n : ℕ} {α : ℝ} {S : Set X} {f : X → Y}

theorem chord (hc : Convex ℝ S) {x : X} (hx : x ∈ S)
    (v : X) (hv : v ∈ vectorSpan ℝ S) :
    ∃ t : ℝ, 0 < t ∧ ∃ y ∈ S, ∃ z ∈ S, v = t • (y-z) := by
  rw [vectorSpan_def] at hv
  induction hv using Submodule.span_induction with
  | mem w h =>
    obtain ⟨y,hy,z,hz,rfl⟩ := h
    exact ⟨1,one_pos,y,hy,z,hz,(one_smul _ _).symm⟩
  | zero => exact ⟨1,one_pos,x,hx,x,hx,by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨r,hr,u,hu,v,hv,rfl⟩ := ha
    obtain ⟨s,hs,y,hy,z,hz,rfl⟩ := hb
    have h : 0 < r+s := by positivity
    have m : r/(r+s)+s/(r+s)=1 := by rw [← add_div,div_self h.ne']
    have l : 0 ≤ r/(r+s) := by positivity
    have k : 0 ≤ s/(r+s) := by positivity
    refine ⟨r+s,h,_,hc hu hy l k m,_,hc hv hz l k m,?_⟩
    simp only [smul_sub,smul_add,smul_smul,mul_div_cancel₀ _ h.ne']
    abel
  | smul a b _ hb =>
    obtain ⟨s,hs,y,hy,z,hz,rfl⟩ := hb
    rcases lt_trichotomy a 0 with ha|ha|ha
    · refine ⟨(-a)*s,mul_pos (neg_pos.mpr ha) hs,z,hz,y,hy,?_⟩
      rw [smul_smul,neg_mul,neg_smul,← smul_neg,neg_sub]
    · exact ⟨1,one_pos,x,hx,x,hx,by simp [ha]⟩
    exact ⟨a*s,by positivity,y,hy,z,hz,smul_smul _ _ _⟩

theorem rank {x : X} (hc : Convex ℝ S) (hx : x ∈ S) (hf : DifferentiableAt ℝ f x)
    {L : ℝ} (hl : ∀ y ∈ S, ∀ z ∈ S, dist y z ≤ L * dist (f y) (f z)) :
    ∀ v ∈ vectorSpan ℝ S, ‖v‖ ≤ L * ‖fderiv ℝ f x v‖ := by
  have slope (v : X) : Tendsto (fun t : ℝ => t⁻¹ • (f (x + t • v) - f x)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ f x v)) := by
    have hray : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
      simpa only [one_smul,id_eq] using! ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    have hcomp : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 := by
      simpa only [Function.comp_def] using! hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hray (by simp)
    simpa only [zero_add,zero_smul,add_zero] using hcomp.tendsto_slope_zero_right
  intro v hv
  obtain ⟨s,_,y,hy,z,hz,rfl⟩ := chord hc hx v hv
  rw [map_smul,norm_smul,norm_smul,mul_left_comm L]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have a := (slope (y-x)).sub (slope (z-x))
  rw [← map_sub,sub_sub_sub_cancel_right] at a
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.mul a.norm)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with t ht ht'
  have ht0 : 0 < t := ht
  have stay (w : X) (hw : w ∈ S) : x + t • (w-x) ∈ S := by
    rw [show x+t • (w-x) = (1-t) • x + t • w by rw [sub_smul,one_smul,smul_sub]; abel]
    exact hc hx hw (sub_nonneg.mpr (le_of_lt ht')) ht0.le (by ring)
  have h := hl _ (stay y hy) _ (stay z hz)
  rw [dist_eq_norm,add_sub_add_left_eq_sub,← smul_sub,sub_sub_sub_cancel_right,
    norm_smul,Real.norm_eq_abs,abs_of_pos ht0] at h
  change ‖y-z‖ ≤ L * ‖t⁻¹ • (_ - f x) - t⁻¹ • (_ - f x)‖
  rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr ht0),
    ← dist_eq_norm,mul_left_comm,← div_eq_inv_mul,le_div_iff₀ ht0,mul_comm]
  simpa only [dist_eq_norm] using h
end RitzPk.FitV9.Closed
end
