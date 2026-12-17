import RitzPk.SphereV9Skin
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace RitzPk.FitV9.Shell.Radial
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public Presentation
open RitzMain.Geometry.AffineInterpolation RitzMain.Geometry.OrderedRefinement
open scoped Classical Topology RealInnerProductSpace NNReal ContDiff
variable {d : ℕ}
local notation "P" => Fin d → ℝ
local notation "Perm" => Equiv.Perm (Fin d)

variable {U : Set (E d)}
private theorem convex_ray (ho : IsOpen U) (hc : Convex ℝ U)
    {x n : E d} {t a : ℝ} (ht : 0 < t) (ha : 0 < a)
    (hx : x ∈ closure U) (hi : x - t • n - a • n ∈ U) : x - t • n ∈ U := by
  have he : x - t • n - a • n ∈ interior U := by rwa [ho.interior_eq]
  apply interior_subset (hc.openSegment_closure_interior_subset_interior hx he ?_)
  refine ⟨a/(a+t),t/(a+t),by positivity,by positivity,by field_simp,?_⟩
  have hsum : a/(a+t)+t/(a+t) = (1:ℝ) := by field_simp
  rw [smul_sub,smul_sub,smul_smul,smul_smul,
    ← sub_add_eq_sub_sub, ← add_smul, ← add_sub_assoc, ← add_smul, hsum,
    one_smul, show t/(a+t)*t + t/(a+t)*a = t by field_simp;ring]

theorem local_cone (ho : IsOpen U) (hc : Convex ℝ U) (hu : U.Nonempty)
    {z : E d} (hz : z ∈ frontier U) :
    ∃ (n : E d) (L : ℝ≥0) (R : ℝ), ‖n‖ = 1 ∧ 0 < R ∧
      (∀ x ∈ frontier U, x ∈ ball z R → ∀ y ∈ frontier U, y ∈ ball z R →
      |Inner.inner ℝ n (x-y)| ≤ (L : ℝ)*‖tangentPart n (x-y)‖) ∧
      ∀ t : ℝ, 0 < t → t < R → z-t • n ∈ U ∧ z+t • n ∉ closure U := by
  obtain ⟨p,hp⟩ := hu
  obtain ⟨r,hr,hrp⟩ := Metric.isOpen_iff.mp ho p hp
  let a := ‖z-p‖
  have ha : 0 < a := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    rintro rfl
    exact hz.2 (by rwa [ho.interior_eq])))
  let n := a⁻¹ • (z-p)
  have hn : ‖n‖ = 1 := by
    unfold n
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < a⁻¹)]
    exact inv_mul_cancel₀ ha.ne'
  have hnp : a • n = z-p := smul_inv_smul₀ ha.ne' _
  let R := min a (r/2)
  have hR : 0 < R := lt_min ha (by positivity)
  let L : ℝ≥0 := ⟨a/R,by positivity⟩
  have slope (x : E d) (hx : x ∈ frontier U) (y : E d) (hy : y ∈ frontier U)
      (hyn : y ∈ ball z R) :
      Inner.inner ℝ n (x-y) ≤ (L : ℝ) * ‖tangentPart n (x-y)‖ := by
    by_contra! h
    let t := Inner.inner ℝ n (x-y)
    let w := tangentPart n (x-y)
    have ht : 0 < t := lt_of_le_of_lt (by positivity) h
    have hw : ‖(a/t) • w‖ < R := by
      rw [norm_smul, Real.norm_eq_abs,abs_of_pos (by positivity : 0 < a/t)]
      change a/R * ‖w‖ < t at h
      rwa [div_mul_eq_mul_div, div_lt_iff₀ ht, mul_comm R, ← div_lt_iff₀ hR, ← div_mul_eq_mul_div]
    have hball : y - (a/t) • (x-y) ∈ ball p r := by
      have he : y - (a/t) • (x-y) - p = (y-z) - (a/t) • w := by
        have e : w = (x-y) - t • n := rfl
        rw [e,smul_sub _ (x-y) (t • n),smul_smul (a/t) t n,div_mul_cancel₀ _ ht.ne',hnp]
        abel
      rw [mem_ball,dist_eq_norm,he]
      apply lt_of_le_of_lt (norm_sub_le _ _)
      rw [mem_ball,dist_eq_norm] at hyn
      linarith only [hyn,hw,show R ≤ r/2 from min_le_right _ _]
    have e : x - t • (t⁻¹ • (x-y)) = y := by rw [smul_inv_smul₀ ht.ne',sub_sub_cancel]
    apply hy.2
    rw [ho.interior_eq, ← e]
    apply convex_ray ho hc ht ha hx.1
    rw [e,smul_smul,← div_eq_mul_inv]
    exact hrp hball
  have cone : ∀ x ∈ frontier U, x ∈ ball z R → ∀ y ∈ frontier U, y ∈ ball z R →
      |Inner.inner ℝ n (x-y)| ≤ (L : ℝ)*‖tangentPart n (x-y)‖ := by
    intro x hx hxz y hy hyz
    refine abs_le.mpr ⟨?_,slope x hx y hy hyz⟩
    have h := slope y hy x hx hxz
    have e : tangentPart n (y-x) = -tangentPart n (x-y) := by
      rw [← neg_sub x y,tangentPart,tangentPart,inner_neg_right,neg_smul]
      abel
    rw [e,norm_neg,← neg_sub x y,inner_neg_right] at h
    exact neg_le.mp h
  have side : ∀ t : ℝ, 0 < t → t < R → z-t • n ∈ U ∧ z+t • n ∉ closure U := by
    intro t ht hl
    have hta := hl.trans_le (show R ≤ a from min_le_left _ _)
    constructor
    · apply convex_ray ho hc ht (sub_pos.mpr hta) hz.1
      rwa [sub_smul,hnp,show z - t • n - (z-p-t • n) = p by abel]
    · intro h
      have h' : z+t • n - t • n - a • n ∈ U := by rwa [add_sub_cancel_right,hnp,sub_sub_cancel]
      have h'' := convex_ray ho hc ht ha h h'
      rw [add_sub_cancel_right] at h''
      exact hz.2 (by rwa [ho.interior_eq])
  exact ⟨n,L,R,hn,hR,cone,side⟩

theorem charts (d : ℕ) : HasOneSidedLipschitzBoundary (region d : Set (E d)) := by
  intro z hz
  let V := ball (0 : E d) (d+3 : ℝ)
  have ne : (d+3 : ℝ) ≠ 0 := by positivity
  rcases boundary.mp hz with hc|hc
  · have ht (x : E d) (hx : x ∈ skin d) : x ∈ frontier (interior (cube d)) := by
      rw [frontier,box_cl,interior_interior]
      obtain ⟨i,hi⟩ := hx.2
      exact ⟨hx.1,fun h => (strict.mp h i).ne hi⟩
    obtain ⟨n,L,R,hn,hr,co,si⟩ := local_cone isOpen_interior box.interior
      ⟨0,strict.mpr (by simp)⟩ (ht z hc)
    obtain ⟨r,h,H⟩ := Metric.isOpen_iff.mp isOpen_ball _ (inner d hc.1)
    have hh (x : E d) (hx : x ∈ frontier (region d : Set (E d))) (h' : x ∈ ball z (min R r)) :
        x ∈ frontier (interior (cube d)) := by
      apply ht
      exact (boundary.mp hx).resolve_right fun he =>
        (mem_sphere.mp he).not_lt (H (ball_subset_ball (min_le_right _ _) h'))
    suffices ∃ G : BoundaryGraph (region d : Set (E d)) z, G.radius = min R r / (4 * ((L : ℝ) + 1)) ∧
        G.axis = -n ∧ LipschitzWith L G.height by
      obtain ⟨G,_,_,hG⟩ := this
      exact ⟨G,L,hG.lipschitzOnWith⟩
    apply ConeChart.exists_graph (region d).isOpen hz (by rwa [norm_neg]) (lt_min hr h)
    · intro x hx hx' y hy hy'
      have he : tangentPart (-n) (x-y) = tangentPart n (x-y) := by
        simp [tangentPart]
      rw [he,inner_neg_left,abs_neg]
      exact co x (hh x hx hx') (ball_subset_ball (min_le_left _ _) hx')
        y (hh y hy hy') (ball_subset_ball (min_le_left _ _) hy')
    intro t h₁ h₂
    obtain ⟨ha,hb⟩ := si t h₁ (lt_min_iff.mp h₂).1
    rw [box_cl] at hb
    rw [smul_neg,sub_neg_eq_add,← sub_eq_add_neg]
    refine ⟨⟨H ?_,hb⟩,?_⟩
    · rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_pos h₁]
      exact (lt_min_iff.mp h₂).2
    intro hh'
    obtain ⟨_,hi,hi'⟩ := _root_.mem_closure_iff.mp hh' _ isOpen_interior ha
    exact hi'.2 (interior_subset hi)
  have hV : z ∈ frontier V := by rwa [show frontier V = _ from frontier_ball (0 : E d) ne]
  obtain ⟨n,L,R,hn,hr,co,si⟩ := local_cone isOpen_ball (convex_ball _ _)
    ⟨0,mem_ball_self (by positivity)⟩ hV
  obtain ⟨r,h,H⟩ := Metric.isOpen_iff.mp (closed d).isOpen_compl z
    (fun hz' => (mem_sphere.mp hc).not_lt (inner d hz'))
  have hh (x : E d) (hx : x ∈ frontier (region d : Set (E d))) (h' : x ∈ ball z (min R r)) :
      x ∈ frontier V := by
    rw [show frontier V = _ from frontier_ball (0 : E d) ne]
    exact (dichotomy hx).resolve_left (H (ball_subset_ball (min_le_right _ _) h'))
  suffices ∃ G : BoundaryGraph (region d : Set (E d)) z, G.radius = min R r / (4 * ((L : ℝ) + 1)) ∧
      G.axis = n ∧ LipschitzWith L G.height by
    obtain ⟨G,_,_,hG⟩ := this
    exact ⟨G,L,hG.lipschitzOnWith⟩
  apply ConeChart.exists_graph (region d).isOpen hz hn (lt_min hr h)
  · intro x hx hx' y hy hy'
    exact co x (hh x hx hx') (ball_subset_ball (min_le_left _ _) hx')
      y (hh y hy hy') (ball_subset_ball (min_le_left _ _) hy')
  intro t h₁ h₂
  obtain ⟨ha,hb⟩ := si t h₁ (lt_min_iff.mp h₂).1
  refine ⟨⟨ha,H ?_⟩,fun he => hb (closure_mono sdiff_subset he)⟩
  rw [mem_ball,dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,hn,mul_one,
    Real.norm_eq_abs,abs_of_pos h₁]
  exact (lt_min_iff.mp h₂).2

end RitzPk.FitV9.Shell.Radial
end
