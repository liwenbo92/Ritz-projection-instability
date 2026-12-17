import RitzPk.WedgeV9Normal
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Edge.Global
open Polynomial Set Filter Completion Metric
open scoped Topology BigOperators RealInnerProductSpace Classical
variable {q N : ℕ} {a h x : ℝ} {f g : ℝ → ℝ}

def trueF (q : ℕ) (x : ℝ) := x^(q+1)
theorem smooth (q : ℕ) : ContDiff ℝ 1 (trueF q) := by unfold trueF; fun_prop

def middle := {X : Space | X 0 ∈ Ioo (0:ℝ) (1/2) ∧ X 2 < 1}
theorem open_middle : IsOpen middle :=
  (isOpen_Ioo.preimage (by fun_prop : Continuous fun X : Space => X 0)).inter
    (isOpen_lt (by fun_prop : Continuous fun X : Space => X 2) continuous_const)

theorem on_side (hf : Continuous f) {Z : Space}
    (hz : Z ∈ frontier (Wedge hf : Set Space)) (hm : Z ∈ middle) :
    ∃ W : ℝ × ℝ, W.1 ∈ Ioo (0:ℝ) (1/2) ∧ |W.2| < 1 ∧ patch f W = Z := by
  rw [(Wedge hf).isOpen.frontier_eq,(filled hf).1] at hz
  have e : |Z 1-f (Z 0)| = Z 2 := hz.1.2.1.antisymm
    (le_of_not_gt fun h => hz.2 ⟨hm.1,h,hm.2⟩)
  refine ⟨(Z 0,Z 1-f (Z 0)),hm.1,e.trans_lt hm.2,?_⟩
  ext i
  fin_cases i
  · rfl
  · exact add_sub_cancel _ _
  · exact e

theorem full_nearest (hq : 1 ≤ q) (hh : 0 < h) (ha : 1/8 ≤ a)
    (hb : node a h q ≤ 3/8) (hw : (q:ℝ)*h ≤ 1/16) (hg : Continuous g)
    (he : EqOn g (fun x => (poly q a h).eval x) (Icc a (node a h q))) :
    let D := Wedge (smooth q).continuous
    ∃ V : Set Space, IsOpen V ∧ (V ∩ frontier (Wedge hg : Set Space)).Nonempty ∧
      ∀ X ∈ V ∩ frontier (Wedge hg : Set Space),
        ∃ n, IsOutwardNormal (Wedge hg) X n ∧
          (∃ Z ∈ frontier (D : Set Space), IsMinOn (dist X) (frontier (D : Set Space)) Z) ∧
          ∀ Z ∈ frontier (D : Set Space), IsMinOn (dist X) (frontier (D : Set Space)) Z →
            0 < Z 1 - trueF q (Z 0) ∧
            ∃ m, IsOutwardNormal D Z m ∧ 1/2 ≤ dist n m := by
  intro D
  obtain ⟨U,⟨Y₀,h₀⟩,ho,hU⟩ := physical_failure hq (by linarith) hh (by linarith)
    (a := a)
  obtain ⟨V,hV,hpatch⟩ := patch_open g hg U ho
  have hi : Ioo a (node a h q) ⊆ Ioo (0:ℝ) (1/2) :=
    fun _ h => ⟨by linarith [h.1],by linarith [h.2]⟩
  have ht {t : ℝ} (h' : t ∈ Ioo (-(q*h)) 0) : |t| ≤ 1/16 := by
    rw [abs_of_neg h'.2]; linarith [h'.1]
  have hm (Y) (h : Y ∈ U) : patch g Y ∈ middle :=
    ⟨hi (hU Y h).1,lt_of_le_of_lt (ht (hU Y h).2.1) (by norm_num)⟩
  have hy (Y) (h : Y ∈ U) : Y ∈ Icc (0:ℝ) (1/2) ×ˢ Icc (-1:ℝ) 1 :=
    ⟨Ioo_subset_Icc_self (hi (hU Y h).1),abs_le.mp ((ht (hU Y h).2.1).trans (by norm_num))⟩
  refine ⟨V ∩ middle,hV.inter open_middle,⟨patch g Y₀,⟨?_,hm _ h₀⟩,side hg (hy _ h₀)⟩,?_⟩
  · exact (show patch g Y₀ ∈ V ∩ range (patch g) from hpatch ▸ (show patch g Y₀ ∈ patch g '' U from ⟨_,h₀,rfl⟩)).1
  rintro X ⟨⟨hv,hm'⟩,hz⟩
  obtain ⟨W,_,_,hw'⟩ := on_side hg hz hm'
  obtain ⟨Y,hY,rfl⟩ : X ∈ patch g '' U := by rw [hpatch]; exact ⟨hv,W,hw'⟩
  obtain ⟨hx,hs,_,hall⟩ := hU Y hY
  have hl : |Y.2| < 1 := by linarith [ht hs]
  have hp : patch g Y = stripMap q a h Y := by
    unfold stripMap patch
    rw [he (Ioo_subset_Icc_self hx)]
  have hc : IsCompact (frontier (D : Set Space)) :=
    (filled (smooth q).continuous).2.of_isClosed_subset isClosed_frontier
      (by rw [← (filled (smooth q).continuous).1]; exact frontier_subset_closure)
  have hf : surface q ⊆ frontier (D : Set Space) := by
    rintro _ ⟨Z,hZ,rfl⟩
    exact side (smooth q).continuous hZ
  have hf' : exactMap q Y ∈ frontier (D : Set Space) := hf ⟨Y,hy Y hY,rfl⟩
  refine ⟨_,outward hg (show ContDiff ℝ 1 (fun x => (poly q a h).eval x) by simp only [formula]; fun_prop) hi (he.mono Ioo_subset_Icc_self) Y hx hs.2.ne hl,
    hc.exists_isMinOn ⟨_,hf'⟩ (by fun_prop),?_⟩
  intro Z hZ hmin
  rw [hp] at hmin
  have hd := (hmin hf').trans ((matched hh Y (Ioo_subset_Icc_self hx) false).1.trans
    ((pow_le_of_le_one (by positivity) (by linarith : (q:ℝ)*h ≤ 1) (Nat.succ_ne_zero q)).trans hw))
  have hmid : Z ∈ middle := by
    have hx' := (PiLp.dist_apply_le _ _ (0 : Fin 3)).trans hd
    have hz' := (PiLp.dist_apply_le _ _ (2 : Fin 3)).trans hd
    change dist Y.1 (Z 0) ≤ 1/16 at hx'
    change dist |Y.2| (Z 2) ≤ 1/16 at hz'
    rw [Real.dist_eq,abs_le] at hx' hz'
    exact ⟨⟨by linarith [hx.1],by linarith [hx.2]⟩,by linarith [ht hs]⟩
  obtain ⟨P,hP,hu,rfl⟩ := on_side (smooth q).continuous hZ hmid
  have hP' : patch (trueF q) P ∈ surface q :=
    ⟨P,⟨Ioo_subset_Icc_self hP,abs_le.mp hu.le⟩,rfl⟩
  obtain ⟨Q,_,e,hq',hd'⟩ := hall _ hP' (fun _ h => hmin (hf h))
  have eq : Q = P := patch_inj (trueF q) e
  subst Q
  refine ⟨?_,_,outward (smooth q).continuous (smooth q) Subset.rfl (fun _ _ => rfl)
    P hP hq'.ne' hu,hd'⟩
  change 0 < trueF q P.1 + P.2 - trueF q P.1
  rwa [add_sub_cancel_left]
end RitzPk.FitV8.Edge.Global
