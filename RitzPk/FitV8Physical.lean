import RitzPk.FitV8Strip
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Edge
open Polynomial Set Filter
open scoped Topology BigOperators RealInnerProductSpace
variable {q : ℕ} {a h x : ℝ}

def projectedNormal (f : ℝ → ℝ) (Y : ℝ × ℝ) := unitN (deriv f Y.1) (decide (0 < Y.2))

theorem physical_failure (hq : 1 ≤ q) (ha : 0 ≤ a) (hh : 0 < h) (hb : node a h q ≤ 1/2) :
    ∃ U : Set (ℝ × ℝ), U.Nonempty ∧ IsOpen U ∧ ∀ Y ∈ U,
      Y.1 ∈ Ioo a (node a h q) ∧ Y.2 ∈ Ioo (-(q*h)) 0 ∧
      (∃ Z ∈ surface q, IsMinOn (dist (stripMap q a h Y)) (surface q) Z) ∧
      ∀ Z ∈ surface q, IsMinOn (dist (stripMap q a h Y)) (surface q) Z →
        ∃ W ∈ Icc (0:ℝ) (1/2) ×ˢ Icc (-1:ℝ) 1, exactMap q W = Z ∧ 0 < W.2 ∧
          1/2 ≤ dist (projectedNormal (fun x => (poly q a h).eval x) Y)
            (projectedNormal (fun x => x^(q+1)) W) := by
  obtain ⟨U,hn,ho,hU⟩ := nearest_strip hq ha hh hb
  refine ⟨U,hn,ho,?_⟩
  intro Y hY
  obtain ⟨hx,ht,⟨V,hV,hv⟩,hw⟩ := hU Y hY
  refine ⟨hx,ht,⟨_,⟨V,hV,rfl⟩,(to_surface _ _).mp hv⟩,?_⟩
  rintro _ ⟨W,hW,rfl⟩ hm
  have hp := hw W hW ((to_surface _ _).mpr hm)
  refine ⟨W,hW,rfl,hp,?_⟩
  simp only [projectedNormal,show ¬ 0 < Y.2 from not_lt.mpr ht.2.le,hp,decide_true,decide_false]
  apply le_trans _ (PiLp.dist_apply_le _ _ (1 : Fin 3))
  rw [Real.dist_eq,(unit_properties _ _).2.1,(unit_properties _ _).2.1]
  exact opposite _ _ (slope_le q hW.1)

theorem patch_inj (f : ℝ → ℝ) : Function.Injective (patch f) := by
  rintro ⟨x,t⟩ ⟨y,s⟩ he
  have hx := congrArg (fun z : Space => z 0) he
  have ht := congrArg (fun z : Space => z 1) he
  change x = y at hx
  change f x + t = f y + s at ht
  subst y
  exact Prod.ext rfl (add_left_cancel ht)

theorem patch_open (f : ℝ → ℝ) (hf : Continuous f) (U : Set (ℝ × ℝ)) (hu : IsOpen U) :
    ∃ V : Set Space, IsOpen V ∧ patch f '' U = V ∩ Set.range (patch f) := by
  let g (Z : Space) := (Z 0,Z 1 - f (Z 0))
  have hg : Continuous g := by unfold g; fun_prop
  have he (Y : ℝ × ℝ) : g (patch f Y) = Y := by simp [g,patch,vec]
  refine ⟨g ⁻¹' U,hu.preimage hg,Set.ext fun z => ⟨?_,?_⟩⟩
  · rintro ⟨Y,hY,rfl⟩
    exact ⟨show g (patch f Y) ∈ U by rwa [he],⟨Y,rfl⟩⟩
  · rintro ⟨hz,Y,rfl⟩
    exact ⟨Y,by change g (patch f Y) ∈ U at hz; rwa [he] at hz,rfl⟩

end RitzPk.FitV8.Edge
