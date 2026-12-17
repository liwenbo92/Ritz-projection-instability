import RitzPk.Completion.Geometry.FaithfulLiftH01
import RitzMain.Realization.HostPerturbationGeometry

/-! Ambient changes from small displacements supported in the open domain. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal Classical

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- A small displacement glued by zero off the actual open set. -/
structure RegularChange (Ω : TopologicalSpace.Opens (E d)) where
  displacement : E d → E d
  small : LipschitzWith (1/2 : ℝ≥0) displacement
  outside : ∀ x ∉ (Ω : Set (E d)), displacement x = 0

namespace RegularChange
variable (Z W : RegularChange Ω)

/-- The dimension witness is explicit to keep it out of later instances. -/
theorem exists_home (hd : 2 ≤ d) : ∃ e : E d ≃ₜ E d,
    (∀ x, e x = x+Z.displacement x) ∧ LipschitzWith 2 e ∧ LipschitzWith 2 e.symm := by
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨e,he,hf,hg⟩ :=
    RitzMain.Geometry.Collar.exists_halfLipschitz_ambientHomeomorph Z.small
  exact ⟨e,he,hf.weaken (by
    rw [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    norm_num),hg⟩

def home (hd : 2 ≤ d) := Classical.choose (Z.exists_home hd)

theorem home_apply (hd : 2 ≤ d) (x : E d) : Z.home hd x = x+Z.displacement x :=
  (Classical.choose_spec (Z.exists_home hd)).1 x

theorem lipschitz (hd : 2 ≤ d) : LipschitzWith 2 (Z.home hd) :=
  (Classical.choose_spec (Z.exists_home hd)).2.1

theorem inverse_lipschitz (hd : 2 ≤ d) : LipschitzWith 2 (Z.home hd).symm :=
  (Classical.choose_spec (Z.exists_home hd)).2.2

theorem fixed (hd : 2 ≤ d) {x : E d} (hx : x ∉ (Ω : Set (E d))) : Z.home hd x = x := by
  rw [home_apply,Z.outside x hx,add_zero]

theorem image (hd : 2 ≤ d) : Z.home hd '' (Ω : Set (E d)) = (Ω : Set (E d)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    by_contra h
    exact h (show Z.home hd x ∈ (Ω : Set (E d)) by
      rw [(Z.home hd).injective (Z.fixed hd h)]
      exact hx)
  · intro y hy
    refine ⟨(Z.home hd).symm y,?_,(Z.home hd).apply_symm_apply y⟩
    by_contra h
    have he := Z.fixed hd h
    rw [Homeomorph.apply_symm_apply] at he
    exact h (he ▸ hy)

def between (hd : 2 ≤ d) := (Z.home hd).symm.trans (W.home hd)

theorem between_image (hd : 2 ≤ d) :
    Z.between W hd '' (Ω : Set (E d)) = (Ω : Set (E d)) := by
  change ((W.home hd) ∘ (Z.home hd).symm) '' _ = _
  rw [Set.image_comp,Geometry.FaithfulLift.image_symm _ (Z.image hd),W.image]

theorem between_fixed (hd : 2 ≤ d) {x : E d} (hx : x ∉ (Ω : Set (E d))) :
    Z.between W hd x = x := by
  have he : (Z.home hd).symm x = x := by
    exact (congrArg (Z.home hd).symm (Z.fixed hd hx)).symm.trans
      ((Z.home hd).symm_apply_apply x)
  change W.home hd ((Z.home hd).symm x) = x
  rw [he,W.fixed hd hx]

theorem between_lip (hd : 2 ≤ d) : LipschitzWith (2*2) (Z.between W hd) :=
  (W.lipschitz hd).comp (Z.inverse_lipschitz hd)

theorem between_inv (hd : 2 ≤ d) : LipschitzWith (2*2) (Z.between W hd).symm :=
  (Z.lipschitz hd).comp (W.inverse_lipschitz hd)

end RegularChange

end RitzPk.Completion.Public
