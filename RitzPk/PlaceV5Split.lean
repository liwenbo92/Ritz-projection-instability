import RitzPk.PlaceV5Pull
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology
variable {m : ℕ}
local notation "D" => Fin (m+2)
local notation "V" => EuclideanSpace ℝ D
local notation "J" => Option (Option (Fin (m+1)))

open RitzMain.Analysis.Sobolev RitzMain.Geometry MeasureTheory Filter
variable {ε : ℝ}

local notation "C" => _root_.Geometry.SimplicialComplex ℝ V
variable {r : ℝ} {K L : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (m+2)))}

open scoped Pointwise

theorem strict_roof {x : V} (hx : x ∈ interior (roof m r)) :
    (∀ i, 0 < x i) ∧ height x < r := by
  have h (z : V) : ∃ t : ℝ, 0 < t ∧ x + t • z ∈ roof m r := by
    have hc : Continuous (fun t : ℝ => x + t • z) := by fun_prop
    have h0 : x + (0:ℝ) • z ∈ interior (roof m r) := by simpa
    exact (Filter.Eventually.and self_mem_nhdsWithin (hc.continuousWithinAt.eventually
      (mem_interior_iff_mem_nhds.mp h0)) : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Set.Ioi 0 ∧
        x + t • z ∈ roof m r).exists
  constructor
  · intro i
    obtain ⟨t,ht,hz⟩ := h (-top m)
    have hp := hz.1 i
    simp at hp
    linarith [mul_pos ht (top_positive m i)]
  obtain ⟨t,ht,hz⟩ := h (top m)
  have hb := hz.2
  rw [show height (x + t • top m) = height x + t*height (top m) by
    simp [height,sum_add_distrib,mul_sum],top_height] at hb
  linarith

theorem small_roof (m : ℕ) : roof m (1/16) = (1/16:ℝ) • roof m 1 := by
  rw [← inner_cover (plug m),innerBlock,simplicialComplexAffineImage_space,(plug m).cover]
  rfl

theorem split_integral (f : V → ℝ) (hf : IntegrableOn f (cavity m)) :
    (∫ x in cavity m, f x) = (∫ x in zone m, f x) +
      ∫ x in (1/16:ℝ) • (cavity m : Set V), f x := by
  have h1 := convex_restrictVolume_eq_interior _ (convex_roof m 1)
  have h2 := convex_restrictVolume_eq_interior _ (convex_band m)
  have h3 := convex_restrictVolume_eq_interior _ (convex_roof m (1/16))
  have h4 : roof m 1 = band m ∪ roof m (1/16) := by
    ext x
    simp only [roof,band,Set.mem_setOf_eq,Set.mem_union]
    constructor
    · rintro ⟨hx,hh⟩
      rcases le_total (height x) (1/16) with h|h
      · exact Or.inr ⟨hx,h⟩
      exact Or.inl ⟨hx,h,hh⟩
    rintro (⟨hx,_,h⟩|⟨hx,h⟩)
    · exact ⟨hx,h⟩
    exact ⟨hx,by linarith⟩
  have hd : AEDisjoint volume (band m) (roof m (1/16)) := by
    have hz : Disjoint (band m) (interior (roof m (1/16))) :=
      Set.disjoint_left.mpr fun _ h k => (strict_roof k).2.not_ge h.2.1
    exact hz.aedisjoint.congr (Filter.EventuallyEq.rfl)
      (interior_ae_eq_of_null_frontier ((convex_roof m (1/16)).addHaar_frontier volume)).symm
  have hm : MeasurableSet (roof m (1/16)) := by
    rw [← roof_span m (by norm_num : (0:ℝ)<1/16),cap,space _ cap_inj]
    exact ((Set.finite_range _).isCompact_convexHull ℝ).measurableSet
  change Integrable f (volume.restrict (interior (roof m 1))) at hf
  rw [← h1,h4] at hf
  change (∫ x in interior (roof m 1), f x) = (∫ x in interior (band m), f x) +
    ∫ x in (1/16:ℝ) • interior (roof m 1), f x
  rw [← h1,← h2,← interior_smul₀ (by norm_num : (1/16:ℝ) ≠ 0),← small_roof,← h3,h4]
  exact setIntegral_union₀ hd hm.nullMeasurableSet (IntegrableOn.mono_set hf Set.subset_union_left)
    (IntegrableOn.mono_set hf Set.subset_union_right)

end RitzPk.CornerV5.Placing
