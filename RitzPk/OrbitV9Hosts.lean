import RitzPk.StepV9Located
import RitzPk.StepV9Traced
import RitzPk.FitV8Joint
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.Centered
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory SeedGrid
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open GridLedger
variable {D : Bank I K} {G : LocalGrids I}

open QualitativeFlow RitzMain.Geometry.OrderedRefinement

open RitzPk.FitV8.Step (p P target site separate)
open Filter
open scoped Topology
variable {m a b : ℕ} {lo up κ : ℝ}

def chart (T : Chart I) : Transition.Point (n+1) → E (n+1) :=
  T.f ∘ macroReferenceMap I.basis

theorem chart_image (T : Chart I) (m : ℕ) (t : Bool) :
    chart T '' target (n+1) m (if t then 2 else 0) =
    T.f '' ((fun x => shiftAt I m t + dyadic m • x) '' affineBasisHull I.basis) := by
  rw [chart,Set.image_comp]
  apply congrArg (T.f '' ·)
  rw [show affineBasisHull I.basis = macroReferenceMap I.basis '' P (n+1) from
    (macroReferenceMap_image_orderedUnitSimplex I.basis).symm,target,image_image,image_image]
  apply image_congr
  intro x _
  have h := (Active.start I).compose (a := m) t x
  rw [Nat.zero_add] at h
  exact h

theorem host_image (T : Chart I) (m : ℕ) :
    hostAt T m = chart T '' target (n+1) m 2 :=
  (hostAt_eq T m).trans (chart_image T m true).symm

theorem reserve_image (T : Chart I) (X : Active I m) :
    (X.subdivision.mesh.T X.active).cell = chart T '' target (n+1) m 0 := by
  have h : EqOn (X.subdivision.mesh.T X.active).forward T.f
      (X.subdivision.mesh.T X.active).refCell := by
    rw [X.subdivision.forward_eq,X.parent_eq]
    apply T.parent.mono
    rw [← X.parent_eq]
    exact X.subdivision.referenceInto _
  rw [← FixedChart.forward_image,h.image_eq,← orderedReferenceBasis_hull _ X.order,
    Twin.translated_hull _ I.basis X.offset m X.basis_eq,X.aligned]
  exact (chart_image T m false).symm

theorem disjoint (T : Chart I) {i j : ℕ} (h : i < j) :
    Disjoint (hostAt T i) (hostAt T j) := by
  rw [host_image,host_image,Set.disjoint_left]
  rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
  have hi : Function.Injective (chart T) := T.f.injective.comp (macroReferenceMap_injective _)
  exact Set.disjoint_left.mp (separate (by omega) h) hx (hi he ▸ hy)

theorem accumulates (T : Chart I) {z : ℕ → E (n+1)} (hz : ∀ j, z j ∈ hostAt T j) :
    Tendsto z atTop (𝓝 (chart T p)) := by
  have hu (j : ℕ) : ∃ u ∈ P (n+1), chart T (site j 2 u) = z j := by
    obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := (host_image T j).subset (hz j)
    exact ⟨u,hu,he⟩
  choose u hu he using hu
  have ht : Tendsto (fun j => site j 2 (u j)) atTop (𝓝 (p : Transition.Point (n+1))) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (show Tendsto (fun j => p i + dyadic j * 3) atTop (𝓝 (p i)) by
        simpa using (dyadic_tendsto_zero.mul_const 3).const_add (p i))
    · intro j
      have hi := (FitV8.Step.p_bounds i).2
      have h0 : 0 < 1/((↑(n+1):ℝ)+1) := by positivity
      simp only [site,Nat.cast_ofNat]
      exact le_add_of_nonneg_right (mul_nonneg (dyadic_pos j).le (by linarith [((hu j).1 i).1]))
    · intro j
      have hi := (FitV8.Step.p_bounds i).1
      have h0 : 0 < 1/((↑(n+1):ℝ)+1) := by positivity
      simp only [site,Nat.cast_ofNat]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith [((hu j).1 i).2]) (dyadic_pos j).le)
  have hc : Continuous (chart T) := T.f.toAffineMap.continuous_of_finiteDimensional.comp
    (macroReferenceMap I.basis).continuous_of_finiteDimensional
  exact ((hc.tendsto _).comp ht).congr' (Eventually.of_forall he)
end RitzPk.Completion.Public.PolynomialHistory.Centered
