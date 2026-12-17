import RitzPk.HostV9Core
noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution.V09
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

open SuppliedSimilarity
variable {Ω : TopologicalSpace.Opens (E d)}

/-- H1 fields on the open cell, constrained only on children of the chosen parent. -/
structure Probe (U : TopologicalSpace.Opens (E d)) (N : MappedMesh Ω)
    (active : Fin N.n → Prop) (k : ℕ) where
  value : Lp ℝ 2 (volume.restrict (U : Set (E d)))
  gradient : Lp (E d) 2 (volume.restrict (U : Set (E d)))
  polynomial : ∀ i, active i → ∃ c : Coefficients d k,
    value =ᵐ[volume.restrict ((N.T i).cell ∩ (U : Set (E d)))] (N.T i).physicalPolynomial c
  weak : ∀ (φ : TestFunction U ℝ ⊤) (v : E d),
    (∫ x in (U : Set (E d)), value x * fderiv ℝ (φ : E d → ℝ) x v) =
      -(∫ x in (U : Set (E d)), inner ℝ (gradient x) v * φ x)

variable {U : TopologicalSpace.Opens (E d)} (c : E d) {r : ℝ} (hr : 0<r)
  (himage : imageOpen c hr D ≤ U) (M : MappedMesh D) (N : MappedMesh Ω)
  (active : Fin N.n → Prop) (parent : Fin M.n → Fin N.n) (hp : ∀ j, active (parent j))
  (A : Fin M.n → E d →ᵃ[ℝ] E d)
  (hA : ∀ j, MapsTo (A j) (M.T j).refCell (N.T (parent j)).refCell)
  (hmap : ∀ j ξ, ξ∈(M.T j).refCell →
    (N.T (parent j)).forward (A j ξ)=SuppliedSimilarity.map c r ((M.T j).forward ξ)) (k : ℕ)

def toFree (v : Probe U N active k) : FreeMappedProbe M (fun _=>k) where
  value := backField c hr D U v.value
  gradient := r • backField c hr D U v.gradient
  polynomial := by
    intro j
    obtain ⟨a,ha⟩ := v.polynomial (parent j) (hp j)
    obtain ⟨b,hb⟩ := physicalPolynomial_map c hr (M.T j) (N.T (parent j))
      (A j) (hA j) (hmap j) a
    have hmem : MapsTo (SuppliedSimilarity.map c r) ((M.T j).cell∩(D:Set (E d)))
        ((N.T (parent j)).cell∩(U:Set (E d))) := by
      intro x hx
      exact ⟨cell_map_mem c hr (M.T j) (N.T (parent j)) (A j) (hA j) (hmap j) hx.1,
        himage ⟨x,hx.2,rfl⟩⟩
    have ha' := ae_map_restrict c hr
      ((M.T j).compactCell.measurableSet.inter D.isOpen.measurableSet)
      ((N.T (parent j)).compactCell.measurableSet.inter U.isOpen.measurableSet) hmem ha
    have hv := (backField_ae c hr himage v.value).filter_mono
      (ae_mono (Measure.restrict_mono_set volume
        (show (M.T j).cell ∩ (D:Set (E d)) ⊆ (D:Set (E d)) from inter_subset_right)))
    refine ⟨b,?_⟩
    filter_upwards [hv,ha',ae_restrict_mem
      ((M.T j).compactCell.measurableSet.inter D.isOpen.measurableSet)] with x hx hp hxcell
    exact hx.trans (hp.trans (hb x hxcell.1))
  weak := backField_weak c hr himage v.value v.gradient v.weak

include hp hA hmap in
theorem probe_bound (hd : 2 ≤ d) {C : ℝ} (hC : 0 ≤ C) (z : H01 D)
    (hreact : ∀ v : FreeMappedProbe M (fun _ => k), freeMappedSup v ≠ ⊤ →
      |freeMappedPair v z| ≤ C*(freeMappedSup v).toReal)
    (v : Probe U N active k) (hne : eLpNorm (v.value : E d → ℝ) ∞
      (volume.restrict (U : Set (E d))) ≠ ⊤) :
    |∫ x in (U : Set (E d)), inner ℝ (v.gradient x)
      (H01_gradient U (place c hr himage z) x)| ≤
        C * (eLpNorm (v.value : E d → ℝ) ∞ (volume.restrict (U : Set (E d)))).toReal := by
  let w := toFree c hr himage M N active parent hp A hA hmap k v
  have hs : freeMappedSup w ≤ eLpNorm (v.value : E d → ℝ) ∞ (volume.restrict (U : Set (E d))) :=
    backField_essentialSup_le c hr himage v.value
  rw [← backField_pair hd c hr himage]
  exact (hreact w (IntrinsicFreePlacement.freeSup_ne_top w)).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hne hs) hC)

end RitzPk.Resolution.V09
