import RitzPk.HostV9Probe
noncomputable section
set_option autoImplicit false
namespace RitzPk.Resolution.V09
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open Completion Completion.Public Completion.Geometry Completion.Geometry.SuppliedFamily
open Completion.Geometry.SuppliedNormalized Set MeasureTheory Metric
open scoped Classical ENNReal Distributions Topology NNReal
variable {d k : ℕ} {Q D : TopologicalSpace.Opens (E d)}

open SuppliedSimilarity
variable {Ω U : TopologicalSpace.Opens (E d)}

theorem probe_finite {N : MappedMesh Ω} {active : Fin N.n → Prop}
    (hcover : ∀ x ∈ (U : Set (E d)), ∃ i, active i ∧ x ∈ (N.T i).cell)
    (v : Probe U N active k) :
    eLpNorm (v.value : E d → ℝ) ∞ (volume.restrict (U : Set (E d))) ≠ ⊤ := by
  classical
  choose c hc using fun i : {i : Fin N.n // active i} => v.polynomial i.val i.property
  choose C hC using fun i => (N.T i.val).physicalPolynomial_bound (c i)
  let L := ∑ i : {i : Fin N.n // active i}, max 0 (C i)
  have hle (i : {i : Fin N.n // active i}) : C i ≤ L :=
    (le_max_right 0 (C i)).trans (Finset.single_le_sum
      (fun j _ => le_max_left 0 (C j)) (Finset.mem_univ i))
  have hpoly : ∀ᵐ x ∂volume, ∀ i : {i : Fin N.n // active i},
      x ∈ (N.T i.val).cell ∩ (U : Set (E d)) →
        v.value x = (N.T i.val).physicalPolynomial (c i) x :=
    ae_all_iff.mpr (fun i => (ae_restrict_iff'
      ((N.T i.val).compactCell.measurableSet.inter U.isOpen.measurableSet)).mp (hc i))
  have hbound : ∀ᵐ x ∂volume.restrict (U : Set (E d)), ‖v.value x‖ ≤ L := by
    apply (ae_restrict_iff' U.isOpen.measurableSet).mpr
    filter_upwards [hpoly] with x hx hxD
    obtain ⟨j,hj,hi⟩ := hcover x hxD
    let i : {i : Fin N.n // active i} := ⟨j,hj⟩
    rw [hx i ⟨hi,hxD⟩]
    exact (hC i x hi).trans (hle i)
  rw [eLpNorm_exponent_top]
  exact ((eLpNormEssSup_le_of_ae_bound hbound).trans_lt ENNReal.ofReal_lt_top).ne

def Tight (V : Set (E d)) (z : H01 Ω) : Prop :=
  ∃ K : Set (E d), IsCompact K ∧ K ⊆ V ∧
    ∀ᵐ x ∂volume, x ∉ K → H01_value Ω z x = 0 ∧ H01_gradient Ω z x = 0

theorem tight_place (z : H01 D) (hz : Strict z)
    (c : E d) {r : ℝ} (hr : 0 < r) (h : imageOpen c hr D ≤ Ω) :
    Tight (imageOpen c hr D) (place c hr h z) := by
  obtain ⟨V,hV,u,hK,hsub,rfl⟩ := hz
  refine ⟨SuppliedSimilarity.map c r '' closure (V : Set (E d)),
    hK.image (map_lipschitz c r).continuous, image_mono hsub,?_⟩
  filter_upwards [place_value_ae c hr h (H01_inclusion hV u),
    place_gradient_ae c hr h (H01_inclusion hV u),
    ae_inv c hr (H01_zero_outside V u.property).1,
    ae_inv c hr (H01_zero_outside V u.property).2] with x hv hg hu hd hx
  have ho : inv c r x ∉ (V : Set (E d)) :=
    fun hmem => hx ⟨_,subset_closure hmem,map_inv c hr x⟩
  rw [hv,hg,H01_inclusion_value,H01_inclusion_gradient,
    show H01_value V u (inv c r x) = 0 from hu ho,
    show H01_gradient V u (inv c r x) = 0 from hd ho,mul_zero,smul_zero]
  exact ⟨rfl,rfl⟩

theorem Tight.smul {V : Set (E d)} {z : H01 Ω} (h : Tight V z) (a : ℝ) :
    Tight V (a • z) := by
  obtain ⟨K,hK,hV,ha⟩ := h
  refine ⟨K,hK,hV,?_⟩
  rw [map_smul,map_smul]
  filter_upwards [ha,Lp.coeFn_smul a (H01_value Ω z),Lp.coeFn_smul a (H01_gradient Ω z)]
    with x hx hv hg ho
  simp only [hv,hg,Pi.smul_apply,(hx ho).1,(hx ho).2,smul_zero,and_self]

end RitzPk.Resolution.V09
