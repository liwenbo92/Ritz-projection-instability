import RitzPk.Completion.Geometry.HostAffineCoordinates
import RitzPk.Completion.Geometry.HostProbeRestriction

/-!
# Complete core fields after genuine affine reference reparametrization

The physical core and its H01 source/dual are retained. A final mesh may
represent a core cell using a different actual affine reference chart.
Whole-cell affine identities give every polynomial coefficient in both
directions. Every outer free H1 probe restricts with its original trace,
weak identity and essential supremum. The entire inner H01 dual extends
into the complete final Pk space, including zero polynomials on the
actual exterior cells, and its pairing is exactly preserved.

All assumptions below are explicit subordinate geometry: open-set
inclusion, whole-cell affine chart maps, and the actual exterior/core
dichotomy. None assumes a reaction conclusion or a completion producer.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Host
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped ENNReal Distributions

variable {d : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

private theorem integral_derivative_on_superdomain
    (φ : TestFunction D ℝ ⊤) {U : Set (E d)} (hDU : (D:Set (E d))⊆U)
    (f : E d → ℝ) (v : E d) :
    (∫ x in U, f x*fderiv ℝ (φ:E d→ℝ) x v)=
      ∫ x:E d, f x*fderiv ℝ (φ:E d→ℝ) x v := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hxs : x∉tsupport (φ:E d→ℝ) := fun h => hx (hDU (φ.tsupport_subset h))
  rw [fderiv_of_notMem_tsupport ℝ hxs,ContinuousLinearMap.zero_apply,mul_zero]

private theorem integral_test_on_superdomain
    (φ : TestFunction D ℝ ⊤) {U : Set (E d)} (hDU : (D:Set (E d))⊆U)
    (f : E d → ℝ) : (∫ x in U, f x*φ x)=∫ x:E d, f x*φ x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  have hxs : x∉tsupport (φ:E d→ℝ) := fun h => hx (hDU (φ.tsupport_subset h))
  rw [image_eq_zero_of_notMem_tsupport hxs,mul_zero]

section Restriction
variable (hDΩ : D≤Ω) (M : MappedMesh Ω) (N : MappedMesh D)
  (parent : Fin N.n → Fin M.n) (A : Fin N.n → E d →ᵃ[ℝ] E d)
  (hA : ∀ j, MapsTo (A j) (N.T j).refCell (M.T (parent j)).refCell)
  (hmap : ∀ j, EqOn (N.T j).forward ((M.T (parent j)).forward ∘ A j) (N.T j).refCell)
  (k : ℕ)

/-- Actual free-probe restriction to an affinely reparametrized core.
It uses all degree-k coefficients and every compact test. -/
def reparametrizedFreeProbe (v : FreeMappedProbe M (fun _=>k)) :
    FreeMappedProbe N (fun _=>k) where
  value := restrictLocalField D Ω v.value
  gradient := restrictLocalField D Ω v.gradient
  polynomial := by
    intro j
    obtain ⟨c,hc⟩ := v.polynomial (parent j)
    obtain ⟨b,hb⟩ := physicalPolynomial_pullback (M.T (parent j)) (N.T j)
      (A j) (hA j) (hmap j) c
    have hsub : (N.T j).cell∩(D:Set (E d)) ⊆
        (M.T (parent j)).cell∩(Ω:Set (E d)) := by
      intro x hx
      exact ⟨cell_subset_of_unchanged_map _ _ (A j) (hA j) (hmap j) hx.1,hDΩ hx.2⟩
    have hc' := hc.filter_mono (ae_mono (Measure.restrict_mono_set volume hsub))
    have hv := (restrictLocalField_ae hDΩ v.value).filter_mono
      (ae_mono (Measure.restrict_mono_set volume
        (show (N.T j).cell∩(D:Set (E d))⊆D from inter_subset_right)))
    refine ⟨b,?_⟩
    filter_upwards [hv,hc',ae_restrict_mem
      ((N.T j).compactCell.measurableSet.inter D.isOpen.measurableSet)] with x hx hc hxcell
    exact hx.trans (hc.trans (hb hxcell.1))
  weak := by
    intro φ a
    have houter := v.weak (affineExtendTest hDΩ φ) a
    change (∫ x in (Ω:Set (E d)), v.value x*fderiv ℝ (φ:E d→ℝ) x a)=
      -(∫ x in (Ω:Set (E d)), inner ℝ (v.gradient x) a*φ x) at houter
    rw [integral_derivative_on_superdomain φ hDΩ,
      integral_test_on_superdomain φ hDΩ] at houter
    calc
      (∫ x in (D:Set (E d)), restrictLocalField D Ω v.value x*fderiv ℝ (φ:E d→ℝ) x a)=
          ∫ x in (D:Set (E d)), v.value x*fderiv ℝ (φ:E d→ℝ) x a := by
        apply integral_congr_ae
        filter_upwards [restrictLocalField_ae hDΩ v.value] with x hx
        rw [hx]
      _ = ∫ x:E d, v.value x*fderiv ℝ (φ:E d→ℝ) x a :=
        integral_derivative_on_superdomain φ (Set.Subset.refl _) _ _
      _ = -(∫ x:E d, inner ℝ (v.gradient x) a*φ x) := houter
      _ = -(∫ x in (D:Set (E d)), inner ℝ (v.gradient x) a*φ x) := by
        rw [integral_test_on_superdomain φ (Set.Subset.refl _)]
      _ = -(∫ x in (D:Set (E d)),
          inner ℝ (restrictLocalField D Ω v.gradient x) a*φ x) := by
        congr 1
        apply integral_congr_ae
        filter_upwards [restrictLocalField_ae hDΩ v.gradient] with x hx
        rw [hx]

theorem reparametrizedFreeProbe_sup_le (v : FreeMappedProbe M (fun _=>k)) :
    freeMappedSup (reparametrizedFreeProbe hDΩ M N parent A hA hmap k v)≤freeMappedSup v :=
  restrictLocalField_eLpNorm_le hDΩ v.value ∞

/-- The entire H01 dual is included, so its complete gradient vanishes
outside D. No zero trace is required of the restricted free probe. -/
theorem reparametrizedFreeProbe_pair (v : FreeMappedProbe M (fun _=>k)) (z : H01 D) :
    freeMappedPair (reparametrizedFreeProbe hDΩ M N parent A hA hmap k v) z=
      freeMappedPair v (H01_inclusion hDΩ z) := by
  have hz : ∀ᵐ x ∂volume, x ∉ (D:Set (E d)) → H01_gradient D z x=0 :=
    (H01_zero_outside D z.property).2
  have hD : (∫ x in (D:Set (E d)), inner ℝ (v.gradient x) (H01_gradient D z x))=
      ∫ x:E d, inner ℝ (v.gradient x) (H01_gradient D z x) := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hz] with x hx hxn
    rw [hx hxn,inner_zero_right]
  have hΩ : (∫ x in (Ω:Set (E d)), inner ℝ (v.gradient x) (H01_gradient D z x))=
      ∫ x:E d, inner ℝ (v.gradient x) (H01_gradient D z x) := by
    apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hz] with x hx hxn
    rw [hx (fun h => hxn (hDΩ h)),inner_zero_right]
  change (∫ x in (D:Set (E d)),
    inner ℝ (restrictLocalField D Ω v.gradient x) (H01_gradient D z x))=_
  calc
    _ = ∫ x in (D:Set (E d)), inner ℝ (v.gradient x) (H01_gradient D z x) := by
      apply integral_congr_ae
      filter_upwards [restrictLocalField_ae hDΩ v.gradient] with x hx
      rw [hx]
    _ = ∫ x in (Ω:Set (E d)), inner ℝ (v.gradient x) (H01_gradient D z x) :=
      hD.trans hΩ.symm
    _ = freeMappedPair v (H01_inclusion hDΩ z) := rfl

include hA hmap in
theorem reparametrized_reaction (z : H01 D) {C : ℝ} (hC : 0≤C)
    (hreact : ∀ v : FreeMappedProbe N (fun _=>k), freeMappedSup v≠⊤ →
      |freeMappedPair v z|≤C*(freeMappedSup v).toReal) :
    ∀ v : FreeMappedProbe M (fun _=>k), freeMappedSup v≠⊤ →
      |freeMappedPair v (H01_inclusion hDΩ z)|≤C*(freeMappedSup v).toReal := by
  intro v hv
  let vD := reparametrizedFreeProbe hDΩ M N parent A hA hmap k v
  have hs : freeMappedSup vD≤freeMappedSup v :=
    reparametrizedFreeProbe_sup_le hDΩ M N parent A hA hmap k v
  have hfin : freeMappedSup vD≠⊤ := ne_top_of_le_ne_top hv hs
  have hp := hreact vD hfin
  have he := reparametrizedFreeProbe_pair hDΩ M N parent A hA hmap k v z
  change freeMappedPair vD z=_ at he
  rw [← he]
  exact hp.trans (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hv hs) hC)

end Restriction

/-- The same complete local H01 dual belongs to the complete global
Pk space. Core cells use the actual inverse affine coordinates; every
exterior cell receives the actual zero polynomial. -/
theorem reparametrized_dual_mem (hDΩ : D≤Ω) (M : MappedMesh Ω) (N : MappedMesh D)
    (parent : Fin N.n → Fin M.n) (A : Fin N.n → E d ≃ᵃ[ℝ] E d)
    (hA : ∀ j, BijOn (A j) (N.T j).refCell (M.T (parent j)).refCell)
    (hmap : ∀ j, EqOn (N.T j).forward ((M.T (parent j)).forward ∘ A j) (N.T j).refCell)
    (hexterior : ∀ i, (∃ j, parent j=i) ∨ Disjoint (M.T i).cell (D:Set (E d)))
    (k : ℕ) (z : (N.pkStage k).V) :
    H01_inclusion hDΩ z.val ∈ (M.pkStage k).V := by
  classical
  apply (mem_fullMappedP_iff Ω (fun _=>k) M.T _).mpr
  intro i
  rcases hexterior i with ⟨j,rfl⟩ | hmiss
  · obtain ⟨c,hc⟩ := (mem_fullMappedP_iff D (fun _=>k) N.T z.val).mp z.property j
    obtain ⟨b,hb⟩ := physicalPolynomial_reparametrize (M.T (parent j)) (N.T j)
      (A j) (hA j) (hmap j) c
    have hcell := cell_eq_of_unchanged_bijOn (M.T (parent j)) (N.T j)
      (A j).toAffineMap (hA j) (hmap j)
    refine ⟨b,?_⟩
    change H01_value D z.val =ᵐ[volume.restrict (M.T (parent j)).cell] _
    rw [← hcell]
    filter_upwards [hc,ae_restrict_mem (N.T j).compactCell.measurableSet] with x hx hxcell
    exact hx.trans (hb hxcell)
  · refine ⟨0,?_⟩
    filter_upwards [ae_restrict_of_ae (H01_zero_outside D z.val.property).1,
      ae_restrict_mem (M.T i).compactCell.measurableSet] with x hx hxcell
    change H01_value D z.val x=(M.T i).physicalPolynomial (0:Coefficients d k) x
    rw [show H01_value D z.val x = 0 from hx (fun hxD => Set.disjoint_left.mp hmiss hxcell hxD)]
    simp [MappedCell.physicalPolynomial,evalPolynomial]

end RitzPk.Completion.Geometry.Host
