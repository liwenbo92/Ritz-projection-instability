import RitzPk.Geometry.CanonicalDualSobolev
import RitzMain.Realization.PhysicalSupportedCellEnergy

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped Classical BigOperators ENNReal

variable {d k : ℕ} {D Ω : TopologicalSpace.Opens (E d)}

/-- Literal inclusion of complete physical top cells. The vertices and
their entire convex hulls are unchanged. -/
def affineSubmeshTopCell (N : BoundaryFittedMesh D) (M : BoundaryFittedMesh Ω)
    (hNM : N.complex ≤ M.complex) :
    simplicialTopCells N.complex ↪ simplicialTopCells M.complex where
  toFun s := ⟨s.val, hNM s.property.1, s.property.2⟩
  inj' := by
    intro s t h
    exact Subtype.ext (congrArg (fun t : simplicialTopCells M.complex => t.val) h)

@[simp] theorem affineSubmeshTopCell_hull
    (N : BoundaryFittedMesh D) (M : BoundaryFittedMesh Ω)
    (hNM : N.complex ≤ M.complex) (s : simplicialTopCells N.complex) :
    simplicialTopCellHull M.complex (affineSubmeshTopCell N M hNM s) =
      simplicialTopCellHull N.complex s := rfl

/-- Actual full simplices are closures of their interiors. This statement
does not identify either physical domain with the interior of its closure. -/
theorem affineTopCell_subset_closure_interior
    (R : _root_.Geometry.SimplicialComplex ℝ (E d)) (s : simplicialTopCells R) :
    simplicialTopCellHull R s ⊆ closure (interior (simplicialTopCellHull R s)) := by
  simpa only [affineBasisHull, range_physicalTopCellBasis, simplicialTopCellHull]
    using affineBasisHull_subset_closure_interior (physicalTopCellBasis R s)

/-- A global top cell outside the retained local complex misses the
actual open local domain, even when it touches the closed patch boundary.
Both density steps concern true full simplex interiors. -/
theorem affineSubmesh_exteriorCell_disjoint
    (N : BoundaryFittedMesh D) (M : BoundaryFittedMesh Ω)
    (hNM : N.complex ≤ M.complex) (t : simplicialTopCells M.complex)
    (ht : t.val ∉ N.complex.faces) :
    Disjoint (simplicialTopCellHull M.complex t) (D : Set (E d)) := by
  have hInterior : Disjoint (interior (simplicialTopCellHull M.complex t))
      (D : Set (E d)) := by
    apply Set.disjoint_left.mpr
    intro x hxt hxD
    obtain ⟨s, hxs⟩ := mem_iUnion.mp
      (simplicialTopCellHull_cover D N.complex N.finite_faces N.carrier_eq hxD)
    have hne : t ≠ affineSubmeshTopCell N M hNM s := by
      intro he
      apply ht
      have hv := congrArg Subtype.val he
      exact hv.symm ▸ s.property.1
    obtain ⟨y, hyt, hys⟩ :=
      mem_closure_iff.mp (affineTopCell_subset_closure_interior N.complex s hxs)
        _ isOpen_interior hxt
    exact (Set.disjoint_left.mp
      (physicalTopCellInteriors_pairwise_disjoint M.complex hne)) hyt hys
  apply Set.disjoint_left.mpr
  intro x hxt hxD
  obtain ⟨y, hyD, hyt'⟩ :=
    mem_closure_iff.mp (affineTopCell_subset_closure_interior M.complex t hxt)
      (D : Set (E d)) D.isOpen hxD
  exact (Set.disjoint_left.mp hInterior) hyt' hyD

/-- The geometric dichotomy is derived from actual subcomplex inclusion.
It is not an assumed compatibility oracle for the global polynomial space. -/
theorem affineSubmesh_globalCell_dichotomy
    (N : BoundaryFittedMesh D) (M : BoundaryFittedMesh Ω)
    (hNM : N.complex ≤ M.complex) (t : simplicialTopCells M.complex) :
    (∃ s : simplicialTopCells N.complex,
      simplicialTopCellHull M.complex t = simplicialTopCellHull N.complex s) ∨
      Disjoint (simplicialTopCellHull M.complex t) (D : Set (E d)) := by
  by_cases ht : t.val ∈ N.complex.faces
  · exact Or.inl ⟨⟨t.val, ht, t.property.2⟩, rfl⟩
  · exact Or.inr (affineSubmesh_exteriorCell_disjoint N M hNM t ht)

/-- Every local full Pk field, including all cell bubbles and boundary
modes allowed by its actual H01 condition, has its literal zero extension
in the full global Pk space. No global nodal-span premise is used. -/
theorem affineSubmesh_zeroExtension_mem
    (N : BoundaryFittedMesh D) (M : BoundaryFittedMesh Ω)
    (hDΩ : D ≤ Ω) (hNM : N.complex ≤ M.complex)
    (z : simplicialFullPk D k N.complex) :
    H01_inclusion hDΩ (z : H01 D) ∈ simplicialFullPk Ω k M.complex := by
  apply (mem_simplicialFullPk_iff Ω k M.complex _).mpr
  intro t ht hcard
  by_cases hlocal : t ∈ N.complex.faces
  · obtain ⟨c, hc⟩ :=
      (mem_simplicialFullPk_iff D k N.complex (z : H01 D)).mp z.property t hlocal hcard
    exact ⟨c, hc⟩
  · refine ⟨0, ?_⟩
    have hmiss := affineSubmesh_exteriorCell_disjoint N M hNM ⟨t, ht, hcard⟩ hlocal
    filter_upwards [ae_restrict_of_ae (H01_zero_outside D (z : H01 D).property).1,
      ae_restrict_mem (t.finite_toSet.isCompact_convexHull ℝ).measurableSet]
      with x hx hxt
    have hxD : x ∉ (D : Set (E d)) := fun h =>
      (Set.disjoint_left.mp hmiss) hxt h
    change H01_value D (z : H01 D) x = evalPolynomial (0 : Coefficients d k) x
    rw [show H01_value D (z : H01 D) x = 0 from hx hxD]
    simp [evalPolynomial]

/-- The extension is linear because it is the existing actual H01
inclusion, now restricted to the proved full-space inclusion. -/
def affineSubmeshZeroExtension
    (N : BoundaryFittedMesh D) (M : BoundaryFittedMesh Ω)
    (hDΩ : D ≤ Ω) (hNM : N.complex ≤ M.complex) :
    simplicialFullPk D k N.complex →ₗ[ℝ] simplicialFullPk Ω k M.complex where
  toFun z := ⟨H01_inclusion hDΩ (z : H01 D),
    affineSubmesh_zeroExtension_mem N M hDΩ hNM z⟩
  map_add' _ _ := Subtype.ext rfl
  map_smul' _ _ := Subtype.ext rfl

@[simp] theorem affineSubmeshZeroExtension_value
    (N : BoundaryFittedMesh D) (M : BoundaryFittedMesh Ω)
    (hDΩ : D ≤ Ω) (hNM : N.complex ≤ M.complex)
    (z : simplicialFullPk D k N.complex) :
    H01_value Ω (affineSubmeshZeroExtension N M hDΩ hNM z : H01 Ω) =
      H01_value D (z : H01 D) := rfl

@[simp] theorem affineSubmeshZeroExtension_gradient
    (N : BoundaryFittedMesh D) (M : BoundaryFittedMesh Ω)
    (hDΩ : D ≤ Ω) (hNM : N.complex ≤ M.complex)
    (z : simplicialFullPk D k N.complex) :
    H01_gradient Ω (affineSubmeshZeroExtension N M hDΩ hNM z : H01 Ω) =
      H01_gradient D (z : H01 D) := rfl

/-- Recover complete matching polynomials from every global full-space
probe by actual H01 welding. The domain may have cracks. -/
theorem affineFullPk_matchedProbe (M : BoundaryFittedMesh Ω)
    (u : simplicialFullPk Ω k M.complex) :
    ∃ p : matchedLocalPk (fun _ : simplicialTopCells M.complex => k)
        (simplicialTopCellHull M.complex),
      ∀ s, H01_value Ω (u : H01 Ω) =ᵐ[volume.restrict (simplicialTopCellHull M.complex s)]
        (p.val s).val := by
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite M.complex M.finite_faces).fintype
  exact exists_matchedLocalPk_of_fullAffineP Ω (fun _ => k)
    (simplicialTopCellHull M.complex) (simplicialTopCellHull_isCompact M.complex)
    (fun _ => convex_convexHull ℝ _) (affineTopCell_subset_closure_interior M.complex)
    (simplicialTopCellHull_ae_cover Ω M.complex M.finite_faces M.carrier_eq) u

/-- Every global probe restricts to the entire free local matched space,
with the actual global essential supremum controlling whole closed cells.
The probe need not vanish on the local patch boundary. -/
theorem affineSubmesh_restrict_globalProbe
    (N : BoundaryFittedMesh D) (M : BoundaryFittedMesh Ω)
    (hDΩ : D ≤ Ω) (hNM : N.complex ≤ M.complex)
    (u : simplicialFullPk Ω k M.complex) :
    ∃ p : matchedLocalPk (fun _ : simplicialTopCells N.complex => k)
        (simplicialTopCellHull N.complex),
      (∀ s, H01_value Ω (u : H01 Ω) =ᵐ[volume.restrict (simplicialTopCellHull N.complex s)]
        (p.val s).val) ∧
      ∀ s x, x ∈ simplicialTopCellHull N.complex s →
        |(p.val s).val x| ≤ (physicalEssentialSup Ω (u : H01 Ω)).toReal := by
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite M.complex M.finite_faces).fintype
  obtain ⟨q, hq⟩ := affineFullPk_matchedProbe M u
  let p : matchedLocalPk (fun _ : simplicialTopCells N.complex => k)
      (simplicialTopCellHull N.complex) :=
    restrictMatchedLocalPk (fun _ => k) (simplicialTopCellHull M.complex)
      (affineSubmeshTopCell N M hNM) q
  have hp (s : simplicialTopCells N.complex) :
      H01_value Ω (u : H01 Ω) =ᵐ[volume.restrict (simplicialTopCellHull N.complex s)]
        (p.val s).val := hq (affineSubmeshTopCell N M hNM s)
  have hfinite : physicalEssentialSup Ω (u : H01 Ω) ≠ ⊤ :=
    fullAffineP_essentialSup_ne_top Ω (fun _ => k) (simplicialTopCellHull M.complex)
      (simplicialTopCellHull_measurableSet M.complex) (simplicialTopCellHull_isBounded M.complex)
      (simplicialTopCellHull_ae_cover Ω M.complex M.finite_faces M.carrier_eq) u
  refine ⟨p, hp, ?_⟩
  intro s x hx
  exact H01_polynomial_abs_le_essentialSup Ω (u : H01 Ω) (p.val s).property
    (simplicialTopCellHull_measurableSet N.complex s)
    (affineTopCell_subset_closure_interior N.complex s)
    ((N.interior_fit s).trans hDΩ) (hp s) hfinite hx

/-- The actual finite sum of local polynomial/Sobolev pairings. Its
enumeration is taken from the literal finite local complex. -/
def affineLocalPairing (N : BoundaryFittedMesh D)
    (p : matchedLocalPk (fun _ : simplicialTopCells N.complex => k)
      (simplicialTopCellHull N.complex)) (z : H01 D) : ℝ := by
  letI : Fintype (simplicialTopCells N.complex) :=
    (simplicialTopCells_finite N.complex N.finite_faces).fintype
  exact ∑ s, ∫ x in simplicialTopCellHull N.complex s,
    inner ℝ (gradient (p.val s).val x) (H01_gradient D z x)

/-- The local free pairing is exactly the ambient Sobolev pairing with
the actual zero-extended dual. The ambient probe is arbitrary H01 and is
only assumed polynomial on the actual local cells, with no local boundary
condition. The support argument uses the true local open domain. -/
theorem affineLocalPairing_eq_dirichlet
    (N : BoundaryFittedMesh D) (hDΩ : D ≤ Ω) (u : H01 Ω) (z : H01 D)
    (p : matchedLocalPk (fun _ : simplicialTopCells N.complex => k)
      (simplicialTopCellHull N.complex))
    (hp : ∀ s, H01_value Ω u =ᵐ[volume.restrict (simplicialTopCellHull N.complex s)]
      (p.val s).val) :
    affineLocalPairing N p z = H01_dirichlet Ω u (H01_inclusion hDΩ z) := by
  letI : Fintype (simplicialTopCells N.complex) :=
    (simplicialTopCells_finite N.complex N.finite_faces).fintype
  have hz : (H01_value Ω (H01_inclusion hDΩ z) : E d → ℝ) =ᵐ[
      volume.restrict (⋃ s : simplicialTopCells N.complex,
        simplicialTopCellHull N.complex s)ᶜ] 0 := by
    have hclosed : IsClosed (⋃ s : simplicialTopCells N.complex,
        simplicialTopCellHull N.complex s) :=
      (isCompact_iUnion (simplicialTopCellHull_isCompact N.complex)).isClosed
    filter_upwards [ae_restrict_of_ae (H01_zero_outside D z.property).1,
      ae_restrict_mem hclosed.measurableSet.compl] with x hx hxout
    exact hx (fun hxD => hxout
      (simplicialTopCellHull_cover D N.complex N.finite_faces N.carrier_eq hxD))
  have hsum := H01_dirichlet_eq_sum_on_supported_topCells Ω N.complex
    (fun s : simplicialTopCells N.complex => s) (fun _ _ h => h)
    (H01_inclusion hDΩ z) u hz
  calc
    affineLocalPairing N p z =
        ∑ s, ∫ x in simplicialTopCellHull N.complex s,
          inner ℝ (H01_gradient Ω (H01_inclusion hDΩ z) x) (H01_gradient Ω u x) := by
      unfold affineLocalPairing
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨c, hc⟩ := (mem_totalDegreeSpace_iff (p.val s).val).mp (p.val s).property
      have hgrad := H01_gradient_eq_polynomialGradient_on_convex Ω u
        (simplicialTopCellHull N.complex s) (convex_convexHull ℝ _) c
        (by rw [hc]; exact hp s)
      rw [hc] at hgrad
      apply integral_congr_ae
      filter_upwards [hgrad] with x hx
      rw [hx, H01_inclusion_gradient]
      exact real_inner_comm _ _
    _ = H01_dirichlet Ω (H01_inclusion hDΩ z) u := hsum.symm
    _ = H01_dirichlet Ω u (H01_inclusion hDΩ z) := real_inner_comm _ _

/-- A free local reaction estimate is transferred to every global full
Pk probe, with its original constant and actual essential supremum.
The local estimate quantifies over all matched probes, not merely H01(D). -/
theorem affineSubmesh_freeReaction_bound
    (N : BoundaryFittedMesh D) (M : BoundaryFittedMesh Ω)
    (hDΩ : D ≤ Ω) (hNM : N.complex ≤ M.complex) (z : H01 D) (C : ℝ)
    (hreact : ∀ p : matchedLocalPk (fun _ : simplicialTopCells N.complex => k)
        (simplicialTopCellHull N.complex), ∀ B : ℝ, 0 ≤ B →
      (∀ s x, x ∈ simplicialTopCellHull N.complex s → |(p.val s).val x| ≤ B) →
        |affineLocalPairing N p z| ≤ C * B)
    (u : simplicialFullPk Ω k M.complex) :
    |H01_dirichlet Ω (u : H01 Ω) (H01_inclusion hDΩ z)| ≤
      C * (physicalEssentialSup Ω (u : H01 Ω)).toReal := by
  obtain ⟨p, hp, hbound⟩ := affineSubmesh_restrict_globalProbe N M hDΩ hNM u
  rw [← affineLocalPairing_eq_dirichlet N hDΩ (u : H01 Ω) z p hp]
  exact hreact p _ ENNReal.toReal_nonneg hbound

end RitzPk.Completion
