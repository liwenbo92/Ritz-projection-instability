import RitzMain.Geometry.SupportingFaceCover
import RitzMain.Geometry.HomotheticAnnulus

/-!
Actual finite normalized supporting halfspaces of a finite vertex hull.

The functionals are chosen from the proved normalized exposing functionals of
the actual nonempty proper exposed faces. Their closed halfspaces recover the
body by the ordinary gauge; their open halfspaces recover the interior by
finiteness and the open-map property of each nonzero functional. Positive
homotheties replace the threshold one by the actual scaling parameter.
-/

set_option autoImplicit false
open Set
open scoped Pointwise

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev PolytopeSupportIndex (V : Finset E) :=
  {G : Set E // G ∈ properSupportingFaces (convexHull ℝ (V : Set E))}

instance finitePolytopeSupportIndex (V : Finset E) : Finite (PolytopeSupportIndex V) :=
  (finite_properSupportingFaces V).to_subtype

/-- Each index is an actual proper face; normalization is a proved existence
result, so this choice adds no supporting-halfspace representation premise. -/
def polytopeSupportFunctional (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (G : PolytopeSupportIndex V) :
    E →L[ℝ] ℝ :=
  Classical.choose (exists_normalized_exposing_functional h0 G.property.2.2
    G.property.1 G.property.2.1)

theorem polytopeSupportFunctional_spec (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (G : PolytopeSupportIndex V) :
    polytopeSupportFunctional V h0 G ≠ 0 ∧
      (∀ x ∈ convexHull ℝ (V : Set E), polytopeSupportFunctional V h0 G x ≤ 1) ∧
      G.val = {x ∈ convexHull ℝ (V : Set E) | polytopeSupportFunctional V h0 G x = 1} :=
  Classical.choose_spec (exists_normalized_exposing_functional h0 G.property.2.2
    G.property.1 G.property.2.1)

theorem polytopeSupportFunctional_nonzero (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (G : PolytopeSupportIndex V) :
    polytopeSupportFunctional V h0 G ≠ 0 := (polytopeSupportFunctional_spec V h0 G).1

theorem polytopeSupportFunctional_le_one (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (G : PolytopeSupportIndex V)
    {x : E} (hx : x ∈ convexHull ℝ (V : Set E)) :
    polytopeSupportFunctional V h0 G x ≤ 1 := (polytopeSupportFunctional_spec V h0 G).2.1 x hx

theorem polytopeSupportFunctional_face_level (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (G : PolytopeSupportIndex V) :
    G.val = {x ∈ convexHull ℝ (V : Set E) | polytopeSupportFunctional V h0 G x = 1} :=
  (polytopeSupportFunctional_spec V h0 G).2.2

theorem polytopeSupportFunctional_eq_one_of_mem (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (G : PolytopeSupportIndex V)
    {x : E} (hx : x ∈ G.val) : polytopeSupportFunctional V h0 G x = 1 := by
  rw [polytopeSupportFunctional_face_level V h0 G] at hx
  exact hx.2

/-- An outside point has gauge greater than one. Its gauge-normalized
frontier representative belongs to an actual proper supporting face, whose
chosen normalized functional therefore detects the original outside point. -/
theorem mem_convexHull_iff_supportFunctional_le_one (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (x : E) :
    x ∈ convexHull ℝ (V : Set E) ↔
      ∀ G : PolytopeSupportIndex V, polytopeSupportFunctional V h0 G x ≤ 1 := by
  classical
  constructor
  · intro hx G
    exact polytopeSupportFunctional_le_one V h0 G hx
  · intro hsupport
    by_contra hx
    have hclosed : IsClosed (convexHull ℝ (V : Set E)) :=
      (V.finite_toSet.isCompact_convexHull ℝ).isClosed
    have hgmem : gauge (convexHull ℝ (V : Set E)) x ≤ 1 ↔
        x ∈ convexHull ℝ (V : Set E) := by
      simpa only [hclosed.closure_eq] using gauge_le_one_iff_mem_closure (x := x)
        (convex_convexHull ℝ (V : Set E)) (mem_interior_iff_mem_nhds.mp h0)
    have hg : 1 < gauge (convexHull ℝ (V : Set E)) x :=
      lt_of_not_ge (fun hle => hx (hgmem.mp hle))
    have hpos : 0 < gauge (convexHull ℝ (V : Set E)) x := zero_lt_one.trans hg
    obtain ⟨F, hF, hyF⟩ := exists_proper_supporting_face_of_mem_frontier
      (convex_convexHull ℝ (V : Set E)) hclosed h0
      (inv_gauge_smul_mem_frontier (convex_convexHull ℝ (V : Set E)) h0 hpos)
    let G : PolytopeSupportIndex V := ⟨F, hF⟩
    have hmul : (gauge (convexHull ℝ (V : Set E)) x)⁻¹ *
        polytopeSupportFunctional V h0 G x = 1 := by
      have hyone := polytopeSupportFunctional_eq_one_of_mem V h0 G hyF
      simpa only [map_smul, smul_eq_mul] using hyone
    have hvalue : polytopeSupportFunctional V h0 G x =
        gauge (convexHull ℝ (V : Set E)) x := by
      have hh := congrArg (fun t : ℝ => gauge (convexHull ℝ (V : Set E)) x * t) hmul
      simpa only [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul, mul_one] using hh
    have hle := hsupport G
    rw [hvalue] at hle
    exact (not_le_of_gt hg) hle

theorem convexHull_eq_iInter_supportFunctional_le_one (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) :
    convexHull ℝ (V : Set E) =
      ⋂ G : PolytopeSupportIndex V, {x | polytopeSupportFunctional V h0 G x ≤ 1} := by
  ext x
  simpa only [mem_iInter, mem_setOf_eq] using mem_convexHull_iff_supportFunctional_le_one V h0 x

theorem supportFunctional_lt_one_of_mem_interior (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (G : PolytopeSupportIndex V)
    {x : E} (hx : x ∈ interior (convexHull ℝ (V : Set E))) :
    polytopeSupportFunctional V h0 G x < 1 := by
  let l := polytopeSupportFunctional V h0 G
  have hsub : l '' interior (convexHull ℝ (V : Set E)) ⊆ Iic (1 : ℝ) := by
    rintro _ ⟨y, hy, rfl⟩
    exact polytopeSupportFunctional_le_one V h0 G (interior_subset hy)
  have hlopen : IsOpenMap l := l.isOpenMap_of_ne_zero (polytopeSupportFunctional_nonzero V h0 G)
  have hlt : l x ∈ interior (Iic (1 : ℝ)) :=
    (interior_maximal hsub (hlopen _ isOpen_interior)) ⟨x, hx, rfl⟩
  simpa only [interior_Iic, mem_Iio] using hlt

theorem mem_interior_convexHull_iff_supportFunctional_lt_one (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) (x : E) :
    x ∈ interior (convexHull ℝ (V : Set E)) ↔
      ∀ G : PolytopeSupportIndex V, polytopeSupportFunctional V h0 G x < 1 := by
  constructor
  · intro hx G
    exact supportFunctional_lt_one_of_mem_interior V h0 G hx
  · intro hstrict
    have hopen : IsOpen (⋂ G : PolytopeSupportIndex V,
        {y : E | polytopeSupportFunctional V h0 G y < 1}) :=
      isOpen_iInter_of_finite (fun G =>
        isOpen_lt (polytopeSupportFunctional V h0 G).continuous continuous_const)
    have hsub : (⋂ G : PolytopeSupportIndex V,
        {y : E | polytopeSupportFunctional V h0 G y < 1}) ⊆ convexHull ℝ (V : Set E) := by
      intro y hy
      apply (mem_convexHull_iff_supportFunctional_le_one V h0 y).mpr
      intro G
      exact (mem_iInter.mp hy G).le
    exact (interior_maximal hsub hopen) (mem_iInter.mpr hstrict)

theorem interior_convexHull_eq_iInter_supportFunctional_lt_one (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) :
    interior (convexHull ℝ (V : Set E)) =
      ⋂ G : PolytopeSupportIndex V, {x | polytopeSupportFunctional V h0 G x < 1} := by
  ext x
  simpa only [mem_iInter, mem_setOf_eq] using
    mem_interior_convexHull_iff_supportFunctional_lt_one V h0 x

theorem mem_smul_convexHull_iff_supportFunctional_le (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {t : ℝ} (ht : 0 < t) (x : E) :
    x ∈ t • convexHull ℝ (V : Set E) ↔
      ∀ G : PolytopeSupportIndex V, polytopeSupportFunctional V h0 G x ≤ t := by
  rw [mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_convexHull_iff_supportFunctional_le_one V h0]
  apply forall_congr'
  intro G
  rw [map_smul, smul_eq_mul, ← div_eq_inv_mul]
  exact div_le_one ht

theorem smul_convexHull_eq_iInter_supportFunctional_le (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {t : ℝ} (ht : 0 < t) :
    t • convexHull ℝ (V : Set E) =
      ⋂ G : PolytopeSupportIndex V, {x | polytopeSupportFunctional V h0 G x ≤ t} := by
  ext x
  simpa only [mem_iInter, mem_setOf_eq] using mem_smul_convexHull_iff_supportFunctional_le V h0 ht x

theorem mem_interior_smul_convexHull_iff_supportFunctional_lt (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {t : ℝ} (ht : 0 < t) (x : E) :
    x ∈ interior (t • convexHull ℝ (V : Set E)) ↔
      ∀ G : PolytopeSupportIndex V, polytopeSupportFunctional V h0 G x < t := by
  rw [interior_smul₀ ht.ne', mem_smul_set_iff_inv_smul_mem₀ ht.ne',
    mem_interior_convexHull_iff_supportFunctional_lt_one V h0]
  apply forall_congr'
  intro G
  rw [map_smul, smul_eq_mul, ← div_eq_inv_mul]
  exact div_lt_one ht

theorem interior_smul_convexHull_eq_iInter_supportFunctional_lt (V : Finset E)
    (h0 : (0 : E) ∈ interior (convexHull ℝ (V : Set E))) {t : ℝ} (ht : 0 < t) :
    interior (t • convexHull ℝ (V : Set E)) =
      ⋂ G : PolytopeSupportIndex V, {x | polytopeSupportFunctional V h0 G x < t} := by
  ext x
  simpa only [mem_iInter, mem_setOf_eq] using
    mem_interior_smul_convexHull_iff_supportFunctional_lt V h0 ht x

end
end RitzMain.Geometry.Collar
