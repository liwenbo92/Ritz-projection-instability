import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-!
Actual compact interior homothetic simplex hosts.

The centre is the genuine vertex centroid of a full affine basis. Positive
contraction constructs another actual full affine basis. Its closed carrier is
compact, lies in the original simplex interior, and has a positive closed
metric neighbourhood still inside that interior. All norms and distances are
the actual ambient ones. No interior centre or containment is assumed at the
simplex endpoint, and no domain triangulation or collar is constructed here.
-/

set_option autoImplicit false
open Set

namespace RitzMain.Geometry.OrderedRefinement
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compact convex contraction about an interior point has actual positive
clearance from the complement of the original interior. -/
theorem compact_homothety_inside_interior {S : Set E}
    (hcompact : IsCompact S) (hconvex : Convex ℝ S) {c : E}
    (hc : c ∈ interior S) {t : ℝ} (ht : 0 ≤ t) (hlt : t < 1) :
    IsCompact (AffineMap.homothety c t '' S) ∧
      AffineMap.homothety c t '' S ⊆ interior S ∧
      ∃ ε : ℝ, 0 < ε ∧
        Metric.cthickening ε (AffineMap.homothety c t '' S) ⊆ interior S := by
  have himage : IsCompact (AffineMap.homothety c t '' S) :=
    hcompact.image (AffineMap.homothety_continuous c t)
  have hsubset : AffineMap.homothety c t '' S ⊆ interior S := by
    rintro _ ⟨x, hx, rfl⟩
    have heq : AffineMap.homothety c t x = (1 - t) • c + t • x := by
      change t • (x - c) + c = (1 - t) • c + t • x
      module
    rw [heq]
    exact hconvex.combo_interior_self_mem_interior hc hx (sub_pos.mpr hlt) ht
      (sub_add_cancel 1 t)
  exact ⟨himage, hsubset,
    himage.exists_cthickening_subset_open isOpen_interior hsubset⟩

variable {ι : Type*} [Fintype ι]

/-- The centre is the actual vertex centroid, before choosing a contraction. -/
def simplexHostCenter (b : AffineBasis ι ℝ E) : E := Finset.univ.centroid ℝ b

theorem simplexHostCenter_mem_interior (b : AffineBasis ι ℝ E) :
    simplexHostCenter b ∈ interior (convexHull ℝ (range b)) :=
  b.centroid_mem_interior_convexHull

/-- Unit scaling and translation construct an actual nondegenerate full basis. -/
def simplexHostBasis (b : AffineBasis ι ℝ E) (t : ℝ) (ht : 0 < t) : AffineBasis ι ℝ E :=
  ((1 - t) • simplexHostCenter b) +ᵥ ((Units.mk0 t ht.ne') • b)

theorem simplexHostBasis_apply (b : AffineBasis ι ℝ E) (t : ℝ) (ht : 0 < t) (i : ι) :
    simplexHostBasis b t ht i = simplexHostCenter b + t • (b i - simplexHostCenter b) := by
  change (1 - t) • simplexHostCenter b + t • b i = _
  module

theorem simplexHostBasis_homothety (b : AffineBasis ι ℝ E) (t : ℝ) (ht : 0 < t) (i : ι) :
    simplexHostBasis b t ht i = AffineMap.homothety (simplexHostCenter b) t (b i) := by
  rw [simplexHostBasis_apply]
  exact add_comm _ _

theorem simplexHostBasis_range (b : AffineBasis ι ℝ E) (t : ℝ) (ht : 0 < t) :
    range (simplexHostBasis b t ht) = AffineMap.homothety (simplexHostCenter b) t '' range b := by
  calc
    _ = range (fun i => AffineMap.homothety (simplexHostCenter b) t (b i)) :=
      congrArg Set.range (funext (simplexHostBasis_homothety b t ht))
    _ = _ := Set.range_comp _ _

theorem simplexHostBasis_carrier (b : AffineBasis ι ℝ E) (t : ℝ) (ht : 0 < t) :
    convexHull ℝ (range (simplexHostBasis b t ht)) =
      AffineMap.homothety (simplexHostCenter b) t '' convexHull ℝ (range b) := by
  rw [simplexHostBasis_range,
    (AffineMap.homothety (simplexHostCenter b) t).image_convexHull]

theorem simplexHostBasis_isCompact (b : AffineBasis ι ℝ E) (t : ℝ) (ht : 0 < t) :
    IsCompact (convexHull ℝ (range (simplexHostBasis b t ht))) :=
  (Set.finite_range _).isCompact_convexHull ℝ

theorem simplexHostBasis_nonempty (b : AffineBasis ι ℝ E) (t : ℝ) (ht : 0 < t) :
    (convexHull ℝ (range (simplexHostBasis b t ht))).Nonempty := by
  rw [simplexHostBasis_carrier]
  exact ⟨_, simplexHostCenter b, interior_subset (simplexHostCenter_mem_interior b), rfl⟩

theorem simplexHostBasis_sub (b : AffineBasis ι ℝ E) (t : ℝ) (ht : 0 < t) (i j : ι) :
    simplexHostBasis b t ht i - simplexHostBasis b t ht j = t • (b i - b j) := by
  rw [simplexHostBasis_apply, simplexHostBasis_apply]
  module

theorem simplexHostBasis_norm_sub (b : AffineBasis ι ℝ E) (t : ℝ) (ht : 0 < t) (i j : ι) :
    ‖simplexHostBasis b t ht i - simplexHostBasis b t ht j‖ = t * ‖b i - b j‖ := by
  rw [simplexHostBasis_sub, norm_smul, Real.norm_eq_abs, abs_of_pos ht]

theorem simplexHostBasis_dist (b : AffineBasis ι ℝ E) (t : ℝ) (ht : 0 < t) (i j : ι) :
    dist (simplexHostBasis b t ht i) (simplexHostBasis b t ht j) = t * dist (b i) (b j) := by
  simpa only [dist_eq_norm] using simplexHostBasis_norm_sub b t ht i j

/-- Distinct vertices become strictly closer for a genuine contraction. -/
theorem simplexHostBasis_dist_lt (b : AffineBasis ι ℝ E) (t : ℝ) (ht : 0 < t)
    (hlt : t < 1) {i j : ι} (hij : i ≠ j) :
    dist (simplexHostBasis b t ht i) (simplexHostBasis b t ht j) < dist (b i) (b j) := by
  rw [simplexHostBasis_dist]
  have hdist : 0 < dist (b i) (b j) :=
    dist_pos.mpr (fun heq => hij (b.ind.injective heq))
  nlinarith

/-- The closed homothetic simplex is compactly contained in the original
interior, witnessed also by an actual positive closed-neighbourhood radius. -/
theorem simplexHostBasis_compactlyContained (b : AffineBasis ι ℝ E)
    (t : ℝ) (ht : 0 < t) (hlt : t < 1) :
    IsCompact (convexHull ℝ (range (simplexHostBasis b t ht))) ∧
      convexHull ℝ (range (simplexHostBasis b t ht)) ⊆ interior (convexHull ℝ (range b)) ∧
      ∃ ε : ℝ, 0 < ε ∧ Metric.cthickening ε
        (convexHull ℝ (range (simplexHostBasis b t ht))) ⊆ interior (convexHull ℝ (range b)) := by
  have h := compact_homothety_inside_interior ((Set.finite_range b).isCompact_convexHull ℝ)
    (convex_convexHull ℝ _) (simplexHostCenter_mem_interior b) ht.le hlt
  simpa only [← simplexHostBasis_carrier b t ht] using h

/-- In positive simplex dimension the actual carrier inclusion is proper.
No such assertion is made for a singleton basis in the zero space. -/
theorem simplexHostBasis_ssubset [Nontrivial ι] (b : AffineBasis ι ℝ E)
    (t : ℝ) (ht : 0 < t) (hlt : t < 1) :
    convexHull ℝ (range (simplexHostBasis b t ht)) ⊂ convexHull ℝ (range b) := by
  have hsub := (simplexHostBasis_compactlyContained b t ht hlt).2.1
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  have hnot : b i ∉ interior (convexHull ℝ (range b)) := by
    intro hb
    rw [b.interior_convexHull] at hb
    have hj := hb j
    rw [b.coord_apply_ne hij.symm] at hj
    exact (lt_irrefl (0 : ℝ)) hj
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨hsub.trans interior_subset, ?_⟩
  intro heq
  apply hnot
  apply hsub
  rw [heq]
  exact subset_convexHull ℝ (range b) (mem_range_self i)

/-- A full simplex supplies its own interior centre and actual smaller full
homothetic simplex, without an interior-centre or containment oracle. -/
theorem exists_interior_simplex_host (b : AffineBasis ι ℝ E) (t : ℝ)
    (ht : 0 < t) (hlt : t < 1) :
    ∃ c : E, c ∈ interior (convexHull ℝ (range b)) ∧
      ∃ p : AffineBasis ι ℝ E,
        (∀ i, p i = c + t • (b i - c)) ∧
        convexHull ℝ (range p) = AffineMap.homothety c t '' convexHull ℝ (range b) ∧
        IsCompact (convexHull ℝ (range p)) ∧
        convexHull ℝ (range p) ⊆ interior (convexHull ℝ (range b)) ∧
        (∃ ε : ℝ, 0 < ε ∧ Metric.cthickening ε (convexHull ℝ (range p)) ⊆
          interior (convexHull ℝ (range b))) ∧
        ∀ i j, ‖p i - p j‖ = t * ‖b i - b j‖ := by
  obtain ⟨hcompact, hsubset, hclearance⟩ := simplexHostBasis_compactlyContained b t ht hlt
  exact ⟨simplexHostCenter b, simplexHostCenter_mem_interior b, simplexHostBasis b t ht,
    simplexHostBasis_apply b t ht, simplexHostBasis_carrier b t ht, hcompact, hsubset,
    hclearance, simplexHostBasis_norm_sub b t ht⟩

end
end RitzMain.Geometry.OrderedRefinement
