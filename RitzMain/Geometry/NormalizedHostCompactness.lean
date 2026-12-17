import RitzMain.Geometry.PhysicalInradius
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Tactic

/-!
A concrete compact enlargement of the actual shape-controlled host family.
The source normalization is centroid zero. Physical inradius supplies a
genuine contained half-radius ball; convex averaging moves that ball to the
canonical centroid with one further factor equal to the number of vertices.
Compact standard-simplex weights prove the closed finite-hull membership
graph. Thus the normalized fixed-ball family is compact and all its limits
remain full affine rank. No singular-value or compactness oracle is used.
-/

set_option autoImplicit false
open Set Metric
open scoped Classical

namespace RitzMain.Geometry.Collar
noncomputable section

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem finite_hull_mem_iff_weights (p : ι → E) (x : E) :
    x ∈ convexHull ℝ (range p) ↔
      ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∑ i, w i • p i = x := by
  let T : (ι → ℝ) →ₗ[ℝ] E := ∑ i, (LinearMap.proj (R := ℝ) i).smulRight (p i)
  have hT (w : ι → ℝ) : T w = ∑ i, w i • p i := by simp [T]
  have himage : T '' stdSimplex ℝ ι = convexHull ℝ (range p) := by
    rw [← convexHull_rangle_single_eq_stdSimplex, T.image_convexHull, ← range_comp]
    have hcomp : T ∘ (fun i : ι => Pi.single i (1 : ℝ)) = p := by
      funext i
      simp [T, Pi.single_apply]
    rw [hcomp]
  rw [← himage]
  constructor
  · rintro ⟨w, hw, hTx⟩
    exact ⟨w, hw.1, hw.2, (hT w).symm.trans hTx⟩
  · rintro ⟨w, hw0, hw1, hwx⟩
    exact ⟨w, ⟨hw0, hw1⟩, (hT w).trans hwx⟩

theorem tuple_centroid_eq_average [Nonempty ι] (p : ι → E) :
    Finset.univ.centroid ℝ p = (Fintype.card ι : ℝ)⁻¹ • ∑ i, p i := by
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty)]
  simp only [Finset.centroidWeights_apply, Finset.card_univ]
  rw [Finset.smul_sum]

theorem tuple_centroid_mem_hull [Nonempty ι] (p : ι → E) :
    Finset.univ.centroid ℝ p ∈ convexHull ℝ (range p) := by
  rw [Finset.centroid_def]
  exact affineCombination_mem_convexHull
    (fun i _ => by rw [Finset.centroidWeights_apply]; positivity)
    (Finset.univ.sum_centroidWeights_eq_one_of_nonempty ℝ Finset.univ_nonempty)

/-- An actual contained ball yields a ball around the canonical centroid.
This uses only convex combinations of the actual vertices and the given ball. -/
theorem closedBall_centroid_subset_of_contained_ball [Nonempty ι] (p : ι → E)
    {c : E} {r : ℝ} (hr : 0 ≤ r) (hball : closedBall c r ⊆ convexHull ℝ (range p)) :
    closedBall (Finset.univ.centroid ℝ p) (r / (Fintype.card ι : ℝ)) ⊆
      convexHull ℝ (range p) := by
  let N : ℝ := Fintype.card ι
  have hN : 0 < N := by dsimp [N]; exact_mod_cast Fintype.card_pos
  have hNne : N ≠ 0 := ne_of_gt hN
  let g := Finset.univ.centroid ℝ p
  have hg : g = N⁻¹ • ∑ i, p i := tuple_centroid_eq_average p
  have hc : c ∈ convexHull ℝ (range p) := hball (mem_closedBall_self hr)
  obtain ⟨w, hw0, hw1, hwc⟩ := (finite_hull_mem_iff_weights p c).mp hc
  have hwle (i : ι) : w i ≤ 1 := by
    rw [← hw1]
    exact Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
  intro z hz
  have hzdist : ‖z - g‖ ≤ r / N := by
    simpa only [mem_closedBall, dist_eq_norm] using hz
  let y := c + N • (z - g)
  have hyball : y ∈ closedBall c r := by
    rw [mem_closedBall, dist_eq_norm]
    dsimp [y]
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hN]
    simpa only [mul_comm] using (le_div_iff₀ hN).mp hzdist
  have hy : y ∈ convexHull ℝ (range p) := hball hyball
  let W : Option ι → ℝ := fun o => match o with
    | none => N⁻¹
    | some i => N⁻¹ * (1 - w i)
  let Z : Option ι → E := fun o => match o with
    | none => y
    | some i => p i
  have hW0 : ∀ o, 0 ≤ W o := by
    intro o
    cases o with
    | none => exact inv_nonneg.mpr hN.le
    | some i => exact mul_nonneg (inv_nonneg.mpr hN.le) (sub_nonneg.mpr (hwle i))
  have hsumOne : ∑ i : ι, (1 : ℝ) = N := by simp [N]
  have hW1 : ∑ o : Option ι, W o = 1 := by
    rw [Fintype.sum_option]
    dsimp [W]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hsumOne, hw1]
    field_simp [hNne]
    ring
  have hpartial : (∑ i, (N⁻¹ * (1 - w i)) • p i) = g - N⁻¹ • c := by
    simp_rw [mul_smul, sub_smul, one_smul]
    rw [← Finset.smul_sum, Finset.sum_sub_distrib, smul_sub, hwc, ← hg]
  have hpoint : (∑ o : Option ι, W o • Z o) = z := by
    rw [Fintype.sum_option]
    dsimp [W, Z]
    rw [hpartial]
    dsimp [y]
    rw [smul_add, smul_smul, inv_mul_cancel₀ hNne, one_smul]
    abel
  have hmem : (∑ o : Option ι, W o • Z o) ∈ convexHull ℝ (range p) :=
    (convex_convexHull ℝ _).sum_mem (fun o _ => hW0 o) hW1 (by
      intro o _
      cases o with
      | none => exact hy
      | some i => exact subset_convexHull ℝ _ (mem_range_self i))
  simpa only [hpoint] using hmem

/-- The actual physical supremal inradius supplies a genuine half-radius
ball. No attainment or continuity of that supremum is assumed. -/
theorem closedBall_centroid_subset_of_physicalInradius [Nonempty ι] [Nontrivial E]
    (p : ι → E) (r0 : ℝ) (hr0 : 0 < r0)
    (hrho : r0 ≤ physicalInradius (convexHull ℝ (range p))) :
    closedBall (Finset.univ.centroid ℝ p) (r0 / (2 * (Fintype.card ι : ℝ))) ⊆
      convexHull ℝ (range p) := by
  have hbounded := (finite_range p).isCompact_convexHull ℝ |>.isBounded
  have hne : (convexHull ℝ (range p)).Nonempty :=
    ⟨p (Classical.choice inferInstance), subset_convexHull ℝ _ (mem_range_self _)⟩
  have hhalf : r0 / 2 < sSup (inscribedRadii (convexHull ℝ (range p))) := by
    change r0 / 2 < physicalInradius (convexHull ℝ (range p))
    linarith
  obtain ⟨r, ⟨_hr, c, hball⟩, hlt⟩ :=
    (lt_csSup_iff (inscribedRadii_bddAbove hbounded) (inscribedRadii_nonempty hne)).mp hhalf
  have hsmall : closedBall c (r0 / 2) ⊆ convexHull ℝ (range p) :=
    (closedBall_subset_closedBall hlt.le).trans hball
  simpa only [div_div] using
    closedBall_centroid_subset_of_contained_ball p (by positivity : 0 ≤ r0 / 2) hsmall

/-- The finite-hull membership graph is closed because its barycentric
weights range over the actual compact standard simplex. -/
theorem isClosed_finite_hull_membership_graph :
    IsClosed {q : (ι → E) × E | q.2 ∈ convexHull ℝ (range q.1)} := by
  let F : Set (((ι → E) × E) × stdSimplex ℝ ι) :=
    {z | (∑ i, (z.2 : ι → ℝ) i • z.1.1 i) = z.1.2}
  have hsum : Continuous (fun z : ((ι → E) × E) × stdSimplex ℝ ι =>
      ∑ i, (z.2 : ι → ℝ) i • z.1.1 i) := by
    apply continuous_finsetSum
    intro i _
    exact ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)).smul
      ((continuous_apply i).comp (continuous_fst.comp continuous_fst))
  have hF : IsClosed F := isClosed_eq hsum (continuous_snd.comp continuous_fst)
  have himage : Prod.fst '' F = {q : (ι → E) × E | q.2 ∈ convexHull ℝ (range q.1)} := by
    ext q
    constructor
    · rintro ⟨⟨_q, w⟩, hw, rfl⟩
      exact (finite_hull_mem_iff_weights _ _).mpr ⟨w, w.property.1, w.property.2, hw⟩
    · intro hq
      obtain ⟨w, hw0, hw1, hwq⟩ := (finite_hull_mem_iff_weights _ _).mp hq
      exact ⟨⟨q, ⟨w, hw0, hw1⟩⟩, hwq, rfl⟩
  rw [← himage]
  exact isClosedMap_fst_of_compactSpace F hF

theorem isClosed_fixed_ball_in_finite_hull (r : ℝ) :
    IsClosed {p : ι → E | closedBall (0 : E) r ⊆ convexHull ℝ (range p)} := by
  have hset : {p : ι → E | closedBall (0 : E) r ⊆ convexHull ℝ (range p)} =
      ⋂ x ∈ closedBall (0 : E) r, {p : ι → E | x ∈ convexHull ℝ (range p)} := by
    ext p
    simp only [mem_setOf_eq, mem_iInter, subset_def]
  rw [hset]
  apply isClosed_iInter
  intro x
  apply isClosed_iInter
  intro _hx
  exact isClosed_finite_hull_membership_graph.preimage
    (continuous_id.prodMk continuous_const)

theorem centered_tuple_norm_le_diam [Nonempty ι] (p : ι → E) (hcenter : ∑ i, p i = 0) :
    ‖p‖ ≤ Metric.diam (convexHull ℝ (range p)) := by
  have hg : Finset.univ.centroid ℝ p = 0 := by
    rw [tuple_centroid_eq_average, hcenter, smul_zero]
  have h0 : (0 : E) ∈ convexHull ℝ (range p) := by
    rw [← hg]
    exact tuple_centroid_mem_hull p
  apply (pi_norm_le_iff_of_nonneg Metric.diam_nonneg).mpr
  intro i
  have hdist := Metric.dist_le_diam_of_mem
    ((finite_range p).isCompact_convexHull ℝ).isBounded
    (subset_convexHull ℝ _ (mem_range_self i)) h0
  simpa only [dist_zero_right] using hdist

/-- This is a closed enlargement, not an asserted closed physical-inradius
level set. Its ball condition is derived for every actual controlled host. -/
def centeredBallHostFamily (d : ℕ) (B r : ℝ) :
    Set (Fin (d + 1) → EuclideanSpace ℝ (Fin d)) :=
  {p | (∑ i, p i) = 0 ∧ ‖p‖ ≤ B ∧
    closedBall (0 : EuclideanSpace ℝ (Fin d)) r ⊆ convexHull ℝ (range p)}

theorem isCompact_centeredBallHostFamily (d : ℕ) (B r : ℝ) :
    IsCompact (centeredBallHostFamily d B r) := by
  have hsum : IsClosed {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d) | (∑ i, p i) = 0} :=
    isClosed_eq (by fun_prop) continuous_const
  have hnorm : IsClosed {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d) | ‖p‖ ≤ B} :=
    isClosed_le continuous_norm continuous_const
  have hclosed : IsClosed (centeredBallHostFamily d B r) :=
    hsum.inter (hnorm.inter (isClosed_fixed_ball_in_finite_hull r))
  apply IsCompact.of_isClosed_subset (isCompact_closedBall (0 : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) B)
    hclosed
  intro p hp
  simpa only [mem_closedBall, dist_zero_right] using hp.2.1

theorem centeredBallHostFamily_full_span (d : ℕ) (B r : ℝ) (hr : 0 < r)
    {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hp : p ∈ centeredBallHostFamily d B r) :
    affineSpan ℝ (range p) = ⊤ := by
  have hball : ball (0 : EuclideanSpace ℝ (Fin d)) r ⊆ convexHull ℝ (range p) :=
    ball_subset_closedBall.trans hp.2.2
  have hint := interior_maximal hball isOpen_ball (mem_ball_self hr)
  exact affineSpan_eq_top_of_nonempty_interior ⟨0, hint⟩

theorem centeredBallHostFamily_affineIndependent (d : ℕ) (B r : ℝ) (hr : 0 < r)
    {p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)} (hp : p ∈ centeredBallHostFamily d B r) :
    AffineIndependent ℝ p := by
  have htop := centeredBallHostFamily_full_span d B r hr hp
  have hv : vectorSpan ℝ (range p) = ⊤ :=
    AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d)) htop
  apply (affineIndependent_iff_finrank_vectorSpan_eq (k := ℝ) p
    (by simp : Fintype.card (Fin (d + 1)) = d + 1)).mpr
  rw [hv, finrank_top]
  exact finrank_euclideanSpace_fin

theorem controlled_host_mem_centeredBallHostFamily {d : ℕ} [NeZero d] (B r0 : ℝ) (hr0 : 0 < r0)
    (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hcenter : ∑ i, p i = 0)
    (hdiam : Metric.diam (convexHull ℝ (range p)) ≤ B)
    (hrho : r0 ≤ physicalInradius (convexHull ℝ (range p))) :
    p ∈ centeredBallHostFamily d B (r0 / (2 * (d + 1 : ℝ))) := by
  refine ⟨hcenter, (centered_tuple_norm_le_diam p hcenter).trans hdiam, ?_⟩
  have hg : Finset.univ.centroid ℝ p = 0 := by
    rw [tuple_centroid_eq_average, hcenter, smul_zero]
  simpa only [hg, Fintype.card_fin, Nat.cast_add, Nat.cast_one] using
    closedBall_centroid_subset_of_physicalInradius p r0 hr0 hrho

/-- One actual compact full-rank family and one common physical ball cover
all source-normalized shape-controlled hosts. -/
theorem exists_compact_normalized_host_family (d : ℕ) [NeZero d] (B r0 : ℝ) (hr0 : 0 < r0) :
    ∃ K : Set (Fin (d + 1) → EuclideanSpace ℝ (Fin d)), IsCompact K ∧
      (∀ p, (∑ i, p i) = 0 → Metric.diam (convexHull ℝ (range p)) ≤ B →
        r0 ≤ physicalInradius (convexHull ℝ (range p)) → p ∈ K) ∧
      (∀ p ∈ K, AffineIndependent ℝ p ∧
        closedBall (0 : EuclideanSpace ℝ (Fin d)) (r0 / (2 * (d + 1 : ℝ))) ⊆
          convexHull ℝ (range p) ∧ ‖p‖ ≤ B) := by
  have hr : 0 < r0 / (2 * (d + 1 : ℝ)) := by positivity
  refine ⟨centeredBallHostFamily d B (r0 / (2 * (d + 1 : ℝ))),
    isCompact_centeredBallHostFamily d B _, ?_, ?_⟩
  · exact fun p hc hd hi => controlled_host_mem_centeredBallHostFamily B r0 hr0 p hc hd hi
  · exact fun p hp => ⟨centeredBallHostFamily_affineIndependent d B _ hr hp, hp.2.2, hp.2.1⟩

end
end RitzMain.Geometry.Collar
