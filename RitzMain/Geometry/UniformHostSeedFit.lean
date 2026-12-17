import RitzMain.Geometry.NormalizedHostCompactness
import RitzMain.Geometry.ScalarPolytopeGeometry

/-!
One positive scalar seed fit before every normalized host.

The common ball is constructed from actual physical inradius in
`NormalizedHostCompactness`. A bounded seed is first fitted inside half of
that fixed ball. Monotonicity of scalar images and interior transfers the
same fit to every host. This proves uniform scalar placement only; no
collar perturbation, mesh quality, or energy estimate is asserted.
-/

set_option autoImplicit false
open Set Metric
open scoped Classical Pointwise

namespace RitzMain.Geometry.Collar
noncomputable section

variable {E : Type*}

/-- The actual finite vertex set of a finite tuple. -/
def hostTupleVertices {ι : Type*} [Fintype ι] (p : ι → E) : Finset E :=
  Finset.univ.image p

theorem coe_hostTupleVertices {ι : Type*} [Fintype ι] (p : ι → E) :
    (hostTupleVertices p : Set E) = range p := by
  ext x
  simp [hostTupleVertices]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem convexHull_hostTupleVertices {ι : Type*} [Fintype ι] (p : ι → E) :
    convexHull ℝ (hostTupleVertices p : Set E) = convexHull ℝ (range p) := by
  rw [coe_hostTupleVertices]

/-- The scale is selected from the bounded seed and one fixed ball before
the family index. The family need not be finite or compact. -/
theorem exists_uniform_scalar_fit_of_common_ball {ι : Type*} {P : Set E}
    (Q : ι → Set E) (hbounded : Bornology.IsBounded P) (r : ℝ) (hr : 0 < r)
    (hball : ∀ i, closedBall (0 : E) r ⊆ Q i) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ i,
      (2 : ℝ) • (ρ • P) ⊆ interior ((1 / 2 : ℝ) • Q i) := by
  have h0 : (0 : E) ∈ interior (closedBall (0 : E) r) :=
    interior_maximal ball_subset_closedBall isOpen_ball (mem_ball_self hr)
  obtain ⟨ρ, hρ, hfit⟩ := exists_positive_scalar_fit_bounded hbounded h0
  refine ⟨ρ, hρ, fun i => hfit.trans (interior_mono ?_)⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨z, hball i hz, rfl⟩

/-- Actual finite scaled vertices retain the seed's zero-interior and use
one scalar for every host containing the fixed ball. -/
theorem exists_uniform_scaled_seed_fit_of_common_ball {ι : Type*}
    (Vp : Finset E) (h0p : (0 : E) ∈ interior (convexHull ℝ (Vp : Set E)))
    (Q : ι → Set E) (r : ℝ) (hr : 0 < r)
    (hball : ∀ i, closedBall (0 : E) r ⊆ Q i) :
    ∃ ρ : ℝ, 0 < ρ ∧
      convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E) =
        ρ • convexHull ℝ (Vp : Set E) ∧
      (0 : E) ∈ interior (convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E)) ∧
      ∀ i, (2 : ℝ) • convexHull ℝ (scaledPolytopeVertices ρ Vp : Set E) ⊆
        interior ((1 / 2 : ℝ) • Q i) := by
  obtain ⟨ρ, hρ, hfit⟩ := exists_uniform_scalar_fit_of_common_ball Q
    (Vp.finite_toSet.isCompact_convexHull ℝ).isBounded r hr hball
  refine ⟨ρ, hρ, convexHull_scaledPolytopeVertices ρ Vp,
    zero_mem_interior_scaledPolytopeHull Vp h0p ρ hρ.ne', ?_⟩
  rw [convexHull_scaledPolytopeVertices]
  exact hfit

/-- A compact full-rank enlargement of the actual controlled host class
and one common positive seed scale are selected before the host tuple. -/
theorem exists_compact_host_family_uniform_seed_fit (d : ℕ) [NeZero d]
    (Vp : Finset (EuclideanSpace ℝ (Fin d)))
    (h0p : (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (Vp : Set (EuclideanSpace ℝ (Fin d)))))
    (B r0 : ℝ) (hr0 : 0 < r0) :
    ∃ (K : Set (Fin (d + 1) → EuclideanSpace ℝ (Fin d))) (ρ : ℝ),
      IsCompact K ∧ 0 < ρ ∧
      (∀ p, (∑ i, p i) = 0 → Metric.diam (convexHull ℝ (range p)) ≤ B →
        r0 ≤ physicalInradius (convexHull ℝ (range p)) → p ∈ K) ∧
      (∀ p ∈ K, AffineIndependent ℝ p ∧
        closedBall (0 : EuclideanSpace ℝ (Fin d)) (r0 / (2 * (d + 1 : ℝ))) ⊆
          convexHull ℝ (range p) ∧ ‖p‖ ≤ B) ∧
      convexHull ℝ (scaledPolytopeVertices ρ Vp : Set (EuclideanSpace ℝ (Fin d))) =
        ρ • convexHull ℝ (Vp : Set (EuclideanSpace ℝ (Fin d))) ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈
        interior (convexHull ℝ (scaledPolytopeVertices ρ Vp : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∀ p ∈ K, (2 : ℝ) •
        convexHull ℝ (scaledPolytopeVertices ρ Vp : Set (EuclideanSpace ℝ (Fin d))) ⊆
        interior ((1 / 2 : ℝ) • convexHull ℝ (range p)) := by
  obtain ⟨K, hK, hcover, hgeom⟩ := exists_compact_normalized_host_family d B r0 hr0
  let Q : K → Set (EuclideanSpace ℝ (Fin d)) := fun p => convexHull ℝ (range p.1)
  have hball (p : K) :
      closedBall (0 : EuclideanSpace ℝ (Fin d)) (r0 / (2 * (d + 1 : ℝ))) ⊆ Q p :=
    (hgeom p p.property).2.1
  obtain ⟨ρ, hρ, hscaled, h0scaled, hfit⟩ :=
    exists_uniform_scaled_seed_fit_of_common_ball Vp h0p Q
      (r0 / (2 * (d + 1 : ℝ))) (by positivity) hball
  refine ⟨K, ρ, hK, hρ, hcover, hgeom, hscaled, h0scaled, ?_⟩
  exact fun p hp => hfit ⟨p, hp⟩

/-- In particular, the same actual finite scaled seed fits every physical
shape-controlled tuple, without a host-dependent choice of scale. -/
theorem exists_uniform_seed_fit_for_controlled_hosts (d : ℕ) [NeZero d]
    (Vp : Finset (EuclideanSpace ℝ (Fin d)))
    (h0p : (0 : EuclideanSpace ℝ (Fin d)) ∈
      interior (convexHull ℝ (Vp : Set (EuclideanSpace ℝ (Fin d)))))
    (B r0 : ℝ) (hr0 : 0 < r0) :
    ∃ ρ : ℝ, 0 < ρ ∧
      convexHull ℝ (scaledPolytopeVertices ρ Vp : Set (EuclideanSpace ℝ (Fin d))) =
        ρ • convexHull ℝ (Vp : Set (EuclideanSpace ℝ (Fin d))) ∧
      (0 : EuclideanSpace ℝ (Fin d)) ∈
        interior (convexHull ℝ (scaledPolytopeVertices ρ Vp : Set (EuclideanSpace ℝ (Fin d)))) ∧
      ∀ p : Fin (d + 1) → EuclideanSpace ℝ (Fin d),
        (∑ i, p i) = 0 → Metric.diam (convexHull ℝ (range p)) ≤ B →
        r0 ≤ physicalInradius (convexHull ℝ (range p)) →
        (2 : ℝ) • convexHull ℝ (scaledPolytopeVertices ρ Vp : Set (EuclideanSpace ℝ (Fin d))) ⊆
          interior ((1 / 2 : ℝ) •
            convexHull ℝ (hostTupleVertices p : Set (EuclideanSpace ℝ (Fin d)))) := by
  obtain ⟨K, ρ, _hK, hρ, hcover, _hgeom, hscaled, h0scaled, hfit⟩ :=
    exists_compact_host_family_uniform_seed_fit d Vp h0p B r0 hr0
  refine ⟨ρ, hρ, hscaled, h0scaled, ?_⟩
  intro p hc hd hi
  rw [convexHull_hostTupleVertices]
  exact hfit p (hcover p hc hd hi)

end
end RitzMain.Geometry.Collar
