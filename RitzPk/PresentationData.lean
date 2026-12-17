import RitzPk.PresentationFaces
import RitzPk.Completion.Geometry.SurfaceLipCharts

/-!
# Boundary-only hypotheses

No reference volume, mesh, filling map, or globally Lipschitz inverse is
supplied. The same boundary trace is used on every common face.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open RitzMain.Geometry Completion

variable {q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure Patch (β : E N → E d) (q : ℕ) (σ : Finset (Fin N)) where
  map : E N → E d
  neighborhood : Set (E N)
  isOpen : IsOpen neighborhood
  contains : face σ ⊆ neighborhood
  regular : ContDiffOn ℝ q map neighborhood
  agrees : EqOn map β (face σ)
  lower : ∃ L : ℝ≥0, ∀ x ∈ face σ, ∀ y ∈ face σ, dist x y ≤ L * dist (β x) (β y)

/-- Pure finite simplicial presentations, encoded in the simplex on all
the labels. Arbitrary affine coordinates on closed simplices are allowed
by composing the patch maps with the corresponding affine changes. -/
structure Data (Ω : TopologicalSpace.Opens (E d)) (q N : ℕ) where
  bounded : Bornology.IsBounded (Ω : Set (E d))
  nonempty : (Ω : Set (E d)).Nonempty
  oneSided : HasOneSidedLipschitzBoundary (Ω : Set (E d))
  facets : Finset (Finset (Fin N))
  size : ∀ σ ∈ facets, σ.card = d
  β : E N → E d
  injective : InjOn β (carrier facets)
  image : β '' carrier facets = frontier (Ω : Set (E d))
  patch : ∀ σ ∈ facets, Patch β q σ

namespace Data
variable (B : Data Ω q N)

def Holder (α : ℝ) : Prop :=
  ∀ σ, ∀ h : σ ∈ B.facets, TopDerivativeHolder q α (B.patch σ h).map (face σ)

def HolderBelowOne : Prop := ∀ α : ℝ, 0 < α → α < 1 → B.Holder α

def skeleton : Finset (Finset (Fin N)) :=
  B.facets.biUnion (fun σ => σ.powerset.erase σ)

theorem mem_skeleton (τ : Finset (Fin N)) :
    τ ∈ B.skeleton ↔ ∃ σ ∈ B.facets, τ ⊂ σ := by
  simp only [skeleton,Finset.mem_biUnion,Finset.mem_erase,Finset.mem_powerset,
    Finset.ssubset_iff_subset_ne,and_comm (a := τ ≠ _)]

theorem skeleton_subset : carrier B.skeleton ⊆ carrier B.facets := by
  refine iUnion₂_subset fun τ hτ => ?_
  obtain ⟨σ,hσ,h⟩ := (B.mem_skeleton τ).mp hτ
  exact (face_mono h.1).trans (face_subset hσ)

structure Joins (g : ℕ) where
  pieces : Finset (Finset (Fin N))
  original : pieces ⊆ B.skeleton
  exact : ∀ τ ∈ pieces, ∀ j : Fin d, ∃ p ∈ totalDegreeSpace N g, EqOn (fun x => B.β x j) p (face τ)
  normal : E d → E d
  valid : ∀ x ∈ frontier (Ω : Set (E d)) \ B.β '' carrier pieces, IsOutwardNormal Ω x (normal x)
  continuous : ContinuousOn normal (frontier (Ω : Set (E d)) \ B.β '' carrier pieces)

theorem Joins.subset {g : ℕ} (J : B.Joins g) : carrier J.pieces ⊆ carrier B.facets :=
  (iUnion₂_subset fun _ h => face_subset (J.original h)).trans B.skeleton_subset

theorem smooth_trace (hq : 1 ≤ q) :
    ∃ G : E N → E d, ContDiff ℝ 1 G ∧ EqOn G B.β (carrier B.facets) := by
  apply glue
  intro σ hσ
  let T := B.patch σ hσ
  obtain ⟨G,hG,h⟩ := globalize (face_compact σ).isClosed T.isOpen T.contains T.regular
  exact ⟨G,hG.of_le (by exact_mod_cast hq),fun x hx => (h x hx).eq_of_nhds.trans (T.agrees hx)⟩

theorem continuous : ContinuousOn B.β (carrier B.facets) := by
  let f : B.facets → Set (E N) := fun i => face i.val
  have hc : ContinuousOn B.β (⋃ i, f i) := by
    apply (locallyFinite_of_finite f).continuousOn_iUnion (fun i => (face_compact i.val).isClosed)
    intro i
    let T := B.patch i.val i.property
    exact (T.regular.continuousOn.mono T.contains).congr T.agrees.symm
  exact hc.mono (iUnion₂_subset fun σ h => subset_iUnion f ⟨σ,h⟩)

include B in
theorem compact : IsCompact (frontier (Ω : Set (E d))) := by
  rw [← B.image]
  exact (carrier_compact B.facets).image_of_continuousOn B.continuous

end Data

end RitzPk.Presentation
