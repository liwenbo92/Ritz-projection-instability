import RitzPk.Completion.Public.FixedInputs
import RitzPk.Completion.Geometry.SuppliedPlacedLocality
import RitzPk.MappedSequence

/-!
# A physical, localized sequence for the family-first input theorems

We keep a smaller open domain for both the test and the entire compensated
dual inside each compact host. The local gradient support is a consequence
of extension by zero on this very domain. The full reaction estimate is
tested on the whole mapped trial space.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Completion Completion.Public
open Completion.Geometry Completion.Geometry.SuppliedNormalized Completion.Inputs
open scoped Topology Distributions ENNReal

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)}

structure SeparatedHosts (Ω : TopologicalSpace.Opens (E d)) (K : Set (E d))
    (A : ℕ → Set (E d)) where
  compact : ∀ j, IsCompact (A j)
  inside : ∀ j, A j ⊆ K
  disjoint : Pairwise (fun i j => Disjoint (A i) (A j))
  limitPoint : E d
  limitInside : limitPoint ∈ (Ω : Set (E d))
  avoids : ∀ j, limitPoint ∉ A j
  locallyFinite : ∀ x : E d, x ≠ limitPoint →
    ∃ U : Set (E d), IsOpen U ∧ x ∈ U ∧ {j : ℕ | ∃ y ∈ U, y ∈ A j}.Finite

structure LocalizedSeries (M : ℕ → MappedMesh Ω) (k : ℕ) (K : Set (E d))
    (c γ R E₀ : ℝ) where
  compact : IsCompact K
  inside : K ⊆ (Ω : Set (E d))
  body : ℕ → Set (E d)
  hosts : SeparatedHosts Ω K body
  openSet : ℕ → TopologicalSpace.Opens (E d)
  localSubset : ∀ j, (openSet j : Set (E d)) ⊆ body j
  cert : ∀ j, SignedStageCertificate ((M j).pkStage k) K (c * γ^(j+1)) R
  here : ∀ j, PlacedLocality (cert j) (openSet j)
  c_pos : 0 < c
  growth : 1 < γ
  reaction_pos : 0 < R
  energy_nonneg : 0 ≤ E₀
  energy : ∀ j, ‖H01_gradient Ω (H01_test Ω (cert j).input)‖ ≤ E₀ * (1/2 : ℝ)^(j+1)

namespace LocalizedSeries
variable {M : ℕ → MappedMesh Ω} {K : Set (E d)} {c γ R E₀ : ℝ}
  (P : LocalizedSeries M k K c γ R E₀)

theorem support (j : ℕ) : tsupport ((P.cert j).input : E d → ℝ) ⊆ P.body j :=
  (P.here j).input_support.trans (P.localSubset j)

theorem profile (j : ℕ) (x : E d) : (P.cert j).input x = (P.here j).profile x := by
  have h := congrArg (fun w : TestFunction Ω ℝ ⊤ => w x) (P.here j).input_eq
  exact h

theorem nonzero (j : ℕ) {x : E d} (h : (P.cert j).input x ≠ 0) : x ∈ P.body j :=
  P.support j (subset_tsupport _ h)

def family : DisjointPhysicalFamily Ω k where
  locality := Ω
  localityBounded := (M 0).bounded
  localityInside := le_rfl
  stage := fun j => .mapped Ω (M j)
  inner := fun _ => le_rfl
  source := fun j => (P.cert j).input
  dual := fun j => ⟨(P.cert j).dual.val, (PersistentFixed.ambientSpace_eq_of_mapped
    (T := PhysicalStage.mapped Ω (M j) (k := k)) le_rfl (M j) rfl).symm ▸ (P.cert j).dual.property⟩
  host := P.body
  disjoint := P.hosts.disjoint
  hostCompact := P.hosts.compact
  hostInside := fun j => (P.hosts.inside j).trans P.inside
  common := K
  commonCompact := P.compact
  commonInside := P.inside
  commonLocal := P.inside
  hostCommon := P.hosts.inside
  sourceSupport := P.support
  sourceGradient := by
    intro j
    filter_upwards [(P.here j).source_supported.gradientZero] with x hx
    exact fun he => hx (fun hu => he (P.localSubset j hu))
  dualGradient := by
    intro j
    filter_upwards [(P.here j).dual_supported.gradientZero] with x hx
    exact fun he => hx (fun hu => he (P.localSubset j hu))
  sourceRange := fun j x => by erw [P.profile]; exact (P.here j).profile_range x
  sourcePeak := by
    intro j
    obtain ⟨x,hx⟩ := (P.here j).profile_peak
    exact ⟨x,(P.profile _ _).trans hx⟩
  accumulation := P.hosts.limitPoint
  accumulationInside := P.hosts.limitInside
  sourceAtAccumulation := fun j => by
    by_contra hn
    exact P.hosts.avoids j (P.nonzero j hn)
  locallyFiniteOff := by
    intro x hx
    obtain ⟨U,hu,hx',hf⟩ := P.hosts.locallyFinite x hx
    exact ⟨U,hu,hx',hf.subset (by
      rintro j ⟨y,hy,h⟩
      exact ⟨y,hy,P.nonzero j h⟩)⟩
  c := c
  γ := γ
  reaction := R
  CE := E₀
  c_pos := P.c_pos
  γ_gt_one := P.growth
  reaction_pos := P.reaction_pos
  CE_nonneg := P.energy_nonneg
  energy := P.energy
  signal := fun j => (P.cert j).signal_bound
  fullReaction := by
    intro j v
    have hv := v.property
    have hv := SetLike.le_def.mp (le_of_eq (PersistentFixed.ambientSpace_eq_of_mapped _ (M j) rfl)) hv
    exact (P.cert j).allProbe ⟨v.val,hv⟩

theorem operator (j : ℕ) (hd : 2 ≤ d) :
    (P.family.stage j).ambientOperator Ω (P.family.inner j) hd = mappedRitz hd k (M j) := rfl

end LocalizedSeries
end RitzPk
