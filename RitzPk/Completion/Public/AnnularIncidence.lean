import RitzPk.Completion.Public.PersistentIncidence
import RitzPk.Completion.Geometry.OrderedGridParents
import RitzMain.Geometry.OrderedGridCoverage

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set Metric
open RitzPk.Completion.Geometry PersistentReference
open scoped Classical Topology

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def OnFirstStrip (b : AffineBasis (Fin (d+1)) ℝ (E d))
    (f : E d → E d) (j : Fin d) : Prop :=
  ∀ n : ℕ, ∀ q : OrderedGridCellLabel d (2^n) (pow_pos (by norm_num) n),
    (q.val.1 j).val = 1 → ∃ A : E d →ᵃ[ℝ] E d, EqOn f A
      (affineBasisHull (macroGridBases b (2^n) (pow_pos (by norm_num) n) q))

theorem OnFirstStrip.positive_base {b : AffineBasis (Fin (d+1)) ℝ (E d)}
    {f : E d → E d} {j : Fin d} (h : OnFirstStrip b f j) (n : ℕ) :
    ∀ q : OrderedGridCellLabel d (2^n) (pow_pos (by norm_num) n),
    0 < (q.val.1 j).val → ∃ A : E d →ᵃ[ℝ] E d, EqOn f A
      (affineBasisHull (macroGridBases b (2^n) (pow_pos (by norm_num) n) q)) := by
  induction n with
  | zero =>
    intro q hp
    have hu := (q.val.1 j).isLt
    change (q.val.1 j).val < 1 at hu
    omega
  | succ n ih =>
    have hs := h (n+1)
    intro q hp
    by_cases h1 : (q.val.1 j).val = 1
    · exact hs q h1
    have hn : 0 < (2:ℕ)^n := pow_pos (by norm_num) n
    have h2 : 0 < (2:ℕ) := by decide
    let p := OrderedGridParents.coarseLabel hn h2 q
    have hpos : 0 < (p.val.1 j).val := by
      change 0 < (q.val.1 j).val / 2
      omega
    obtain ⟨A,hA⟩ := ih p hpos
    exact ⟨A,hA.mono (OrderedGridParents.macro_fine_subset_coarse b hn h2 q)⟩

/-- The body is affine. On a prism simplex the distinguished coordinate
is indexed in the actual global vertex order. -/
def AnnularCharts (R : FixedRealization Ω) (O : Order R.mesh) : Prop :=
  ∀ p, R.mesh.WholeMapAffine p ∨
    ∃ j : Fin d, (∀ x ∈ orderedUnitSimplex (Equiv.refl (Fin d)), x j = 0 →
        (R.mesh.T p).forward (macroReferenceMap (orderedReferenceBasis R.mesh O p) x) ∈
          frontier (Ω : Set (E d))) ∧
      OnFirstStrip (orderedReferenceBasis R.mesh O p) (R.mesh.T p).forward j

theorem AnnularCharts.grid {R : FixedRealization Ω} {O : Order R.mesh}
    (h : AnnularCharts R O) : GridAffinity R O 0 := by
  intro n _ p q
  let b := orderedReferenceBasis R.mesh O p
  let r : ℕ := 2^n
  have hr : 0 < r := pow_pos (by norm_num) n
  change (∀ a, (R.mesh.T p).forward (macroGridBases b r hr q a) ∉
    frontier (Ω : Set (E d))) → ∃ A : E d →ᵃ[ℝ] E d,
      EqOn (R.mesh.T p).forward A (affineBasisHull (macroGridBases b r hr q))
  intro hx
  rcases h p with ⟨A,hA⟩|⟨j,hj,hf⟩
  · refine ⟨A,hA.mono ?_⟩
    rw [← orderedReferenceBasis_hull R.mesh O p]
    exact macroGridCellBasis_carrier_subset_macro b r hr q.val.1 q.val.2 q.property
  · apply hf.positive_base n q
    by_contra! hn
    have he : (q.val.1 j).val = 0 := Nat.eq_zero_of_le_zero hn
    apply hx 0
    change (R.mesh.T p).forward (macroReferenceMap b
      (gridCellBasis r hr q.val.1 q.val.2 0)) ∈ frontier (Ω : Set (E d))
    apply hj _ (q.property 0)
    rw [gridCellBasis_apply_coord,chainVertex_zero]
    change ((↑(q.val.1 j).val : ℝ) + 0) / (r : ℝ) = 0
    simp [he]

/-- In particular no boundary-chart input is needed when all original
maps are affine. The same map is used at every level. -/
theorem affine_grid {R : FixedRealization Ω} (O : Order R.mesh)
    (h : ∀ p, R.mesh.WholeMapAffine p) : GridAffinity R O 0 :=
  AnnularCharts.grid (R := R) (O := O) (fun p => Or.inl (h p))

end RitzPk.Completion.Public
