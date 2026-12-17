import RitzPk.FoldV9Host
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace RitzPk.FitV9.Tube.Fold
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter MeasureTheory
open RitzMain.Geometry.AffineInterpolation
open Completion Completion.Geometry Completion.Public Completion.Geometry.Prism
open QualitativeFlow.OriginalTiles
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {O Ω : TopologicalSpace.Opens (E d)}

open QualitativeFlow PersistentReference PersistentFixed
open RitzMain.Geometry.OrderedRefinement RitzMain.Geometry.Collar
variable {R : FixedRealization Ω}

structure State (R : FixedRealization Ω) where
  S : RawSubdivision R
  order : Order S.mesh

namespace State

def split (X : State R) := Grid.rawFixedSubdivision X.S.realization X.order 2 (by decide)
def next (X : State R) : State R :=
  ⟨X.S.trans X.split,Grid.inheritedOrder X.S.realization X.order 2 (by decide)⟩

def seq (O : Order R.mesh) : ℕ → State R
  := Nat.rec (motive := fun _ => State R) ⟨RawSubdivision.refl R,O⟩ (fun _ X => X.next)

variable (O : Order R.mesh)

theorem step (j : ℕ) :
    (seq O (j+1)).S = (seq O j).S.trans (seq O j).split ∧
    ∀ k : ℕ, Nonempty (MappedSubdivision (fun _ => k) (seq O j).S.mesh.T (fun _ => k)
      (seq O (j+1)).S.mesh.T) :=
  ⟨rfl,fun k => ⟨(seq O j).split.fixedRefinement.subdivision k⟩⟩

theorem chain (j : ℕ) (t : Fin (seq O j).S.mesh.n) :
    Chain (orderedReferenceBasis R.mesh O ((seq O j).S.parent t)) j
      (orderedReferenceBasis (seq O j).S.mesh (seq O j).order t) := by
  induction j with
  | zero => exact Chain.root
  | succ j ih =>
    let X := seq O j
    let Y := X.S.realization
    let a := (Grid.enumeration Y.mesh X.order 2 (by decide)).symm t
    let z := Grid.chainLabel Y.mesh X.order 2 (by decide) a
    have he : Grid.bases Y.mesh X.order a.1 2 (by decide) z =
        orderedReferenceBasis (Grid.rawMesh Y X.order 2 (by decide))
          (Grid.inheritedOrder Y X.order 2 (by decide)) t := by
      simpa only [a,z,Equiv.apply_symm_apply] using
        (Grid.inherited_orderedReferenceBasis Y X.order 2 (by decide) a).symm
    change Chain _ _ (orderedReferenceBasis (Grid.rawMesh Y X.order 2 (by decide))
      (Grid.inheritedOrder Y X.order 2 (by decide)) t)
    rw [← he]
    exact (ih a.1).step 1 (by decide) z

def Direct (j : ℕ) (S : RawSubdivision R) (P : Order S.mesh) (t : Fin S.mesh.n) : Prop :=
  ∃ (N : ℕ) (hN : 0 < N) (z : OrderedGridCellLabel d N hN),
    N = 2^j ∧ orderedReferenceBasis S.mesh P t =
      macroGridBases (orderedReferenceBasis R.mesh O (S.parent t)) N hN z ∧
    (S.mesh.T t).cell = (R.mesh.T (S.parent t)).forward ''
      affineBasisHull (macroGridBases (orderedReferenceBasis R.mesh O (S.parent t)) N hN z)

theorem direct_of_chain {j : ℕ} {S : RawSubdivision R} {P : Order S.mesh} {t : Fin S.mesh.n}
    (hc : Chain (orderedReferenceBasis R.mesh O (S.parent t)) j (orderedReferenceBasis S.mesh P t)) :
    Direct O j S P t := by
  obtain ⟨N,hN,z,he,hz⟩ := hc.product
  refine ⟨N,hN,z,he,hz,?_⟩
  rw [← hz,orderedReferenceBasis_hull,S.original_image]

theorem direct (j : ℕ) (t : Fin (seq O j).S.mesh.n) :
    Direct O j (seq O j).S (seq O j).order t :=
  direct_of_chain O (chain O j t)

end State
end RitzPk.FitV9.Tube.Fold
end
