import RitzPk.BraidV9Root
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.QualitativeFlow
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry PersistentReference FixedFlowHeight
open scoped Classical

variable {n : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy}

open PolynomialHistory.Centered
open RitzPk.FitV9.Tube.Fold

def Prisms (V : Aligned Ω) (Z : Roots V.I) : Prop :=
  (∃ X : Original V.P V.Q 0 (FixedGrid.canonicalBasis (n+1)), X.R = V.R) ∧
  V.offset = Z.offset ∧ History V.R Z.order ∧
  (∀ i a b, columnRank V.P V.Q (FixedChart.physicalVertex V.R.mesh i a) <
    columnRank V.P V.Q (FixedChart.physicalVertex V.R.mesh i b) →
    Z.order.rank (FixedChart.physicalVertex V.R.mesh i a) <
      Z.order.rank (FixedChart.physicalVertex V.R.mesh i b))

set_option maxHeartbeats 3000000 in
theorem align_full (hd : 2 ≤ n+1) (P : FixedFlowHeight Ω)
    (Q : SurfaceP1Hierarchy P.proxy) {D : ℝ} (hD : 0 < D)
    (hc : ∀ i, Core P D ((Q.mesh 0).T i)) (ha : ∃ i, (Q.mesh 0).WholeMapAffine i)
    (hzero : Q.mesh 0 = Q.initial.mesh)
    (hpos : ∀ m, 0 < m → Q.mesh m = FixedGrid.dyadicMesh Q.initial.toFixedRealization m) :
    ∃ (V : Aligned Ω) (Z : Roots V.I), Prisms V Z := by
  let b := FixedGrid.canonicalBasis (n+1)
  let X := original P Q hd 0 b
  let R := X.R
  obtain ⟨j,hj⟩ := ha
  have core (t : Fin (Q.mesh 0).n) : Core P D (R.mesh.T (X.old t)) := by
    change Core P D (X.R.mesh.T (X.old t))
    rw [X.old_T]
    exact hc t
  obtain ⟨O,hr⟩ := refine_rank R.mesh (columnRank P Q)
  have start (i : Fin R.mesh.n) (hi : i ∉ range X.old) :
      InitialStair P Q 0 (orderedReferenceBasis R.mesh O i) (R.mesh.T i).forward := by
    obtain ⟨F,j₀,p,hv,he⟩ := X.collar i hi
    refine ordered_stair F j₀ p b R.mesh O i (hr i) hv he ?_
    intro e
    refine ⟨_,?_,SurfaceTrace.of_dyadic hzero hpos F e⟩
    intro a
    rw [AffineMap.comp_apply,orderedFaceAffine_chainVertex,macroReferenceMap_chainVertex]
    rfl
  obtain ⟨I,l,hI,hchain⟩ := initial_dyadic (by omega) R O (X.old j)
  refine ⟨⟨P,Q,R,I,l,D,hD,?_,?_,?_⟩,⟨O,l,hchain⟩,⟨X,rfl⟩,rfl,history (by omega) O,hr⟩
  · rw [hI]
    exact X.old_affine j hj
  · rw [hI]
    exact core j
  · intro i hi m c h
    have hn : I.subdivision.parent i ∉ range X.old := by
      rintro ⟨t,ht⟩
      exact hi (ht ▸ core t)
    have hs := start (I.subdivision.parent i) hn
    obtain ⟨b₀,u,g,p,h₀,htr,hf⟩ := hs
    have ha' : Chain b₀ l (orderedReferenceBasis I.subdivision.mesh I.order i) := by
      simpa only [Nat.zero_add] using h₀.append (hchain i)
    have hs' : InitialStair P Q l (orderedReferenceBasis I.subdivision.mesh I.order i)
        (R.mesh.T (I.subdivision.parent i)).forward := ⟨b₀,u,g,p,ha',htr,hf⟩
    rw [I.subdivision.forward_eq]
    exact hs'.of_chain h

end RitzPk.Completion.Public.QualitativeFlow
