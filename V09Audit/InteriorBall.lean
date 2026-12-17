import V09Audit.Supplied
import V09Audit.Graph
import RitzPk.Completion.Public.PolynomialReconstruction

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace RitzPk.FitV8.Weak.History
open RitzMain.Analysis.Sobolev RitzMain.Geometry Completion Completion.Public Completion.Geometry
open Completion.Public.PolynomialHistory Set Metric Filter PersistentFixed
open scoped Topology Classical
variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem restricted_modulus (R : FixedRealization Ω)
    (reg : ∀ i, RegularCellExtension (R.mesh.T i) q)
    (S : RawSubdivision R) (t : ℝ) :
    fullVolumeModulus S.realization q t ≤ fullVolumeModulus R q t := by
  classical
  have hbounded : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ (R.mesh.T i).refCell,
      ‖iteratedFDeriv ℝ q (R.mesh.T i).forward x‖ ≤ C := by
    intro i
    let T := R.mesh.T i
    let G := reg i
    have hwithin : ContinuousOn
        (iteratedFDerivWithin ℝ q T.forward G.neighborhood) G.neighborhood :=
      G.regular.continuousOn_iteratedFDerivWithin le_rfl G.neighborhood_open.uniqueDiffOn
    have hglobal : ContinuousOn (iteratedFDeriv ℝ q T.forward) G.neighborhood :=
      hwithin.congr (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ)
        (f := T.forward) q G.neighborhood_open).symm
    have hcompact : IsCompact (R.mesh.T i).refCell := by
      rw [R.mesh.refSimplex]
      exact (Set.finite_range _).isCompact_convexHull ℝ
    obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn (hglobal.mono G.contains)
    refine ⟨max 0 C,le_max_left _ _,?_⟩
    exact fun x hx => (hC x hx).trans (le_max_right _ _)
  choose C hC hK using hbounded
  unfold fullVolumeModulus
  apply add_le_add le_rfl
  apply Real.sSup_le
  · rintro v ⟨i,x,hx,y,hy,hxy,rfl⟩
    change ‖iteratedFDeriv ℝ q (S.mesh.T i).forward x -
      iteratedFDeriv ℝ q (S.mesh.T i).forward y‖ ≤ _
    rw [S.forward_eq]
    refine le_csSup ?_ ⟨S.parent i,x,S.referenceInto i hx,y,S.referenceInto i hy,hxy,rfl⟩
    refine ⟨(∑ j, C j)+(∑ j, C j),?_⟩
    rintro w ⟨j,u,hu,v,hv,_,rfl⟩
    have hj : C j ≤ ∑ l, C l :=
      Finset.single_le_sum (fun l _ => hC l) (Finset.mem_univ j)
    exact (norm_sub_le _ _).trans (add_le_add ((hK j u hu).trans hj) ((hK j v hv).trans hj))
  · apply Real.sSup_nonneg
    rintro v ⟨i,x,hx,y,hy,_,rfl⟩
    exact norm_nonneg _


theorem prepare_ball (hd : 2 ≤ d) (R : FixedRealization Ω)
    (x : E d) (hx : x ∈ (Ω : Set (E d))) (r : ℝ) (hr : 0 < r)
    (fix : ∀ i y, y ∈ (R.mesh.T i).refCell → (R.mesh.T i).forward y ∈ ball x r →
      (R.mesh.T i).forward y = y) :
    ∃ m, ∃ i, (FaceJet.preparation R m).mesh.WholeMapAffine i := by
  obtain ⟨m,hm⟩ := ((FixedGrid.rawDyadic_maxDiameter_tendsto (by omega : 0 < d) R).eventually
    (gt_mem_nhds hr)).exists
  let S := FaceJet.preparation R m
  have h : x ∈ closure (Ω : Set (E d)) := subset_closure hx
  rw [S.mesh.cover] at h
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  refine ⟨m,i,AffineMap.id ℝ _,?_⟩
  intro y hy
  have hb : (S.mesh.T i).forward y ∈ ball x r := mem_ball.mpr
    (((dist_le_diam_of_mem (S.mesh.T i).compactCell.isBounded
      ((S.mesh.T i).mapsForward hy) hi).trans
        (CompatibleNodal.cell_diameter_le_maximum S.mesh i)).trans_lt hm)
  change (S.mesh.T i).forward y = y
  rw [S.forward_eq] at hb ⊢
  exact fix _ _ (S.referenceInto i hy) hb

section
variable {n : ℕ} {D : TopologicalSpace.Opens (E (n+1))}
theorem interior_ball_E3 (hd : 2 ≤ n+1) (hq : 1 ≤ q)
    (hne : (D : Set (E (n+1))).Nonempty)
    (hr : HasOneSidedRegularBoundary (D : Set (E (n+1))) q)
    (U : BoundaryRegularRealization D 1)
    (reg : ∀ i, RegularCellExtension (U.mesh.T i) q)
    (x : E (n+1)) (r : ℝ) (hradius : 0 < r) (hx : x ∈ (D : Set (E (n+1))))
    (G₀ : E (n+1) → E (n+1)) (inj : Function.Injective G₀)
    (agrees : ∀ i, EqOn (U.mesh.T i).forward G₀ (U.mesh.T i).refCell)
    (fixed : EqOn G₀ id (ball x r))
    (good : PaperWindows (fullVolumeModulus U.toRegularRealization.toFixedRealization q)) :
    ∃ (P : BoundaryPresentation D q) (J : P.MixedJoins q) (T : ReconstructedBoundaryReference P),
      J.selected = ∅ ∧ (∃ m, T.realization = (FaceJet.preparation U.toRegularRealization.toFixedRealization m).realization) ∧
      ∃ (B : TopologicalSpace.Opens (E (n+1))), D ≤ B ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
      ∃ K : Set (E (n+1)), IsCompact K ∧ K ⊆ interior T.core ∧
      ∀ k : ℕ, 1 ≤ k → ∃ (C : StructuralConstants (n+1) B) (G : PolynomialGeometryConstants)
        (H : PersistentHistoryConstants (n+1) k) (b M : ℝ), 0 < M ∧ C.support = K ∧
        ∀ ell Λ ν : ℝ, 0 < ell → 0 < Λ → 1 < ν → Result J T C G H hd b M ell Λ ν := by
  obtain ⟨P,rfl,J,hJ⟩ := P18.local_presentation hd hq U hne hr reg
  let R := P.realization.toRegularRealization.toFixedRealization
  have fix (i) (y) (hy : y ∈ (R.mesh.T i).refCell)
      (hb : (R.mesh.T i).forward y ∈ ball x r) : (R.mesh.T i).forward y = y :=
    inj ((fixed hb).trans (agrees i hy))
  obtain ⟨m,i,hi⟩ := prepare_ball hd R x hx r hradius fix
  let S := FaceJet.preparation R m
  obtain ⟨I⟩ := reservoir_of_whole_cell S.realization i hi
  obtain ⟨Y⟩ := volume_trace_refinement P S
  let T : ReconstructedBoundaryReference P :=
    { realization := S.realization
      boundary := Y
      core := I.reservoir
      coreCompact := I.compact
      coreInterior := I.interior_nonempty
      coreInside := I.inside
      coreAffine := by
        intro j hj
        by_cases he : j = I.host
        · subst j
          exact I.affine
        obtain ⟨z,hz,hz'⟩ := hj
        exact (Set.disjoint_left.mp (SuppliedNormalized.original_exterior_disjoint_interior
          S.realization I.host j he) hz (I.hostInside hz')).elim }
  have hreg (j : Fin S.mesh.n) : RegularCellExtension (S.mesh.T j) q := by
    let A := reg (S.parent j)
    exact ⟨A.neighborhood,A.neighborhood_open,(S.referenceInto j).trans A.contains,
      by rw [S.forward_eq]; exact A.regular,
      fun y hy => by rw [S.forward_eq]; exact A.nonsingular y (S.referenceInto j hy)⟩
  refine ⟨P,J,T,hJ,⟨m,rfl⟩,volume_windows hd hq J T hreg ?_⟩
  intro ε hε
  obtain ⟨a,ha,N,h⟩ := extend_windows good ε hε
  refine ⟨a,ha,N,?_⟩
  intro l hl
  obtain ⟨j,h1,h2,h3⟩ := h l hl
  exact ⟨j,h1,h2,(restricted_modulus R reg S _).trans h3⟩
end
end RitzPk.FitV8.Weak.History
end
