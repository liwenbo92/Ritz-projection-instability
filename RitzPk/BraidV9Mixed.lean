import RitzPk.UnionV9Boundary
import RitzPk.BraidV9Root
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8
open RitzMain.Analysis.Sobolev Completion Completion.Public
open Completion.Public.PolynomialHistory Set Filter
open Completion.Public.PolynomialHistory.Twin Completion.Inputs
open scoped Topology

variable {n q : ℕ} {Ω : TopologicalSpace.Opens (E (n+1))}

theorem root_catalogue (hd : 2 ≤ n+1) (hq : 1 ≤ q) (P : BoundaryPresentation Ω q)
    (hne : (Ω : Set (E (n+1))).Nonempty) :
    ∃ Y : ProjectedCatalogue hd P, Y.I.support ⊆ interior Y.T.core ∧ Nonempty (Centered.Roots Y.I) := by
  obtain ⟨T,reg,⟨tr⟩⟩ := projected_reconstruction hd hq P hne
  obtain ⟨I,hI,hz⟩ := RegularLocalization.root_inside (by omega) T.realization T.coreInterior T.coreInside
  obtain ⟨G⟩ := degreeBanks_exists hd I
  refine ⟨⟨T,fun i => Classical.choice (reg i),tr,I,hI.trans interior_subset,T.coreAffine _ ?_,G⟩,hI,hz⟩
  obtain ⟨x,hx⟩ := I.subdivision.mesh.interiorsNonempty I.cell
  have hx' : x ∈ I.support := interior_subset hx
  exact ⟨x,I.subdivision.physical_subset I.cell hx',interior_subset (hI hx')⟩

end RitzPk.FitV8
end
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Linked
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.Geometry.PersistentReference
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set Filter MeasureTheory
open scoped Topology NNReal Distributions Classical
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k} {ell ε Λ ν b : ℝ} {K : ℝ≥0}

open AvailableScales
variable {P : BoundaryPresentation Ω q} {seams : Set (E (n+1))}

set_option maxHeartbeats 4500000 in
theorem mixed_roots (hd : 2 ≤ n+1) (hq : 1 ≤ q) (J : P.MixedJoins q)
    (hP : P.HolderBelowOne) (hne : (Ω : Set (E (n+1))).Nonempty) (hell : 0 < ell) :
    ∃ (Y : ProjectedCatalogue hd P) (Z : Centered.Roots Y.I) (B : TopologicalSpace.Opens (E (n+1))) (hB : Ω ≤ B),
    Tube.Fold.History Y.T.realization Z.order ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∃ (L : Scheduled.Table Y.I J.selected q hd B ell) (T : Plan (n+1)) (b M : ℕ → ℝ),
    (∀ s, 0 < M s) ∧
    ∀ ε : ℝ, 0 < ε → ∃ u : H01 Ω, Common Ω ε Y.I.support u ∧
    ∀ (s : ℕ) (Λ ν : ℝ), 0 < Λ → 1 < ν →
    ∃ (r t : ℕ) (D : Scheduled.Row Y.I J.selected q (s+1) hd (L.C s) (L.G s) (L.H s) ell
          (demand t) (slope t) r)
      (m : ℕ) (hg : ThinGrade D.family Λ ν m),
      let X := thinExtras D.motion hg
      let F := thinFamily D.family hg
      Follows T X (fun j => D.level (2*j+m)) (L.H s).coarseLower (L.H s).coarseUpper ∧
      HEq D (L.row r) ∧ (Centered.Physical Y.I (s+1) D.persistent.coarseLevel D.persistent.boundaryLevel D.raw ∧ Centered.Exterior Z D.persistent.boundaryLevel D.raw) ∧ Y.I.support ⊆ interior Y.T.core ∧ Scheduled.LocalRow D Y.T.core ∧ FitV8.FullLimits X (thinHistory D.history hg) ∧
      Nonempty (SharpPolynomialRates X (L.G s)) ∧
      (∀ j, FitV8.TargetNormals J X (L.G s) j ∧ FitV8.CompactStage X (b s) (M s) j) ∧
      (3 ≤ n+1 → FixedInputGrowth F (H01_inclusion hB u) ∧
        ∀ j, H01_inclusion (F.inner j) ((X.transport j).map u) = H01_inclusion hB u) := by
  obtain ⟨Y,hcore,⟨Z⟩⟩ := FitV8.root_catalogue hd hq P hne
  obtain ⟨B,hB,hb,hbuf⟩ := NodalImage.buffer_exists P.realization.mesh.bounded
  obtain ⟨L,hL⟩ := Scheduled.indexed_table_exists hd hq J Y hP hB hb hbuf hell
  have h (s : ℕ) : ∃ b M : ℝ, 0 < M ∧ Cut Ω q hd (L.G s) b M :=
    FitV8.compact_sharp hq P.realization.mesh.bounded hd (L.G s)
  choose b M hM ht using h
  obtain ⟨T,hT,_⟩ := schedule (n := n) (fun i => (L.row i).level) (fun i => (L.row i).address_eq)
    (fun i j => ⟨((L.row i).family.stage j).trial.D,(L.row i).motion.mesh j⟩)
  refine ⟨Y,Z,B,hB,Tube.Fold.history (by omega) Z.order,hb,L,T,b,M,hM,?_⟩
  intro ε he
  obtain ⟨u,hu,hwin⟩ := strong_signal L he hB
  refine ⟨u,hu,?_⟩
  intro s Λ ν hΛ hν
  obtain ⟨t,hl,hn⟩ := cofinal (Λ := Λ) hν
  let r := Nat.pair s t
  have hr : Nat.unpair r = (s,t) := Nat.unpair_pair s t
  have h₁ : Λ ≤ demand (Nat.unpair r).2 := by rw [hr]; exact hl
  have h₂ : slope (Nat.unpair r).2 ≤ ν := by rw [hr]; exact hn
  have h₃ : (Nat.unpair r).1 = s := congrArg Prod.fst hr
  rw [← h₃]
  let D := L.row r
  obtain ⟨p,hp⟩ := hwin r
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((FitV8.nearest_component hq J D.motion D.selected D.sharp).and
    (ht _ D.motion D.sharp))
  obtain ⟨m,hg,hm,hmm⟩ := ((thin_grade_eventually D.motion hΛ h₁ (slope_gt_one _) h₂).and
    ((eventually_ge_atTop p).and (eventually_ge_atTop N))).exists
  refine ⟨r,_,D,m,hg,⟨increasing D.address_eq m,(L.H _).coarseLower_pos,
    (L.H _).coarseUpper_pos,?_⟩,HEq.rfl,D.recorded.full Z,hcore,(hL r).2,FitV8.limits _ hb _,⟨thinRates D.sharp hg⟩,
    fun j => hN (2*j+m) (by omega),?_⟩
  · intro j
    refine ⟨hT r (2*j+m),?_⟩
    have hdia := D.persistent.actualMaximum (2*j+m)
    have hunit : D.persistent.scaleUnit = 1 := (hL r).1
    rw [D.persistent.coarse_eq,hunit,one_mul,D.coarse,← dyadic_eq_rpow_neg] at hdia
    exact hdia
  intro hd3
  obtain ⟨U,eq,_,hs⟩ := hu hd3
  refine ⟨thin_growth hg _ (hp m hm hd3),?_⟩
  intro j
  rw [← eq]
  exact transported_common hB U (hs.trans (L.support _).symm.subset) D.motion D.sharp (2*j+m)

end RitzPk.FitV9.Linked
end

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Linked
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.Geometry.PersistentReference
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set Filter MeasureTheory
open scoped Topology NNReal Distributions Classical
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k} {ell ε Λ ν b : ℝ} {K : ℝ≥0}

open Presentation Presentation.Refinement
variable {N : ℕ}

def RootMixed (hd : 2 ≤ n+1) {P : BoundaryPresentation Ω q} (J : P.MixedJoins q) (ell : ℝ) : Prop :=
    ∃ (Y : ProjectedCatalogue hd P) (Z : Centered.Roots Y.I) (B : TopologicalSpace.Opens (E (n+1))) (hB : Ω ≤ B),
    Tube.Fold.History Y.T.realization Z.order ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∃ (L : Scheduled.Table Y.I J.selected q hd B ell) (T : Plan (n+1)) (b M : ℕ → ℝ),
    (∀ s, 0 < M s) ∧
    ∀ ε : ℝ, 0 < ε → ∃ u : H01 Ω, Common Ω ε Y.I.support u ∧
    ∀ (s : ℕ) (Λ ν : ℝ), 0 < Λ → 1 < ν →
    ∃ (r t : ℕ) (D : Scheduled.Row Y.I J.selected q (s+1) hd (L.C s) (L.G s) (L.H s) ell
          (demand t) (slope t) r)
      (m : ℕ) (hg : ThinGrade D.family Λ ν m),
      let X := thinExtras D.motion hg
      let F := thinFamily D.family hg
      Follows T X (fun j => D.level (2*j+m)) (L.H s).coarseLower (L.H s).coarseUpper ∧
      HEq D (L.row r) ∧ (Centered.Physical Y.I (s+1) D.persistent.coarseLevel D.persistent.boundaryLevel D.raw ∧ Centered.Exterior Z D.persistent.boundaryLevel D.raw) ∧ Y.I.support ⊆ interior Y.T.core ∧ Scheduled.LocalRow D Y.T.core ∧ FitV8.FullLimits X (thinHistory D.history hg) ∧
      Nonempty (SharpPolynomialRates X (L.G s)) ∧
      (∀ j, FitV8.TargetNormals J X (L.G s) j ∧ FitV8.CompactStage X (b s) (M s) j) ∧
      (3 ≤ n+1 → FixedInputGrowth F (H01_inclusion hB u) ∧
        ∀ j, H01_inclusion (F.inner j) ((X.transport j).map u) = H01_inclusion hB u)

theorem boundary_roots (hd : 2 ≤ n+1) (hq : 1 ≤ q) (B : Data Ω q N)
    (h : B.HolderBelowOne) (J : Incident B) :
    ∃ (P : BoundaryPresentation Ω q) (R : Refinement B P),
      (∀ σ ∈ B.facets,
        (face σ = ⋃ i, ⋃ (_ : (R.part i).σ = σ), (R.part i).label '' refFace P i) ∧
        (B.β '' face σ = ⋃ i, ⋃ (_ : (R.part i).σ = σ), physFace P i)) ∧
      P.HolderBelowOne ∧ ∃ H : P.MixedJoins q, H.selected = B.β '' carrier J.pieces ∧
        ∀ ell : ℝ, 0 < ell → RootMixed hd H ell := by
  obtain ⟨P,R,cover,hP,H,he,_⟩ := FitV8.boundary_only hd hq B h J
  exact ⟨P,R,cover,hP,H,he,fun _ hell => mixed_roots hd hq H hP B.nonempty hell⟩

end RitzPk.FitV9.Linked
end

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV9.Linked
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Completion.Geometry.PersistentReference
open Completion.Public.PolynomialHistory Completion.Public.PolynomialHistory.Twin
open Set Filter MeasureTheory
open scoped Topology NNReal Distributions Classical
variable {n q k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B} {G : PolynomialGeometryConstants}
  {H : PersistentHistoryConstants (n+1) k} {ell ε Λ ν b : ℝ} {K : ℝ≥0}

open QualitativeFlow Presentation Presentation.Refinement
variable {N : ℕ}
def DirectMixed (hd : 2 ≤ n+1) {P : BoundaryPresentation Ω q} (J : P.MixedJoins q) (ell : ℝ) : Prop :=
    ∃ (Y : ProjectedCatalogue hd P) (Z : Centered.Roots Y.I) (B : TopologicalSpace.Opens (E (n+1))) (hB : Ω ≤ B),
    Tube.Fold.History Y.T.realization Z.order ∧ Bornology.IsBounded (B : Set (E (n+1))) ∧
    ∃ (L : Scheduled.Table Y.I J.selected q hd B ell) (T : Plan (n+1)) (b M : ℕ → ℝ),
    Full Ω q T ∧ (∀ s, 0 < M s) ∧
    ∀ ε : ℝ, 0 < ε → ∃ u : H01 Ω, Common Ω ε Y.I.support u ∧
    ∀ (s : ℕ) (Λ ν : ℝ), 0 < Λ → 1 < ν →
    ∃ (r t : ℕ) (D : Scheduled.Row Y.I J.selected q (s+1) hd (L.C s) (L.G s) (L.H s) ell
          (demand t) (slope t) r)
      (m : ℕ) (hg : ThinGrade D.family Λ ν m),
      let X := thinExtras D.motion hg
      let F := thinFamily D.family hg
      Follows T X (fun j => D.level (2*j+m)) (L.H s).coarseLower (L.H s).coarseUpper ∧
      HEq D (L.row r) ∧ (Centered.Physical Y.I (s+1) D.persistent.coarseLevel D.persistent.boundaryLevel D.raw ∧ Centered.Exterior Z D.persistent.boundaryLevel D.raw) ∧ Y.I.support ⊆ interior Y.T.core ∧ Scheduled.LocalRow D Y.T.core ∧ FitV8.FullLimits X (thinHistory D.history hg) ∧
      Nonempty (SharpPolynomialRates X (L.G s)) ∧
      (∀ j, FitV8.TargetNormals J X (L.G s) j ∧ FitV8.CompactStage X (b s) (M s) j) ∧
      (3 ≤ n+1 → FixedInputGrowth F (H01_inclusion hB u) ∧
        ∀ j, H01_inclusion (F.inner j) ((X.transport j).map u) = H01_inclusion hB u)

theorem boundary_direct (hd : 2 ≤ n+1) (hq : 1 ≤ q) (B : Data Ω q N)
    (h : B.HolderBelowOne) (J : Incident B) :
    ∃ (P : BoundaryPresentation Ω q) (R : Refinement B P),
      (∀ σ ∈ B.facets,
        (face σ = ⋃ i, ⋃ (_ : (R.part i).σ = σ), (R.part i).label '' refFace P i) ∧
        (B.β '' face σ = ⋃ i, ⋃ (_ : (R.part i).σ = σ), physFace P i)) ∧
      P.HolderBelowOne ∧ ∃ H : P.MixedJoins q, H.selected = B.β '' carrier J.pieces ∧
        ∀ ell : ℝ, 0 < ell → DirectMixed hd H ell := by
  obtain ⟨P,R,cover,hP,H,he,all⟩ := boundary_roots hd hq B h J
  refine ⟨P,R,cover,hP,H,he,?_⟩
  intro ell hell
  obtain ⟨Y,Z,B,hB,hz,hb,L,T,b,M,hM,h⟩ := all ell hell
  obtain ⟨u,_,win⟩ := h 1 zero_lt_one
  obtain ⟨_,_,D,_,_,hf,_⟩ := win 0 1 2 zero_lt_one one_lt_two
  obtain ⟨U,hU,hp,_⟩ := totalize D.address_eq hf
  refine ⟨Y,Z,B,hB,hz,hb,L,U,b,M,hU,hM,?_⟩
  intro ε he
  obtain ⟨v,hv,hv'⟩ := h ε he
  refine ⟨v,hv,?_⟩
  intro s Λ ν hΛ hν
  obtain ⟨r,t,D,m,hg,ht,rest⟩ := hv' s Λ ν hΛ hν
  exact ⟨r,t,D,m,hg,ht.transfer hp,rest⟩
end RitzPk.FitV9.Linked
end
