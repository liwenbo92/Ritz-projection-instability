import RitzPk.SignedV9Probe
noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8.Linked
open RitzMain.Analysis.Sobolev Completion Completion.Public Completion.Inputs
open Completion.Public.PolynomialHistory.Twin MeasureTheory Set Filter
open scoped Topology Distributions NNReal
variable {n k q : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
    {hd : 2 ≤ n+1} {C : StructuralConstants (n+1) B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    {R : FixedRealization Ω} {G : PolynomialGeometryConstants}
    {H : PersistentHistoryConstants (n+1) k} {S : Set (E (n+1))}

open Completion.Geometry.PersistentReference

def Signed (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F) : Prop :=
  ∃ z : E (n+1), ∃ c : ℝ, 0 < c ∧ ∀ (a : ℕ → ℝ), (∃ M : ℝ, ∀ j, |a j| ≤ M) →
    ∃ u : H01 Ω, let v := fun x => ∑' j, a j * F.source j x
                 H01_value Ω u =ᵐ[volume] v ∧ tsupport v ⊆ C.support ∧
                 (Tendsto a atTop (𝓝 0) → Continuous v) ∧
                 (∀ x, x ≠ z → ContDiffAt ℝ (↑(⊤ : ℕ∞)) v x) ∧
                 (∀ j, H01_inclusion (F.inner j) ((X.transport j).map u) = X.fixedInput u) ∧
                 ∀ j, |a j| * c * C.growth^(j+1) ≤
                   (physicalEssentialSup B ((F.stage j).ambientOperator B (F.inner j) hd
                     (X.fixedInput u))).toReal

variable {m : ℕ} {Λ' ν' : ℝ}
set_option maxHeartbeats 1600000 in
theorem on_selected (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (D₀ : DisjointPhysicalFamily B k) (hC : D₀.common = C.support)
    (hs : ∀ j x, D₀.source j x = F.source j x)
    (hout : ∀ u j, familyOutput D₀ hd u j =
      (physicalEssentialSup B ((F.stage j).ambientOperator B (F.inner j) hd u)).toReal)
    (hg : D₀.γ = C.growth)
    (hl : ∀ j, ∃ L : ℝ≥0, LipschitzWith L (X.globalHomeomorphism j))
    (h : ThinGrade F Λ' ν' m) : Signed (thinExtras X h) := by
  let D := subpackets D₀ m
  refine ⟨D.accumulation,D.c/D.reaction,div_pos D.c_pos D.reaction_pos,?_⟩
  rintro a ⟨M,ha⟩
  obtain ⟨u,hu⟩ := restrict_input D hd a ha X.original.mesh.bounded X.ambientContains
    (hC.subset.trans X.supportOriginal)
  obtain ⟨hv,hct⟩ := realize D hd a ha
  have hval : H01_value Ω u =ᵐ[volume] D.value a := by
    rwa [← hu,H01_inclusion_value] at hv
  have he : (fun x => ∑' j, a j * (thinFamily F h).source j x) = D.value a := by
    funext x
    exact tsum_congr fun j => congrArg (a j * ·) (hs (2*j+m) x).symm
  have ht := (D.value_support a).trans hC.subset
  refine ⟨u,?_⟩
  dsimp only
  rw [he]
  refine ⟨hval,ht,hct,?_,?_,?_⟩
  · intro x hx
    obtain ⟨U,hU,hxU,hfin⟩ := D.locallyFiniteOff x hx
    let s := hfin.toFinset
    have hw : D.value a =ᶠ[𝓝 x] fun y => ∑ i ∈ s, a i * D.source i y := by
      filter_upwards [hU.mem_nhds hxU] with y hy
      apply tsum_eq_sum
      intro i hi
      have hz : D.source i y = 0 := by
        by_contra hn
        exact hi (hfin.mem_toFinset.mpr ⟨y,hy,hn⟩)
      rw [hz,mul_zero]
    exact (ContDiffAt.sum (fun i _ => contDiffAt_const.mul
      ((D.source i).contDiff.contDiffAt))).congr_of_eventuallyEq hw
  · intro j
    obtain ⟨_,hl'⟩ := hl (2*j+m)
    exact transport_fixed (thinExtras X h) j hl' u _ hval ht
  · intro j
    change _ ≤ (physicalEssentialSup B ((F.stage (2*j+m)).ambientOperator B
      (F.inner (2*j+m)) hd (H01_inclusion X.ambientContains u))).toReal
    rw [hu,← hout,← hg]
    exact le_trans (le_of_eq (by change _ = |a j| * (D.c * D₀.γ ^ (j+1)) / D.reaction
                                 ring)) (signed_growth D hd a ha j)

theorem signed_lipschitz {K : ℝ≥0} (Z : Reading R q K G F) (hd3 : 3 ≤ n+1)
    (h : ThinGrade F Λ' ν' m) : Signed (thinExtras Z.motion h) := by
  obtain ⟨D,_,_,hC,hs,hout,hg,_,_⟩ := Z.fixed hd3
  exact on_selected Z.motion D hC hs hout hg (fun j => ⟨_,Z.lip j⟩) h

theorem signed_boundary {I : Grid.InitialReservoir R} {r : ℕ}
    {D : Scheduled.Row I S q k hd C G H ell Λ ν r} {U : Set (E (n+1))}
    (hl : Scheduled.LocalRow D U) (hc : C.support = I.support)
    (hd3 : 3 ≤ n+1) (h : ThinGrade D.family Λ' ν' m) :
    Signed (thinExtras D.motion h) :=
  on_selected D.motion (Scheduled.packets hl hc hd3) rfl (fun j x => (hl.2.2 j x).symm)
    (fun _ _ => rfl) rfl (sharp_lip D.motion D.sharp) h

end RitzPk.FitV8.Linked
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
open Completion.Geometry Completion.Public.PolynomialHistory.NodalImage
def SignedMixed (A : Data Ω q N) (hd : 2 ≤ n+1) {P : BoundaryPresentation Ω q} (J : P.MixedJoins q) (ell : ℝ) : Prop :=
    ∃ (Y : ProjectedCatalogue hd P) (B : TopologicalSpace.Opens (E (n+1))) (hB : Ω ≤ B),
    Bornology.IsBounded (B : Set (E (n+1))) ∧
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
      (∀ j σ, σ ∈ A.facets → Tiled (X.mesh j) (X.globalHomeomorphism j '' (A.β '' face σ))) ∧
      (3 ≤ n+1 → FitV8.Linked.Signed X) ∧ HEq D (L.row r) ∧ Y.I.support ⊆ interior Y.T.core ∧ Scheduled.LocalRow D Y.T.core ∧ FitV8.FullLimits X (thinHistory D.history hg) ∧
      Nonempty (SharpPolynomialRates X (L.G s)) ∧
      (∀ j, FitV8.TargetNormals J X (L.G s) j ∧ FitV8.CompactStage X (b s) (M s) j) ∧
      (3 ≤ n+1 → FixedInputGrowth F (H01_inclusion hB u) ∧
        ∀ j, H01_inclusion (F.inner j) ((X.transport j).map u) = H01_inclusion hB u)

theorem boundary_series (hd : 2 ≤ n+1) (hq : 1 ≤ q) (B : Data Ω q N)
    (h : B.HolderBelowOne) (J : Incident B) :
    ∃ (P : BoundaryPresentation Ω q) (R : Refinement B P),
      (∀ σ ∈ B.facets,
        (face σ = ⋃ i, ⋃ (_ : (R.part i).σ = σ), (R.part i).label '' refFace P i) ∧
        (B.β '' face σ = ⋃ i, ⋃ (_ : (R.part i).σ = σ), physFace P i)) ∧
      P.HolderBelowOne ∧ ∃ H : P.MixedJoins q, H.selected = B.β '' carrier J.pieces ∧
        ∀ ell : ℝ, 0 < ell → SignedMixed B hd H ell := by
  obtain ⟨P,R,cover,hP,H,he,all⟩ := boundary_faces hd hq B h J
  refine ⟨P,R,cover,hP,H,he,?_⟩
  intro ell hell
  obtain ⟨Y,B',hB,hb,L,T,b,M,hT,hM,h⟩ := all ell hell
  refine ⟨Y,B',hB,hb,L,T,b,M,hT,hM,?_⟩
  intro ε hε
  obtain ⟨u,hu,hv⟩ := h ε hε
  refine ⟨u,hu,?_⟩
  intro s Λ ν hΛ hν
  obtain ⟨r,t,D,m,hg,hf,hfaces,heq,hs,hl,rest⟩ := hv s Λ ν hΛ hν
  exact ⟨r,t,D,m,hg,hf,hfaces,fun hd3 => FitV8.Linked.signed_boundary hl (L.support s) hd3 hg,
    heq,hs,hl,rest⟩

end RitzPk.FitV9.Linked
end
