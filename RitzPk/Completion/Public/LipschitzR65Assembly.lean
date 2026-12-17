import RitzPk.Completion.Public.LipschitzR65Segments
import RitzPk.Completion.Public.LipschitzR65Join
import RitzPk.Completion.Public.LipschitzR65Times
import RitzPk.Completion.Public.LipschitzR65Descendant
import RitzPk.Completion.Public.LipschitzR65Finish
import RitzPk.Completion.Public.QualitativeR64Proxy

/-!
# Exact ordered Lipschitz frames

The original order of each raw cell survives the scalar change on the
true collar. The vector flattening is applied later, in from_layouts.
Neither operation changes the domain. No regularity of the original
height beyond Lipschitz continuity enters the construction.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.Annular
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter
open RitzMain.Geometry.OrderedRefinement
open RitzPk.Completion.Geometry PersistentReference QualitativeFlow
open scoped Classical NNReal Topology

section Placement
variable {l m : ℕ} {Ω : TopologicalSpace.Opens (E (l+1))}
  {P : FixedFlowHeight Ω} {Q : SurfaceP1Hierarchy P.proxy} {D K : ℝ}
  {h : E (l+1) → ℝ → ℝ} {hm : 0 < m}

set_option maxHeartbeats 3200000 in
theorem place_grid (X : OrderedBase P Q D)
    (T : Tail P Q m 1) (H : Reparam P h K)
    (J : Joined P Q X.cutting m hm h) : Placed X m hm h K H := by
  obtain ⟨V,hv⟩ := J.profile
  let Y := X.cutting m hm
  let R := H.realization Y.R
  let O := H.order Y.R Y.O
  constructor
  intro w
  let U := Y.R.mesh.T w
  let b := orderedReferenceBasis Y.R.mesh Y.O w
  have hb : affineBasisHull b = U.refCell := orderedReferenceBasis_hull _ _ _
  rcases X.classify_grid m hm w with hc | ⟨i,hi⟩
  · let p := (X.raw m).parent w
    let S := X.R.mesh.T p
    have hs : U.refCell ⊆ S.refCell := (X.raw m).referenceInto w
    have he : U.forward = S.forward := (X.raw m).forward_eq w
    refine Or.inl ⟨S,hc,mem_range_self p,hs,?_⟩
    intro x hx
    change H.home (U.forward x) = S.forward x
    rw [he]
    exact H.fixed _ (hc.inside (S.mapsForward (hs hx)))
  let c := Y.c i
  have hf : c.Represents b U.forward := hi
  right
  rcases (show c.j.val+1 ≤ 2^m from c.j.isLt).eq_or_lt with last|inner
  · refine Or.inr ⟨c.pivot,c.depth_on_top b last T H V hv U.forward hf,?_⟩
    intro n q hq
    cases n with
    | zero =>
      have hlt := (q.val.1 c.pivot).isLt
      change (q.val.1 c.pivot).val < 1 at hlt
      exact (hlt.ne hq).elim
    | succ j =>
      let Z := X.cutting (m+(j+1)) (by omega)
      obtain ⟨t,href,hfor⟩ := X.subcell m hm w (j+1) q
      have he : (Z.R.mesh.T t).refCell =
          affineBasisHull (macroGridBases b (2^(j+1)) (by positivity) q) := href
      have hs : (Z.R.mesh.T t).refCell ⊆ affineBasisHull b := by
        rw [he]
        exact macroGridCellBasis_carrier_subset_macro b (2^(j+1)) (by positivity) q.val.1 q.val.2 q.property
      have ht (x) (hx : x ∈ (Z.R.mesh.T t).refCell) :
          (c.point b x).2 ∈ Icc (1-heightScale (m+j)) (1-heightScale (m+(j+1))) := by
        rw [he] at hx
        exact c.strip_time b last j q hq hx
      have hsl := c.sloped_of_samples b H U.forward hf Z.R t hs hfor (J.layer j) ht
      rw [he] at hsl
      exact hsl
  · refine Or.inl ⟨?_,c.sloped_of_samples b H U.forward hf Y.R w hb.symm.subset rfl J.body
      (fun _ hx => c.body_time b inner (hb.symm.subset hx))⟩
    intro x hx
    let S := R.mesh.T w
    have hy : S.inverse x ∈ affineBasisHull b := hb.symm.subset (S.mapsInverse hx)
    have hp : S.forward (S.inverse x) ∈ slab P Q m 0 :=
      c.inside_body b inner T H V hv U.forward hf hy
    rwa [S.rightInverse hx] at hp

theorem prepare_grid (hd : 2 ≤ l+1) (X : OrderedBase P Q D) : Nonempty (Prepared P Q D) := by
  obtain ⟨K,hK⟩ := join_segments hd P Q X.cutting (segments (by omega) P Q)
  refine ⟨⟨X,K,?_⟩⟩
  filter_upwards [hK,fine_tail hd P Q 1 zero_lt_one] with m h T
  obtain ⟨hm,f,H,J⟩ := h
  exact ⟨hm,f,H,place_grid X T H J⟩

end Placement

/-- The initial order, scalar reparametrization and all annular models
are chosen before the degree, grading and amplification parameters. -/
theorem raw_frames {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} (hd : 2 ≤ d)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) : HasRawFrames Ω := by
  cases d with
  | zero => omega
  | succ l =>
    obtain ⟨P,Q,D,hD,hc,_,hzero,hpos⟩ := proxy_grid hd hΩ hne hLip
    obtain ⟨X⟩ := ordered_base hd P Q hc hzero hpos
    obtain ⟨W⟩ := prepare_grid hd X
    exact W.frames hd hD

end RitzPk.Completion.Public.Annular
