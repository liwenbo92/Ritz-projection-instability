import RitzPk.FitV8Mixed
import RitzPk.Completion.Geometry.PolynomialSeamNormals

noncomputable section
set_option autoImplicit false
namespace RitzPk.FitV8
open RitzMain.Analysis.Sobolev Completion Completion.Public Completion.Geometry
open Set Filter Metric MeasureTheory
open scoped Topology
variable {d k q : ℕ} {Ω B : TopologicalSpace.Opens (E d)}
    {hd : 2 ≤ d} {C : StructuralConstants d B} {ell Λ ν : ℝ}
    {F : StrongFamily B k hd .nonnegative C ell Λ ν}
    {P : BoundaryPresentation Ω q} {G : PolynomialGeometryConstants}

theorem seam_null (hd : 2 ≤ d) (J : P.MixedJoins q) :
    Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ) J.selected = 0 := by
  refine measure_mono_null ?_ (Matched.originalSkeleton_hausdorff_null hd P)
  obtain ⟨A,hA,he⟩ := J.original
  rw [he]
  exact iUnion₂_subset fun i hi _ hx => mem_iUnion.mpr
    ⟨i.1,mem_iUnion.mpr ⟨i.2,mem_iUnion.mpr ⟨hA i hi,hx⟩⟩⟩

def TargetNormals (J : P.MixedJoins q)
    (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F) (G : PolynomialGeometryConstants)
    (j : ℕ) : Prop :=
  ∃ N : Set (E d), Measure.hausdorffMeasure ((d-1 : ℕ) : ℝ) N = 0 ∧
    ∀ y ∈ frontier ((F.stage j).trial.D : Set (E d)) \ N,
      let x := (X.globalHomeomorphism j).symm y
      x ∈ frontier (Ω : Set (E d)) \ J.selected ∧
      ∃ n n' : E d, IsOutwardNormal Ω x n ∧ IsOutwardNormal (F.stage j).trial.D y n' ∧
        ∀ p ∈ frontier (Ω : Set (E d)), dist y p = infDist y (frontier (Ω : Set (E d))) →
          p ∈ connectedComponentIn (frontier (Ω : Set (E d)) \ J.selected) x ∧
          ∃ np : E d, IsOutwardNormal Ω p np ∧
            dist n' n + dist n' np ≤ 2 * G.comparison * (F.stage j).maximum^q

set_option maxHeartbeats 1800000 in
theorem nearest_component (hq : 1 ≤ q) (J : P.MixedJoins q)
    (X : MovingPolynomialExtras Ω B q k hd C ell Λ ν F)
    (he : X.originalSeams = J.selected) (S : SharpPolynomialRates X G) :
    ∀ᶠ j in atTop, TargetNormals J X G j := by
  have hcompact := P.realization.mesh.bounded.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure
  obtain ⟨L,r,hL,hr,hs⟩ := PieceNormal.exists_small_connected_boundary_set P.oneSided hcompact
  have h₁ : Tendsto (fun j => 2*L*|G.comparison*(F.stage j).maximum^q|) atTop (𝓝 0) := by
    simpa only [zero_pow (by omega : q ≠ 0),mul_zero,abs_zero] using
      ((F.maximumTendsToZero.pow q).const_mul G.comparison).abs.const_mul (2*L)
  have h₂ : Tendsto (fun j => 2*(G.comparison*(F.stage j).maximum^(q+1))) atTop (𝓝 0) := by
    simpa only [zero_pow (Nat.succ_ne_zero q),mul_zero] using
      ((F.maximumTendsToZero.pow (q+1)).const_mul G.comparison).const_mul 2
  filter_upwards [h₁.eventually (gt_mem_nhds zero_lt_one),h₂.eventually (gt_mem_nhds hr)]
    with j hb hδ
  let Y := X.globalHomeomorphism j
  have hfix (z) (hz : z ∈ J.selected) : Y z = z :=
    (congrFun (X.globalMap j) _).trans (X.seamsFixed _ _ (he.symm.subset hz))
  obtain ⟨N,hN,hn⟩ := S.normals j
  refine ⟨N ∪ J.selected,measure_union_null hN (seam_null hd J),?_⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ : y ∈ Y '' frontier (Ω : Set (E d)) := by
    rw [Y.image_frontier,X.domainImage j]
    exact hy.1
  have hx' : x ∈ frontier (Ω : Set (E d)) \ J.selected :=
    ⟨hx,fun h => hy.2 (Or.inr ((hfix x h).symm ▸ h))⟩
  change Y.symm (Y x) ∈ _ ∧ _
  simp only [Y,Homeomorph.symm_apply_apply]
  rw [← X.globalMap j,he] at hn
  obtain ⟨n,n',hv,hv',hn',hp'⟩ := hn x hx' (fun h => hy.2 (Or.inl h))
  refine ⟨hx',n,n',hv,hv',?_⟩
  intro p hp hnear
  obtain ⟨np,hp₁,hp₂⟩ := hp' p hp hnear
  refine ⟨?_,np,hp₁,by linarith only [hn',hp₂]⟩
  have hvv : dist (Y x) x ≤ _ := (congrArg (fun z => dist z x)
    (congrFun (X.globalMap j) x)).trans_le (S.displacement j x)
  have hclose := (nearest_distance_le_twice hx hnear).trans
    (mul_le_mul_of_nonneg_left hvv (by norm_num))
  obtain ⟨U,_,hU,hxU,hpU,hsub,hsize⟩ := hs x hx p hp (hclose.trans_lt hδ)
  have hc := nearest_seam_clearance_any_degree Y J hL (abs_nonneg _) hb hfix
    (fun u _ v _ => by
      rw [show (Y : E d → E d) = _ from X.globalMap j]
      exact (S.lipschitz j u v).trans (mul_le_mul_of_nonneg_right (le_abs_self _) dist_nonneg))
    hx' hnear
  have havoid : U ⊆ frontier (Ω : Set (E d)) \ J.selected := by
    intro z hz
    exact ⟨hsub hz,fun h => (not_lt_of_ge (hsize z hz)) (hc.1 z h)⟩
  exact hU.subset_connectedComponentIn hxU havoid hpU

end RitzPk.FitV8
