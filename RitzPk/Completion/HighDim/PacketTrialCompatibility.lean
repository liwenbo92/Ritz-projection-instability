import RitzPk.Completion.HighDim.PacketTrialEntrances
import RitzPk.Completion.HighDim.PacketPolyhedralRegions

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open RitzPk.Completion.HighDim.PacketParameters (portCenter)
open Set Metric RitzPk.AffineExpressions RitzPk.Completion.HighDim
open RitzPk.Completion.RoutingNeighborhoods
open scoped Classical Topology

variable {p M : ℕ}

def trialPrescribedSet (p M : ℕ) : Set (Z p) :=
  rootSlabProjection p M ∪ ⋃ i : Fin (childCount p M), projectedBox p M i 0

theorem trialPrescribedSet_closed (p M : ℕ) : IsClosed (trialPrescribedSet p M) := by
  have hbox (i : Fin (childCount p M)) : IsClosed (projectedBox p M i 0) := by
    change IsClosed {z : Z p | ∀ j, |z j-(if j=0 then center p M i else 0)| ≤
      projectedWidth p M j+0}
    simp only [setOf_forall]
    exact isClosed_iInter (fun j => isClosed_le (by fun_prop) continuous_const)
  have hrootbox : IsClosed (rootBox p (parentWidth p M) 0) := by
    change IsClosed {z : Z p | ∀ j, |z j| ≤ parentWidth p M j+0}
    simp only [setOf_forall]
    exact isClosed_iInter (fun j => isClosed_le (by fun_prop) continuous_const)
  have houter : IsClosed {z : Z p | ∃ j, |z j|=parentWidth p M j} := by
    simp only [setOf_exists]
    exact isClosed_iUnion_of_finite (fun j => isClosed_eq (by fun_prop) continuous_const)
  have hnotch : IsClosed (notchFootprint p) := by
    change IsClosed ({z : Z p | ∀ j : Fin p, |z j.castSucc| ≤ 2} ∩
      {z : Z p | z (Fin.last p) ∈ Icc 2 4})
    apply IsClosed.inter
    · simp only [setOf_forall]
      exact isClosed_iInter (fun j => isClosed_le (by fun_prop) continuous_const)
    · exact isClosed_Icc.preimage (by fun_prop)
  exact (hrootbox.inter (houter.union hnotch)).union
    (isClosed_iUnion_of_finite hbox)

private theorem projected_not_root_prescription (hp : 0 < p)
    (hlarge : 100*100^p < M) {x : Ambient p}
    (hx : x ∈ outerBox p M) (hlast : x.1 (Fin.last p) < 2) :
    x.1 ∉ rootSlabProjection p M := by
  intro hz
  rcases hz.2 with ⟨j,hj⟩ | hn
  · exact (ne_of_lt (hx.1 j)) hj
  · linarith [hn.2.1]

theorem fullTrack_projected_avoids_prescription (hp : 0 < p)
    (hlarge : 100*100^p < M) (σ : Fin (childCount p M) → Bool)
    (a : Fin 3) {x : Ambient p} (hx : x ∈ fullTrack hp σ a) :
    x.1 ∉ trialPrescribedSet p M := by
  have ht := (scale_small_of_large hp hlarge).1
  have hroot : x.1 ∉ rootSlabProjection p M := by
    obtain ⟨u,v,rfl,hu,hv⟩ := fullTrack_bounds hp hlarge σ a hx
    exact projected_not_root_prescription hp hlarge
      (planar_track_outer hp hlarge hu hv (by norm_num))
      (plane_below_notch hp hlarge hv)
  have hout (b : Fin 2) (hb : x ∈ outsideTrack hp (M := M) b) :
      ∀ i : Fin (childCount p M), x.1 ∉ projectedBox p M i 0 := by
    obtain ⟨u,rfl,hu⟩ := outsideTrack_bounds hp hlarge b hb
    intro i hi
    have hsecond := hi (routingSecond hp)
    have hY := routeY_pos hp hlarge
    have hab : |-portCenter b*routeY p M|=routeY p M := by
      rw [abs_mul,abs_neg,portCenter_abs,one_mul,abs_of_pos hY]
    rw [routingPoint_second,
      if_neg (routingSecond_ne_first hp),sub_zero,add_zero,
      projectedWidth_second hp hlarge,hab] at hsecond
    unfold routeY at hsecond
    linarith
  have hchild : ∀ i : Fin (childCount p M), x.1 ∉ projectedBox p M i 0 := by
    fin_cases a
    · exact hout 0 hx
    · obtain ⟨u,v,rfl,hu,hv,hprotect⟩ := middleTrack_safe hp hlarge σ hx
      intro i hi
      have hfirst := hi 0
      have hsecond := hi (routingSecond hp)
      simp only [routingPoint_first,projectedWidth,if_true,add_zero] at hfirst
      have he := hprotect i (by linarith)
      have hab := middleHeight_abs hp hlarge σ i.val
      rw [routingPoint_second,
        if_neg (routingSecond_ne_first hp),sub_zero,add_zero,
        projectedWidth_second hp hlarge,he,hab] at hsecond
      unfold routeMiddleHeight at hsecond
      linarith
    · exact hout 1 hx
  rintro (hz|hz)
  · exact hroot hz
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact hchild i hi

theorem childConnector_projected_avoids_prescription (hp : 0 < p)
    (hlarge : 100*100^p < M) (σ : Fin (childCount p M) → Bool)
    (i : Fin (childCount p M)) (a : Fin 2) {x : Ambient p}
    (hx : x ∈ childConnector hp σ i a) : x.1 ∉ trialPrescribedSet p M := by
  obtain ⟨u,v,s,rfl,hu,hs,hsign,hv,hmiddle⟩ := childConnector_bounds hp hlarge σ i a hx
  have hfirst := connector_first_inside hp hlarge hu
  have ht := scale_small_of_large hp hlarge
  have hroot : planeRoutePoint hp u v ∉ rootSlabProjection p M :=
    projected_not_root_prescription hp hlarge
      (planar_track_outer hp hlarge hfirst.1.le hv (s := 0) (by norm_num))
      (plane_below_notch hp hlarge hv)
  have hchild (j : Fin (childCount p M)) :
      planeRoutePoint hp u v ∉ projectedBox p M j 0 := by
    intro hj
    have hjx := hj 0
    simp only [planeRoutePoint_first,projectedWidth,if_true,add_zero] at hjx
    by_cases he : i=j
    · subst j
      linarith [le_abs_self (u-center p M i),hu.1]
    · exact he (near_center_unique hp hlarge i j u
        (by linarith [hfirst.2,ht.1]) (by linarith [ht.1]))
  rintro (hz|hz)
  · exact hroot hz
  · obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    exact hchild j hj

theorem rootRoute_projected_avoids_prescription (hp : 0 < p)
    (hlarge : 100*100^p < M) (a : Fin 2) {x : Ambient p}
    (hx : x ∈ rootRoute hp (M := M) a) : x.1 ∉ trialPrescribedSet p M := by
  have ht := scale_small_of_large hp hlarge
  have hcorr := rootRoute_in_corridors hp hlarge a hx
  have houter : x ∈ outerBox p M := by rcases hcorr with h|h <;> exact h.1.1
  have hlast : x.1 (Fin.last p) < 2 := by
    rcases hcorr with h|h
    · have hl : x.1 (Fin.last p) ≤ 3/2 := h.1.2
      linarith
    · have hl : x.1 (Fin.last p)=3/2 := h.1.2
      linarith
  have hroot := projected_not_root_prescription hp hlarge houter hlast
  have hchild (i : Fin (childCount p M)) : x.1 ∉ projectedBox p M i 0 := by
    intro hi
    rcases hcorr with h|h
    · have hb := hi 0
      simp only [projectedWidth,if_true,add_zero] at hb
      have hc := center_margin hp hlarge i
      have hz : |x.1 0| ≤ |x.1 0-center p M i|+|center p M i| := by
        simpa only [sub_add_cancel] using abs_add_le (x.1 0-center p M i) (center p M i)
      have hs : portCenter a*x.1 0 ≤ |x.1 0| := by
        calc
          _ ≤ |portCenter a*x.1 0| := le_abs_self _
          _ = _ := by rw [abs_mul,portCenter_abs,one_mul]
      have hf : routeX p M ≤ portCenter a*x.1 0 := h.2
      change |center p M i|+10*scale M < parentWidth p M 0/2 at hc
      unfold routeX at hf
      linarith
    · have hl : x.1 (Fin.last p)=3/2 := h.1.2
      have he : x.1 ∈ projectedBox p M i (2*scale M) := by
        intro j
        exact (hi j).trans (by linarith [ht.1])
      have hb := expanded_last_small hp (show 0<M by omega) ht.2.1 i he
      rw [hl] at hb
      norm_num at hb
  rintro (hz|hz)
  · exact hroot hz
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact hchild i hi

theorem routingSkeleton_projected_avoids_prescription (hp : 0 < p)
    (hlarge : 100*100^p < M) (σ : Fin (childCount p M) → Bool)
    (a : Fin 3) : Disjoint (Prod.fst '' routingSkeleton hp σ a) (trialPrescribedSet p M) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,rfl⟩ hz
  rcases hx with hx|hx
  · exact fullTrack_projected_avoids_prescription hp hlarge σ a hx hz
  · obtain ⟨⟨e,_⟩,he⟩ := mem_iUnion.mp hx
    rcases e with b|⟨i,b⟩
    · exact rootRoute_projected_avoids_prescription hp hlarge b he hz
    · exact childConnector_projected_avoids_prescription hp hlarge σ i b he hz

def rootEntranceFlatOpen (p : ℕ) (a : Fin 2) : Set (Z p) :=
  {z | |z 0-portCenter a| < 1/4 ∧ 1 < z (Fin.last p)}

def childEntranceFlatOpen (hp : 0 < p) (M : ℕ)
    (i : Fin (childCount p M)) (a : Fin 2) : Set (Z p) :=
  {z | (∀ j, |z j-(if j=0 then center p M i else 0)| <
    projectedWidth p M j+(3/2)*scale M) ∧
    1/2 < portCenter a*(-(scale M)⁻¹*z (routingSecond hp))}

theorem rootEntranceFlatOpen_open (p : ℕ) (a : Fin 2) : IsOpen (rootEntranceFlatOpen p a) := by
  unfold rootEntranceFlatOpen
  rw [setOf_and]
  apply IsOpen.inter
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_lt continuous_const (continuous_apply _)

theorem childEntranceFlatOpen_open (hp : 0 < p) (M : ℕ)
    (i : Fin (childCount p M)) (a : Fin 2) : IsOpen (childEntranceFlatOpen hp M i a) := by
  unfold childEntranceFlatOpen
  rw [setOf_and]
  apply IsOpen.inter
  · change IsOpen {z : Z p | ∀ j, |z j-(if j=0 then center p M i else 0)| <
      projectedWidth p M j+(3/2)*scale M}
    simp only [setOf_forall]
    exact isOpen_iInter_of_finite (fun j => isOpen_lt (by fun_prop) continuous_const)
  · exact isOpen_lt continuous_const (by fun_prop)

theorem ridge_of_port_strict (a : Fin 2) {s : ℝ}
    (hs : 1/2 < portCenter a*s) : PacketParameters.ridge s=(a.val : ℝ) := by
  fin_cases a
  · norm_num [portCenter] at hs
    rw [PacketParameters.ridge, if_neg (show ¬s ≤ -1/2 by linarith),
      if_neg (show ¬s ≤ 1/2 by linarith)]
    simp
  · norm_num [portCenter] at hs
    simp [PacketParameters.ridge,show s ≤ -1/2 by linarith]

theorem slabTrialValue_on_rootEntranceFlatOpen (hp : 0 < p)
    (hlarge : 100*100^p < M) (σ : Fin (childCount p M) → Bool)
    (a : Fin 2) {z : Z p} (hz : z ∈ rootEntranceFlatOpen p a) :
    slabTrialValue hp M σ z=(a.val : ℝ) := by
  have hb (i : Fin (childCount p M)) : trialBump p M i z=0 := by
    apply le_antisymm _ (trialBump_nonneg p M i z)
    by_contra! hi
    have he := expanded_avoids_notch hp hlarge i (trialBump_pos_mem (by omega) hi)
    linarith [hz.2]
  rw [slabTrialValue_eq_root_of_zero hp σ hb]
  apply ridge_of_port_strict a
  have h := abs_lt.mp hz.1
  fin_cases a <;> norm_num [portCenter] at h ⊢ <;> linarith

theorem slabTrialValue_on_childEntranceFlatOpen (hp : 0 < p)
    (hlarge : 100*100^p < M) (σ : Fin (childCount p M) → Bool)
    (i : Fin (childCount p M)) (a : Fin 2) {z : Z p}
    (hz : z ∈ childEntranceFlatOpen hp M i a) :
    slabTrialValue hp M σ z=((childNetwork (σ i) a).val : ℝ)/2 := by
  rw [slabTrialValue_on_child_flat_box hp (by omega) σ i (fun j => (hz.1 j).le)]
  unfold childTrialValue
  rw [ridge_of_port_strict a hz.2,child_trial_owner_value]

theorem rootEntrance_projected_flat_open (hp : 0 < p) (a : Fin 2)
    {x : Ambient p} (hx : x ∈ rootEntrance p M a) :
    x.1 ∈ rootEntranceFlatOpen p a := by
  have hf := portPyramid_first a (3/2) (-routingDepth M) hx
  have hl := rootEntrance_last hp a hx
  exact ⟨abs_lt.mpr ⟨by linarith [hf.1],by linarith [hf.2]⟩,by linarith [hl.1]⟩

theorem childEntrance_projected_flat_open (hp : 0 < p)
    (hlarge : 100*100^p < M) (i : Fin (childCount p M))
    (a : Fin 2) {x : Ambient p} (hx : x ∈ childEntrance hp hlarge i a) :
    x.1 ∈ childEntranceFlatOpen hp M i a := by
  have hb := childEntrance_projected_one_scale hp hlarge i a hx
  have ht := (scale_small_of_large hp hlarge).1
  refine ⟨fun j => (hb j).trans_lt (by linarith),?_⟩
  obtain ⟨y,hy,rfl⟩ := hx
  rw [childProduct_second]
  have he : -(scale M)⁻¹*(-scale M*y.1 0)=y.1 0 := by
    field_simp [ne_of_gt ht] <;> ring
  rw [he]
  have hf := portPyramid_first a 5 (routingDepth M/scale M) hy
  fin_cases a <;> norm_num [portCenter] at hf ⊢ <;> linarith

theorem routingEntrance_projected_plateau (hp : 0 < p)
    (hlarge : 100*100^p < M) (σ : Fin (childCount p M) → Bool)
    (e : PacketRouteIndex p M) :
    Prod.fst '' packetRouteEntrance hp hlarge e ⊆
      interior {z | slabTrialValue hp M σ z=((packetRouteOwner σ e).val : ℝ)/2} := by
  rcases e with a|⟨i,a⟩
  · rintro z ⟨x,hx,rfl⟩
    have hsub : rootEntranceFlatOpen p a ⊆
        {z | slabTrialValue hp M σ z=((rootNetwork a).val : ℝ)/2} :=
      fun z hz => (slabTrialValue_on_rootEntranceFlatOpen hp hlarge σ a hz).trans
        (root_trial_owner_value a)
    exact interior_maximal hsub (rootEntranceFlatOpen_open p a)
      (rootEntrance_projected_flat_open hp a hx)
  · rintro z ⟨x,hx,rfl⟩
    have hsub : childEntranceFlatOpen hp M i a ⊆
        {z | slabTrialValue hp M σ z=((childNetwork (σ i) a).val : ℝ)/2} :=
      fun z hz => slabTrialValue_on_childEntranceFlatOpen hp hlarge σ i a hz
    exact interior_maximal hsub (childEntranceFlatOpen_open hp M i a)
      (childEntrance_projected_flat_open hp hlarge i a hx)

/-- The safe set allows changing the profile away from prescribed data,
or within an already constant open plateau of exactly the same owner. -/
def routingTrialSafe (hp : 0 < p) (M : ℕ)
    (σ : Fin (childCount p M) → Bool) (a : Fin 3) : Set (Z p) :=
  (trialPrescribedSet p M)ᶜ ∪ interior {z | slabTrialValue hp M σ z=(a.val : ℝ)/2}

theorem routingTrialSafe_open (hp : 0 < p) (M : ℕ)
    (σ : Fin (childCount p M) → Bool) (a : Fin 3) :
    IsOpen (routingTrialSafe hp M σ a) :=
  (trialPrescribedSet_closed p M).isOpen_compl.union isOpen_interior

theorem routingSkeletonHull_subset_safe (hp : 0 < p)
    (hlarge : 100*100^p < M) (σ : Fin (childCount p M) → Bool) (a : Fin 3) :
    routingSkeletonHull hp hlarge σ a ⊆ routingTrialSafe hp M σ a := by
  rintro z (hz|hz)
  · exact Or.inl (fun hf => Set.disjoint_left.mp
      (routingSkeleton_projected_avoids_prescription hp hlarge σ a) hz hf)
  · obtain ⟨e,he⟩ := mem_iUnion.mp hz
    apply Or.inr
    simpa only [e.property] using routingEntrance_projected_plateau hp hlarge σ e.val he

/-- The returned open sets are disjoint and contain the entire projected
skeleton plus every assigned complete closed entrance.  Their intersection
with the fixed prescribed set already has the correct constant value. -/
theorem routing_trial_safe_neighborhoods (hp : 0 < p)
    (hlarge : 100*100^p < M) (σ : Fin (childCount p M) → Bool) :
    ∃ U : Fin 3 → Set (Z p), (∀ a, IsOpen (U a)) ∧
      (∀ a, routingSkeletonHull hp hlarge σ a ⊆ U a) ∧
      Pairwise (fun a b => Disjoint (U a) (U b)) ∧
      (∀ a z, z ∈ U a → z ∈ trialPrescribedSet p M →
        slabTrialValue hp M σ z=(a.val : ℝ)/2) := by
  obtain ⟨r,hr,hsep⟩ := finite_common_cthickening
    (routingSkeletonHull hp hlarge σ) (routingSkeletonHull_compact hp hlarge σ)
    (routingSkeletonHulls_disjoint hp hlarge σ)
  let U := fun a => thickening r (routingSkeletonHull hp hlarge σ a) ∩
    routingTrialSafe hp M σ a
  refine ⟨U,fun a => isOpen_thickening.inter (routingTrialSafe_open hp M σ a),?_,?_,?_⟩
  · intro a z hz
    exact ⟨mem_thickening_iff.mpr ⟨z,hz,by simpa using hr⟩,
      routingSkeletonHull_subset_safe hp hlarge σ a hz⟩
  · intro a b hab
    exact (hsep hab).mono (fun _ hx => thickening_subset_cthickening _ _ hx.1)
      (fun _ hx => thickening_subset_cthickening _ _ hx.1)
  · intro a z hz hf
    rcases hz.2 with hnot|hflat
    · exact False.elim (hnot hf)
    · change z ∈ {z | slabTrialValue hp M σ z = (a.val : ℝ)/2}
      exact interior_subset hflat

end RitzPk.PacketPacking
