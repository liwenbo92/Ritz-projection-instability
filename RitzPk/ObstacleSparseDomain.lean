import RitzPk.ObstacleExample
import RitzPk.ObstacleStrong

/-! The actual oscillating domain. Only one patch of a bi-Lipschitz
boundary correspondence is used, and no nearest-point rule is needed. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set RitzPk.Completion.Public
open scoped Classical Topology

open Metric RitzMain.Analysis.Sobolev MeasureTheory RitzPk.Completion

def oscDomain : TopologicalSpace.Opens (E 2) := profile.domain 0 1
def Γ := frontier (oscDomain : Set (E 2))
def n : E 2 → E 2 := profile.normal 0 1

theorem domain_spec : (oscDomain : Set (E 2)).Nonempty ∧
    Bornology.IsBounded (oscDomain : Set (E 2)) ∧
    HasOneSidedRegularBoundary (oscDomain : Set (E 2)) 1 ∧
    HasOneSidedLipschitzBoundary (oscDomain : Set (E 2)) ∧
    ContinuousOn n Γ ∧ (∀ x ∈ Γ, IsOutwardNormal oscDomain x (n x)) :=
  ⟨profile.nonempty (show (0:Fin 2) ≠ 1 by decide),profile.bounded _ _,profile.regular (show (0:Fin 2) ≠ 1 by decide),
    profile.one_sided (show (0:Fin 2) ≠ 1 by decide),(profile.normal_spec (show (0:Fin 2) ≠ 1 by decide)).2,
    (profile.normal_spec (show (0:Fin 2) ≠ 1 by decide)).1⟩

theorem near {x : E 2} (hx : x ∈ Γ) (hr : ‖x‖ ≤ 1) :
    ‖x‖ ≤ 2*|x 0| ∧ Aligned (g (x 0)) (n x) := by
  have he : x 1 = primitive (x 0) :=
    (profile.local_eq (show (0:Fin 2) ≠ 1 by decide) hr).mp hx
  constructor
  · have h := primitive_bound (x 0)
    have hh : ‖x‖^2 = |x 0|^2 + |x 1|^2 := by
      rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two];simp only [Real.norm_eq_abs]
    rw [he] at hh
    exact le_of_sq_le_sq (by nlinarith [pow_le_pow_left₀ (abs_nonneg _) h 2]) (by positivity)
  · obtain ⟨h1,h2⟩ := profile.local_normal (show (0:Fin 2) ≠ 1 by decide) hr
    change n x 0 = -g (x 0)/Real.sqrt (1+(g (x 0))^2) at h1
    change n x 1 = 1/Real.sqrt (1+(g (x 0))^2) at h2
    unfold Aligned
    rw [h1,h2]
    refine ⟨by ring,?_⟩
    have hs : Real.sqrt (1+(g (x 0))^2) ≤ 2 := by
      rw [Real.sqrt_le_iff]
      exact ⟨by norm_num, by nlinarith [abs_le.mp (g_bound (x 0))]⟩
    exact (div_le_div_iff₀ (by norm_num) (by positivity)).mpr (by linarith)

variable {D : TopologicalSpace.Opens (E 2)} {κ L ε : ℝ}

local notation "V" => E 2

/-- Only the restriction of the inverse correspondence to the polygonal
boundary is used. Values away from the boundary are arbitrary. -/
structure BoundaryMatch (M : BoundaryFittedMesh D) (κ L ε : ℝ) where
  shape : M.ShapeBound κ
  inv : V → V
  onto : inv '' frontier (D : Set V) = Γ
  upper : ∀ x ∈ frontier (D : Set V), ∀ y ∈ frontier (D : Set V),
    dist (inv x) (inv y) ≤ L * dist x y
  lower : ∀ x ∈ frontier (D : Set V), ∀ y ∈ frontier (D : Set V),
    dist x y ≤ L * dist (inv x) (inv y)
  error : ∀ f ∈ M.complex.faces, f.card = 2 →
    convexHull ℝ (f : Set V) ⊆ frontier (D : Set V) →
    ∃ (m : V) (B : Set V), Measure.hausdorffMeasure (1:ℝ) B = 0 ∧
      ∀ z ∈ intrinsicInterior ℝ (convexHull ℝ (f : Set V)) \ B, dist (n (inv z)) m ≤ ε

/-- The point over the origin is not isolated. A second nearby boundary
point lies in an incident face, which in dimension two must be an edge. -/
private theorem BoundaryMatch.incident_edge {M : BoundaryFittedMesh D}
    (P : BoundaryMatch M κ L ε) (hl : 0 < L) {c : V}
    (hc : c ∈ frontier (D : Set V)) (he : P.inv c = 0) :
    ∃ f ∈ M.complex.faces, f.card = 2 ∧ c ∈ convexHull ℝ (f : Set V) ∧
      convexHull ℝ (f : Set V) ⊆ frontier (D : Set V) := by
  obtain ⟨r,hr,hi⟩ := ResolvedDomain.incident_ball M c
  let t := min (1/2) (r/(4*L))
  have ht : 0 < t := by unfold t; positivity
  let x : V := EuclideanSpace.single 0 t + EuclideanSpace.single 1 (primitive t)
  have hx : x 0 = t := by simp [x]
  have hy : x 1 = primitive t := by simp [x]
  have hs : ‖x‖ ≤ 2*t := by
    refine (norm_add_le _ _).trans ?_
    rw [PiLp.norm_single,PiLp.norm_single,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_pos ht]
    have h := primitive_bound t
    rw [abs_of_pos ht] at h
    linarith
  have hmem : x ∈ Γ :=
    (profile.local_eq (show (0:Fin 2) ≠ 1 by decide)
      (hs.trans (by linarith [show t ≤ 1/2 from min_le_left _ _]))).mpr (by rw [hx,hy];rfl)
  obtain ⟨z,hz,hxz⟩ := P.onto.symm.subset hmem
  have hzc : z ≠ c := by
    rintro rfl
    rw [← hxz,he] at hx
    exact ht.ne (by simpa using hx)
  have hb : z ∈ ball c r := by
    refine (P.lower z hz c hc).trans_lt ?_
    rw [hxz,he,dist_zero_right]
    have h := (le_div_iff₀ (by positivity : 0 < 4*L)).mp
      (show t ≤ r/(4*L) from min_le_right _ _)
    nlinarith [mul_le_mul_of_nonneg_left hs hl.le]
  obtain ⟨f,hf,hz',hfr⟩ := M.boundary_fit z hz
  have hc' := hi f hf z hb hz'
  refine ⟨f,hf,le_antisymm (ResolvedDomain.boundary_face_card_le M hf hfr) ?_,hc',hfr⟩
  by_contra! hlt
  have hf1 : f.card = 1 := by
    have hpos : 0 < f.card := Finset.card_pos.mpr (M.complex.nonempty_of_mem_faces hf)
    omega
  obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp hf1
  simp only [Finset.coe_singleton,convexHull_singleton,Set.mem_singleton_iff] at hc' hz'
  exact hzc (hz'.trans hc'.symm)

theorem BoundaryMatch.localize {M : BoundaryFittedMesh D} (P : BoundaryMatch M κ L ε)
    (hl : 0 < L) (hf : L*M.maxDiameter ≤ 1) :
    ∃ Q : Matched M κ (2*L) ε, frontier (D : Set V) ⊆ closedBall Q.center (L * diam Γ) := by
  have h0 : (0:V) ∈ Γ :=
    (profile.local_eq (show (0:Fin 2) ≠ 1 by decide) (by simp)).mpr (by simp [profile.zero])
  obtain ⟨c,hc,he⟩ := P.onto.symm.subset h0
  have hne : (D : Set V).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,frontier_empty] at hc
    exact hc
  have hmem (z : V) (hz : z ∈ frontier (D : Set V)) : P.inv z ∈ Γ :=
    P.onto.subset (mem_image_of_mem _ hz)
  have hnear (z : V) (hz : z ∈ frontier (D : Set V)) (hd : dist z c ≤ M.maxDiameter) :
      ‖P.inv z‖ ≤ 2*|P.inv z 0| ∧ Aligned (g (P.inv z 0)) (n (P.inv z)) := by
    apply near (hmem z hz)
    have h := (P.upper z hz c hc).trans ((mul_le_mul_of_nonneg_left hd hl.le).trans hf)
    rwa [he,dist_zero_right] at h
  have hi : LipschitzOnWith ⟨L,hl.le⟩ P.inv (frontier (D : Set V)) :=
    lipschitzOnWith_iff_dist_le_mul.mpr P.upper
  let π : V →L[ℝ] ℝ := EuclideanSpace.proj 0
  obtain ⟨u,hu,hu'⟩ := (π.lipschitz.lipschitzOnWith.comp hi (mapsTo_univ _ _)).extend_real
  have hu0 (z : V) (hz : z ∈ frontier (D : Set V)) : u z = P.inv z 0 := (hu' hz).symm
  refine ⟨⟨hne,P.shape,c,hc,P.incident_edge hl hc he,u,hu.continuous,by rw [hu0 c hc,he];rfl,?_,?_⟩,?_⟩
  · intro z hz hd
    rw [hu0 z hz]
    have h := P.lower z hz c hc
    rw [he,dist_zero_right] at h
    exact h.trans ((mul_le_mul_of_nonneg_left (hnear z hz hd).1 hl.le).trans_eq (by ring))
  · intro f hmem' hcard hx hfr
    obtain ⟨m,B,hB,her⟩ := P.error f hmem' hcard hfr
    refine ⟨m,B,by simpa using hB,?_⟩
    intro z hz
    have hz' := intrinsicInterior_subset hz.1
    have hd : dist z c ≤ M.maxDiameter := by
      obtain ⟨t,ht⟩ := face_in_topCell M hmem'
      have hsub : convexHull ℝ (f : Set V) ⊆ simplicialTopCellHull M.complex t :=
        convexHull_mono (Finset.coe_subset.mpr ht)
      exact (dist_le_diam_of_mem (simplicialTopCellHull_isCompact M.complex t).isBounded
        (hsub hz') (hsub hx)).trans ((M.maxDiameter_isGreatest hne).2 (mem_range_self t))
    rw [hu0 z (hfr hz')]
    exact ⟨_,(hnear z (hfr hz') hd).2,her z hz⟩
  · intro z hz
    exact (P.lower z hz c hc).trans (mul_le_mul_of_nonneg_left
      (dist_le_diam_of_mem (domain_spec.2.1.closure.subset frontier_subset_closure)
        (hmem z hz) (hmem c hc)) hl.le)

structure Correspondence (M : BoundaryFittedMesh D) (κ L ε : ℝ) where
  shape : M.ShapeBound κ
  Θ : E 2 ≃ₜ E 2
  image : Θ '' (oscDomain : Set (E 2)) = (D : Set (E 2))
  forward : ∀ x y, dist (Θ x) (Θ y) ≤ L*dist x y
  inverse : ∀ x y, dist (Θ.symm x) (Θ.symm y) ≤ L*dist x y
  error : ∀ f ∈ M.complex.faces, f.card = 2 →
    convexHull ℝ (f : Set (E 2)) ⊆ frontier (D : Set (E 2)) →
    ∃ (m : E 2) (B : Set (E 2)), Measure.hausdorffMeasure (1:ℝ) B = 0 ∧
      ∀ z ∈ intrinsicInterior ℝ (convexHull ℝ (f : Set (E 2))) \ B,
        dist (n (Θ.symm z)) m ≤ ε

theorem Correspondence.matched {M : BoundaryFittedMesh D}
    (P : Correspondence M κ L ε) (hl : 0 < L) (hf : L*M.maxDiameter ≤ 1) :
    Nonempty (Matched M κ (2*L) ε) := by
  have hγ : P.Θ '' Γ = frontier (D : Set (E 2)) := by
    rw [Γ,P.Θ.image_frontier,P.image]
  let B : BoundaryMatch M κ L ε := {
    shape := P.shape
    inv := P.Θ.symm
    onto := by rw [← hγ, image_image]; simp
    upper := fun x _ y _ => P.inverse x y
    lower := by
      intro x _ y _
      simpa using P.forward (P.Θ.symm x) (P.Θ.symm y)
    error := P.error }
  obtain ⟨Q,_⟩ := B.localize hl hf
  exact ⟨Q⟩

end RitzPk.Obstacle.Sparse
