import V09Audit.Coordinate
import RitzPk.Completion.Public.AvailableHostGeometry
import RitzMain.Realization.InradiusBarycentricDerivative
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
set_option autoImplicit false
namespace RitzPk.LocalDefect
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open Completion Completion.Public AvailableHost AffineInterpolation
open scoped Topology
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-! A finite set of directions bounds the size of each vertex star.
The small sphere argument only needs intersections larger than a point. -/
namespace Star
open scoped Classical
variable {M : MappedMesh Ω} {κ L : ℝ} {x : E d}

def cells (M : MappedMesh Ω) (x : E d) : Finset (Fin M.n) :=
  Finset.univ.filter fun i => x ∈ (M.T i).cell

@[simp] theorem mem {i : Fin M.n} : i ∈ cells M x ↔ x ∈ (M.T i).cell := by
  simp [cells]

theorem cv (aff : ∀ i, M.WholeMapAffine i) (i : Fin M.n) :
    Convex ℝ (M.T i).cell := by
  rw [← physicalBasis_hull M i (aff i)]
  exact convex_convexHull _ _

theorem positive (hd : 2 ≤ d) (sh : M.ShapeBound κ) (i : Fin M.n) :
    0 < diam (M.T i).cell := by
  letI : NeZero d := ⟨by omega⟩
  have h := physicalInradius_le_half_diam
    ((M.interiorsNonempty i).mono interior_subset) (M.T i).compactCell.isBounded
  linarith [(sh i).1]

theorem hit (hd : 2 ≤ d) (sh : M.ShapeBound κ) (hL : 0 < L) (hκ : κ < L)
    {s : Finset (E d)} (net : closedBall (0 : E d) 1 ⊆ ⋃ v ∈ s, ball v (1/L))
    (i : Fin M.n) (hi : i ∈ cells M x) :
    ∃ v ∈ s, x + diam (M.T i).cell • v ∈ interior (M.T i).cell := by
  let h := diam (M.T i).cell
  have hp : 0 < h := positive hd sh i
  have hr : h/L < physicalInradius (M.T i).cell := by
    rw [div_lt_iff₀ hL,mul_comm]
    exact ((div_le_iff₀ (sh i).1).mp (sh i).2).trans_lt
      (mul_lt_mul_of_pos_right hκ (sh i).1)
  obtain ⟨r,⟨hr0,c,hc⟩,hr'⟩ := exists_lt_of_lt_csSup
    (inscribedRadii_nonempty ⟨x,mem.mp hi⟩) hr
  have hcx : dist c x ≤ h :=
    dist_le_diam_of_mem (M.T i).compactCell.isBounded (hc (mem_closedBall_self hr0)) (mem.mp hi)
  let z := h⁻¹ • (c - x)
  have hz : z ∈ closedBall (0 : E d) 1 := by
    rw [mem_closedBall,dist_zero_right]
    simpa only [z,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
      ← dist_eq_norm,inv_mul_le_iff₀ hp,mul_one] using hcx
  obtain ⟨v,hv,hzv⟩ := mem_iUnion₂.mp (net hz)
  refine ⟨v,hv, mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (isOpen_ball.mem_nhds ?_) (ball_subset_closedBall.trans hc))⟩
  have he : x + h • z = c := by simp [z,smul_smul,hp.ne']
  change dist (x + h • v) c < r
  calc
    _ = h * dist z v := by
      rw [dist_comm,← he,dist_add_left,dist_eq_norm,← smul_sub,norm_smul,
        Real.norm_eq_abs,abs_of_pos hp,dist_eq_norm]
    _ < h * (1/L) := mul_lt_mul_of_pos_left (mem_ball.mp hzv) hp
    _ < r := by simpa [div_eq_mul_inv] using hr'

theorem shrink {A : Set (E d)} (ha : Convex ℝ A) (hx : x ∈ A)
    {a b : ℝ} (hp : 0 < a) (hle : a ≤ b) {v : E d}
    (h : x + b • v ∈ interior A) : x + a • v ∈ interior A := by
  have hb := hp.trans_le hle
  have ht : a/b ∈ Ioc (0:ℝ) 1 := ⟨div_pos hp hb,div_le_one_of_le₀ hle hb.le⟩
  simpa only [smul_smul,div_mul_cancel₀ _ hb.ne'] using ha.add_smul_mem_interior hx h ht

theorem count (hd : 2 ≤ d) (sh : M.ShapeBound κ) (aff : ∀ i, M.WholeMapAffine i)
    (hL : 0 < L) (hκ : κ < L) {s : Finset (E d)}
    (net : closedBall (0 : E d) 1 ⊆ ⋃ v ∈ s, ball v (1/L)) :
    (cells M x).card ≤ s.card := by
  choose! v hv hv' using hit (x := x) hd sh hL hκ net
  refine Finset.card_le_card_of_injOn v (fun i hi => hv i hi) ?_
  intro i hi j hj he
  by_contra hn
  have h := hv' j hj
  rw [← he] at h
  let a := min (diam (M.T i).cell) (diam (M.T j).cell)
  have hp : 0 < a := lt_min (positive hd sh i) (positive hd sh j)
  have hpos := (isOpen_interior.inter isOpen_interior).measure_pos volume
    ⟨x + a • v i,shrink (cv aff i) (mem.mp hi) hp (min_le_left _ _) (hv' i hi),
      shrink (cv aff j) (mem.mp hj) hp (min_le_right _ _) h⟩
  exact hpos.ne (le_antisymm bot_le (le_trans (measure_mono
    (inter_subset_inter interior_subset interior_subset)) (M.aeDisjoint hn).le))

theorem edge (b : AffineBasis (Fin (d+1)) ℝ (E d)) {a c : Fin (d+1)} (hne : a ≠ c)
    (hr : 0 < physicalInradius (affineBasisHull b)) :
    physicalInradius (affineBasisHull b) ≤ dist (b a) (b c) := by
  have he : coordDerivative b a (b a - b c) = 1 := by
    rw [coordDerivative_apply]
    simpa [vadd_eq_add,AffineBasis.coord_apply,hne] using ((b.coord a).map_vadd (b c) (b a - b c)).symm
  have h := (coordDerivative b a).le_opNorm (b a - b c)
  rw [he,norm_one,← dist_eq_norm] at h
  calc
    _ ≤ (‖coordDerivative b a‖ * dist (b a) (b c)) * physicalInradius (affineBasisHull b) :=
      le_mul_of_one_le_left hr.le h
    _ = (‖coordDerivative b a‖ * physicalInradius (affineBasisHull b)) * dist (b a) (b c) := by ring
    _ ≤ _ := mul_le_of_le_one_left dist_nonneg (coordDerivative_mul_physicalInradius_le_one b a)

theorem step (sh : M.ShapeBound κ) (hf : M.FaceToFace) (aff : ∀ i, M.WholeMapAffine i)
    (hL : 1 ≤ L) (hκ : κ ≤ L) {i j : Fin M.n}
    (ht : ((M.T i).cell ∩ (M.T j).cell).Nontrivial) :
    diam (M.T j).cell ≤ L * diam (M.T i).cell := by
  by_cases hn : j = i
  · subst j; exact le_mul_of_one_le_left diam_nonneg hL
  obtain ⟨s,t,hs,_⟩ := hf j i hn
  let b := physicalBasis M j (aff j)
  rw [inter_comm,hs,← physicalBasis_face M j (aff j) s] at ht
  have ht' : (b '' (s : Set (Fin (d+1)))).Nontrivial := by
    by_contra! h
    have sub : convexHull ℝ (b '' (s : Set (Fin (d+1)))) ⊆ b '' (s : Set (Fin (d+1))) :=
      convexHull_min (Subset.refl _) h.convex
    exact ht.not_subsingleton (fun _ hu _ hv => h (sub hu) (sub hv))
  obtain ⟨_,⟨a,ha,rfl⟩,_,⟨c,hc,rfl⟩,hne⟩ := ht'
  have hv (m : Fin (d+1)) (hm : m ∈ s) : b m ∈ (M.T i).cell := by
    have h : b m ∈ (M.T j).cell ∩ (M.T i).cell := by
      rw [hs,← physicalBasis_face M j (aff j) s]
      exact subset_convexHull ℝ _ ⟨m,hm,rfl⟩
    exact h.2
  have he : physicalInradius (M.T j).cell ≤ dist (b a) (b c) := by
    have hr := (sh j).1
    rw [← physicalBasis_hull M j (aff j)] at hr ⊢
    exact edge b (fun h => hne (congrArg b h)) hr
  exact ((div_le_iff₀ (sh j).1).mp ((sh j).2.trans hκ)).trans
    (mul_le_mul_of_nonneg_left (he.trans (dist_le_diam_of_mem
      (M.T i).compactCell.isBounded (hv a ha) (hv c hc))) (zero_le_one.trans hL))

def region (M : MappedMesh Ω) (s : Finset (Fin M.n)) := ⋃ i ∈ s, (M.T i).cell

theorem closed (s : Finset (Fin M.n)) : IsClosed (region M s) :=
  isClosed_biUnion_finset fun i _ => (M.T i).compactCell.isClosed

theorem near (M : MappedMesh Ω) (hx : x ∈ (Ω : Set (E d))) :
    ∃ r > 0, ball x r ⊆ region M (cells M x) := by
  let outside := Finset.univ \ cells M x
  have hn : x ∉ region M outside := by
    intro h
    obtain ⟨i,hi,hx'⟩ := mem_iUnion₂.mp h
    exact (Finset.mem_sdiff.mp hi).2 (mem.mpr hx')
  obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp
    (Ω.isOpen.inter (closed outside).isOpen_compl) x ⟨hx,hn⟩
  refine ⟨r,hr,?_⟩
  intro y hy
  have h := hb hy
  have hy' := subset_closure h.1
  rw [M.cover] at hy'
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy'
  by_cases hm : i ∈ cells M x
  · exact mem_iUnion₂.mpr ⟨i,hm,hi⟩
  exact (h.2 (mem_iUnion₂.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hm⟩,hi⟩)).elim

theorem reaches (hd : 2 ≤ d) (sh : M.ShapeBound κ) (aff : ∀ i, M.WholeMapAffine i)
    {i : Fin M.n} (hi : i ∈ cells M x) :
    ∃ a > 0, ∀ r : ℝ, 0 < r → r ≤ a → (sphere x r ∩ (M.T i).cell).Nonempty := by
  have hn : ∃ y ∈ (M.T i).cell, y ≠ x := by
    by_contra! h
    exact (positive hd sh i).ne' (diam_subsingleton
      (fun y hy z hz => (h y hy).trans (h z hz).symm))
  obtain ⟨y,hy,hne⟩ := hn
  refine ⟨dist y x,dist_pos.mpr hne,?_⟩
  intro r hr hle
  obtain ⟨z,hz,he⟩ := (cv aff i).isPreconnected.intermediate_value
    (mem.mp hi) hy (f := fun t => dist t x) (continuous_id.dist continuous_const).continuousOn
    (show r ∈ Icc (dist x x) (dist y x) from ⟨by simpa using hr.le,hle⟩)
  exact ⟨z,he,hz⟩

/-- A nonempty proper subcollection has contact beyond the center with its complement. -/
theorem crossing (hd : 2 ≤ d) (sh : M.ShapeBound κ) (aff : ∀ i, M.WholeMapAffine i)
    (hx : x ∈ (Ω : Set (E d))) {s : Finset (Fin M.n)}
    (hne : s.Nonempty) (hs : s ⊂ cells M x) :
    ∃ i ∈ s, ∃ j ∈ cells M x, j ∉ s ∧ ((M.T i).cell ∩ (M.T j).cell).Nontrivial := by
  obtain ⟨i,hi⟩ := hne
  obtain ⟨j,hj,hjs⟩ := Finset.exists_of_ssubset hs
  obtain ⟨a,ha,hia⟩ := reaches hd sh aff (hs.1 hi)
  obtain ⟨b,hb,hjb⟩ := reaches hd sh aff hj
  obtain ⟨c,hc,hc'⟩ := near M hx
  let r := min a (min b (c/2))
  have hr : 0 < r := lt_min ha (lt_min hb (by positivity))
  obtain ⟨u,hu,hu'⟩ := hia r hr (min_le_left _ _)
  obtain ⟨v,hv,hv'⟩ := hjb r hr ((min_le_right _ _).trans (min_le_left _ _))
  let t := cells M x \ s
  have cover : sphere x r ⊆ region M s ∪ region M t := by
    intro w hw
    have hr' : r < c := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hc)
    obtain ⟨m,hm,hw'⟩ := mem_iUnion₂.mp (hc' (mem_ball.mpr ((mem_sphere.mp hw).trans_lt hr')))
    by_cases h : m ∈ s
    · exact Or.inl (mem_iUnion₂.mpr ⟨m,h,hw'⟩)
    exact Or.inr (mem_iUnion₂.mpr ⟨m,Finset.mem_sdiff.mpr ⟨hm,h⟩,hw'⟩)
  have hrank : 1 < Module.rank ℝ (E d) := by
    rw [← Module.finrank_eq_rank]
    have hd' : 1 < Module.finrank ℝ (E d) := by simpa [E] using (show 1 < d from hd)
    exact_mod_cast hd'
  obtain ⟨w,hw,hw₁,hw₂⟩ := isPreconnected_closed_iff.mp (isPreconnected_sphere hrank x r)
    _ _ (closed s) (closed t) cover ⟨u,hu,mem_iUnion₂.mpr ⟨i,hi,hu'⟩⟩
    ⟨v,hv,mem_iUnion₂.mpr ⟨j,Finset.mem_sdiff.mpr ⟨hj,hjs⟩,hv'⟩⟩
  obtain ⟨p,hp,wp⟩ := mem_iUnion₂.mp hw₁
  obtain ⟨q,hq,wq⟩ := mem_iUnion₂.mp hw₂
  obtain ⟨hq',hqs⟩ := Finset.mem_sdiff.mp hq
  exact ⟨p,hp,q,hq',hqs,w,⟨wp,wq⟩,x,⟨mem.mp (hs.1 hp),mem.mp hq'⟩,
    dist_pos.mp (hr.trans_eq (mem_sphere.mp hw).symm)⟩

/-- If some incident diameter still exceeds the n-th threshold,
the first n expansions have each reached a new cell. -/
theorem propagate (hd : 2 ≤ d) (sh : M.ShapeBound κ) (hf : M.FaceToFace)
    (aff : ∀ i, M.WholeMapAffine i) (hL : 1 ≤ L) (hκ : κ ≤ L)
    (hx : x ∈ (Ω : Set (E d))) {i j : Fin M.n} (hi : i ∈ cells M x) (hj : j ∈ cells M x)
    {N : ℕ} (hn : (cells M x).card ≤ N) :
    diam (M.T j).cell ≤ L^N * diam (M.T i).cell := by
  let s (n : ℕ) := (cells M x).filter fun t => diam (M.T t).cell ≤ L^n * diam (M.T i).cell
  have hsub (n : ℕ) : s n ⊆ cells M x := Finset.filter_subset _ _
  have hm : Monotone s := by
    intro a b hab t ht
    obtain ⟨ht',h⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨ht',h.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hL hab) diam_nonneg)⟩
  have hzero : i ∈ s 0 := Finset.mem_filter.mpr ⟨hi,by simp⟩
  by_contra! hbad
  have hj' : j ∉ s N := fun h => hbad.not_ge (Finset.mem_filter.mp h).2
  have grow : ∀ n ≤ N, n < (s n).card := by
    intro n
    induction n with
    | zero => exact fun _ => Finset.card_pos.mpr ⟨i,hzero⟩
    | succ n ih =>
      intro hn'
      have hn0 : n ≤ N := by omega
      have hp : s n ⊂ cells M x := ⟨hsub n,fun h => hj' (hm hn0 (h hj))⟩
      obtain ⟨u,hu,v,hv,hout,touch⟩ := crossing hd sh aff hx
        ⟨i,hm (Nat.zero_le n) hzero⟩ hp
      have hv' : v ∈ s (n+1) := by
        refine Finset.mem_filter.mpr ⟨hv,?_⟩
        rw [pow_succ',mul_assoc]
        exact (step sh hf aff hL hκ touch).trans (mul_le_mul_of_nonneg_left
          (Finset.mem_filter.mp hu).2 (zero_le_one.trans hL))
      have hstrict : s n ⊂ s (n+1) := ⟨hm (Nat.le_succ n),fun h => hout (h hv')⟩
      exact lt_of_le_of_lt (ih hn0) (Finset.card_lt_card hstrict)
  exact (grow N le_rfl).not_ge ((Finset.card_le_card (hsub N)).trans hn)

end Star

/-- Uniform valence and diameter comparison at any common interior point.
The bounds precede the domain, the mesh, the point and the two cells. -/
theorem affine_star (hd : 2 ≤ d) (κ : ℝ) :
    ∃ (N : ℕ) (Q : ℝ), 1 ≤ Q ∧
      ∀ {D : TopologicalSpace.Opens (E d)} (M : MappedMesh D),
      M.ShapeBound κ → M.FaceToFace → (∀ i, M.WholeMapAffine i) →
      ∀ x ∈ (D : Set (E d)), (Star.cells M x).card ≤ N ∧
        ∀ i j, x ∈ (M.T i).cell → x ∈ (M.T j).cell →
          diam (M.T i).cell / Q ≤ diam (M.T j).cell ∧
          diam (M.T j).cell ≤ Q * diam (M.T i).cell := by
  classical
  let L := max 1 κ + 1
  have hL : 1 ≤ L := by unfold L; linarith [le_max_left (1:ℝ) κ]
  have hk : κ < L := by unfold L; linarith [le_max_right (1:ℝ) κ]
  have hp := zero_lt_one.trans_le hL
  obtain ⟨s,hs⟩ := (isCompact_closedBall (0 : E d) 1).elim_finite_subcover
    (fun v => ball v (1/L)) (fun _ => isOpen_ball)
    (fun z _ => mem_iUnion.mpr ⟨z,mem_ball_self (one_div_pos.mpr hp)⟩)
  refine ⟨s.card,L^s.card,one_le_pow₀ hL,?_⟩
  intro D M sh hf aff x hx
  have hn := Star.count (x := x) hd sh aff hp hk hs
  refine ⟨hn,?_⟩
  intro i j hi hj
  have bound := fun (a b : Fin M.n) (ha : x ∈ (M.T a).cell) (hb : x ∈ (M.T b).cell) =>
    Star.propagate hd sh hf aff hL hk.le hx (Star.mem.mpr ha) (Star.mem.mpr hb) hn
  exact ⟨(div_le_iff₀ (pow_pos hp s.card)).mpr (by rw [mul_comm]; exact bound j i hj hi),
    bound i j hi hj⟩

/-- The compact-interior hypothesis in E.1 is automatic for affine meshes. -/
theorem affine_neighborControl (hd : 2 ≤ d) (B : ℕ → FixedRealization Ω)
    (fine : Fine B) {κ : ℝ} (shape : ∀ j, (B j).mesh.ShapeBound κ)
    (aff : ∀ j i, (B j).mesh.WholeMapAffine i) : NeighborControl B := by
  obtain ⟨_,Q,hQ,h⟩ := affine_star hd κ
  intro K hK hsub
  obtain ⟨δ,hδ,hinside⟩ := hK.exists_thickening_subset_open Ω.isOpen hsub
  refine ⟨Q,hQ,?_⟩
  filter_upwards [fine.eventually (gt_mem_nhds hδ)] with j hj
  intro i t hmeet hn
  obtain ⟨y,hy,hK'⟩ := hmeet
  obtain ⟨a,b,hab⟩ := hn
  let M := (B j).mesh
  let x := (M.T i).forward (M.vertices i a)
  have vert (m : Fin M.n) (p : Fin (d+1)) :
      (M.T m).forward (M.vertices m p) ∈ (M.T m).cell := by
    apply (M.T m).mapsForward
    rw [M.refSimplex m]
    exact subset_convexHull ℝ _ (mem_range_self p)
  have hi : x ∈ (M.T i).cell := vert i a
  have ht : x ∈ (M.T t).cell := by
    change x = (M.T t).forward (M.vertices t b) at hab
    rw [hab]; exact vert t b
  have hmax : diam (M.T i).cell ≤ M.maxDiameter :=
    le_csSup M.diameterValues_finite.bddAbove (mem_range_self i)
  have hx : x ∈ (Ω : Set (E d)) :=
    hinside (mem_thickening_iff.mpr ⟨y,hK',
      ((dist_le_diam_of_mem (M.T i).compactCell.isBounded hi hy).trans hmax).trans_lt hj⟩)
  exact (h M (shape j) (B j).faceToFace (aff j) x hx).2 i t hi ht

/-- E.1 with neighbor control discharged from physical shape and affinity. -/
theorem proposition_E1_affine {k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) (B : ℕ → FixedRealization Ω)
    (A : AffineBasis (Fin (d+1)) ℝ (E d))
    (hs : ∀ j i, ((B j).mesh.T i).refCell = affineBasisHull A)
    (fine : Fine B) {κ : ℝ} (shape : ∀ j, (B j).mesh.ShapeBound κ)
    (aff : ∀ j i, (B j).mesh.WholeMapAffine i) :
    let I := canonical B k hk
    (InverseControl B →
      (Approximates B k ↔ Consistent B k I) ∧ (RitzConverges B k hd ↔ Consistent B k I)) ∧
    (GlobalInverse B →
      (Approximates B k ↔ Tendsto (fun j => (I j).coordinateDefectSquared (Ω : Set (E d)))
        atTop (𝓝 0))) :=
  proposition_E1 hd hk B A hs fine (affine_neighborControl hd B fine shape aff)

end RitzPk.LocalDefect
end
