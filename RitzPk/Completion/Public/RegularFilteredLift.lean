import RitzPk.Completion.Geometry.BoundaryProjection
import RitzPk.Completion.Public.PolynomialNodalSeams

/-!
# A finite order, degree preserving lift on the actual raw mesh

At each positive degree interpolate the weighted lift of the remaining
error. After the last interpolation fill just its residual. The weighted
extension occurs inside an interpolant or on data whose polynomial part
has already disappeared. No quotient or subdivision of the face occurs.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal FullMappedNodal
open scoped Classical BigOperators

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} (M : MappedMesh Ω)
  (U : Set (E d)) (e : Fin M.n → E d → E d)

def sample (q : ℕ) (i : Fin M.n) (x : E d) : E d :=
  let b := referenceBasis M i
  WithLp.toLp 2 fun t : Fin d =>
    (latticeLift b (fun a : BaryIndex d q => e i (latticeNode b a) t)).val x

def Degree (q : ℕ) (f : E d → E d) : Prop :=
  ∀ t : Fin d, (fun x => f x t) ∈ totalDegreeSpace d q

theorem sample_degree (q : ℕ) (i : Fin M.n) : Degree q (sample M e q i) :=
  fun t => (latticeLift (referenceBasis M i)
    (fun a : BaryIndex d q => e i (latticeNode (referenceBasis M i) a) t)).property

theorem sample_trace (hq : 0 < q) (i : Fin M.n) (s : Finset (Fin (d+1)))
    (f : E d → E d) (hf : Degree q f) (he : EqOn (e i) f (M.referenceFace i s)) :
    EqOn (sample M e q i) f (M.referenceFace i s) := by
  intro x hx
  ext t
  let b := referenceBasis M i
  let p : totalDegreeSpace d q := ⟨fun y => f y t,hf t⟩
  let u := fun a : BaryIndex d q => e i (latticeNode b a) t
  have hu (a : BaryIndex d q) (ha : MassSupported s a) : u a = latticeEval b p a :=
    congrArg (fun z : E d => z t) (he (latticeNode_mem_face b hq s a ha))
  have h := latticeLift_face_congr b s u (latticeEval b p) hu hx
  rw [lattice_reproduce b hq p] at h
  exact h

theorem sample_agree (hq : 0 < q) (h : Coherent M e) : Coherent M (sample M e q) := by
  intro i j s t A hA he x hx
  ext l
  exact latticeLift_eqOn_affine_face (referenceBasis M i) (referenceBasis M j)
    hq s t A hA (fun y => e i y l) (fun y => e j y l)
    (fun _ hy => congrArg (fun z : E d => z l) (h hA he hy)) hx

theorem correction_agree (h : Coherent M e) : Coherent M (correction M U e) := by
  intro i j s t A hA he x hx
  have hv := shift_agree M U e h hA he hx
  unfold shift at hv
  rw [h hA he hx] at hv
  rw [sub_eq_add_neg,sub_eq_add_neg] at hv
  exact neg_injective (add_left_cancel hv)

theorem correction_trace (i : Fin M.n) :
    EqOn (correction M U e i) (e i) (M.referenceFace i (marked M U i)) := by
  intro x hx
  have h : EqOn (RitzMain.Geometry.AffineInterpolation.nodal
      (referenceBasis M i) (datum M U e i x)) (AffineMap.const ℝ (E d) (e i x))
      (M.referenceFace i (marked M U i)) := by
    apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
    rintro _ ⟨a,ha,rfl⟩
    have hp : project M U i a x = x := project_fixed M U i a hx
    refine (RitzMain.Geometry.AffineInterpolation.nodal_vertex
      (referenceBasis M i) (datum M U e i x) a).trans ?_
    rw [datum,if_pos (show a ∈ marked M U i from ha),hp,AffineMap.const_apply]
  exact h hx

theorem correction_zero (i : Fin M.n)
    (hz : ∀ x ∈ M.referenceFace i (marked M U i), e i x = 0) :
    EqOn (correction M U e i) 0 (M.T i).refCell := by
  intro x hx
  rw [correction_sum]
  exact Finset.sum_eq_zero fun a ha => by
    rw [hz _ (into_marked M U i ha hx),smul_zero]

/-- The range of the nth partial sum lies in P_n. -/
def partialLift : ℕ → Fin M.n → E d → E d
  | 0 => 0
  | n+1 => partialLift n + sample M (correction M U (e - partialLift n)) (n+1)

def lift (n : ℕ) := partialLift M U e n + correction M U (e - partialLift M U e n)

def clearFace (n : ℕ) := e - lift M U e n

theorem degree_partial (n : ℕ) (i : Fin M.n) : Degree n (partialLift M U e n i) := by
  induction n with
  | zero =>
    intro t
    exact (totalDegreeSpace d 0).zero_mem
  | succ n ih =>
    intro t
    rw [partialLift]
    have hu := sample_degree M (correction M U (e - partialLift M U e n)) (n+1) i t
    simpa only [Pi.add_apply,PiLp.add_apply] using!
      (totalDegreeSpace d (n+1)).add_mem (totalDegreeSpace_mono (Nat.le_succ n) (ih t)) hu

theorem partial_agree (he : Coherent M e) (n : ℕ) : Coherent M (partialLift M U e n) := by
  induction n with
  | zero => intro i j s t A hA hf x hx; rfl
  | succ n ih =>
    have hu : Coherent M (e - partialLift M U e n) := by
      intro i j s t A hA hf x hx
      exact congrArg₂ (fun y z : E d => y-z) (he hA hf hx) (ih hA hf hx)
    have hv : Coherent M (sample M (correction M U (e - partialLift M U e n)) (n+1)) :=
      sample_agree M _ (Nat.succ_pos n) (correction_agree M U _ hu)
    rw [partialLift]
    intro i j s t A hA hf x hx
    exact congrArg₂ (fun y z : E d => y+z) (ih hA hf hx) (hv hA hf hx)

theorem clear_agree (he : Coherent M e) (n : ℕ) : Coherent M (clearFace M U e n) := by
  have hp : Coherent M (partialLift M U e n) := partial_agree M U e he n
  have hu : Coherent M (e - partialLift M U e n) := by
    intro i j s t A hA hf x hx
    exact congrArg₂ (fun y z : E d => y-z) (he hA hf hx) (hp hA hf hx)
  intro i j s t A hA hf x hx
  exact congrArg₂ (fun y z : E d => y-z) (he hA hf hx)
    (congrArg₂ (fun y z : E d => y+z) (hp hA hf hx)
      (correction_agree M U _ hu hA hf hx))

theorem clears (n : ℕ) (i : Fin M.n) {x : E d}
    (hx : x ∈ M.referenceFace i (marked M U i)) : clearFace M U e n i x = 0 := by
  simp only [clearFace,lift,Pi.sub_apply,Pi.add_apply,
    correction_trace M U (e - partialLift M U e n) i hx]
  abel

theorem zero_degree (n : ℕ) : Degree n (0 : E d → E d) := by
  intro t
  exact (totalDegreeSpace d n).zero_mem

theorem zero_partial (i : Fin M.n) (s : Finset (Fin (d+1)))
    (hz : ∀ x ∈ M.referenceFace i s, e i x = 0) (n : ℕ) :
    EqOn (partialLift M U e n i) 0 (M.referenceFace i s) := by
  induction n with
  | zero => intro x hx; rfl
  | succ n ih =>
    let r := e - partialLift M U e n
    have hr : ∀ x ∈ M.referenceFace i s, r i x = 0 := by
      intro x hx
      change e i x - partialLift M U e n i x = 0
      rw [hz x hx,ih hx,Pi.zero_apply,sub_zero]
    have hc : EqOn (correction M U r i) 0 (M.referenceFace i s) := by
      intro x hx
      exact (sub_eq_zero.mp (preserve M U r i s hr hx)).symm.trans (hr x hx)
    have hs := sample_trace M _ (Nat.succ_pos n) i s 0 (zero_degree _) hc
    intro x hx
    rw [partialLift]
    change partialLift M U e n i x + sample M (correction M U r) (n+1) i x = 0
    rw [ih hx,hs hx,Pi.zero_apply,zero_add]

theorem preserves (n : ℕ) (i : Fin M.n) (s : Finset (Fin (d+1)))
    (hz : ∀ x ∈ M.referenceFace i s, e i x = 0) {x : E d}
    (hx : x ∈ M.referenceFace i s) : clearFace M U e n i x = 0 := by
  have hp := zero_partial M U e i s hz n
  have hu : ∀ y ∈ M.referenceFace i s, (e - partialLift M U e n) i y = 0 := by
    intro y hy
    simp only [Pi.sub_apply,hz y hy,hp hy,Pi.zero_apply,sub_zero]
  have h := preserve M U _ i s hu hx
  simp only [shift,Pi.sub_apply] at h
  simp only [clearFace,lift,Pi.sub_apply,Pi.add_apply]
  rw [sub_add_eq_sub_sub]
  exact h

theorem partial_vertex (n : ℕ) (i : Fin M.n) (a : Fin (d+1))
    (hz : e i (M.vertices i a) = 0) :
    partialLift M U e n i (M.vertices i a) = 0 := by
  have hs : M.referenceFace i {a} = {M.vertices i a} := by
    rw [MappedMesh.referenceFace,Finset.coe_singleton,image_singleton,convexHull_singleton]
  have h := zero_partial M U e i {a} (by
    rw [hs]
    exact fun x hx => (congrArg (e i) (mem_singleton_iff.mp hx)).trans hz) n
  exact h (hs.symm.subset (by simp))

theorem clear_vertex (n : ℕ) (i : Fin M.n) (a : Fin (d+1))
    (hz : e i (M.vertices i a) = 0) :
    clearFace M U e n i (M.vertices i a) = 0 := by
  let r := e - partialLift M U e n
  have hr : r i (M.vertices i a) = 0 := by
    change e i (M.vertices i a) - partialLift M U e n i (M.vertices i a) = 0
    rw [partial_vertex M U e n i a hz,sub_zero,hz]
  simp only [clearFace,lift,Pi.sub_apply,Pi.add_apply,sub_add_eq_sub_sub]
  exact preserve_vertex M U r i a hr

/-- Even if the input has a polynomial description only on the face,
the partial sum already realizes its exact trace at the first available
degree. The zero-degree constant case is deliberately excluded. -/
theorem exact_at_degree (hq : 0 < q) (i : Fin M.n) (f : E d → E d) (hf : Degree q f)
    (he : EqOn (e i) f (M.referenceFace i (marked M U i))) :
    EqOn (partialLift M U e q i) f (M.referenceFace i (marked M U i)) := by
  cases q with
  | zero => omega
  | succ n =>
    let p := partialLift M U e n
    let r := e - p
    have hd : Degree (n+1) (f - p i) := by
      intro t
      simpa only [Pi.sub_apply,PiLp.sub_apply] using! (totalDegreeSpace d (n+1)).sub_mem
        (hf t) (totalDegreeSpace_mono (Nat.le_succ n) (degree_partial M U e n i t))
    have hc : EqOn (correction M U r i) (f - p i) (M.referenceFace i (marked M U i)) := by
      intro x hx
      exact (correction_trace M U r i hx).trans
        (congrArg (fun z : E d => z-p i x) (he hx))
    have hs := sample_trace M _ (Nat.succ_pos n) i _ _ hd hc
    intro x hx
    rw [partialLift]
    change p i x + sample M (correction M U r) (n+1) i x = f x
    rw [hs hx,Pi.sub_apply]
    abel

theorem stable (hq : 0 < q) (i : Fin M.n) (f : E d → E d) (hf : Degree q f)
    (he : EqOn (e i) f (M.referenceFace i (marked M U i))) (n : ℕ) (hn : q ≤ n) :
    partialLift M U e n i = partialLift M U e q i := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    let r := e - partialLift M U e n
    have hz : ∀ y ∈ M.referenceFace i (marked M U i), r i y = 0 := by
      intro y hy
      change e i y - partialLift M U e n i y = 0
      rw [ih]
      exact sub_eq_zero.mpr ((he hy).trans (exact_at_degree M U e hq i f hf he hy).symm)
    have hc := correction_zero M U r i hz
    have hh : sample M (correction M U r) (n+1) i = 0 := by
      let b := referenceBasis M i
      funext x
      ext t
      have hu : (fun a : BaryIndex d (n+1) => correction M U r i (latticeNode b a) t) = 0 := by
        funext a
        have ha := hc ((referenceBasis_hull M i).subset (latticeNode_mem b (Nat.succ_pos n) a))
        exact congrArg (fun z : E d => z t) ha
      change (latticeLift b (fun a : BaryIndex d (n+1) =>
        correction M U r i (latticeNode b a) t)).val x = _
      rw [hu,map_zero] <;> rfl
    rw [partialLift]
    change partialLift M U e n i + sample M (correction M U r) (n+1) i = _
    rw [hh,add_zero,ih]

theorem degree_preserving (hq : 0 < q) (i : Fin M.n)
    (f : E d → E d) (hf : Degree q f)
    (he : EqOn (e i) f (M.referenceFace i (marked M U i))) (n : ℕ) (hn : q ≤ n) :
    ∃ p : E d → E d, Degree q p ∧ EqOn (lift M U e n i) p (M.T i).refCell := by
  refine ⟨partialLift M U e q i,degree_partial M U e q i,?_⟩
  have h := stable M U e hq i f hf he n hn
  have hz : ∀ y ∈ M.referenceFace i (marked M U i), (e - partialLift M U e n) i y = 0 := by
    intro y hy
    simp only [Pi.sub_apply,h]
    exact sub_eq_zero.mpr ((he hy).trans (exact_at_degree M U e hq i f hf he hy).symm)
  intro x hx
  simp only [lift,Pi.add_apply,correction_zero M U (e - partialLift M U e n) i hz hx,
    Pi.zero_apply,add_zero,h]

end RitzPk.Completion.Public.FilteredLift
