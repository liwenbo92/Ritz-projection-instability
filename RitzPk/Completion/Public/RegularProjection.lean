import RitzPk.Completion.Public.RegularClosedFaces
import RitzPk.Completion.Public.PolynomialFaceJet
import RitzPk.Completion.Geometry.BoundaryProjectionEstimates

/-! Process every old closed face. The same induction transports the
polynomial jet estimates and ordinary pointwise regularity. A zero
residual on a raw cell stays zero even if several walls touch it. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.ClosedFaces
open RitzMain.Analysis.Sobolev Set Metric Filter
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal PersistentFixed
open NodalImage (RefShape)
open scoped Classical BigOperators NNReal Topology

variable {d q : ℕ} {Ω : TopologicalSpace.Opens (E d)} (P : ClosedFaces Ω q)
  (S : RawSubdivision P.realization)

def wall (a : Fin P.count) := P.realization.mesh.physicalFace (P.cell a) (P.face a)

theorem wall_subset (a : Fin P.count) : wall P a ⊆ frontier (Ω : Set (E d)) := by
  rw [← P.cover]
  intro x hx
  exact mem_iUnion.mpr ⟨a,hx⟩

theorem wall_contact (a : Fin P.count) (i : Fin S.mesh.n) :
    contact P S a i = S.mesh.referenceFace i (marked S.mesh (wall P a) i) :=
  contact_eq P S a i

theorem marked_physical_subset (a : Fin P.count) (i : Fin S.mesh.n) :
    S.mesh.physicalFace i (marked S.mesh (wall P a) i) ⊆ wall P a := by
  rintro _ ⟨x,hx,rfl⟩
  have hcontact : x ∈ contact P S a i := (wall_contact P S a i).symm.subset hx
  exact hcontact.2

variable (Q : Fin S.mesh.n → (E d → E d) → Prop)

def Advances : Prop :=
  ∀ (a : Fin P.count) (i : Fin S.mesh.n)
    (e : Fin S.mesh.n → E d → E d) (L : E d → E d), Q i L →
    (∀ x ∈ (S.mesh.T i).refCell, L x = (S.mesh.T i).forward x + e i x) →
    ∃ g : E d → E d, Q i g ∧ ∀ x ∈ (S.mesh.T i).refCell,
      g x = (S.mesh.T i).forward x + shift S.mesh (wall P a) e i x

structure Progress (s : Finset (Fin P.count)) (L : ℝ) (e : Fin S.mesh.n → E d → E d) : Prop where
  coherent : Coherent S.mesh e
  vertices : ∀ i j, e i (S.mesh.vertices i j) = 0
  fixed : ∀ a ∈ s, ∀ i, ∀ x ∈ contact P S a i, e i x = 0
  interior : ∀ i, Disjoint (S.mesh.T i).cell (frontier (Ω : Set (E d))) →
    ∀ x ∈ (S.mesh.T i).refCell, e i x = error S.mesh i x
  unchanged : ∀ i, S.mesh.WholeMapAffine i →
    ∀ x ∈ (S.mesh.T i).refCell, e i x = 0
  charts : ∀ i, ∃ g : E d → E d, Q i g ∧
    ∀ x ∈ (S.mesh.T i).refCell, g x = (S.mesh.T i).forward x + e i x
  secants : ∀ i, ∀ x ∈ (S.mesh.T i).refCell, ∀ y ∈ (S.mesh.T i).refCell,
    dist (e i x) (e i y) ≤ L * dist x y

/-- An indexed invariant retains the exact number of face corrections.
The vanishing at vertices is already available from the geometric induction. -/
def AdvancesIndexed (B : ℕ → Fin S.mesh.n → (E d → E d) → Prop) : Prop :=
  ∀ (n : ℕ) (a : Fin P.count) (i : Fin S.mesh.n)
    (e : Fin S.mesh.n → E d → E d) (L : E d → E d), B n i L →
    (∀ i j, e i (S.mesh.vertices i j) = 0) →
    (∀ x ∈ (S.mesh.T i).refCell, L x = (S.mesh.T i).forward x + e i x) →
    ∃ g : E d → E d, B (n+1) i g ∧ ∀ x ∈ (S.mesh.T i).refCell,
      g x = (S.mesh.T i).forward x + shift S.mesh (wall P a) e i x

set_option maxHeartbeats 1500000 in
theorem projected_charts_indexed (B : ℕ → Fin S.mesh.n → (E d → E d) → Prop)
    (base : ∀ i, B 0 i (Prism.referenceSecant S.mesh i)) (step : AdvancesIndexed P S B)
    {κ ε : ℝ} (hk : 0 < κ) (hs : RefShape S.mesh κ) (hε : 0 < ε)
    (he : ∀ i, ∀ x ∈ (S.mesh.T i).refCell, ∀ y ∈ (S.mesh.T i).refCell,
      dist (error S.mesh i x) (error S.mesh i y) ≤ ε * dist x y)
    (s : Finset (Fin P.count)) :
    ∃ e, Progress P S (B s.card) s ((1+2*(((d+1 : ℕ) : ℝ)*κ))^s.card*ε) e := by
  let K := ((d+1 : ℕ) : ℝ)*κ
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty,pow_zero,one_mul]
    refine ⟨error S.mesh,?_,?_,by simp,fun _ _ _ _ => rfl,?_,?_,he⟩
    · intro i j s t A hA hf x hx
      exact error_agree S.mesh hA hf hx
    · intro i j
      rw [error,Prism.referenceSecant_vertex]
      exact sub_self _
    · rintro i ⟨A,hA⟩ x hx
      have hsec : EqOn (Prism.referenceSecant S.mesh i) A (S.mesh.T i).refCell := by
        rw [S.mesh.refSimplex]
        apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
        rintro _ ⟨j,rfl⟩
        exact (Prism.referenceSecant_vertex S.mesh i j).trans
          (hA (reference_vertex_mem S.mesh i j))
      rw [error,hsec hx,hA hx,sub_self]
    · intro i
      exact ⟨_,base i,fun x _ => by dsimp only [error]; abel⟩
  | @insert a s ha ih =>
    obtain ⟨e,H⟩ := ih
    let U := wall P a
    refine ⟨shift S.mesh U e,?_,fun i j => preserve_vertex S.mesh U e i j (H.vertices i j),
      ?_,?_,?_,?_,?_⟩
    · intro i j s t A hA hf x hx
      exact shift_agree S.mesh U e H.coherent hA hf hx
    · intro b hb i x hx
      rw [wall_contact] at hx
      rcases Finset.mem_insert.mp hb with hba | hb
      · subst b
        exact shift_boundary_face S.mesh U e i (marked_physical_subset P S a i) hx
      · refine preserve S.mesh U e i (marked S.mesh (wall P b) i) ?_ hx
        intro y hy
        exact H.fixed b hb i y ((wall_contact P S b i).symm.subset hy)
    · intro i hdis x hx
      have hu : marked S.mesh U i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro j hj
        exact Set.disjoint_left.mp hdis (physicalVertex_mem S.mesh i j)
          (wall_subset P a ((mem_marked S.mesh U i j).mp hj))
      rw [shift,correction_sum,hu,Finset.sum_empty,sub_zero,H.interior i hdis x hx]
    · intro i hi x hx
      have hz := H.unchanged i hi
      rw [shift,hz x hx,correction_sum]
      apply sub_eq_zero.mpr
      symm
      apply Finset.sum_eq_zero
      intro j hj
      rw [hz _ (referenceFace_subset S.mesh i _ (into_marked S.mesh U i hj hx)),smul_zero]
    · intro i
      obtain ⟨g,hg,h⟩ := H.charts i
      rw [Finset.card_insert_of_notMem ha]
      exact step s.card a i e g hg H.vertices h
    · intro i x hx y hy
      have hw : (∑ j, ‖RitzMain.Geometry.AffineInterpolation.coordDerivative
          (referenceBasis S.mesh i) j‖)*diam (S.mesh.T i).refCell ≤ K := by
        have hir := (hs i).1
        have hshape := (hs i).2
        rw [← referenceBasis_hull S.mesh i] at hir hshape ⊢
        simpa only [Fintype.card_fin,K] using
          RitzMain.Geometry.AffineInterpolation.sum_coordDerivative_mul_diam_le_of_shape
            (referenceBasis S.mesh i) hir hshape
      change dist (shift S.mesh U e i x) (shift S.mesh U e i y) ≤
        (1+2*K)^(insert a s).card*ε*dist x y
      rw [Finset.card_insert_of_notMem ha,pow_succ',mul_assoc (1+2*K) ((1+2*K)^s.card) ε]
      exact shift_dist S.mesh U e H.vertices i hw
        (show 0 ≤ (1+2*K)^s.card*ε by unfold K; positivity) (H.secants i) hx hy

set_option maxHeartbeats 1500000 in
theorem projected_charts
    (base : ∀ i, Q i (Prism.referenceSecant S.mesh i)) (step : Advances P S Q)
    {κ ε : ℝ} (hk : 0 < κ) (hs : RefShape S.mesh κ) (hε : 0 < ε)
    (he : ∀ i, ∀ x ∈ (S.mesh.T i).refCell, ∀ y ∈ (S.mesh.T i).refCell,
      dist (error S.mesh i x) (error S.mesh i y) ≤ ε * dist x y)
    (s : Finset (Fin P.count)) :
    ∃ e, Progress P S Q s ((1+2*(((d+1 : ℕ) : ℝ)*κ))^s.card*ε) e := by
  exact projected_charts_indexed P S (fun _ => Q) base
    (fun _ a i e g hg _ h => step a i e g hg h) hk hs hε he s

def GlobalSmooth : Prop :=
  ∀ a, ContDiff ℝ (↑(⊤ : ℕ∞)) (P.extension a).map

def Regular (i : Fin S.mesh.n) (f : E d → E d) : Prop :=
  (∀ x ∈ (S.mesh.T i).refCell, ContDiffAt ℝ q f x) ∧
    (P.GlobalSmooth → ContDiff ℝ (↑(⊤ : ℕ∞)) f)

theorem regular_base (i : Fin S.mesh.n) :
    Regular P S i (Prism.referenceSecant S.mesh i) :=
  ⟨fun _ _ => ((FaceJet.affine_smooth (Prism.referenceSecant S.mesh i)).of_le (by simp)).contDiffAt,
    fun _ => (FaceJet.affine_smooth (Prism.referenceSecant S.mesh i)).of_le le_top⟩

private theorem finite_sum_at {ι : Type} (s : Finset ι) (f : ι → E d → E d) (x : E d)
    (h : ∀ i ∈ s, ContDiffAt ℝ q (f i) x) :
    ContDiffAt ℝ q (fun y => ∑ i ∈ s, f i y) x := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiffAt_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

private theorem smooth_sum {ι : Type} (s : Finset ι) (f : ι → E d → E d)
    (h : ∀ i ∈ s, ContDiff ℝ (↑(⊤ : ℕ∞)) (f i)) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => ∑ i ∈ s, f i y) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact contDiff_const
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

set_option maxHeartbeats 1900000 in
theorem regular_step : Advances P S (Regular P S) := by
  intro a i e L hL h
  obtain ⟨_,A,hA,he⟩ := raw_contact P S a i
  let π := project S.mesh (wall P a) i
  let F := marked S.mesh (wall P a) i
  have hp (j : Fin (d+1)) (hj : j ∈ F) : MapsTo (π j) (S.mesh.T i).refCell (contact P S a i) := by
    rw [wall_contact]
    exact into_marked S.mesh (wall P a) i hj
  let r (j : Fin (d+1)) (x : E d) :=
    (referenceBasis S.mesh i).coord j x • (L (π j x) - (P.extension a).map (A (π j x)))
  refine ⟨fun x => L x - ∑ j ∈ F, r j x,⟨?_,?_⟩,?_⟩
  · intro x hx
    apply (hL.1 x hx).sub
    refine finite_sum_at F r x ?_
    intro j hj
    have hc := hp j hj hx
    have hu : ContDiffAt ℝ q (fun y => π j y) x :=
      ((FaceJet.affine_smooth (π j)).of_le (by simp)).contDiffAt
    have hv : ContDiffAt ℝ q (fun y => A (π j y)) x :=
      ((FaceJet.affine_smooth (A.comp (π j))).of_le (by simp)).contDiffAt
    have hw : ContDiffAt ℝ q (fun y => (referenceBasis S.mesh i).coord j y) x :=
      ((FaceJet.affine_smooth ((referenceBasis S.mesh i).coord j)).of_le (by simp)).contDiffAt
    have ht : ContDiffAt ℝ q (P.extension a).map (A (π j x)) :=
      (P.extension a).regular.contDiffAt
        ((P.extension a).neighborhood_open.mem_nhds ((P.extension a).contains (hA hc)))
    exact hw.smul (((hL.1 _ hc.1).comp x hu).sub (ht.comp x hv))
  · intro hs
    apply (hL.2 hs).sub
    refine smooth_sum F r ?_
    intro j _
    have hu : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => π j y) :=
      (FaceJet.affine_smooth (π j)).of_le le_top
    have hv : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => A (π j y)) :=
      (FaceJet.affine_smooth (A.comp (π j))).of_le le_top
    have hw : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun y => (referenceBasis S.mesh i).coord j y) :=
      (FaceJet.affine_smooth ((referenceBasis S.mesh i).coord j)).of_le le_top
    exact hw.smul (((hL.2 hs).comp hu).sub ((hs a).comp hv))
  intro x hx
  have heq : BoundaryProjection.correction S.mesh (wall P a) e i x = ∑ j ∈ F, r j x := by
    rw [correction_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hsub : L (π j x) - (P.extension a).map (A (π j x)) = e i (π j x) := by
      have hj' : (P.extension a).map (A (π j x)) = (S.mesh.T i).forward (π j x) :=
        he (hp j hj hx)
      rw [hj',h (π j x) (hp j hj hx).1,add_sub_cancel_left]
    exact congrArg (fun z : E d => (referenceBasis S.mesh i).coord j x • z) hsub.symm
  rw [shift,heq]
  dsimp only
  rw [h x hx]
  abel

end RitzPk.Completion.Public.PolynomialHistory.ClosedFaces
