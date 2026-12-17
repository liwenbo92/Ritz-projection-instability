import RitzPk.Completion.Public.RegularFilteredSecants
import RitzPk.Completion.Public.RegularProjectionRate
import RitzPk.Completion.Public.PolynomialTaylor

/-! The filtered lift can already be iterated on the supplied complex.
Its cellwise regularity follows from the polynomial partial sum and one
ordinary last correction. Its secant constant is absorbed by enlarging
the reference budget before the old modulus is evaluated. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal PersistentFixed
open PolynomialHistory PolynomialHistory.ClosedFaces
open PolynomialHistory.NodalImage (RefShape VectorPolynomial)
open scoped Classical BigOperators NNReal Topology

variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem residual_shift (M : MappedMesh Ω) (U : Set (E d)) (e : Fin M.n → E d → E d)
    (n : ℕ) (i : Fin M.n) (x : E d) :
    clearFace M U e n i x = shift M U (e - partialLift M U e n) i x := by
  simp only [clearFace,lift,shift,Pi.sub_apply,Pi.add_apply]
  abel

theorem empty_mark (M : MappedMesh Ω) (U : Set (E d)) (e : Fin M.n → E d → E d)
    (n : ℕ) (i : Fin M.n) (h : marked M U i = ∅) :
    clearFace M U e n i = e i := by
  have hz (w : Fin M.n → E d → E d) (x : E d) : correction M U w i x = 0 := by
    rw [correction_sum,h,Finset.sum_empty]
  have hp : partialLift M U e n i = 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      let w := correction M U (e - partialLift M U e n)
      have hw : sample M w (n+1) i = 0 := by
        funext x
        ext t
        let b := referenceBasis M i
        have hzero : (fun a : BaryIndex d (n+1) => w i (latticeNode b a) t) = 0 := by
          funext a
          exact congrArg (fun z : E d => z t) (hz (e - partialLift M U e n) (latticeNode b a))
        change (latticeLift b (fun a : BaryIndex d (n+1) =>
          w i (latticeNode b a) t)).val x = _
        rw [hzero,map_zero] <;> rfl
      rw [partialLift]
      change partialLift M U e n i + sample M w (n+1) i = 0
      rw [ih,hw,zero_add]
  funext x
  rw [residual_shift,shift,hz,sub_zero]
  simp only [Pi.sub_apply,hp,Pi.zero_apply,sub_zero]

variable (P : ClosedFaces Ω m) (S : RawSubdivision P.realization) (n : ℕ)

theorem regular_advance (a : Fin P.count) (i : Fin S.mesh.n)
    (e : Fin S.mesh.n → E d → E d) (L : E d → E d) (hL : Regular P S i L)
    (h : ∀ x ∈ (S.mesh.T i).refCell, L x = (S.mesh.T i).forward x + e i x) :
    ∃ g, Regular P S i g ∧ ∀ x ∈ (S.mesh.T i).refCell,
      g x = (S.mesh.T i).forward x + clearFace S.mesh (wall P a) e n i x := by
  let p := partialLift S.mesh (wall P a) e n
  have hh : ContDiff ℝ ⊤ (p i) := VectorPolynomial.smooth
    (q := n) (p := p i) (degree_partial S.mesh (wall P a) e n i)
  have hsub : Regular P S i (L - p i) :=
    ⟨fun x hx => (hL.1 x hx).sub (hh.of_le (by simp)).contDiffAt,
      fun hs => (hL.2 hs).sub (hh.of_le le_top)⟩
  obtain ⟨g,hg,hg'⟩ := regular_step P S a i (e-p) (L-p i) hsub (by
    intro x hx
    simp only [Pi.sub_apply,h x hx]
    abel)
  exact ⟨g,hg,fun x hx => by rw [residual_shift]; exact hg' x hx⟩

/-- B is the bound of one filtered step. Inflate the original shape
parameter once, retaining the old ambient rate definition. -/
def StepBound (M : MappedMesh Ω) (n : ℕ) (B : ℝ) : Prop :=
  ∀ (U : Set (E d)) (e : Fin M.n → E d → E d) {L : ℝ}, 0 < L →
    (∀ i j, e i (M.vertices i j) = 0) →
    (∀ i, ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell, dist (e i x) (e i y) ≤ L * dist x y) →
    ∀ i, ∀ x ∈ (M.T i).refCell, ∀ y ∈ (M.T i).refCell,
      dist (clearFace M U e n i x) (clearFace M U e n i y) ≤ B * L * dist x y

/-- The property is carried by the chosen representatives. A proof of
this step can therefore be used without reselecting physical charts. -/
def Advances (Q : ℕ → Fin S.mesh.n → (E d → E d) → Prop) : Prop :=
  ∀ (r : ℕ) (a : Fin P.count) (i : Fin S.mesh.n)
    (e : Fin S.mesh.n → E d → E d) (L : E d → E d), Q r i L →
    (∀ i j, e i (S.mesh.vertices i j) = 0) →
    (∀ x ∈ (S.mesh.T i).refCell, L x = (S.mesh.T i).forward x + e i x) →
    ∃ g, Q (r+1) i g ∧ ∀ x ∈ (S.mesh.T i).refCell,
      g x = (S.mesh.T i).forward x + clearFace S.mesh (wall P a) e n i x

set_option maxHeartbeats 2200000 in
theorem progress (Q : ℕ → Fin S.mesh.n → (E d → E d) → Prop)
    (base : ∀ i, Q 0 i (Prism.referenceSecant S.mesh i)) (step : Advances P S n Q)
    {B ε : ℝ} (hb : 0 < B) (hs : StepBound S.mesh n B)
    (hε : 0 < ε)
    (he : ∀ i, ∀ x ∈ (S.mesh.T i).refCell, ∀ y ∈ (S.mesh.T i).refCell,
      dist (error S.mesh i x) (error S.mesh i y) ≤ ε * dist x y)
    (s : Finset (Fin P.count)) :
    ∃ e, Progress P S (Q s.card) s (B^s.card * ε) e := by
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.card_empty,pow_zero,one_mul] using
      (show ∃ e, Progress P S (Q 0) ∅ ε e from by
        refine ⟨error S.mesh,?_,?_,by simp,fun _ _ _ _ => rfl,?_,?_,he⟩
        · intro i j s t A hA hf x hx
          exact error_agree S.mesh hA hf hx
        · intro i j
          rw [error,Prism.referenceSecant_vertex,physicalVertex,sub_self]
        · rintro i ⟨A,hA⟩ x hx
          have hsec : EqOn (Prism.referenceSecant S.mesh i) A (S.mesh.T i).refCell := by
            rw [S.mesh.refSimplex]
            apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
            rintro _ ⟨j,rfl⟩
            exact (Prism.referenceSecant_vertex S.mesh i j).trans
              (hA (reference_vertex_mem S.mesh i j))
          rw [error,hsec hx,hA hx,sub_self]
        · intro i
          exact ⟨_,base i,fun x _ => by dsimp only [error]; abel⟩)
  | @insert a s ha ih =>
    obtain ⟨e,H⟩ := ih
    let U := wall P a
    refine ⟨clearFace S.mesh U e n,clear_agree S.mesh U e H.coherent n,
      fun i j => clear_vertex S.mesh U e n i j (H.vertices i j),?_,?_,?_,?_,?_⟩
    · intro b hb i x hx
      rw [wall_contact] at hx
      rcases Finset.mem_insert.mp hb with hba | hb
      · subst b
        exact clears S.mesh U e n i hx
      · refine preserves S.mesh U e n i (marked S.mesh (wall P b) i) ?_ hx
        exact fun y hy => H.fixed b hb i y ((wall_contact P S b i).symm.subset hy)
    · intro i hd x hx
      have hu : marked S.mesh U i = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun j hj => Set.disjoint_left.mp hd (physicalVertex_mem S.mesh i j)
          (wall_subset P a ((mem_marked S.mesh U i j).mp hj))
      rw [empty_mark S.mesh U e n i hu,H.interior i hd x hx]
    · intro i hi x hx
      have hf : S.mesh.referenceFace i Finset.univ = (S.mesh.T i).refCell := by
        simp only [MappedMesh.referenceFace,Finset.coe_univ,Set.image_univ,S.mesh.refSimplex]
      exact preserves S.mesh U e n i Finset.univ
        (fun y hy => H.unchanged i hi y (hf.subset hy)) (hf.symm.subset hx)
    · intro i
      obtain ⟨g,hg,he'⟩ := H.charts i
      rw [Finset.card_insert_of_notMem ha]
      exact step s.card a i e g hg H.vertices he'
    · rw [Finset.card_insert_of_notMem ha,pow_succ',mul_assoc B (B^s.card) ε]
      exact hs U e (mul_pos (pow_pos hb _) hε) H.vertices H.secants

theorem project_filtered_with (hd : 0 < d)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    {κ : ℝ} (hk : 0 < κ) (n : ℕ) :
    ∃ t : ℝ, κ ≤ t ∧ ∀ T : RawSubdivision P.realization, RefShape T.mesh κ →
      ∀ h : ℝ, 0 < h → T.mesh.maxDiameter ≤ h → P.rate t h ≤ 1/2 →
      ∀ Q : ℕ → Fin T.mesh.n → (E d → E d) → Prop,
      (∀ r i g, Q r i g → Regular P T i g) →
      (∀ i, Q 0 i (Prism.referenceSecant T.mesh i)) → Advances P T n Q →
      ∃ Z : ProjectionAt P T (P.rate t h), ∀ i, Q P.count i (Z.g i) := by
  obtain ⟨B,hB,hsec⟩ := clear_secants hd hk n
  let t := max κ B
  have ht : 0 < t := hk.trans_le (le_max_left _ _)
  let F := 1+2*(((d+1:ℕ):ℝ)*t)
  have hf : B ≤ F := by
    have hu : (1:ℝ) ≤ ((d+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_pos d
    have hw := mul_le_mul_of_nonneg_right hu ht.le
    unfold F
    nlinarith only [hw,ht,show B ≤ t from le_max_right _ _]
  refine ⟨t,le_max_left _ _,?_⟩
  intro T hs h hh hm small
  have hs' : RefShape T.mesh t := fun i => ⟨(hs i).1,(hs i).2.trans (le_max_left _ _)⟩
  have hstep : StepBound T.mesh n F := by
    intro U e L hL hv he i x hx y hy
    exact (hsec T.mesh U e hs hL hv he i x hx y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hL.le) dist_nonneg)
  intro Q hQ base step
  apply project_via P T Q hQ reg ht hs' hh hm small
  intro ε hε he
  exact progress P T n Q base step (hB.trans_le hf) hstep hε he Finset.univ

theorem project_filtered (hd : 0 < d)
    (reg : ∀ i, RegularCellExtension (P.realization.mesh.T i) 1)
    {κ : ℝ} (hk : 0 < κ) (n : ℕ) :
    ∃ t : ℝ, κ ≤ t ∧ ∀ T : RawSubdivision P.realization, RefShape T.mesh κ →
      ∀ h : ℝ, 0 < h → T.mesh.maxDiameter ≤ h → P.rate t h ≤ 1/2 →
      Nonempty (ProjectionAt P T (P.rate t h)) := by
  obtain ⟨t,ht,h⟩ := project_filtered_with P hd reg hk n
  refine ⟨t,ht,?_⟩
  intro T hs h' hh hm small
  obtain ⟨Z,_⟩ := h T hs h' hh hm small (fun _ => Regular P T) (fun _ _ _ hreg => hreg)
    (regular_base P T) (fun _ a i e L hL _ hchart => regular_advance P T n a i e L hL hchart)
  exact ⟨Z⟩

end RitzPk.Completion.Public.FilteredLift
