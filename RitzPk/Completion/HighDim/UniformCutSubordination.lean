import RitzPk.Completion.HighDim.SaturatedCutFaces

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim.SourceRelative
open Set RitzPk.AffineExpressions RitzMain.Geometry.Collar
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem form_eval_half_sum (q : Form E) (x y : E) :
    q.eval ((1/2 : ℝ) • x+(1/2 : ℝ) • y)=
      (q.eval x+q.eval y)/2 := by
  simp only [Form.eval,map_add,map_smul,smul_eq_mul]
  ring

/-- One comparison has a point detecting both whole-set weak signs. -/
theorem exists_one_comparison_representative {S : Set E} (hSne : S.Nonempty)
    (q : Form E × Form E) (hsign : UniformComparison S q) :
    ∃ x ∈ S,
      (q.1.eval x ≤ q.2.eval x → ∀ y ∈ S, q.1.eval y ≤ q.2.eval y) ∧
      (q.2.eval x ≤ q.1.eval x → ∀ y ∈ S, q.2.eval y ≤ q.1.eval y) := by
  by_cases hle : ∀ y ∈ S, q.1.eval y ≤ q.2.eval y
  · by_cases hge : ∀ y ∈ S, q.2.eval y ≤ q.1.eval y
    · obtain ⟨x,hx⟩ := hSne
      exact ⟨x,hx,fun _ => hle,fun _ => hge⟩
    · push Not at hge
      obtain ⟨x,hx,hlt⟩ := hge
      exact ⟨x,hx,fun _ => hle,fun h => False.elim ((not_le_of_gt hlt) h)⟩
  · have hge := hsign.resolve_left hle
    push Not at hle
    obtain ⟨x,hx,hlt⟩ := hle
    exact ⟨x,hx,fun h => False.elim ((not_le_of_gt hlt) h),fun _ => hge⟩

/-- A detecting point keeps that property when averaged with any point
of the same uniformly signed set. Strict inequalities cannot cancel. -/
theorem comparison_representative_half_sum {S : Set E} (q : Form E × Form E)
    (hsign : UniformComparison S q) {x y : E} (hy : y ∈ S)
    (hx :
      (q.1.eval x ≤ q.2.eval x → ∀ z ∈ S, q.1.eval z ≤ q.2.eval z) ∧
      (q.2.eval x ≤ q.1.eval x → ∀ z ∈ S, q.2.eval z ≤ q.1.eval z)) :
    (q.1.eval ((1/2 : ℝ) • x+(1/2 : ℝ) • y) ≤
        q.2.eval ((1/2 : ℝ) • x+(1/2 : ℝ) • y) →
      ∀ z ∈ S, q.1.eval z ≤ q.2.eval z) ∧
    (q.2.eval ((1/2 : ℝ) • x+(1/2 : ℝ) • y) ≤
        q.1.eval ((1/2 : ℝ) • x+(1/2 : ℝ) • y) →
      ∀ z ∈ S, q.2.eval z ≤ q.1.eval z) := by
  constructor
  · intro h
    by_contra hwhole
    have hxlt : q.2.eval x < q.1.eval x :=
      lt_of_not_ge (fun hle => hwhole (hx.1 hle))
    have hyge := (hsign.resolve_left hwhole) y hy
    rw [form_eval_half_sum,form_eval_half_sum] at h
    linarith
  · intro h
    by_contra hwhole
    have hxlt : q.1.eval x < q.2.eval x :=
      lt_of_not_ge (fun hle => hwhole (hx.2 hle))
    have hyle := (hsign.resolve_right hwhole) y hy
    rw [form_eval_half_sum,form_eval_half_sum] at h
    linarith

/-- A single point represents every weak sign on a finite list, including
all equality strata. The construction uses only finitely many midpoints. -/
theorem exists_uniform_comparison_representative {S : Set E}
    (hSne : S.Nonempty) (hconv : Convex ℝ S)
    (tests : Finset (Form E × Form E))
    (hsign : ∀ q ∈ tests, UniformComparison S q) :
    ∃ x ∈ S, ∀ q ∈ tests,
      (q.1.eval x ≤ q.2.eval x → ∀ y ∈ S, q.1.eval y ≤ q.2.eval y) ∧
      (q.2.eval x ≤ q.1.eval x → ∀ y ∈ S, q.2.eval y ≤ q.1.eval y) := by
  revert hsign
  induction tests using Finset.induction_on with
  | empty =>
      intro _hsign
      obtain ⟨x,hx⟩ := hSne
      exact ⟨x,hx,by simp⟩
  | @insert q tests hq ih =>
      intro hsign
      have hrest : ∀ r ∈ tests, UniformComparison S r :=
        fun r hr => hsign r (Finset.mem_insert_of_mem hr)
      obtain ⟨x,hx,hxrep⟩ := ih hrest
      obtain ⟨y,hy,hyrep⟩ := exists_one_comparison_representative hSne q
        (hsign q (Finset.mem_insert_self _ _))
      let z := (1/2 : ℝ) • x+(1/2 : ℝ) • y
      have hz : z ∈ S := hconv hx hy (by norm_num) (by norm_num) (by norm_num)
      refine ⟨z,hz,?_⟩
      intro r hr
      rcases Finset.mem_insert.mp hr with heq|hr
      · subst r
        have h := comparison_representative_half_sum q
          (hsign q (Finset.mem_insert_self _ _)) hx hyrep
        simpa only [z,add_comm] using h
      · exact comparison_representative_half_sum r (hrest r hr) hy (hxrep r hr)

/-- The representative determines two complete sign chambers. Their
intersection contains the entire prescribed set, not just its vertices
or its representative, and is an exposed face of an actual cut cell. -/
theorem resolved_face_containing_of_representative
    (C : Set (Set E)) (tests : Finset (Form E × Form E))
    {S P : Set E} (hP : P ∈ C) (hSP : S ⊆ P) {x : E} (hx : x ∈ S)
    (hrep : ∀ q ∈ tests,
      (q.1.eval x ≤ q.2.eval x → ∀ y ∈ S, q.1.eval y ≤ q.2.eval y) ∧
      (q.2.eval x ≤ q.1.eval x → ∀ y ∈ S, q.2.eval y ≤ q.1.eval y)) :
    ∃ G ∈ resolvedFaces C tests, S ⊆ G ∧ G ⊆ P ∧
      ∀ q ∈ tests,
        (q.1.eval x ≤ q.2.eval x → ∀ y ∈ G, q.1.eval y ≤ q.2.eval y) ∧
        (q.2.eval x ≤ q.1.eval x → ∀ y ∈ G, q.2.eval y ≤ q.1.eval y) := by
  let l : tests → E →L[ℝ] ℝ := fun q => comparisonLin q.val
  let c : tests → ℝ := fun q => comparisonLevel q.val
  let σ : tests → Bool := fun q => if l q x ≤ c q then true else false
  let τ : tests → Bool := fun q => if l q x < c q then true else false
  let A := hyperplaneSignCell P l c σ
  let B := hyperplaneSignCell P l c τ
  have hSA : S ⊆ A := by
    intro y hy
    apply (mem_hyperplaneSignCell P l c σ y).mpr
    refine ⟨hSP hy,?_⟩
    intro q
    by_cases hq : l q x ≤ c q
    · have hle := (hrep q.val q.property).1 ((comparison_le q.val x).mp hq) y hy
      simpa only [σ,if_pos hq,ite_true] using (comparison_le q.val y).mpr hle
    · have hge := (hrep q.val q.property).2
        ((comparison_ge q.val x).mp (le_of_lt (lt_of_not_ge hq))) y hy
      simpa only [σ,if_neg hq,Bool.false_eq_true,ite_false] using
        (comparison_ge q.val y).mpr hge
  have hSB : S ⊆ B := by
    intro y hy
    apply (mem_hyperplaneSignCell P l c τ y).mpr
    refine ⟨hSP hy,?_⟩
    intro q
    by_cases hq : l q x < c q
    · have hle := (hrep q.val q.property).1 ((comparison_le q.val x).mp hq.le) y hy
      simpa only [τ,if_pos hq,ite_true] using (comparison_le q.val y).mpr hle
    · have hge := (hrep q.val q.property).2
        ((comparison_ge q.val x).mp (le_of_not_gt hq)) y hy
      simpa only [τ,if_neg hq,Bool.false_eq_true,ite_false] using
        (comparison_ge q.val y).mpr hge
  have hA : A ∈ finiteHyperplaneArrangement P l c := ⟨⟨x,hSA hx⟩,σ,rfl⟩
  have hB : B ∈ finiteHyperplaneArrangement P l c := ⟨⟨x,hSB hx⟩,τ,rfl⟩
  refine ⟨A ∩ B,⟨⟨x,hSA hx,hSB hx⟩,A,mem_iUnion₂.mpr ⟨P,hP,hA⟩,
    (finiteHyperplaneArrangement_inter_isExposed P l c hA hB).1⟩,
    fun _ hy => ⟨hSA hy,hSB hy⟩,
    inter_subset_left.trans (hyperplaneSignCell_subset P l c σ),?_⟩
  intro q hq
  let i : tests := ⟨q,hq⟩
  constructor
  · intro hqx y hy
    have hi : l i x ≤ c i := (comparison_le q x).mpr hqx
    have hyi := ((mem_hyperplaneSignCell P l c σ y).mp hy.1).2 i
    apply (comparison_le q y).mp
    simpa only [σ,if_pos hi,ite_true] using hyi
  · intro hqx y hy
    have hi : ¬ l i x < c i := not_lt_of_ge ((comparison_ge q x).mpr hqx)
    have hyi := ((mem_hyperplaneSignCell P l c τ y).mp hy.2).2 i
    apply (comparison_ge q y).mp
    simpa only [τ,if_neg hi,Bool.false_eq_true,ite_false] using hyi

theorem resolved_face_containing_uniform_convex
    (C : Set (Set E)) (tests : Finset (Form E × Form E))
    {S P : Set E} (hP : P ∈ C) (hSP : S ⊆ P)
    (hSne : S.Nonempty) (hconv : Convex ℝ S)
    (hsign : ∀ q ∈ tests, UniformComparison S q) :
    ∃ x ∈ S, ∃ G ∈ resolvedFaces C tests, S ⊆ G ∧ G ⊆ P ∧
      ∀ q ∈ tests,
        (q.1.eval x ≤ q.2.eval x → ∀ y ∈ G, q.1.eval y ≤ q.2.eval y) ∧
        (q.2.eval x ≤ q.1.eval x → ∀ y ∈ G, q.2.eval y ≤ q.1.eval y) := by
  obtain ⟨x,hx,hrep⟩ := exists_uniform_comparison_representative hSne hconv tests hsign
  obtain ⟨G,hG,hSG,hGP,hweak⟩ :=
    resolved_face_containing_of_representative C tests hP hSP hx hrep
  exact ⟨x,hx,G,hG,hSG,hGP,hweak⟩

end RitzPk.Completion.HighDim.SourceRelative
