import RitzMain.Geometry.FiniteHyperplaneArrangement

noncomputable section
set_option autoImplicit false
namespace RitzPk.AffineExpressions
open Set RitzMain.Geometry.Collar
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  lin : E →L[ℝ] ℝ
  c : ℝ

def Form.eval (a : Form E) (x : E) : ℝ := a.lin x+a.c
def Form.plus (a b : Form E) : Form E := ⟨a.lin+b.lin,a.c+b.c⟩
def Form.scale (r : ℝ) (a : Form E) : Form E := ⟨r • a.lin,r*a.c⟩

theorem Form.plus_eval (a b : Form E) (x : E) : (a.plus b).eval x=a.eval x+b.eval x := by
  simp [Form.plus,Form.eval]; ring

theorem Form.scale_eval (r : ℝ) (a : Form E) (x : E) : (a.scale r).eval x=r*a.eval x := by
  simp [Form.scale,Form.eval,smul_eq_mul]; ring

inductive Expr (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  | leaf : Form E → Expr E
  | add : Expr E → Expr E → Expr E
  | scale : ℝ → Expr E → Expr E
  | minimum : Expr E → Expr E → Expr E
  | maximum : Expr E → Expr E → Expr E

def Expr.eval : Expr E → E → ℝ
  | .leaf a => a.eval
  | .add a b => fun x=>a.eval x+b.eval x
  | .scale r a => fun x=>r*a.eval x
  | .minimum a b => fun x=>min (a.eval x) (b.eval x)
  | .maximum a b => fun x=>max (a.eval x) (b.eval x)

def Expr.pieces : Expr E → Finset (Form E)
  | .leaf a => {a}
  | .add a b => (a.pieces.product b.pieces).image (fun q=>q.1.plus q.2)
  | .scale r a => a.pieces.image (Form.scale r)
  | .minimum a b => a.pieces∪b.pieces
  | .maximum a b => a.pieces∪b.pieces

def Expr.tests : Expr E → Finset (Form E × Form E)
  | .leaf _ => ∅
  | .add a b => a.tests∪b.tests
  | .scale _ a => a.tests
  | .minimum a b => a.tests∪b.tests∪a.pieces.product b.pieces
  | .maximum a b => a.tests∪b.tests∪a.pieces.product b.pieces

def UniformComparison (S : Set E) (q : Form E × Form E) : Prop :=
  (∀ x∈S,q.1.eval x≤q.2.eval x) ∨ (∀ x∈S,q.2.eval x≤q.1.eval x)

/-- The affine piece is a single form on the entire closed sign cell,
not a pointwise choice of linearization. -/
theorem exists_piece_on (e : Expr E) (S : Set E)
    (h : ∀ q∈e.tests,UniformComparison S q) :
    ∃ a∈e.pieces, ∀ x∈S,e.eval x=a.eval x := by
  induction e with
  | leaf a => exact ⟨a,Finset.mem_singleton_self _,fun _ _=>rfl⟩
  | add e f ihe ihf =>
    obtain ⟨a,ha,hA⟩:=ihe (fun q hq=>h q (Finset.mem_union.mpr (Or.inl hq)))
    obtain ⟨b,hb,hB⟩:=ihf (fun q hq=>h q (Finset.mem_union.mpr (Or.inr hq)))
    refine ⟨a.plus b,Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,rfl⟩,?_⟩
    intro x hx
    simp only [Expr.eval,Form.plus_eval,hA x hx,hB x hx]
  | scale r e ih =>
    obtain ⟨a,ha,hA⟩:=ih h
    refine ⟨a.scale r,Finset.mem_image.mpr ⟨a,ha,rfl⟩,?_⟩
    intro x hx
    simp only [Expr.eval,Form.scale_eval,hA x hx]
  | minimum e f ihe ihf =>
    obtain ⟨a,ha,hA⟩:=ihe (fun q hq=>h q (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hq)))))
    obtain ⟨b,hb,hB⟩:=ihf (fun q hq=>h q (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hq)))))
    rcases h (a,b) (Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr ⟨ha,hb⟩))) with hab|hba
    · refine ⟨a,Finset.mem_union.mpr (Or.inl ha),?_⟩
      intro x hx; simp only [Expr.eval,hA x hx,hB x hx,min_eq_left (hab x hx)]
    · refine ⟨b,Finset.mem_union.mpr (Or.inr hb),?_⟩
      intro x hx; simp only [Expr.eval,hA x hx,hB x hx,min_eq_right (hba x hx)]
  | maximum e f ihe ihf =>
    obtain ⟨a,ha,hA⟩:=ihe (fun q hq=>h q (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl hq)))))
    obtain ⟨b,hb,hB⟩:=ihf (fun q hq=>h q (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hq)))))
    rcases h (a,b) (Finset.mem_union.mpr (Or.inr (Finset.mem_product.mpr ⟨ha,hb⟩))) with hab|hba
    · refine ⟨b,Finset.mem_union.mpr (Or.inr hb),?_⟩
      intro x hx; simp only [Expr.eval,hA x hx,hB x hx,max_eq_right (hab x hx)]
    · refine ⟨a,Finset.mem_union.mpr (Or.inl ha),?_⟩
      intro x hx; simp only [Expr.eval,hA x hx,hB x hx,max_eq_left (hba x hx)]

def comparisonLin (q : Form E × Form E) : E →L[ℝ] ℝ := q.1.lin-q.2.lin
def comparisonLevel (q : Form E × Form E) : ℝ := q.2.c-q.1.c

theorem comparison_le (q : Form E × Form E) (x : E) :
    comparisonLin q x≤comparisonLevel q ↔ q.1.eval x≤q.2.eval x := by
  simp only [comparisonLin,comparisonLevel,Form.eval,ContinuousLinearMap.sub_apply]
  constructor <;> intro h <;> linarith

theorem comparison_ge (q : Form E × Form E) (x : E) :
    comparisonLevel q≤comparisonLin q x ↔ q.2.eval x≤q.1.eval x := by
  simp only [comparisonLin,comparisonLevel,Form.eval,ContinuousLinearMap.sub_apply]
  constructor <;> intro h <;> linarith

/-- One arrangement for a finite family of expressions, plus any other
finite list of affine comparisons that the application must resolve. -/
theorem simultaneous_partition {ι : Type*} [Fintype ι] (e : ι→Expr E)
    (extra : Finset (Form E × Form E)) {P : Set E}
    (hP : ∃ V : Finset E,convexHull ℝ (V : Set E)=P) :
    ∃ C : Set (Set E), C.Finite ∧ ⋃₀ C=P ∧
      (∀ F∈C,F.Nonempty ∧ Convex ℝ F ∧ IsCompact F ∧
        ∃ V : Finset E,convexHull ℝ (V:Set E)=F) ∧
      (∀ F∈C,∀ G∈C,IsExposed ℝ F (F∩G) ∧ IsExposed ℝ G (F∩G)) ∧
      (∀ F∈C,∀ i,∃ a∈(e i).pieces,∀ x∈F,(e i).eval x=a.eval x) ∧
      (∀ F∈C,∀ q∈extra,UniformComparison F q) := by
  let T:=extra∪Finset.univ.biUnion (fun i=>(e i).tests)
  let l : T → E →L[ℝ] ℝ := fun q=>comparisonLin q.val
  let c : T → ℝ := fun q=>comparisonLevel q.val
  let C:=finiteHyperplaneArrangement P l c
  have hsign (F : Set E) (hF:F∈C) (q : Form E × Form E) (hq:q∈T) : UniformComparison F q := by
    obtain ⟨_,σ,rfl⟩:=(mem_finiteHyperplaneArrangement P l c F).mp hF
    let j : T:=⟨q,hq⟩
    cases he : σ j with
    | true =>
      left; intro x hx
      have hx':= ((mem_hyperplaneSignCell P l c σ x).mp hx).2 j
      simp only [he,ite_true] at hx'
      exact (comparison_le q x).mp hx'
    | false =>
      right; intro x hx
      have hx':= ((mem_hyperplaneSignCell P l c σ x).mp hx).2 j
      simp only [he,ite_false] at hx'
      exact (comparison_ge q x).mp hx'
  refine ⟨C,finite_finiteHyperplaneArrangement P l c,sUnion_finiteHyperplaneArrangement P l c,?_,?_,?_,?_⟩
  · intro F hF
    obtain ⟨hc,hk⟩:=finiteHyperplaneArrangement_convex_compact hP l c hF
    exact ⟨hF.1,hc,hk,finiteHyperplaneArrangement_finite_vertex_hull hP l c hF⟩
  · exact fun F hF G hG=>finiteHyperplaneArrangement_inter_isExposed P l c hF hG
  · intro F hF i
    exact exists_piece_on (e i) F (fun q hq=>hsign F hF q
      (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩))))
  · intro F hF q hq
    exact hsign F hF q (Finset.mem_union.mpr (Or.inl hq))

end RitzPk.AffineExpressions
