import RitzPk.Geometry.PlanarTriangleOperations

/-! Exact filled receiver coverage by four stellar insertions and two
interior diagonal flips. This is a separate replacement proof for the
source winding/coverage argument, using the very same literal ten faces.
The strict sign certificate is selected before freezing the gap. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PlanarGeometry
open Set
open scoped Classical

theorem realizesSign_pos {n : ℤ} {x : ℝ} (h : realizesSign n x) (hn : n=1) : 0<x := by
  rcases h with ⟨h₀,hx⟩|⟨h₀,hx⟩|⟨h₀,hx⟩ <;> simp_all

theorem realizesSign_negval {n : ℤ} {x : ℝ} (h : realizesSign n x) (hn : n= -1) : x<0 := by
  rcases h with ⟨h₀,hx⟩|⟨h₀,hx⟩|⟨h₀,hx⟩ <;> simp_all

def receiverTri (u η ζ : ℝ) (a b c : Fin 8) : Set Point :=
  triangle (receiverVertices u η ζ a) (receiverVertices u η ζ b) (receiverVertices u η ζ c)

theorem receiverTri_perm (u η ζ : ℝ) {a b c a' b' c' : Fin 8}
    (h : ({a,b,c}:Finset (Fin 8))={a',b',c'}) :
    receiverTri u η ζ a b c=receiverTri u η ζ a' b' c' := by
  have he := congrArg (fun I : Finset (Fin 8)=> receiverVertices u η ζ '' (I : Set (Fin 8))) h
  simpa [receiverTri,triangle,Set.image_insert_eq,Set.image_singleton] using congrArg (convexHull ℝ) he

/-- The closed polygon is the two original diagonal-AC triangles,
not the convex hull of all four vertices. In particular this proof does
not assume convexity of the receiver outer polygon. -/
def receiverOuterBody (u η ζ : ℝ) : Set Point :=
  receiverTri u η ζ 0 1 2 ∪ receiverTri u η ζ 0 2 3

theorem receiver_filled_cover_explicit (u η ζ : ℝ)
    (hsg : ∀ i,0<sortedSigns i * tripleDet u η ζ i) :
    receiverOuterBody u η ζ =
      receiverTri u η ζ 4 1 2 ∪ receiverTri u η ζ 3 0 7 ∪
      receiverTri u η ζ 3 7 6 ∪ receiverTri u η ζ 2 3 6 ∪
      receiverTri u η ζ 2 6 5 ∪ receiverTri u η ζ 4 2 5 ∪
      receiverTri u η ζ 0 4 7 ∪ receiverTri u η ζ 0 1 4 ∪
      receiverTri u η ζ 4 5 7 ∪ receiverTri u η ζ 5 6 7 := by
  let v:=receiverVertices u η ζ
  let T:=receiverTri u η ζ
  have pos (a b c : Fin 8) (h : orientationCode a b c=1) : 0<orient (v a) (v b) (v c) :=
    realizesSign_pos (receiver_realizes_code u η ζ hsg a b c) h
  have neg (a b c : Fin 8) (h : orientationCode a b c= -1) : orient (v a) (v b) (v c)<0 :=
    realizesSign_negval (receiver_realizes_code u η ζ hsg a b c) h
  have perm {a b c a' b' c' : Fin 8} (h : ({a,b,c}:Finset (Fin 8))={a',b',c'}) : T a b c=T a' b' c' :=
    receiverTri_perm u η ζ h
  have s₁ : T 0 2 3=T 0 2 7∪T 2 3 7∪T 3 0 7 :=
    triangle_stellar_cover _ _ _ _ (pos 0 2 3 (by decide)) (pos 0 2 7 (by decide))
      (pos 2 3 7 (by decide)) (pos 3 0 7 (by decide))
  have s₂ : T 0 1 2=T 0 1 4∪T 1 2 4∪T 2 0 4 :=
    triangle_stellar_cover _ _ _ _ (pos 0 1 2 (by decide)) (pos 0 1 4 (by decide))
      (pos 1 2 4 (by decide)) (pos 2 0 4 (by decide))
  have f₁ : T 0 2 7∪T 2 0 4=T 0 4 7∪T 2 7 4 := by
    have h:=triangle_flip_cover (v 0) (v 2) (v 7) (v 4)
      (pos 0 2 7 (by decide)) (neg 0 2 4 (by decide))
      (neg 7 4 0 (by decide)) (pos 7 4 2 (by decide))
    change T 0 2 7∪T 0 2 4=T 7 4 0∪T 7 4 2 at h
    rw [perm (a:=0) (b:=2) (c:=4) (a':=2) (b':=0) (c':=4) (by decide),
      perm (a:=7) (b:=4) (c:=0) (a':=0) (b':=4) (c':=7) (by decide),
      perm (a:=7) (b:=4) (c:=2) (a':=2) (b':=7) (c':=4) (by decide)] at h
    exact h
  have s₃ : T 2 3 7=T 2 3 6∪T 3 7 6∪T 2 6 7 := by
    have h:=triangle_stellar_cover (v 2) (v 3) (v 7) (v 6)
      (pos 2 3 7 (by decide)) (pos 2 3 6 (by decide))
      (pos 3 7 6 (by decide)) (pos 7 2 6 (by decide))
    change T 2 3 7=T 2 3 6∪T 3 7 6∪T 7 2 6 at h
    rwa [perm (a:=7) (b:=2) (c:=6) (a':=2) (b':=6) (c':=7) (by decide)] at h
  have s₄ : T 2 6 7=T 2 6 5∪T 5 6 7∪T 2 5 7 := by
    have h:=triangle_stellar_cover (v 2) (v 6) (v 7) (v 5)
      (pos 2 6 7 (by decide)) (pos 2 6 5 (by decide))
      (pos 6 7 5 (by decide)) (pos 7 2 5 (by decide))
    change T 2 6 7=T 2 6 5∪T 6 7 5∪T 7 2 5 at h
    rwa [perm (a:=6) (b:=7) (c:=5) (a':=5) (b':=6) (c':=7) (by decide),
      perm (a:=7) (b:=2) (c:=5) (a':=2) (b':=5) (c':=7) (by decide)] at h
  have f₂ : T 2 7 4∪T 2 5 7=T 4 2 5∪T 4 5 7 := by
    have h:=triangle_flip_cover (v 2) (v 7) (v 4) (v 5)
      (pos 2 7 4 (by decide)) (neg 2 7 5 (by decide))
      (neg 4 5 2 (by decide)) (pos 4 5 7 (by decide))
    change T 2 7 4∪T 2 7 5=T 4 5 2∪T 4 5 7 at h
    rwa [perm (a:=2) (b:=7) (c:=5) (a':=2) (b':=5) (c':=7) (by decide),
      perm (a:=4) (b:=5) (c:=2) (a':=4) (b':=2) (c':=5) (by decide)] at h
  have hp : T 1 2 4=T 4 1 2 := perm (by decide)
  change T 0 1 2∪T 0 2 3 = _
  rw [s₁,s₂,hp]
  calc
    (T 0 1 4∪T 4 1 2∪T 2 0 4)∪(T 0 2 7∪T 2 3 7∪T 3 0 7) =
        (T 0 2 7∪T 2 0 4)∪(T 0 1 4∪T 4 1 2∪T 2 3 7∪T 3 0 7) := by ac_rfl
    _ = (T 2 7 4∪T 2 5 7)∪(T 0 4 7∪T 0 1 4∪T 4 1 2∪T 3 0 7∪
          T 2 3 6∪T 3 7 6∪T 2 6 5∪T 5 6 7) := by rw [f₁,s₃,s₄]; ac_rfl
    _ = _ := by rw [f₂]; ac_rfl

theorem filledReceiverHull_eq_tri (u η ζ : ℝ) (i : Fin 10) :
    labeledHull (receiverVertices u η ζ) (filledLabels i)=
      receiverTri u η ζ (filledReceiverFaces i 0) (filledReceiverFaces i 1) (filledReceiverFaces i 2) := by
  unfold labeledHull receiverTri triangle
  congr 1
  ext x
  simp [filledLabels,Fin.exists_fin_succ]
  tauto

theorem receiver_filled_cover (u η ζ : ℝ) (hsg : ∀ i,0<sortedSigns i * tripleDet u η ζ i) :
    (⋃ i : Fin 10, labeledHull (receiverVertices u η ζ) (filledLabels i))=receiverOuterBody u η ζ := by
  rw [receiver_filled_cover_explicit u η ζ hsg]
  ext x
  simp [filledReceiverHull_eq_tri, Fin.exists_fin_succ, or_assoc] <;> rfl

/-- Ordered physical receiver coverage and all pairwise exact hull
intersections, before conversion to the E 2 simplicial complex. -/
theorem receiver_filled_geometry (u : ℝ) (hu : 0<u) (hu' : u<1/8) :
    ∃ a>0, ∀ η, 0<η → η<a → ∃ b>0, ∀ ζ, 0<ζ → ζ<b →
      (⋃ i : Fin 10, labeledHull (receiverVertices u η ζ) (filledLabels i))=receiverOuterBody u η ζ ∧
      (∀ i j : Fin 10, i<j → labeledHull (receiverVertices u η ζ) (filledLabels i) ∩
        labeledHull (receiverVertices u η ζ) (filledLabels j)=
        labeledHull (receiverVertices u η ζ) (filledLabels i∩filledLabels j)) := by
  obtain ⟨a,ha,hA⟩:=receiver_ordered_sign_parameters u hu hu'
  refine ⟨a,ha,?_⟩
  intro η he hea
  obtain ⟨b,hb,hB⟩:=hA η he hea
  refine ⟨b,hb,?_⟩
  intro ζ hz hzb
  have h:=(hB ζ hz hzb).2
  exact ⟨receiver_filled_cover u η ζ h,receiver_hulls_inter u η ζ h⟩

end RitzPk.PlanarGeometry
