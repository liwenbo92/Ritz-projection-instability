import RitzPk.Seeds.ReceiverSignCertificate
import RitzMain.Geometry.SupportingFaceCover

/-! Filled receiver: literal separating lines for all 45 pairs of cells.
The finite certificate is independent of real arithmetic. The ordered
sign theorem supplies its physical realization. Each line has opposite
closed halfspaces, and on at least one side its zero vertices are
exactly the common labels. Thus it proves *closed hull* intersections,
not only disjoint open interiors. Coverage is a separate construction. -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
namespace RitzPk.PlanarGeometry
open Set
open RitzMain.Geometry.Collar
open scoped Classical

def sortedCode : Fin 56 → ℤ :=
  ![1, -1, 1, 1, -1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, 1, -1, 1, 1, 1, -1, 1, 1, 1, 1, 1, -1, -1, -1, -1, -1, 1, 1, 1, 1, -1, 1, 1, 1, 1, -1, -1, -1, -1, 1, 1, 1, 1, 1, -1, -1, -1, 1, 1, -1, 1]

theorem sortedSigns_cast (i : Fin 56) : sortedSigns i = (sortedCode i : ℝ) := by
  have hp : (1 : ℝ) = ((1 : ℤ) : ℝ) := by norm_num
  have hn : (-1 : ℝ) = ((-1 : ℤ) : ℝ) := by norm_num
  fin_cases i <;> first | exact hp | exact hn

def orientationCode : Fin 8 → Fin 8 → Fin 8 → ℤ :=
  ![![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, -1, 1, 1, -1, 1], ![0, -1, 0, 1, -1, 1, 1, 1], ![0, 1, -1, 0, 1, -1, -1, -1], ![0, -1, 1, -1, 0, 1, -1, 1], ![0, -1, -1, 1, -1, 0, 1, 1], ![0, 1, -1, 1, 1, -1, 0, -1], ![0, -1, -1, 1, -1, -1, 1, 0]], ![![0, 0, -1, 1, -1, -1, 1, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 1, 1, 1, 1, 1], ![-1, 0, -1, 0, -1, -1, -1, -1], ![1, 0, -1, 1, 0, -1, 1, 1], ![1, 0, -1, 1, 1, 0, 1, 1], ![-1, 0, -1, 1, -1, -1, 0, -1], ![1, 0, -1, 1, -1, -1, 1, 0]], ![![0, 1, 0, -1, 1, -1, -1, -1], ![-1, 0, 0, -1, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, 0, 0, 1, 1, 1, 1], ![-1, 1, 0, -1, 0, -1, -1, -1], ![1, 1, 0, -1, 1, 0, -1, 1], ![1, 1, 0, -1, 1, 1, 0, 1], ![1, 1, 0, -1, 1, -1, -1, 0]], ![![0, -1, 1, 0, -1, 1, 1, 1], ![1, 0, 1, 0, 1, 1, 1, 1], ![-1, -1, 0, 0, -1, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, -1, 1, 0, 0, 1, 1, 1], ![-1, -1, 1, 0, -1, 0, -1, -1], ![-1, -1, 1, 0, -1, 1, 0, -1], ![-1, -1, 1, 0, -1, 1, 1, 0]], ![![0, 1, -1, 1, 0, -1, 1, -1], ![-1, 0, 1, -1, 0, 1, -1, -1], ![1, -1, 0, 1, 0, 1, 1, 1], ![-1, 1, -1, 0, 0, -1, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, -1, -1, 1, 0, 0, 1, 1], ![-1, 1, -1, 1, 0, -1, 0, -1], ![1, 1, -1, 1, 0, -1, 1, 0]], ![![0, 1, 1, -1, 1, 0, -1, -1], ![-1, 0, 1, -1, -1, 0, -1, -1], ![-1, -1, 0, 1, -1, 0, 1, -1], ![1, 1, -1, 0, 1, 0, 1, 1], ![-1, 1, 1, -1, 0, 0, -1, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 1, -1, -1, 1, 0, 0, 1], ![1, 1, 1, -1, 1, 0, -1, 0]], ![![0, -1, 1, -1, -1, 1, 0, 1], ![1, 0, 1, -1, 1, 1, 0, 1], ![-1, -1, 0, 1, -1, -1, 0, -1], ![1, 1, -1, 0, 1, -1, 0, 1], ![1, -1, 1, -1, 0, 1, 0, 1], ![-1, -1, 1, 1, -1, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![-1, -1, 1, -1, -1, 1, 0, 0]], ![![0, 1, 1, -1, 1, 1, -1, 0], ![-1, 0, 1, -1, 1, 1, -1, 0], ![-1, -1, 0, 1, -1, 1, 1, 0], ![1, 1, -1, 0, 1, -1, -1, 0], ![-1, -1, 1, -1, 0, 1, -1, 0], ![-1, -1, -1, 1, -1, 0, 1, 0], ![1, 1, -1, 1, 1, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]]

def cycleOf (a b c : Fin 8) (i : Fin 56) : Prop :=
  let (x,y,z) := sortedTriples i
  (a,b,c)=(x,y,z) ∨ (a,b,c)=(y,z,x) ∨ (a,b,c)=(z,x,y)

instance (a b c : Fin 8) (i : Fin 56) : Decidable (cycleOf a b c i) := by
  unfold cycleOf; infer_instance

def codeCase (a b c : Fin 8) : Prop :=
  ((a=b ∨ b=c ∨ a=c) ∧ orientationCode a b c=0) ∨
  ∃ i : Fin 56, (cycleOf a b c i ∧ orientationCode a b c=sortedCode i) ∨
    (cycleOf b a c i ∧ orientationCode a b c= -sortedCode i)

instance (a b c : Fin 8) : Decidable (codeCase a b c) := by
  unfold codeCase; infer_instance

theorem orientationCode_case : ∀ a b c : Fin 8, codeCase a b c := by decide +kernel

theorem sortedCode_unit : ∀ i : Fin 56, sortedCode i=1 ∨ sortedCode i= -1 := by decide +kernel

theorem orient_cyclic (a b c : Point) : orient b c a=orient a b c := by
  rcases a with ⟨a₀,a₁⟩; rcases b with ⟨b₀,b₁⟩; rcases c with ⟨c₀,c₁⟩
  simp [orient,det]; ring

theorem orient_swap (a b c : Point) : orient b a c= -orient a b c := by
  rcases a with ⟨a₀,a₁⟩; rcases b with ⟨b₀,b₁⟩; rcases c with ⟨c₀,c₁⟩
  simp [orient,det]; ring

theorem orient_cycleOf (v : Fin 8→Point) {a b c : Fin 8} {i : Fin 56}
    (h : cycleOf a b c i) :
    orient (v a) (v b) (v c) = orient (v (sortedTriples i).1)
      (v (sortedTriples i).2.1) (v (sortedTriples i).2.2) := by
  rcases hs : sortedTriples i with ⟨x,y,z⟩
  simp [cycleOf,hs] at h ⊢
  rcases h with h|h|h <;> rcases h with ⟨rfl,rfl,rfl⟩
  · rfl
  · exact orient_cyclic _ _ _
  · rw [orient_cyclic,orient_cyclic]

def realizesSign (n : ℤ) (x : ℝ) : Prop :=
  (n=0 ∧ x=0) ∨ (n=1 ∧ 0<x) ∨ (n= -1 ∧ x<0)

theorem realizesSign_neg {n : ℤ} {x : ℝ} (h : realizesSign n x) : realizesSign (-n) (-x) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;> unfold realizesSign <;> norm_num <;> linarith

theorem realizesSign_nonneg {n : ℤ} {x : ℝ} (h : realizesSign n x) (hn : 0≤n) : 0≤x := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;> linarith

theorem realizesSign_nonpos {n : ℤ} {x : ℝ} (h : realizesSign n x) (hn : n≤0) : x≤0 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;> linarith

theorem realizesSign_zero_iff {n : ℤ} {x : ℝ} (h : realizesSign n x) : x=0 ↔ n=0 := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,h⟩|⟨rfl,h⟩ <;> simp_all [ne_of_gt,ne_of_lt]

theorem receiver_realizes_code (u η ζ : ℝ) (hsg : ∀ i,0<sortedSigns i * tripleDet u η ζ i)
    (a b c : Fin 8) : realizesSign (orientationCode a b c)
      (orient (receiverVertices u η ζ a) (receiverVertices u η ζ b) (receiverVertices u η ζ c)) := by
  let v:=receiverVertices u η ζ
  have hsort (i : Fin 56) : realizesSign (sortedCode i) (tripleDet u η ζ i) := by
    have h:=hsg i
    rw [sortedSigns_cast] at h
    rcases sortedCode_unit i with he|he <;> rw [he] at h ⊢ <;>
      unfold realizesSign <;> norm_num at h ⊢ <;> linarith
  rcases orientationCode_case a b c with ⟨hr,h0⟩|⟨i,hi|hi⟩
  · left; refine ⟨h0,?_⟩
    rcases hr with rfl|rfl|rfl <;> simp [orient,det] <;> ring
  · rw [hi.2,orient_cycleOf v hi.1]
    exact hsort i
  · rw [hi.2,orient_swap (v b) (v a) (v c),orient_cycleOf v hi.1]
    exact realizesSign_neg (hsort i)

def filledReceiverFaces : Fin 10 → Fin 3 → Fin 8 :=
  ![![4,1,2],![3,0,7],![3,7,6],![2,3,6],![2,6,5],![4,2,5],![0,4,7],![0,1,4],![4,5,7],![5,6,7]]

def filledLabels (i : Fin 10) : Finset (Fin 8) := Finset.univ.image (filledReceiverFaces i)

def zerosOn (a b : Fin 8) (I : Finset (Fin 8)) : Finset (Fin 8) :=
  I.filter (fun j=>orientationCode a b j=0)

def finiteSeparator (a b : Fin 8) (I J : Finset (Fin 8)) : Prop :=
  (∀ j ∈ I,0≤orientationCode a b j) ∧ (∀ j ∈ J,orientationCode a b j≤0) ∧
    (zerosOn a b I=I∩J ∨ zerosOn a b J=I∩J)

instance (a b : Fin 8) (I J : Finset (Fin 8)) : Decidable (finiteSeparator a b I J) := by
  unfold finiteSeparator; infer_instance

/-- Finite certificate for all unordered pairs; the witness is a literal
line through two of the eight vertices. -/
theorem receiver_finite_separators : ∀ i j : Fin 10, i<j →
    ∃ a b : Fin 8, finiteSeparator a b (filledLabels i) (filledLabels j) := by decide +kernel

def lineFunctional (a b : Point) : Point →L[ℝ] ℝ :=
  (b.1-a.1) • ContinuousLinearMap.snd ℝ ℝ ℝ -
    (b.2-a.2) • ContinuousLinearMap.fst ℝ ℝ ℝ

theorem lineFunctional_diff (a b x : Point) :
    lineFunctional a b x-lineFunctional a b a=orient a b x := by
  rcases a with ⟨a₀,a₁⟩; rcases b with ⟨b₀,b₁⟩; rcases x with ⟨x₀,x₁⟩
  simp [lineFunctional,orient,det]; ring

def labeledHull (v : Fin 8→Point) (I : Finset (Fin 8)) : Set Point := convexHull ℝ (v '' (I : Set (Fin 8)))

/-- A physical separating line proves precisely the common labeled hull.
One strict-side condition is enough, including disjoint hulls. The
physical proof does not require the vertex map to be injective. -/
theorem labeledHull_inter_of_separator (v : Fin 8→Point) (I J : Finset (Fin 8))
    (l : Point →L[ℝ] ℝ) (c : ℝ)
    (hi : ∀ j ∈ I,c≤l (v j)) (hj : ∀ j ∈ J,l (v j)≤c)
    (hz : (∀ j ∈ I,l (v j)=c→j∈I∩J) ∨ (∀ j ∈ J,l (v j)=c→j∈I∩J)) :
    labeledHull v I ∩ labeledHull v J = labeledHull v (I∩J) := by
  have hI : labeledHull v I ⊆ {x | c≤l x} := by
    apply convexHull_min
    · rintro x ⟨j,hj,rfl⟩; exact hi j hj
    · exact (convex_Ici c).affine_preimage l.toLinearMap.toAffineMap
  have hJ : labeledHull v J ⊆ {x | l x≤c} := by
    apply convexHull_min
    · rintro x ⟨j,hj',rfl⟩; exact hj j hj'
    · exact (convex_Iic c).affine_preimage l.toLinearMap.toAffineMap
  apply Subset.antisymm
  · rintro x ⟨hx,hy⟩
    have he : l x=c := le_antisymm (hJ hy) (hI hx)
    rcases hz with hz|hz
    · have hcut:=convexHull_inter_supporting_level (v '' (I : Set (Fin 8))) (-l) (-c)
          (by rintro _ ⟨j,hj,rfl⟩; simpa using hi j hj)
      have hmem : x∈convexHull ℝ (v '' (I : Set (Fin 8)) ∩ {x | (-l) x= -c}) := by
        rw [← hcut]; exact ⟨hx,by simp [he]⟩
      exact convexHull_mono (by rintro _ ⟨⟨j,hj,rfl⟩,hle⟩; exact ⟨j,hz j hj (by simpa using hle),rfl⟩) hmem
    · have hcut:=convexHull_inter_supporting_level (v '' (J : Set (Fin 8))) l c
          (by rintro _ ⟨j,hj',rfl⟩; exact hj j hj')
      have hmem : x∈convexHull ℝ (v '' (J : Set (Fin 8)) ∩ {x | l x=c}) := by
        rw [← hcut]; exact ⟨hy,he⟩
      exact convexHull_mono (by rintro _ ⟨⟨j,hj,rfl⟩,hle⟩; exact ⟨j,hz j hj hle,rfl⟩) hmem
  · intro x hx
    exact ⟨convexHull_mono (Set.image_mono (by intro j hj; exact (Finset.mem_inter.mp hj).1)) hx,
      convexHull_mono (Set.image_mono (by intro j hj; exact (Finset.mem_inter.mp hj).2)) hx⟩

/-- All ten literal receiver/cap hulls meet face-to-face. This theorem
uses only the exact ordered sign certificate, not a numerical sample or
an orientation-only embedding claim. -/
theorem receiver_hulls_inter (u η ζ : ℝ) (hsg : ∀ i,0<sortedSigns i * tripleDet u η ζ i)
    (i j : Fin 10) (hij : i<j) :
    labeledHull (receiverVertices u η ζ) (filledLabels i) ∩
      labeledHull (receiverVertices u η ζ) (filledLabels j) =
    labeledHull (receiverVertices u η ζ) (filledLabels i∩filledLabels j) := by
  let v:=receiverVertices u η ζ
  obtain ⟨a,b,ha,hb,hz⟩:=receiver_finite_separators i j hij
  let l:=lineFunctional (v a) (v b)
  have hsign (q : Fin 8) := receiver_realizes_code u η ζ hsg a b q
  have he (q : Fin 8) : l (v q)-l (v a)=orient (v a) (v b) (v q) := lineFunctional_diff _ _ _
  apply labeledHull_inter_of_separator v _ _ l (l (v a))
  · intro q hq; have h:=realizesSign_nonneg (hsign q) (ha q hq); linarith [he q]
  · intro q hq; have h:=realizesSign_nonpos (hsign q) (hb q hq); linarith [he q]
  rcases hz with hz|hz
  · left; intro q hq hzero; rw [← hz]
    refine Finset.mem_filter.mpr ⟨hq,(realizesSign_zero_iff (hsign q)).mp ?_⟩
    linarith [he q]
  · right; intro q hq hzero; rw [← hz]
    refine Finset.mem_filter.mpr ⟨hq,(realizesSign_zero_iff (hsign q)).mp ?_⟩
    linarith [he q]

end RitzPk.PlanarGeometry
