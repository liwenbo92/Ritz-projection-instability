import RitzPk.Polynomial.BarycentricNodes
import RitzPk.Interface.MatchedLocalPk

/-! A single global vertex-indexed cardinal formula. It supplies the
simultaneous trace extension on an actual conforming affine complex.
The same formula on both sides of a common face is crucial: independently
chosen cell interpolants are not assumed to glue. No degree-uniform
Lebesgue constant is claimed. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev RitzMain.Geometry.AffineInterpolation Set
open scoped BigOperators Classical

section Embedding
variable {I V : Type*} [Fintype I] [Fintype V]

theorem sum_embedded_zero {A : Type*} [AddCommMonoid A] (e : I ↪ V) (f : V → A)
    (hf : ∀ v, v ∉ range e → f v = 0) : ∑ v, f v = ∑ i, f (e i) := by
  classical
  have h : (∑ v ∈ (Finset.univ : Finset I).map e, f v) = ∑ i, f (e i) := by simp
  rw [← h]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro v hv hv'
  apply hf v
  simpa using hv'

def extendMassFun {k : ℕ} (e : I ↪ V) (a : MassIndex I k) (v : V) : Fin (k+1) :=
  if h : ∃ i, e i = v then a.val h.choose else 0

@[simp] theorem extendMassFun_on {k : ℕ} (e : I ↪ V) (a : MassIndex I k) (i : I) :
    extendMassFun e a (e i) = a.val i := by
  classical
  unfold extendMassFun
  rw [dif_pos ⟨i,rfl⟩]
  apply congrArg a.val
  exact e.injective (Classical.choose_spec (show ∃ j, e j = e i from ⟨i,rfl⟩))

theorem extendMassFun_off {k : ℕ} (e : I ↪ V) (a : MassIndex I k) (v : V) (hv : v ∉ range e) :
    extendMassFun e a v = 0 := by
  classical
  exact dif_neg hv

def extendMass {k : ℕ} (e : I ↪ V) (a : MassIndex I k) : MassIndex V k :=
  ⟨extendMassFun e a,by
    rw [sum_embedded_zero e _ (fun v hv => by rw [extendMassFun_off e a v hv]; rfl)]
    simpa only [extendMassFun_on] using a.property⟩

@[simp] theorem extendMass_on {k : ℕ} (e : I ↪ V) (a : MassIndex I k) (i : I) :
    mass (extendMass e a) (e i) = mass a i := by simp [extendMass,mass]

theorem extendMass_off {k : ℕ} (e : I ↪ V) (a : MassIndex I k) (v : V) (hv : v ∉ range e) :
    mass (extendMass e a) v = 0 := by simp [extendMass,mass,extendMassFun_off e a v hv]
end Embedding

variable {d k : ℕ}
variable (R : _root_.Geometry.SimplicialComplex ℝ (E d))
variable (V : Finset (E d))
variable (hV : ∀ s : simplicialTopCells R, (s.val : Set (E d)) ⊆ V)

/-- Finite global vertex set, obtained from the actual finite full cells. -/
def topVertexFinset [Fintype (simplicialTopCells R)] : Finset (E d) := by
  classical
  exact Finset.univ.biUnion (fun s : simplicialTopCells R => s.val)

theorem subset_topVertexFinset [Fintype (simplicialTopCells R)] (s : simplicialTopCells R) :
    (s.val : Set (E d)) ⊆ topVertexFinset R := by
  classical
  intro x hx; exact Finset.mem_biUnion.mpr ⟨s,Finset.mem_univ _,hx⟩

abbrev cellBasis (s : simplicialTopCells R) := physicalTopCellBasis R s

def cellVertexEmbedding (s : simplicialTopCells R) : Fin (d+1) ↪ ↥V where
  toFun i := ⟨cellBasis R s i,hV s (by rw [← range_physicalTopCellBasis R s]; exact mem_range_self i)⟩
  inj' := by intro i j h; exact (cellBasis R s).ind.injective (congrArg (fun v : ↥V => v.val) h)

def globalLatticeNode (a : MassIndex ↥V k) : E d :=
  ∑ v, ((mass a v:ℝ)/(k:ℝ)) • (v.val : E d)

theorem globalLatticeNode_extend (s : simplicialTopCells R) (a : BaryIndex d k) :
    globalLatticeNode V (extendMass (cellVertexEmbedding R V hV s) a) = latticeNode (cellBasis R s) a := by
  let e := cellVertexEmbedding R V hV s
  unfold globalLatticeNode latticeNode
  rw [sum_embedded_zero e _ (fun v hv => by rw [extendMass_off e a v hv]; simp)]
  simp only [e, extendMass_on]
  rfl

/-- P1 hat on a particular cell. These are actual affine maps with global
physical vertex labels, including the zero hats for absent vertices. -/
def cellHat (s : simplicialTopCells R) (v : ↥V) : E d →ᵃ[ℝ] ℝ :=
  nodal (cellBasis R s) (fun i => if cellBasis R s i = v.val then 1 else 0)

theorem cellHat_on_vertex (s : simplicialTopCells R) (v : ↥V) (i : Fin (d+1)) :
    cellHat R V s v (cellBasis R s i) = if cellBasis R s i = v.val then 1 else 0 := by
  exact nodal_vertex (cellBasis R s) (fun j => if cellBasis R s j = v.val then (1:ℝ) else 0) i

theorem cellHat_eq_coord (s : simplicialTopCells R) (i : Fin (d+1)) :
    cellHat R V s (cellVertexEmbedding R V hV s i) = (cellBasis R s).coord i := by
  classical
  apply AffineMap.ext_on (cellBasis R s).tot
  rintro x ⟨j,rfl⟩
  rw [cellHat_on_vertex,AffineBasis.coord_apply]
  simp only [cellVertexEmbedding,Function.Embedding.coeFn_mk, (cellBasis R s).ind.injective.eq_iff]
  simp [eq_comm]

theorem cellHat_zero_off (s : simplicialTopCells R) (v : ↥V) (hv : v ∉ range (cellVertexEmbedding R V hV s)) :
    cellHat R V s v = 0 := by
  classical
  apply AffineMap.ext_on (cellBasis R s).tot
  rintro x ⟨i,rfl⟩
  rw [cellHat_on_vertex]
  have h : cellBasis R s i ≠ v.val := by
    intro he; apply hv; exact ⟨i,Subtype.ext he⟩
  simp [h]

theorem cellHat_shared (s t : simplicialTopCells R) (v : ↥V) :
    EqOn (cellHat R V s v) (cellHat R V t v)
      (simplicialTopCellHull R s ∩ simplicialTopCellHull R t) := by
  classical
  have h := nodal_eq_on_shared_vertices_hull (cellBasis R s) (cellBasis R t)
    (fun x => if x = v.val then (1:ℝ) else 0)
  rw [range_physicalTopCellBasis,range_physicalTopCellBasis,← R.convexHull_inter_convexHull s.property.1 t.property.1] at h
  exact h

/-- On the convex hull of a subset of the cell vertices, every hat whose
physical vertex is absent from that subset vanishes. No convexity of the
whole parent or patch is needed. -/
theorem cellHat_zero_on_face (s : simplicialTopCells R) (A : Set (E d)) (hA : A ⊆ s.val)
    (v : ↥V) (hv : v.val ∉ A) : EqOn (cellHat R V s v) 0 (convexHull ℝ A) := by
  classical
  change EqOn (cellHat R V s v) ⇑(0 : E d →ᵃ[ℝ] ℝ) (convexHull ℝ A)
  apply (AffineMap.eqOn_affineSpan ?_).mono (convexHull_subset_affineSpan _)
  intro y hy
  have hy' := hA hy
  rw [← range_physicalTopCellBasis R s] at hy'
  obtain ⟨i,rfl⟩ := hy'
  rw [cellHat_on_vertex]
  simp [show cellBasis R s i ≠ v.val from fun he => hv (he ▸ hy)]

/-- One global sum, restricted to the actual affine hat maps of a cell.
Even when V contains many unused vertices, the total mass is k. -/
def globalCellInterpolant (s : simplicialTopCells R) (u : E d → ℝ) : totalDegreeSpace d k :=
  ⟨fun x => ∑ a : MassIndex ↥V k, u (globalLatticeNode V a) *
    ∏ v, cardinalFactor (mass a v) ((k:ℝ)*cellHat R V s v x),by
    have h (a : MassIndex ↥V k) : (fun x => ∏ v, cardinalFactor (mass a v) ((k:ℝ)*cellHat R V s v x)) ∈ totalDegreeSpace d k := by
      exact mass_cardinal_mem a (fun v => (k:ℝ) • cellHat R V s v)
    have he : (fun x => ∑ a : MassIndex ↥V k, u (globalLatticeNode V a) *
        ∏ v, cardinalFactor (mass a v) ((k:ℝ)*cellHat R V s v x)) =
        ∑ a : MassIndex ↥V k, u (globalLatticeNode V a) •
          (fun x => ∏ v, cardinalFactor (mass a v) ((k:ℝ)*cellHat R V s v x)) := by
      funext x; simp [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [he]; exact Submodule.sum_mem _ (fun a _ => (totalDegreeSpace d k).smul_mem _ (h a))⟩

include hV in
theorem globalCellInterpolant_node (hk : 0 < k) (s : simplicialTopCells R) (u : E d → ℝ)
    (c : BaryIndex d k) : (globalCellInterpolant (k := k) R V s u : E d → ℝ) (latticeNode (cellBasis R s) c) =
      u (latticeNode (cellBasis R s) c) := by
  classical
  let e := cellVertexEmbedding R V hV s
  have hval (v : ↥V) : (k:ℝ)*cellHat R V s v (latticeNode (cellBasis R s) c) = (mass (extendMass e c) v:ℝ) := by
    by_cases hv : v ∈ range e
    · obtain ⟨i,rfl⟩ := hv
      rw [cellHat_eq_coord R V hV s i,latticeNode_coord _ hk,extendMass_on]
      field_simp [show (k:ℝ) ≠ 0 by exact_mod_cast hk.ne']
    · rw [cellHat_zero_off R V hV s v hv,extendMass_off e c v hv]; simp
  change (∑ a : MassIndex ↥V k, u (globalLatticeNode V a) * ∏ v, cardinalFactor (mass a v)
    ((k:ℝ)*cellHat R V s v (latticeNode (cellBasis R s) c))) = _
  simp_rw [hval,mass_cardinal]
  rw [Finset.sum_eq_single (extendMass e c)]
  · simp only [ite_true,mul_one]; exact congrArg u (globalLatticeNode_extend R V hV s c)
  · intro a ha hne; simp [hne]
  · simp

include hV in
theorem globalCellInterpolant_reproduce (hk : 0 < k) (s : simplicialTopCells R) (p : totalDegreeSpace d k) :
    globalCellInterpolant R V s p.val = p := by
  apply latticeEval_injective (cellBasis R s) hk
  funext a; exact globalCellInterpolant_node R V hV hk s p.val a

/-- Actual matched field for arbitrary prescribed global nodal values. -/
def globalPkInterpolant (u : E d → ℝ) : matchedLocalPk (fun _ : simplicialTopCells R => k) (simplicialTopCellHull R) :=
  ⟨fun s => globalCellInterpolant R V s u,by
    intro s t x hs ht
    change (∑ a : MassIndex ↥V k, u (globalLatticeNode V a) * ∏ v, cardinalFactor (mass a v) ((k:ℝ)*cellHat R V s v x)) =
      ∑ a : MassIndex ↥V k, u (globalLatticeNode V a) * ∏ v, cardinalFactor (mass a v) ((k:ℝ)*cellHat R V t v x)
    have he (v : ↥V) : cellHat R V s v x = cellHat R V t v x := cellHat_shared R V s t v ⟨hs,ht⟩
    simp_rw [he]⟩

/-- A surviving term at a point of a face has all its positive masses on
that face, so its associated physical lattice node lies on the face. -/
theorem globalLatticeNode_in_face (hk : 0 < k) (s : simplicialTopCells R) (A : Set (E d))
    (hA : A ⊆ s.val) {x : E d} (hx : x ∈ convexHull ℝ A) (a : MassIndex ↥V k)
    (ha : (∏ v, cardinalFactor (mass a v) ((k:ℝ)*cellHat R V s v x)) ≠ 0) :
    globalLatticeNode V a ∈ convexHull ℝ A := by
  classical
  have hz (v : ↥V) (hv : v.val ∉ A) : mass a v = 0 := by
    by_contra hne
    apply ha
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    rw [cellHat_zero_on_face R V s A hA v hv hx,Pi.zero_apply,mul_zero]
    simpa using (cardinalFactor_at_lt (m := 0) (show 0 < mass a v by omega))
  let point : ↥V → E d := fun v => if v.val ∈ A then v.val else x
  have he : globalLatticeNode V a = ∑ v, ((mass a v:ℝ)/(k:ℝ)) • point v := by
    unfold globalLatticeNode; apply Finset.sum_congr rfl
    intro v hv; by_cases h : v.val ∈ A
    · simp [point,h]
    · simp [point,h,hz v h]
  rw [he]
  apply (convex_convexHull ℝ A).sum_mem (fun _ _ => by positivity) (mass_real_sum a hk)
  intro v hv; by_cases h : v.val ∈ A
  · simpa [point,h] using subset_convexHull ℝ A h
  · simpa [point,h] using hx

include hV in
/-- Trace reproduction from actual full polynomial data on a face. We
need no polynomial basis on lower-dimensional faces and no compatibility
premise about chosen higher-order node numbering. -/
theorem globalCellInterpolant_face (hk : 0 < k) (s : simplicialTopCells R) (A : Set (E d))
    (hA : A ⊆ s.val) (u : E d → ℝ) (p : totalDegreeSpace d k)
    (hu : EqOn u p.val (convexHull ℝ A)) :
    EqOn (globalCellInterpolant (k := k) R V s u).val p.val (convexHull ℝ A) := by
  intro x hx
  rw [← globalCellInterpolant_reproduce R V hV hk s p]
  change (∑ a : MassIndex ↥V k, u (globalLatticeNode V a) * ∏ v, cardinalFactor (mass a v) ((k:ℝ)*cellHat R V s v x)) =
    ∑ a : MassIndex ↥V k, p.val (globalLatticeNode V a) * ∏ v, cardinalFactor (mass a v) ((k:ℝ)*cellHat R V s v x)
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hz : (∏ v, cardinalFactor (mass a v) ((k:ℝ)*cellHat R V s v x)) = 0
  · rw [hz,mul_zero,mul_zero]
  · rw [hu (globalLatticeNode_in_face R V hk s A hA hx a hz)]
end RitzPk
