import RitzPk.Completion.Geometry.FixedChartOrder

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentReference
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set FixedChart
open scoped Classical

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- The rank is a single physical function. No independent cell orders
or inherited-height reset is hidden in this record. -/
structure Order (M : MappedMesh D) where
  rank : E d → ℝ
  permutation : ∀ i : Fin M.n, Equiv.Perm (Fin (d+1))
  strictMono : ∀ i, StrictMono ((rank ∘ physicalVertex M i) ∘ permutation i)

/-- Sort a supplied actual height; injectivity is needed only within
one cell. Different cells may have repeated height values. -/
def Order.of_rank (M : MappedMesh D) (h : E d → ℝ)
    (hinj : ∀ i, Function.Injective (h ∘ physicalVertex M i)) : Order M where
  rank := h
  permutation i := antitonePermutation (α := OrderDual ℝ) (h ∘ physicalVertex M i)
  strictMono i := by
    have hm : Monotone ((h ∘ physicalVertex M i) ∘
        antitonePermutation (α := OrderDual ℝ) (h ∘ physicalVertex M i)) :=
      antitone_comp_antitonePermutation (α := OrderDual ℝ) (h ∘ physicalVertex M i)
    have hi := (hinj i).comp
      (antitonePermutation (α := OrderDual ℝ) (h ∘ physicalVertex M i)).injective
    intro a b hab
    exact lt_of_le_of_ne (hm hab.le) (fun he => hab.ne (hi he))

@[simp] theorem Order.of_rank_rank (M : MappedMesh D) (h : E d → ℝ)
    (hinj : ∀ i, Function.Injective (h ∘ physicalVertex M i)) :
    (Order.of_rank M h hinj).rank=h := rfl

/-- The preserved natural global rank initializes the actual real
height once. Its old permutation is retained literally. -/
def initialOrder (M : MappedMesh D) : Order M where
  rank x := (physicalVertexRank M x : ℝ)
  permutation := physicalVertexPermutation M
  strictMono i := by
    intro a b hab
    have h : physicalVertexRank M
        (physicalVertex M i (physicalVertexPermutation M i a))<
        physicalVertexRank M (physicalVertex M i (physicalVertexPermutation M i b)) :=
      globalVertexPermutation_strictMono (physicalVertex M)
        (physicalVertex_injective M) i hab
    change (physicalVertexRank M
        (physicalVertex M i (physicalVertexPermutation M i a)) : ℝ)<
      (physicalVertexRank M (physicalVertex M i (physicalVertexPermutation M i b)) : ℝ)
    exact_mod_cast h

def orderedReferenceBasis (M : MappedMesh D) (O : Order M) (i : Fin M.n) :
    AffineBasis (Fin (d+1)) ℝ (E d) :=
  (referenceBasis M i).reindex (O.permutation i).symm

@[simp] theorem orderedReferenceBasis_apply (M : MappedMesh D) (O : Order M)
    (i : Fin M.n) (a : Fin (d+1)) :
    orderedReferenceBasis M O i a=M.vertices i (O.permutation i a) := by
  simp only [orderedReferenceBasis,AffineBasis.reindex_apply,Equiv.symm_symm]
  rfl

theorem orderedReferenceBasis_range (M : MappedMesh D) (O : Order M) (i : Fin M.n) :
    range (orderedReferenceBasis M O i)=range (M.vertices i) := by
  change range (M.vertices i ∘ (O.permutation i).symm.symm)=_
  exact (O.permutation i).surjective.range_comp _

theorem orderedReferenceBasis_hull (M : MappedMesh D) (O : Order M) (i : Fin M.n) :
    affineBasisHull (orderedReferenceBasis M O i)=(M.T i).refCell := by
  rw [affineBasisHull,orderedReferenceBasis_range,←M.refSimplex i]

def orderedPhysicalVertex (M : MappedMesh D) (O : Order M) (i : Fin M.n)
    (a : Fin (d+1)) : E d := (M.T i).forward (orderedReferenceBasis M O i a)

@[simp] theorem orderedPhysicalVertex_apply (M : MappedMesh D) (O : Order M)
    (i : Fin M.n) (a : Fin (d+1)) :
    orderedPhysicalVertex M O i a=physicalVertex M i (O.permutation i a) := by
  rw [orderedPhysicalVertex,orderedReferenceBasis_apply]
  rfl

theorem orderedPhysicalVertex_strictMono (M : MappedMesh D) (O : Order M) (i : Fin M.n) :
    StrictMono (O.rank ∘ orderedPhysicalVertex M O i) := by
  simpa only [Function.comp_def,orderedPhysicalVertex_apply] using O.strictMono i

theorem orderedPhysicalVertex_range (M : MappedMesh D) (O : Order M) (i : Fin M.n) :
    range (orderedPhysicalVertex M O i)=range (physicalVertex M i) := by
  have he : orderedPhysicalVertex M O i=physicalVertex M i ∘ O.permutation i := by
    funext a
    exact orderedPhysicalVertex_apply M O i a
  rw [he]
  exact (O.permutation i).surjective.range_comp _

/-- Strict sorting gives injectivity of the supplied height on the
unsorted vertices as well. No global injectivity across cells is needed. -/
theorem Order.rank_injective_on_cell (M : MappedMesh D) (O : Order M) (i : Fin M.n) :
    Function.Injective (O.rank ∘ physicalVertex M i) := by
  intro a b he
  have he' : ((O.rank ∘ physicalVertex M i) ∘ O.permutation i)
      ((O.permutation i).symm a)=
      ((O.rank ∘ physicalVertex M i) ∘ O.permutation i) ((O.permutation i).symm b) := by
    simpa only [Function.comp_apply,Equiv.apply_symm_apply] using he
  have hi := (O.strictMono i).injective he'
  exact (O.permutation i).symm.injective hi

theorem Order.rank_injOn_vertices (M : MappedMesh D) (O : Order M) (i : Fin M.n) :
    InjOn O.rank (range (physicalVertex M i)) := by
  rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ he
  exact congrArg (physicalVertex M i) (Order.rank_injective_on_cell M O i he)

/-- The protected natural-rank proof uses only the target linear order;
this explicit generalization admits inherited real affine heights. -/
theorem exists_shared_height_embeddings {X α : Type*} [LinearOrder α]
    {d e : ℕ} (h : X → α) (u : Fin (d+1) → X) (v : Fin (e+1) → X)
    (hu : StrictMono (h ∘ u)) (hv : StrictMono (h ∘ v))
    (hcommon : (range u ∩ range v).Nonempty) :
    ∃ m : ℕ, ∃ η : Fin (m+1) ↪o Fin (d+1), ∃ θ : Fin (m+1) ↪o Fin (e+1),
      (∀ a,u (η a)=v (θ a)) ∧ range (fun a=>u (η a))=range u ∩ range v := by
  classical
  let I := commonVertexIndices u v
  have hI : I.Nonempty := commonVertexIndices_nonempty u v hcommon
  let m := I.card-1
  have hm : I.card=m+1 := by
    have hp := Finset.card_pos.mpr hI
    dsimp only [m]
    omega
  let η : Fin (m+1) ↪o Fin (d+1) := I.orderEmbOfFin hm
  have hη : ∀ a,u (η a)∈range v := by
    intro a
    have hmem := Finset.orderEmbOfFin_mem I hm a
    exact (Finset.mem_filter.mp hmem).2
  let w : Fin (m+1) → Fin (e+1) := fun a=>(hη a).choose
  have hw : ∀a,v (w a)=u (η a) := fun a=>(hη a).choose_spec
  have hmono : StrictMono w := by
    intro a b hab
    apply hv.lt_iff_lt.mp
    change h (v (w a))<h (v (w b))
    rw [hw a,hw b]
    exact hu (η.strictMono hab)
  let θ : Fin (m+1) ↪o Fin (e+1) := OrderEmbedding.ofStrictMono w hmono
  refine ⟨m,η,θ,fun a=>(hw a).symm,?_⟩
  ext x
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨mem_range_self (η a),hη a⟩
  · rintro ⟨⟨a,ha⟩,hxv⟩
    have haI : a∈I := Finset.mem_filter.mpr
      ⟨Finset.mem_univ a,by simpa only [ha] using hxv⟩
    have harange : a∈range η := by
      rw [show range η=(I:Set (Fin (d+1))) from Finset.range_orderEmbOfFin I hm]
      exact haI
    obtain ⟨b,hb⟩ := harange
    exact ⟨b,(congrArg u hb).trans ha⟩

theorem shared_ordered_embeddings (M : MappedMesh D) (O : Order M) (i j : Fin M.n)
    (hcommon : (range (physicalVertex M i) ∩ range (physicalVertex M j)).Nonempty) :
    ∃ m : ℕ, ∃ η θ : Fin (m+1) ↪o Fin (d+1),
      (∀a,orderedPhysicalVertex M O i (η a)=orderedPhysicalVertex M O j (θ a)) ∧
      range (fun a=>orderedPhysicalVertex M O i (η a))=
        range (physicalVertex M i) ∩ range (physicalVertex M j) := by
  obtain ⟨m,η,θ,hm,hr⟩ := exists_shared_height_embeddings O.rank
    (orderedPhysicalVertex M O i) (orderedPhysicalVertex M O j)
    (orderedPhysicalVertex_strictMono M O i) (orderedPhysicalVertex_strictMono M O j)
    (by simpa only [orderedPhysicalVertex_range] using hcommon)
  exact ⟨m,η,θ,hm,by simpa only [orderedPhysicalVertex_range] using hr⟩

/-- The common physical order gives the complete two old reference
faces and the same original affine vertex identification. -/
theorem shared_reference_embeddings (M : MappedMesh D) (O : Order M) (hcompat : M.CompatibleMaps)
    (i j : Fin M.n) (hij : i ≠ j) (s t : Finset (Fin (d+1)))
    (hs : M.physicalFace i s = (M.T i).cell ∩ (M.T j).cell)
    (ht : M.physicalFace j t = (M.T i).cell ∩ (M.T j).cell)
    (A : E d →ᵃ[ℝ] E d)
    (hA : BijOn A (M.referenceFace i s) (M.referenceFace j t))
    (hmap : EqOn ((M.T j).forward ∘ A) (M.T i).forward (M.referenceFace i s))
    (hcommon : (range (physicalVertex M i) ∩ range (physicalVertex M j)).Nonempty) :
    ∃ m : ℕ, ∃ η θ : Fin (m+1) ↪o Fin (d+1),
      M.referenceFace i s = convexHull ℝ (range (fun a => orderedReferenceBasis M O i (η a))) ∧
      M.referenceFace j t = convexHull ℝ (range (fun a => orderedReferenceBasis M O j (θ a))) ∧
      (∀ a, A (orderedReferenceBasis M O i (η a)) = orderedReferenceBasis M O j (θ a)) := by
  obtain ⟨m, η, θ, hmatch, hη⟩ := shared_ordered_embeddings M O i j hcommon
  have hθ : range (fun a => orderedPhysicalVertex M O j (θ a)) =
      range (physicalVertex M i) ∩ range (physicalVertex M j) := by
    rw [show (fun a => orderedPhysicalVertex M O j (θ a)) =
      (fun a => orderedPhysicalVertex M O i (η a)) from funext (fun a => (hmatch a).symm)]
    exact hη
  have hsub (l : Fin M.n) {β : Type} (ζ : β → Fin (d+1)) :
      range (fun a => orderedReferenceBasis M O l (ζ a)) ⊆ (M.T l).refCell := by
    rintro _ ⟨a, rfl⟩
    change orderedReferenceBasis M O l (ζ a) ∈ (M.T l).refCell
    rw [orderedReferenceBasis_apply]
    exact reference_vertex_mem M l _
  have holdsub (l : Fin M.n) (u : Finset (Fin (d+1))) :
      M.vertices l '' (u : Set (Fin (d+1))) ⊆ (M.T l).refCell := by
    rintro _ ⟨a, ha, rfl⟩
    exact reference_vertex_mem M l a
  have hηset : range (fun a => orderedReferenceBasis M O i (η a)) =
      M.vertices i '' (s : Set (Fin (d+1))) := by
    apply reference_sets_eq_of_image_eq M i (hsub i η) (holdsub i s)
    have hshared := shared_physical_vertices M hcompat i j hij s t hs ht
    calc
      _ = range (fun a => orderedPhysicalVertex M O i (η a)) := by
        rw [← Set.range_comp']
        rfl
      _ = range (physicalVertex M i) ∩ range (physicalVertex M j) := hη
      _ = _ := by simpa only [physicalVertex, image_image, Function.comp_def] using hshared.symm
  have hθset : range (fun a => orderedReferenceBasis M O j (θ a)) =
      M.vertices j '' (t : Set (Fin (d+1))) := by
    apply reference_sets_eq_of_image_eq M j (hsub j θ) (holdsub j t)
    have hshared := shared_physical_vertices M hcompat j i hij.symm t s
      (ht.trans (inter_comm _ _)) (hs.trans (inter_comm _ _))
    calc
      _ = range (fun a => orderedPhysicalVertex M O j (θ a)) := by
        rw [← Set.range_comp']
        rfl
      _ = range (physicalVertex M i) ∩ range (physicalVertex M j) := hθ
      _ = _ := by
        simpa only [physicalVertex, image_image, Function.comp_def, inter_comm] using hshared.symm
  have hFi : M.referenceFace i s =
      convexHull ℝ (range (fun a => orderedReferenceBasis M O i (η a))) := by
    rw [hηset]
    rfl
  have hFj : M.referenceFace j t =
      convexHull ℝ (range (fun a => orderedReferenceBasis M O j (θ a))) := by
    rw [hθset]
    rfl
  refine ⟨m, η, θ, hFi, hFj, ?_⟩
  intro a
  have ha : orderedReferenceBasis M O i (η a) ∈ M.referenceFace i s := by
    rw [hFi]
    exact subset_convexHull ℝ _ (mem_range_self a)
  apply forward_injOn M j (referenceFace_subset M j t (hA.mapsTo ha)) (hsub j θ (mem_range_self a))
  exact (hmap ha).trans (hmatch a)

end RitzPk.Completion.Geometry.PersistentReference
