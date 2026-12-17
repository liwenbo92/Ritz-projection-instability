import RitzPk.ShellV9Main
import RitzPk.ClosedV9Jet
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace RitzPk.FitV9.Shell.Radial
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public Presentation
open RitzMain.Geometry.AffineInterpolation RitzMain.Geometry.OrderedRefinement
open scoped Classical Topology RealInnerProductSpace NNReal ContDiff
variable {d : ℕ}
local notation "P" => Fin d → ℝ
local notation "Perm" => Equiv.Perm (Fin d)

abbrev Code (d : ℕ) := Bool × (Fin d → Bool)
abbrev count (d : ℕ) := Fintype.card (Code d)
abbrev Label (d : ℕ) := Fin (count d)
abbrev Param (d : ℕ) := E (count d)
def index (o : Bool) (x : P) : Label d := Fintype.equivFin (Code d) (o,fun i => decide (x i = 1))
def read (u : Label d) := (Fintype.equivFin (Code d)).symm u
def vec (u : Label d) : P := fun i => if (read u).2 i then 1 else 0
def key (o : Bool) (σ : Perm) (k : Fin (d+1)) := index o (chainVertex σ k)
theorem read_key (o : Bool) (σ : Perm) (k : Fin (d+1)) : (read (key o σ k)).1 = o := by
  simp [key,read,index]
theorem vec_key (o : Bool) (σ : Perm) (k : Fin (d+1)) : vec (key o σ k) = chainVertex σ k := by
  funext i
  simp [vec,key,read,index,chainVertex]
theorem unique (o : Bool) (σ : Perm) : Function.Injective (key o σ) := by
  intro i j h
  apply (chainVertex_affineIndependent σ).injective
  simpa only [vec_key] using congrArg vec h

def decode (d : ℕ) : Param d →ₗ[ℝ] (Fin d → ℝ) where
  toFun t := ∑ u, t u • vec u
  map_add' x y := by simp [add_smul,Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum,mul_smul]

theorem decoded (u : Label d) : decode d (vertex u) = vec u := by
  change ∑ v : Label d, vertex u v • vec v = vec u
  rw [Finset.sum_eq_single u]
  · simp [vertex,EuclideanSpace.basisFun_apply]
  · intro v _ hv
    simp [vertex,EuclideanSpace.basisFun_apply,hv]
  simp

def labels (o : Bool) (σ : Perm) := Finset.univ.image (key o σ)
def inverse (o : Bool) (σ : Perm) := nodal (chainBasis σ) (vertex ∘ key o σ)

theorem recover (o : Bool) (σ : Perm) {t : Param d} (ht : t ∈ face (labels o σ)) :
    inverse o σ (decode d t) = t := by
  rw [← face_hull] at ht
  change ((inverse o σ).comp (decode d).toAffineMap) t = AffineMap.id ℝ (Param d) t
  refine AffineMap.eqOn_affineSpan ?_ (convexHull_subset_affineSpan _ ht)
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hu
  change inverse o σ (decode d (vertex (key o σ k))) = _
  rw [decoded,vec_key,← chainBasis_apply]
  exact nodal_vertex _ _ _

theorem decoded_face (o : Bool) (σ : Perm) :
    decode d '' face (labels o σ) = convexHull ℝ (range (chainVertex σ)) := by
  rw [← face_hull,LinearMap.image_convexHull,image_image]
  congr 1
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hu
    exact ⟨k,by simp only [decoded,vec_key]⟩
  rintro ⟨k,rfl⟩
  exact ⟨_,Finset.mem_image.mpr ⟨k,Finset.mem_univ _,rfl⟩,by simp only [decoded,vec_key]⟩

theorem one (o : Bool) (σ τ : Perm) {t u : Param d} (ht : t ∈ face (labels o σ))
    (hu : u ∈ face (labels o τ)) (he : decode d t = decode d u) : t = u := by
  have hx : decode d t ∈ convexHull ℝ (range (chainVertex σ) ∩ range (chainVertex τ)) := by
    rw [← convexHull_chainVertex_inter,← decoded_face o,← decoded_face o]
    exact ⟨⟨_,ht,rfl⟩,⟨_,hu,he.symm⟩⟩
  have h : EqOn (inverse o σ) (inverse o τ) (range (chainVertex σ) ∩ range (chainVertex τ)) := by
    rintro x ⟨⟨i,rfl⟩,⟨k,hk⟩⟩
    calc
      _ = vertex (index o (chainVertex σ i)) := nodal_vertex (chainBasis σ) (vertex ∘ key o σ) i
      _ = _ := by rw [← hk]; exact (nodal_vertex (chainBasis τ) (vertex ∘ key o τ) k).symm
  have hw := AffineMap.eqOn_affineSpan h (convexHull_subset_affineSpan _ hx)
  rwa [recover o σ ht,he,recover o τ hu] at hw

end RitzPk.FitV9.Shell.Radial
end
