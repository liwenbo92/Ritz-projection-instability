import RitzPk.PlaceV5Net
import Mathlib.Tactic
import RitzMain.Realization.BoundaryFittedMeshMetrics
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology

open RitzMain.Analysis.Sobolev RitzMain.Geometry
variable {d : ℕ}

theorem exposed {s : Finset (E d)} (f : E d →L[ℝ] ℝ) (c : ℝ)
    (hle : ∀ z ∈ s, f z ≤ c) {x : E d}
    (hx : x ∈ convexHull ℝ (s : Set (E d))) (hfx : f x = c) :
    x ∈ convexHull ℝ (↑(s.filter (fun z => f z = c)) : Set (E d)) := by
  rw [Finset.convexHull_eq] at hx ⊢
  obtain ⟨w,hw,hs,he⟩ := hx
  simp only [centerMass,hs,inv_one,one_smul,id_eq] at he
  have h : ∑ z ∈ s, w z * (c - f z) = 0 := by
    simp only [mul_sub,sum_sub_distrib,← sum_mul,hs,one_mul]
    rw [← he,map_sum] at hfx
    simpa [map_smul] using (sub_eq_zero.mpr hfx.symm)
  have hz (z) (hsz : z ∈ s) (hn : z ∉ s.filter (fun z => f z = c)) : w z = 0 := by
    have ht := (sum_eq_zero_iff_of_nonneg (fun a ha =>
      mul_nonneg (hw a ha) (sub_nonneg.mpr (hle a ha)))).mp h z hsz
    exact (mul_eq_zero.mp ht).resolve_right fun heq =>
      hn (mem_filter.mpr ⟨hsz,(sub_eq_zero.mp heq).symm⟩)
  have hsum := (sum_subset (filter_subset _ s) hz).trans hs
  refine ⟨w,fun z h => hw z (mem_filter.mp h).1,hsum,?_⟩
  simp only [centerMass,hsum,inv_one,one_smul,id_eq]
  exact (sum_subset (filter_subset _ s) (fun z h k => by rw [hz z h k,zero_smul])).trans he

def fit {Ω : TopologicalSpace.Opens (E d)} (hΩ : Convex ℝ (Ω : Set (E d)))
    (K : _root_.Geometry.SimplicialComplex ℝ (E d)) (hf : K.faces.Finite)
    (hs : K.space = closure (Ω : Set (E d)))
    (hr : interior (closure (Ω : Set (E d))) = Ω) : BoundaryFittedMesh Ω where
  complex := K
  finite_faces := hf
  carrier_eq := hs
  interior_fit := by
    intro s
    rw [← hr]
    apply interior_mono
    rw [← hs]
    exact fun _ h => _root_.Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨s.val,s.property.1,h⟩
  boundary_fit := by
    intro x hx
    rw [frontier,Ω.isOpen.interior_eq] at hx
    obtain ⟨f,hf'⟩ := geometric_hahn_banach_open_point hΩ Ω.isOpen hx.2
    have hle : closure (Ω : Set (E d)) ⊆ {y | f y ≤ f x} :=
      closure_minimal (fun y hy => (hf' y hy).le) (isClosed_le f.continuous continuous_const)
    obtain ⟨s,hks,hxs⟩ := _root_.Geometry.SimplicialComplex.mem_space_iff.mp
      (show x ∈ K.space by rw [hs]; exact hx.1)
    have hsub : convexHull ℝ (s : Set (E d)) ⊆ closure (Ω : Set (E d)) := by
      rw [← hs]
      exact fun _ h => _root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s,hks,h⟩
    let t := s.filter (fun z => f z = f x)
    have hxt : x ∈ convexHull ℝ (t : Set (E d)) :=
      exposed f (f x) (fun z hz => hle (hsub (subset_convexHull ℝ _ hz))) hxs rfl
    have hn : t.Nonempty := by
      by_contra! h
      simp [h] at hxt
    refine ⟨t,K.down_closed hks (filter_subset _ _) hn,hxt,?_⟩
    intro z hz
    have he : f z = f x := by
      apply convexHull_min (t:={a | f a = f x}) (fun a ha => (mem_filter.mp ha).2) _ hz
      intro a ha b hb u v _ _ huv
      change f a = f x at ha
      change f b = f x at hb
      change f _ = f x
      rw [map_add,map_smul,map_smul,ha,hb,← add_smul,huv,one_smul]
    rw [frontier,Ω.isOpen.interior_eq]
    exact ⟨hsub (convexHull_mono (show (t : Set (E d)) ⊆ s from filter_subset _ _) hz),
      fun h => (hf' z h).ne he⟩

end RitzPk.CornerV5.Placing
