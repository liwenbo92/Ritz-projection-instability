import RitzPk.PlaceV5Fan
import Mathlib.Tactic
import RitzMain.Geometry.CompatibleComplexUnion
import RitzMain.Geometry.SimplicialComplexAffineTransport
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology
variable {m : ℕ}
local notation "D" => Fin (m+2)
local notation "V" => EuclideanSpace ℝ D
local notation "J" => Option (Option (Fin (m+1)))

open RitzMain.Analysis.Sobolev RitzMain.Geometry MeasureTheory Filter
variable {ε : ℝ} (he : 0 < ε) (hu : ε ≤ 11/32)

local notation "C" => _root_.Geometry.SimplicialComplex ℝ V
variable {r : ℝ} {K L : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (m+2)))}

theorem on_end (hr : 0 < r) (h : Trace K r) {s : Finset V} (hs : s ∈ K.faces)
    {x : V} (hx : x ∈ convexHull ℝ (s : Set V)) (he : height x = r)
    (side : (∀ z ∈ s, height z ≤ r) ∨ (∀ z ∈ s, r ≤ height z)) :
    ∃ t ∈ (cap m r).faces, t ⊆ s ∧ x ∈ convexHull ℝ (t : Set V) := by
  let t := s.filter (fun z => height z = r)
  have ht : x ∈ convexHull ℝ (t : Set V) := by
    rcases side with h|h
    · exact exposed (CornerV5.height m) r h hx he
    have hu := exposed (-(CornerV5.height m)) (-r) (s:=s)
      (fun z hz => neg_le_neg (h z hz)) hx (congrArg Neg.neg he)
    simp only [neg_apply,neg_inj] at hu
    exact hu
  have hn : t.Nonempty := by by_contra! h; simp [h] at ht
  exact ⟨t,trace_sub hr h (K.down_closed hs (filter_subset _ _) hn)
    (fun z hz => (mem_filter.mp hz).2),filter_subset _ _,ht⟩

theorem match_ends (hr : 0 < r) (hK : Trace K r) (hL : Trace L r)
    (hk : ∀ z ∈ K.space, height z ≤ r) (hl : ∀ z ∈ L.space, r ≤ height z)
    (s : Finset V) (hs : s ∈ K.faces) (t : Finset V) (ht : t ∈ L.faces) :
    convexHull ℝ (s : Set V) ∩ convexHull ℝ (t : Set V) =
      convexHull ℝ ((s : Set V) ∩ (t : Set V)) := by
  refine Set.Subset.antisymm ?_ (Set.subset_inter
    (convexHull_mono Set.inter_subset_left) (convexHull_mono Set.inter_subset_right))
  rintro x ⟨hx,hy⟩
  have h1 : ∀ z ∈ convexHull ℝ (s : Set V), height z ≤ r := fun z hz =>
    hk z (_root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨s,hs,hz⟩)
  have h2 : ∀ z ∈ convexHull ℝ (t : Set V), r ≤ height z := fun z hz =>
    hl z (_root_.Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t,ht,hz⟩)
  have he := le_antisymm (h1 x hx) (h2 x hy)
  obtain ⟨u,hu,us,xu⟩ := on_end hr hK hs hx he
    (.inl fun z hz => h1 z (subset_convexHull ℝ _ hz))
  obtain ⟨v,hv,vt,xv⟩ := on_end hr hL ht hy he
    (.inr fun z hz => h2 z (subset_convexHull ℝ _ hz))
  exact convexHull_mono (Set.inter_subset_inter (show (u : Set V) ⊆ s from us)
    (show (v : Set V) ⊆ t from vt)) ((cap m r).inter_subset_convexHull hu hv ⟨xu,xv⟩)

theorem net_nodes {ι W : Type} [Fintype ι] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (v : ι → W) (p : ι → ℕ) : (net v p).vertices ⊆ Set.range v := by
  intro x hx
  obtain ⟨s,_,he⟩ := extract (v:=v) (p:=p) (f:={x}) hx
  obtain ⟨i,_,hi⟩ := mem_image.mp (show x ∈ s.image v by rw [he]; simp)
  exact ⟨i,hi⟩

theorem layer_trace (m : ℕ) (he : 0 < ε) (b : Bool) : Trace (layer m ε) (scale b) := by
  constructor
  · apply face_node (seed_face he)
    cases b
    · exact mem_image.mpr ⟨some none,mem_univ _,rfl⟩
    simp only [scale,if_true,one_smul]
    exact mem_image.mpr ⟨none,mem_univ _,rfl⟩
  intro x hx h
  obtain ⟨i,rfl⟩ := net_nodes _ _ hx
  rw [loc_height] at h
  rcases i with ⟨a,j⟩|a|_|(_|j)
  · exact Or.inr ⟨j,by simp only [loc,axis]; rw [show scale a = scale b from h]⟩
  all_goals cases b <;> norm_num [scale] at h
  all_goals simp [scale,loc,vertex,bot]

end RitzPk.CornerV5.Placing
