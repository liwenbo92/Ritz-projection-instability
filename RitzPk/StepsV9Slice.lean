import RitzPk.StepsV9Base
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace RitzPk.FitV9.Tube.Steps
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set Metric Filter
open Completion Geometry.Staircase
open scoped Classical Topology NNReal
variable {d : ℕ} {O : TopologicalSpace.Opens (E d)}

variable {M : BoundaryFittedMesh O} {s t : Finset (E d)}

def level (p : s) (u : ℝ) : Set (E d) := {x | (x,u) ∈ pts s p}

theorem level_sub (p : s) (u : ℝ) : level p u ⊆ (s : Set (E d)) := by
  intro x hx
  have h : (x,u) ∈ pts s p := hx
  obtain ⟨i,hi⟩ := h
  have he := congrArg Prod.fst hi
  cases i with
  | none => exact (show p.val = x from he) ▸ p.property
  | some i => exact (show i.val = x from he) ▸ i.property

theorem slice (p : s) {u : ℝ} (hu : u = 0 ∨ u = 1) {x : E d} (h : (x,u) ∈ piece s p) :
    x ∈ convexHull ℝ (level p u) := by
  let C := convexHull ℝ (level p u)
  let A : Set (E d × ℝ) := {z | z.2 ∈ Icc (0:ℝ) 1 ∧ (z.2 = u → z.1 ∈ C)}
  have ha : Convex ℝ A := by
    intro z hz w hw a b ha hb hab
    refine ⟨convex_Icc (0:ℝ) 1 hz.1 hw.1 ha hb hab,?_⟩
    change a*z.2+b*w.2 = u → a • z.1+b • w.1 ∈ C
    intro he
    rcases ha.eq_or_lt with h0|hp
    · have h1 : b = 1 := by linarith
      simp [← h0,h1] at he ⊢
      exact hw.2 he
    rcases hb.eq_or_lt with h0|hq
    · have h1 : a = 1 := by linarith
      simp [← h0,h1] at he ⊢
      exact hz.2 he
    have h₁ := hz.1
    have h₂ := hw.1
    have h₃ : z.2 = u ∧ w.2 = u := by
      rcases hu with rfl|rfl <;> constructor <;>
        nlinarith [h₁.1,h₁.2,h₂.1,h₂.2,mul_nonneg ha h₁.1,mul_nonneg hb h₂.1,
          mul_le_of_le_one_right ha h₁.2,mul_le_of_le_one_right hb h₂.2]
    exact convex_convexHull ℝ _ (hz.2 h₃.1) (hw.2 h₃.2) ha hb hab
  have sub : pts s p ⊆ A := by
    rintro ⟨y,t⟩ hy
    have ht := (show piece s p ⊆ _ from subset_iUnion (piece s) p)
      (subset_convexHull ℝ (pts s p) hy)
    rw [cover] at ht
    exact ⟨ht.2,fun (e : t = u) => subset_convexHull ℝ _ (show (y,u) ∈ pts s p by rwa [← e])⟩
  exact (convexHull_min sub ha h).2 rfl

theorem slice_face (M : BoundaryFittedMesh O) (hs : s ∈ M.complex.faces)
    (ht : t ∈ M.complex.faces) (p : s) (q : t) {u v : ℝ}
    (hu : u = 0 ∨ u = 1) (hv : v = 0 ∨ v = 1)
    {x : E d} (hx : (x,u) ∈ piece s p) (hy : (x,v) ∈ piece t q) :
    x ∈ convexHull ℝ (level p u ∩ level q v) := by
  let a := {i ∈ s | i ∈ level p u}
  let b := {i ∈ t | i ∈ level q v}
  have he : (a : Set (E d)) = level p u := by
    ext i
    simp [a]
    exact fun h => level_sub p u h
  have hf : (b : Set (E d)) = level q v := by
    ext i
    simp [b]
    exact fun h => level_sub q v h
  have ha : a.Nonempty := Finset.coe_nonempty.mp (he.symm ▸
    (convexHull_nonempty_iff.mp ⟨x,slice p hu hx⟩))
  have hb : b.Nonempty := Finset.coe_nonempty.mp (hf.symm ▸
    (convexHull_nonempty_iff.mp ⟨x,slice q hv hy⟩))
  have h := M.complex.convexHull_inter_convexHull
    (M.complex.down_closed hs (Finset.filter_subset _ _) ha)
    (M.complex.down_closed ht (Finset.filter_subset _ _) hb)
  rw [he,hf] at h
  rw [← h]
  exact ⟨slice p hu hx,slice q hv hy⟩

end RitzPk.FitV9.Tube.Steps
end
