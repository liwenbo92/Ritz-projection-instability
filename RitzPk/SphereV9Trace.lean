import RitzPk.SphereV9Map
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

def marked (o : Bool) (t : Param d) := ∃ (σ : Perm) (u : Bool), t ∈ face (wall o σ u)
def fn (o : Bool) (t : Param d) := if o then proj (plane d t) else plane d t
def β (t : Param d) := fn (decide (marked true t)) t

theorem mark_eq {t : Param d} {a b : Bool} (ha : marked a t) (hb : marked b t) : a = b := by
  obtain ⟨σ,u,h⟩ := ha
  obtain ⟨τ,v,g⟩ := hb
  have he : ∃ i, t i ≠ 0 := by
    by_contra! h'
    have hm := h.2.2
    simp [h'] at hm
  obtain ⟨i,hi⟩ := he
  have h₁ : i ∈ wall a σ u := Classical.byContradiction fun hh => hi (h.2.1 i hh)
  have h₂ : i ∈ wall b τ v := Classical.byContradiction fun hh => hi (g.2.1 i hh)
  obtain ⟨k,_,hk⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h₁)
  obtain ⟨l,_,hl⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase h₂)
  rw [← read_key a σ k,hk,← hl,read_key]

theorem trace {o : Bool} {t : Param d} (ht : marked o t) : β t = fn o t := by
  unfold β
  cases o
  · have hh : ¬ marked true t := fun hc => Bool.noConfusion (mark_eq ht hc)
    simp [hh]
  simp [ht]

theorem walls_iff {t : Param d} : t ∈ carrier (faces d) ↔ ∃ o, marked o t := by
  constructor
  · intro h
    obtain ⟨s,hs,h⟩ := mem_iUnion₂.mp h
    obtain ⟨⟨o,σ,u⟩,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨o,σ,u,h⟩
  rintro ⟨o,σ,u,h⟩
  exact mem_iUnion₂.mpr ⟨wall o σ u,Finset.mem_image.mpr ⟨(o,σ,u),Finset.mem_univ _,rfl⟩,h⟩

variable [NeZero d]

omit [NeZero d] in
theorem split_tag {x y : E d} {a b : Bool} (hx : x ∈ skin d) (hy : y ∈ skin d)
    (h : (if a then proj x else x) = (if b then proj y else y)) : a = b ∧ x = y := by
  cases a <;> cases b <;> simp only [Bool.false_eq_true,↓reduceIte] at h
  · exact ⟨rfl,h⟩
  · exact ((mem_sphere.mp (proj_sphere hy)).not_lt (h ▸ inner d hx.1 : proj y ∈ ball 0 (d+3:ℝ))).elim
  · exact ((mem_sphere.mp (proj_sphere hx)).not_lt (h.symm ▸ inner d hy.1 : proj x ∈ ball 0 (d+3:ℝ))).elim
  exact ⟨rfl,proj_inj hx hy h⟩

theorem inj : InjOn (β (d := d)) (carrier (faces d)) := by
  intro t ht w hw he
  obtain ⟨a,σ,u,h⟩ := walls_iff.mp ht
  obtain ⟨b,τ,v,g⟩ := walls_iff.mp hw
  rw [trace (o := a) ⟨σ,u,h⟩,trace (o := b) ⟨τ,v,g⟩] at he
  obtain ⟨rfl,he'⟩ := split_tag (a := a) (b := b) (plane_skin h) (plane_skin g) he
  apply one a σ τ (face_mono (Finset.erase_subset _ _) h) (face_mono (Finset.erase_subset _ _) g)
  ext i
  have hh := congrArg (fun z : E d => z i) he'
  simp only [coord] at hh
  linarith

theorem onto : β '' carrier (faces d) = frontier (region d : Set (E d)) := by
  ext x
  rw [boundary]
  constructor
  · rintro ⟨t,ht,rfl⟩
    obtain ⟨o,σ,u,h⟩ := walls_iff.mp ht
    rw [trace (o := o) ⟨σ,u,h⟩]
    cases o
    · exact Or.inl (plane_skin h)
    exact Or.inr (proj_sphere (plane_skin h))
  rintro (h|h)
  · obtain ⟨σ,u,t,ht,rfl⟩ := plane_surj false h
    exact ⟨t,walls_iff.mpr ⟨false,σ,u,ht⟩,trace (o := false) ⟨σ,u,ht⟩⟩
  obtain ⟨y,hy,rfl⟩ := proj_surj h
  obtain ⟨σ,u,t,ht,rfl⟩ := plane_surj true hy
  exact ⟨t,walls_iff.mpr ⟨true,σ,u,ht⟩,trace (o := true) ⟨σ,u,ht⟩⟩

end RitzPk.FitV9.Shell.Radial
end
