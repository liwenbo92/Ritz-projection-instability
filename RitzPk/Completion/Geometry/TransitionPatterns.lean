import RitzPk.Completion.Geometry.TransitionPrescription

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Transition
open RitzMain.Geometry.OrderedRefinement Set
open scoped Classical

variable {d k l a b : ℕ}

def halfPoint (u : Fin d → Fin 3) : Point d := fun i => (u i : ℝ) / 2
def halfGrid (d : ℕ) : Finset (Point d) :=
  (Finset.univ : Finset (Fin d → Fin 3)).image halfPoint

theorem lattice_vertex {s : Finset (Point d)} (hs : s ∈ (standard d l).faces)
    {x : Point d} (hx : x ∈ s) (i : Fin d) : ∃ n : ℕ, scale l * x i = (n : ℝ) := by
  obtain ⟨_,v,σ,hv⟩ := (standard_mem _).mp hs
  obtain ⟨j,rfl⟩ := hv hx
  unfold basis
  rw [gridCellBasis_apply_coord]
  change ∃ n : ℕ, scale l * (((v i : ℝ) + chainVertex σ j i) / scale l) = (n : ℝ)
  have hc (u : ℝ) : scale l * (u / scale l) = u := by field_simp [(scale_pos l).ne']
  rw [hc]
  by_cases he : (σ.symm i).val < j.val
  · exact ⟨(v i).val+1,by simp [chainVertex,he]⟩
  · exact ⟨(v i).val,by simp [chainVertex,he]⟩

theorem half_lattice (hl : l = k ∨ l = k+1) {s : Finset (Point d)}
    (hs : s ∈ (standard d l).faces) {x : Point d} (hx : x ∈ s) (i : Fin d) :
    ∃ n : ℕ, 2 * (scale k * x i) = (n : ℝ) := by
  obtain ⟨n,hn⟩ := lattice_vertex hs hx i
  rcases hl with he | he
  · rw [he] at hn
    exact ⟨2*n,by rw [hn]; norm_cast⟩
  · rw [he,scale_succ,mul_assoc] at hn
    exact ⟨n,hn⟩

theorem normalized_vertex (v : Addr d k) (hl : l = k ∨ l = k+1)
    {s : Finset (Point d)} (hs : s ∈ (standard d l).faces)
    {x : Point d} (hx : x ∈ s) (hb : x ∈ box v) :
    localGridCoordinates v x ∈ halfGrid d := by
  have h (i : Fin d) : ∃ t : Fin 3, (t : ℝ) / 2 = localGridCoordinates v x i := by
    obtain ⟨n,hn⟩ := half_lattice hl hs hx i
    have h₁ : 2*(v i : ℝ) ≤ (n : ℝ) := by linarith only [(hb i).1,hn]
    have h₂ : (n : ℝ) ≤ 2*(v i : ℝ)+2 := by linarith only [(hb i).2,hn]
    have hlo : 2*(v i).val ≤ n := by exact_mod_cast h₁
    have hhi : n ≤ 2*(v i).val+2 := by exact_mod_cast h₂
    refine ⟨⟨n-2*(v i).val,by omega⟩,?_⟩
    change ((n-2*(v i).val : ℕ) : ℝ) / 2 = scale k * x i - (v i : ℝ)
    rw [Nat.cast_sub hlo,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [hn]
  choose u hu using h
  exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,funext hu⟩

/-- Each finite list of prescribed faces in the leaf chart lies in
this fixed double powerset. It depends only on dimension. -/
theorem prescribed_patterns (v : Addr d k) (S : Finset (Finset (Point d)))
    (hs : ∀ s ∈ S, (s : Cell d) ⊆ box v ∧
      (s ∈ (insideGrid d a b k).faces ∨ s ∈ (outsideGrid d a b k).faces)) :
    S.image (fun s => s.image (localGridCoordinates v)) ∈ (halfGrid d).powerset.powerset := by
  apply Finset.mem_powerset.mpr
  intro t ht
  obtain ⟨s,hS,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hb,hg⟩ := hs s hS
  apply Finset.mem_powerset.mpr
  intro y hy
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
  rcases hg with h | h
  · exact normalized_vertex v (Or.inl rfl) h.1 hx (hb hx)
  · exact normalized_vertex v (Or.inr rfl) h.1 hx (hb hx)

end RitzPk.Completion.Geometry.Transition
