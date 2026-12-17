import RitzPk.ShellV9Normal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace RitzPk.FitV9.Shell
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public
open scoped Classical Topology RealInnerProductSpace
variable {d : ℕ}

open Presentation
variable {N q : ℕ}

theorem flat {v : E N → E d} {S : Set (E N)} (hs : Convex ℝ S)
    (hp : ∀ i, ∃ p ∈ totalDegreeSpace N q, EqOn (fun x => v x i) p S)
    {c : E d} {r : ℝ} (h : MapsTo v S (sphere c r)) {x y} (hx : x ∈ S) (hy : y ∈ S) :
    v x = v y := by
  let a := fun t : ℝ => x + t • (y-x)
  have ha : MapsTo a (Icc 0 1) S := by
    intro t ht
    have he : a t = (1-t) • x + t • y := by simp [a,sub_smul,smul_sub]; abel
    rw [he]
    exact hs hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  have hz : v (a 0) = v (a 1) := by
    by_contra hn
    apply sphere_edge hn (h.comp ha)
    intro i
    obtain ⟨p,hm,he⟩ := hp i
    obtain ⟨b,rfl⟩ := (mem_totalDegreeSpace_iff p).mp hm
    exact ⟨linePolynomial b x (y-x),fun t ht =>
      (he (ha ht)).trans (linePolynomial_eval _ _ _ _).symm⟩
  simpa [a,add_comm] using hz

theorem outer (d : ℕ) : sphere (0 : E d) (d + 3 : ℝ) ⊆ frontier (region d : Set (E d)) := by
  intro x hx
  have hn : x ∉ ball (0 : E d) (d+3 : ℝ) := (mem_sphere.mp hx).not_lt
  have hm : x ∈ closure (ball (0 : E d) (d+3 : ℝ)) := by
    rw [closure_ball (0 : E d) (by positivity : (d+3 : ℝ) ≠ 0)]
    exact (mem_sphere.mp hx).le
  rw [frontier,(region d).isOpen.interior_eq]
  refine ⟨?_,fun h => hn h.1⟩
  rw [Metric.mem_closure_iff] at hm ⊢
  intro ε he
  obtain ⟨δ,hδ,hd⟩ := isOpen_iff.mp (closed d).isOpen_compl x (fun h => hn (inner d h))
  obtain ⟨y,hy,h⟩ := hm (min ε δ) (lt_min he hδ)
  exact ⟨y,⟨hy,hd (by rw [mem_ball,dist_comm]; exact (lt_min_iff.mp h).2)⟩,(lt_min_iff.mp h).1⟩

theorem dichotomy {x : E d} (hx : x ∈ frontier (region d : Set (E d))) :
    x ∈ cube d ∨ x ∈ sphere (0 : E d) (d+3 : ℝ) := by
  by_cases hc : x ∈ cube d
  · exact .inl hc
  have ht := closure_mono (show (region d : Set (E d)) ⊆ ball 0 (d+3 : ℝ) from sdiff_subset)
    (frontier_subset_closure hx)
  rw [closure_ball (0 : E d) (by positivity : (d+3 : ℝ) ≠ 0)] at ht
  exact .inr (mem_sphere.mpr (le_antisymm (mem_closedBall.mp ht)
    (le_of_not_gt (fun h => hx.2 ((region d).isOpen.interior_eq.symm.subset ⟨h,hc⟩)))))

theorem outer_facet (hd : 0 < d) (B : Data (region d) q N) :
    ∃ σ ∈ B.facets, MapsTo B.β (face σ) (sphere 0 (d+3 : ℝ)) := by
  let i : Fin d := ⟨0,hd⟩
  let x : E d := EuclideanSpace.single i (d+3 : ℝ)
  have hx : x ∈ sphere 0 (d+3 : ℝ) := by
    rw [mem_sphere,dist_zero_right]
    simp [x,abs_of_pos (show (0:ℝ) < d+3 by positivity)]
  obtain ⟨u,hu,he⟩ := B.image.symm.subset (outer d hx)
  obtain ⟨σ,hσ,h⟩ := mem_iUnion₂.mp hu
  refine ⟨σ,hσ,?_⟩
  have hc := (face_convex σ).isPreconnected.image B.β (B.continuous.mono (face_subset hσ))
  have sub : B.β '' face σ ⊆ cube d ∪ sphere 0 (d+3 : ℝ) := by
    rintro _ ⟨y,hy,rfl⟩
    exact dichotomy (B.image.subset (mem_image_of_mem _ (face_subset hσ hy)))
  intro y hy
  rcases sub (mem_image_of_mem _ hy) with h'|h'
  · obtain ⟨z,_,hz,hz'⟩ := isPreconnected_closed_iff.mp hc _ _ (closed d) isClosed_sphere sub
      ⟨_,mem_image_of_mem _ hy,h'⟩ ⟨x,⟨u,h,he⟩,hx⟩
    exact ((mem_sphere.mp hz').not_lt (mem_ball.mp (inner d hz))).elim
  exact h'

end RitzPk.FitV9.Shell
end
