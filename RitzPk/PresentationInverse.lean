import RitzPk.PresentationData

/-!
# The inverse labels on the whole frontier

Closed pieces make the inverse continuous. The one-sided graph charts
give the global Lipschitz bound via scalar selection on parameter balls,
without assuming a bound on the number of visits to any face.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open RitzMain.Geometry Completion

variable {q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem norm_coords (z : E N) {C : ℝ} (h : ∀ i, ‖z i‖ ≤ C) : ‖z‖ ≤ N * C := by
  calc
    ‖z‖ = ‖∑ i, z i • vertex i‖ := congrArg norm (label_sum z).symm
    _ ≤ ∑ i, ‖z i • vertex i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin N, C := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [norm_smul,vertex,OrthonormalBasis.norm_eq_one,mul_one] using h i
    _ = _ := by simp

theorem dist_coords (x y : E N) {C : ℝ} (h : ∀ i, dist (x i) (y i) ≤ C) : dist x y ≤ N * C := by
  rw [dist_eq_norm]
  exact norm_coords _ (fun i => by simpa only [dist_eq_norm] using! h i)

theorem cube_bounded (N : ℕ) : Bornology.IsBounded (cube N) := by
  apply isBounded_iff_forall_norm_le.mpr
  refine ⟨N * (1:ℝ),fun t ht => norm_coords _ ?_⟩
  intro i
  simpa only [Real.norm_eq_abs,abs_of_nonneg (ht i).1] using (ht i).2

theorem lip_coords {S : Set (E d)} {f : E d → E N} {L : ℝ≥0}
    (h : ∀ i, LipschitzOnWith L (fun x => f x i) S) :
    LipschitzOnWith (N * L) f S := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  simpa only [NNReal.coe_mul,NNReal.coe_natCast,mul_assoc] using
    dist_coords (f x) (f y) (fun i => (h i).dist_le_mul x hx y hy)

namespace Data
variable (B : Data Ω q N)

theorem inverse_bound :
    ∃ M : ℝ≥0, 1 ≤ M ∧ ∀ x ∈ carrier B.facets, ∀ y ∈ carrier B.facets,
      dist x y ≤ M * dist (B.β x) (B.β y) := by
  let n := Fintype.card (↥B.facets)
  let e : Fin n ≃ ↥B.facets := (Fintype.equivFin _).symm
  let cells (i : Fin n) := B.β '' face (e i).val
  have hcover : frontier (Ω : Set (E d)) ⊆ ⋃ i, cells i := by
    rw [← B.image]
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨σ,hσ,ht'⟩ := mem_iUnion₂.mp ht
    obtain ⟨i,hi⟩ := e.surjective ⟨σ,hσ⟩
    exact mem_iUnion.mpr ⟨i,t,by simpa only [hi] using ht',rfl⟩
  have hc (i : Fin n) : IsClosed (cells i) :=
    ((face_compact _).image_of_continuousOn
      (B.continuous.mono (face_subset (e i).property))).isClosed
  let g := Function.invFunOn B.β (carrier B.facets)
  have hg : LeftInvOn g B.β (carrier B.facets) := B.injective.leftInvOn_invFunOn
  choose L hL using fun i => (B.patch (e i).val (e i).property).lower
  let K := Finset.univ.sup L
  obtain ⟨C,hC⟩ := Geometry.SurfaceChart.uniform_selection B.oneSided B.compact K 1
  have hcoord (j : Fin N) :
      LipschitzOnWith C (fun z => g z j) (frontier (Ω : Set (E d))) := by
    let f := fun z => g z j
    have hfi (i : Fin n) : LipschitzOnWith K f (cells i) := by
      apply LipschitzOnWith.of_dist_le_mul
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      have hle : L i ≤ K := Finset.le_sup (f := L) (Finset.mem_univ i)
      simp only [f,hg (face_subset (e i).property hx),hg (face_subset (e i).property hy)]
      exact (PiLp.dist_apply_le x y j).trans ((hL i x hx y hy).trans
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr hle) dist_nonneg))
    choose a ha he using fun i => (hfi i).extend_real
    refine hC n f a (((locallyFinite_of_finite cells).continuousOn_iUnion hc
      (fun i => (hfi i).continuousOn)).mono hcover) ?_ ha ?_
    · rw [← B.image]
      rintro _ ⟨x,hx,rfl⟩
      have h := carrier_cube _ hx j
      simpa only [f,hg hx,Real.norm_eq_abs,abs_of_nonneg h.1,NNReal.coe_one] using h.2
    · intro z hz
      obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hz)
      exact ⟨i,he i hi⟩
  refine ⟨max 1 (N*C),le_max_left _ _,?_⟩
  intro x hx y hy
  have h := (lip_coords hcoord).weaken (le_max_right 1 (N*C))
  have hm (z) (hz : z ∈ carrier B.facets) : B.β z ∈ frontier (Ω : Set (E d)) :=
    B.image ▸ mem_image_of_mem B.β hz
  simpa only [hg hx,hg hy] using h.dist_le_mul (B.β x) (hm x hx) (B.β y) (hm y hy)

end Data

end RitzPk.Presentation
