import RitzPk.Polynomial.SemanticExamples
import RitzPk.Completion.Geometry.LocalMeshFacet
import RitzPk.Completion.Geometry.MatchedOutwardComparison

/-!
# A local normal from an actual regular inverse

The occupied half is identified by regular openness. The opposite open
half of a small *reference* ball is connected and avoids the frontier.
Its image must be exterior since the center is on the frontier. Thus the
negative active coordinate of the inverse is a signed defining function.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.LocalFacet
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric MeasureTheory Filter
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)} {x : E d}

theorem signed_near (hD : interior (closure (D : Set (E d))) = (D : Set (E d)))
    (hx : x ∈ frontier (D : Set (E d))) (F G : E d → E d)
    (hF : Continuous F) (hG : ContinuousAt G x)
    (a : E d →ᵃ[ℝ] ℝ) (hr : ∀ᶠ y in 𝓝 x, F (G y) = y)
    (hl : ∀ᶠ z in 𝓝 (G x), G (F z) = z)
    (hzero : ∀ᶠ y in 𝓝 x, y ∈ frontier (D : Set (E d)) → a (G y) = 0)
    (hin : ∀ᶠ z in 𝓝 (G x), 0 ≤ a z → F z ∈ closure (D : Set (E d)) ∧
      (a z = 0 → F z ∈ frontier (D : Set (E d)))) :
    ∀ᶠ y in 𝓝 x, y ∈ (D : Set (E d)) ↔ -a (G y) < 0 := by
  have hFx := hr.self_of_nhds
  have ht : Tendsto F (𝓝 (G x)) (𝓝 x) := by
    simpa only [hFx] using (hF.tendsto (G x))
  obtain ⟨r,hr',hb⟩ := Metric.mem_nhds_iff.mp (hin.and (hl.and (ht.eventually hzero)))
  let B := ball (G x) r
  let A := B ∩ (a ⁻¹' Iio (0:ℝ))
  have hp : IsPreconnected (F '' A) :=
    ((convex_ball (G x) r).inter ((convex_Iio (0:ℝ)).affine_preimage a)).isPreconnected.image
      F hF.continuousOn
  have hav : ∀ z ∈ F '' A, z ∉ frontier (D : Set (E d)) := by
    rintro _ ⟨z,hz,rfl⟩ hf
    obtain ⟨_,he,h⟩ := hb hz.1
    have hh := h hf
    rw [he] at hh
    exact (ne_of_lt (show a z < 0 from hz.2)) hh
  have hext : F '' A ⊆ (closure (D : Set (E d)))ᶜ := by
    rcases Matched.preconnected_side_of_avoids_frontier D hp hav with h | h
    · exfalso
      have hsub : ∀ᶠ y in 𝓝 x, y ∈ closure (D : Set (E d)) := by
        filter_upwards [hr,hG.eventually (ball_mem_nhds (G x) hr')] with y he hy
        rw [← he]
        rcases le_or_gt 0 (a (G y)) with hle | hlt
        · exact ((hb hy).1 hle).1
        · exact subset_closure (h ⟨_,⟨hy,hlt⟩,rfl⟩)
      have hxi : x ∈ interior (closure (D : Set (E d))) :=
        mem_interior_iff_mem_nhds.mpr hsub
      rw [hD] at hxi
      rw [D.isOpen.frontier_eq] at hx
      exact hx.2 hxi
    · exact h
  filter_upwards [hr,hG.eventually (ball_mem_nhds (G x) hr'), hzero, hG.eventually hin]
    with y he hy h0 hpos
  rw [neg_lt_zero]
  constructor
  · intro hyD
    by_contra! hn
    rcases hn.eq_or_lt with hEq | hlt
    · have hf := (hpos hEq.ge).2 hEq
      rw [he,D.isOpen.frontier_eq] at hf
      exact hf.2 hyD
    · exact hext ⟨_,⟨hy,hlt⟩,he⟩ (subset_closure hyD)
  · intro h
    have hcl : y ∈ closure (D : Set (E d)) := he ▸ (hpos h.le).1
    by_contra hnot
    exact (ne_of_gt h) (h0 (by rw [D.isOpen.frontier_eq]; exact ⟨hcl,hnot⟩))

theorem defining_gradient (F G : E d → E d)
    (hF : DifferentiableAt ℝ F (G x)) (hG : DifferentiableAt ℝ G x)
    (a : E d →ᵃ[ℝ] ℝ) (p : E d) (haOne : a p = 1) (ha : a (G x) = 0)
    (hr : F (G x) = x) (hl : ∀ᶠ z in 𝓝 (G x), G (F z) = z) :
    gradient (fun y => -a (G y)) x ≠ 0 := by
  let f : E d → ℝ := fun y => -a (G y)
  have hf : DifferentiableAt ℝ f x :=
    ((affine_hasFDerivAt a (G x)).differentiableAt.comp x hG).neg
  have he : f ∘ F =ᶠ[𝓝 (G x)] fun y => -a y :=
    hl.mono (fun z hz => congrArg (fun w => -a w) hz)
  intro h
  have hzero : fderiv ℝ f x = 0 := by
    ext v
    rw [← inner_gradient_left]
    change gradient f x = 0 at h
    simp [h]
  have hder : HasFDerivAt (fun y => -a y) (0 : E d →L[ℝ] ℝ) (G x) := by
    have hc := (show HasFDerivAt f (fderiv ℝ f x) (F (G x)) by rw [hr]; exact hf.hasFDerivAt).comp
      (G x) hF.hasFDerivAt
    rw [hzero] at hc
    simpa using hc.congr_of_eventuallyEq he.symm
  have hd := (affine_hasFDerivAt a (G x)).neg.unique hder
  have van (z : E d) : a.linear z = 0 := by
    have hz := DFunLike.congr_fun hd z
    change -a.linear z = 0 at hz
    exact neg_eq_zero.mp hz
  have hae (z : E d) : a z = a 0 := (congrFun a.decomp z).trans (by simp [van])
  exact one_ne_zero (haOne.symm.trans ((hae p).trans ((hae (G x)).symm.trans ha)))

theorem outward (M : MappedMesh D) (hf : M.FaceToFace) (hb : M.BoundaryFitted)
    (hD : interior (closure (D : Set (E d))) = (D : Set (E d)))
    (hc : ∀ i, ContDiff ℝ ⊤ (M.T i).forward)
    {m : WithTop ℕ∞} (hm : 1 ≤ m)
    (H : ∀ i, InversePatch.Reversible (M.T i) m)
    (hx : x ∈ frontier (D : Set (E d))) (hs : x ∉ skeleton M) :
    ∃ n : E d, IsOutwardNormal D x n := by
  obtain ⟨i,s,hi,hsub⟩ := hb x hx
  obtain ⟨a,p,hp,hface,hact⟩ := active M hs (proper M i s hsub) hi
  let F := (M.T i).forward
  let G := (H i).g
  let V := (H i).V
  have hcell := face_subset M i s hi
  have hxV := (H i).op.mem_nhds ((H i).contains hcell)
  have hG : ContDiffOn ℝ 1 G V := (H i).regular.of_le hm
  have hxg := hG.contDiffAt hxV
  have he : G x = (M.T i).inverse x := (H i).eqOn hcell
  have hr : ∀ᶠ y in 𝓝 x, F (G y) = y :=
    eventually_of_mem hxV (fun y hy => (H i).right y hy)
  have hl : ∀ᶠ z in 𝓝 (G x), G (F z) = z := by
    rw [he]
    exact (H i).localLeft _ ((M.T i).mapsInverse hcell)
  have hz : ∀ᶠ y in 𝓝 x, y ∈ frontier (D : Set (E d)) → a (G y) = 0 := by
    filter_upwards [boundary_germ M hf hb hs hi hsub] with y hy hyD
    obtain ⟨z,hz,rfl⟩ := hy hyD
    have hz' := FixedChart.referenceFace_subset M i s hz
    change a ((H i).g _) = _
    rw [(H i).eqOn ((M.T i).mapsForward hz'),(M.T i).leftInverse hz']
    exact hface z hz
  have hin : ∀ᶠ z in 𝓝 (G x), 0 ≤ a z → F z ∈ closure (D : Set (E d)) ∧
      (a z = 0 → F z ∈ frontier (D : Set (E d))) := by
    rw [he]
    filter_upwards [hact] with z hz ha
    refine ⟨?_,fun heq => hsub ⟨z,(hz ha).2 heq,rfl⟩⟩
    rw [M.cover]
    exact mem_iUnion.mpr ⟨i,(M.T i).mapsForward (hz ha).1⟩
  have hside := signed_near hD hx F G (hc i).continuous hxg.continuousAt a hr hl hz hin
  let f : E d → ℝ := fun y => -a (G y)
  have hg : gradient f x ≠ 0 := defining_gradient F G ((hc i).differentiable (by simp) _)
    (hxg.differentiableAt (by simp)) a p hp (hz.self_of_nhds hx) hr.self_of_nhds hl
  have hg' := norm_pos_iff.mpr hg
  obtain ⟨W,hW,ho,hxW⟩ := _root_.mem_nhds_iff.mp (hside.and (show ∀ᶠ y in 𝓝 x, y ∈ V from hxV))
  refine ⟨‖gradient f x‖⁻¹ • gradient f x, ?_,W,f,‖gradient f x‖,ho,hxW,?_,?_,hg',?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hg'),inv_mul_cancel₀ hg'.ne']
  · have ha : ContDiff ℝ 1 (a : E d → ℝ) :=
      (totalDegree_contDiff (affineMap_mem_totalDegree_one a)).of_le (by simp)
    exact (ha.comp_contDiffOn (hG.mono (fun y hy => (hW hy).2))).neg
  · exact neg_eq_zero.mpr (hz.self_of_nhds hx)
  · exact fun _ hy => (hW hy).1
  · rw [smul_smul,mul_inv_cancel₀ hg'.ne',one_smul]

end RitzPk.Completion.Geometry.LocalFacet
