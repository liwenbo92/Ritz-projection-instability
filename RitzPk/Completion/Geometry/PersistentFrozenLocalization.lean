import RitzPk.Completion.Geometry.PersistentFrozenBank

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFrozen
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.SmoothCut
open RitzMain.Analysis.ScaleSelection Set Metric Filter
open PersistentReference PersistentFixed
open scoped Classical Topology Distributions

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {I : Grid.InitialReservoir R} {Seed : EnclosedSeed d k}

def accumulation (I : Grid.InitialReservoir R) : E d :=
  (I.subdivision.mesh.T I.cell).forward I.origin

theorem initial_origin_mem : I.origin∈(I.subdivision.mesh.T I.cell).refCell := by
  change orderedReferenceBasis I.subdivision.mesh I.order I.cell 0∈_
  rw [←orderedReferenceBasis_hull I.subdivision.mesh I.order I.cell]
  exact subset_convexHull ℝ _ (mem_range_self 0)

theorem accumulation_inside : accumulation I∈(D:Set (E d)) :=
  I.support_inside ((I.subdivision.mesh.T I.cell).mapsForward initial_origin_mem)

theorem unfilled_origin_mem (m : ℕ) :
    I.origin∈((unfilledState I m).subdivision.mesh.T (unfilledState I m).reservoir).refCell := by
  have hv : orderedReferenceBasis (unfilledState I m).subdivision.mesh
      (unfilledState I m).order (unfilledState I m).reservoir 0∈
      ((unfilledState I m).subdivision.mesh.T (unfilledState I m).reservoir).refCell := by
    rw [←orderedReferenceBasis_hull (unfilledState I m).subdivision.mesh
      (unfilledState I m).order (unfilledState I m).reservoir]
    exact subset_convexHull ℝ _ (mem_range_self 0)
  rw [(unfilledState I m).basis_eq] at hv
  simpa only [Grid.InitialReservoir.origin,sub_self,smul_zero,add_zero] using hv

theorem unfilled_forward (m : ℕ) :
    ((unfilledState I m).subdivision.mesh.T (unfilledState I m).reservoir).forward=
      (I.subdivision.mesh.T I.cell).forward := by
  rw [(unfilledState I m).subdivision.forward_eq,(unfilledState I m).parent_eq,
    I.subdivision.forward_eq I.cell]

theorem accumulation_mem_unfilled (m : ℕ) :
    accumulation I∈
      ((unfilledState I m).subdivision.mesh.T (unfilledState I m).reservoir).cell := by
  have h:=((unfilledState I m).subdivision.mesh.T (unfilledState I m).reservoir).mapsForward
    (unfilled_origin_mem (I:=I) m)
  rw [unfilled_forward] at h
  exact h

theorem accumulation_not_anchor (hd : 0<d) (m : ℕ) (hm : 0<m) :
    accumulation I∉(anchorOpen I m hm:Set (E d)) := by
  intro h
  exact Set.disjoint_left.mp (unfilled_reservoir_disjoint_anchor hd m hm)
    (accumulation_mem_unfilled m) h

def cornerSimilarity (I : Grid.InitialReservoir R) (m : ℕ) : E d≃ᵃ[ℝ]E d :=
  cutPhysicalSimilarity (I.origin-dyadic m • I.origin) (dyadic m) (dyadic_pos m)

@[simp] theorem cornerSimilarity_basis (I : Grid.InitialReservoir R) (m : ℕ)
    (a : Fin (d+1)) :
    cornerSimilarity I m (I.basis a)=I.origin+dyadic m • (I.basis a-I.origin) := by
  simp only [cornerSimilarity,cutPhysicalSimilarity_apply,smul_sub]
  abel

theorem unfilled_reference_image (m : ℕ) :
    cornerSimilarity I m '' affineBasisHull I.basis=
      ((unfilledState I m).subdivision.mesh.T (unfilledState I m).reservoir).refCell := by
  erw [affineBasisHull,(cornerSimilarity I m).toAffineMap.image_convexHull,←Set.range_comp]
  have he : cornerSimilarity I m ∘ I.basis=
      orderedReferenceBasis (unfilledState I m).subdivision.mesh
        (unfilledState I m).order (unfilledState I m).reservoir := by
    funext a
    exact (cornerSimilarity_basis I m a).trans ((unfilledState I m).basis_eq a).symm
  erw [he]
  exact orderedReferenceBasis_hull _ _ _

theorem unfilled_reference_diameter (m : ℕ) :
    diam ((unfilledState I m).subdivision.mesh.T (unfilledState I m).reservoir).refCell=
      dyadic m*diam (affineBasisHull I.basis) := by
  rw [←unfilled_reference_image]
  have he : (cornerSimilarity I m:E d→E d)=
      (fun x=>I.origin-dyadic m • I.origin+dyadic m • x) := by
    funext x
    exact cutPhysicalSimilarity_apply _ _ _ x
  rw [he]
  exact diam_similarity _ _ _ (dyadic_pos m)

def localizationConstant (I : Grid.InitialReservoir R) : ℝ :=
  FixedChart.commonChartBound R*diam (affineBasisHull I.basis)

theorem unfilled_physical_diameter (m : ℕ) :
    diam ((unfilledState I m).subdivision.mesh.T (unfilledState I m).reservoir).cell≤
      localizationConstant I*dyadic m := by
  let S:=unfilledState I m
  have h:=FixedChart.image_diameter_bounds (S.subdivision.mesh.T S.reservoir)
    (S.subdivision.common_biLipschitz S.reservoir) Subset.rfl
    (Host.chart_ref_compact (S.subdivision.mesh.T S.reservoir))
  rw [FixedChart.forward_image] at h
  change diam ((unfilledState I m).subdivision.mesh.T (unfilledState I m).reservoir).cell≤_
  have hdiam:=h.2
  change diam ((unfilledState I m).subdivision.mesh.T (unfilledState I m).reservoir).cell≤
    FixedChart.commonChartBound R*
      diam ((unfilledState I m).subdivision.mesh.T (unfilledState I m).reservoir).refCell at hdiam
  rw [unfilled_reference_diameter] at hdiam
  simpa only [localizationConstant,mul_assoc,mul_comm,mul_left_comm] using hdiam

theorem unfilled_distance (m : ℕ) {x : E d}
    (hx : x∈((unfilledState I m).subdivision.mesh.T (unfilledState I m).reservoir).cell) :
    dist x (accumulation I)≤localizationConstant I*dyadic m :=
  (dist_le_diam_of_mem
    ((unfilledState I m).subdivision.mesh.T (unfilledState I m).reservoir).compactCell.isBounded
    hx (accumulation_mem_unfilled m)).trans (unfilled_physical_diameter m)

/-- Geometric local finiteness depends only on injective positive levels.
The degree labels, source depths and local profile choices may be arbitrary. -/
theorem anchors_locallyFiniteOff (level : ℕ→ℕ) (hlevel : ∀j,0<level j)
    (hinj : Function.Injective level) (x : E d) (hx : x≠accumulation I) :
    ∃U : Set (E d),IsOpen U ∧ x∈U ∧
      {j : ℕ | ∃y∈U,y∈(anchorOpen I (level j) (hlevel j):Set (E d))}.Finite := by
  let ε:=dist x (accumulation I)/3
  have hε : 0<ε := div_pos (dist_pos.mpr hx) (by norm_num)
  have ht : Tendsto (fun m=>localizationConstant I*dyadic m) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using dyadic_tendsto_zero.const_mul (localizationConstant I)
  obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  let N:=max M 1
  have hN : 0<N := lt_of_lt_of_le (by norm_num : 0<1) (le_max_right _ _)
  have hsmall : localizationConstant I*dyadic N<ε := hM N (le_max_left _ _)
  have hfinite : {j : ℕ | level j≤N}.Finite :=
    (Set.finite_Iic N).preimage hinj.injOn
  refine ⟨ball x ε,isOpen_ball,mem_ball_self hε,hfinite.subset ?_⟩
  rintro j ⟨y,hy,hhost⟩
  by_contra hlarge
  have hnj : N<level j := lt_of_not_ge hlarge
  have hyr:=later_anchor_subset_reservoir hN (hlevel j) hnj (interior_subset hhost)
  have hyp : dist y (accumulation I)<ε := (unfilled_distance N hyr).trans_lt hsmall
  have hxy : dist x y<ε := by simpa only [mem_ball,dist_comm] using hy
  have htri:=dist_triangle x y (accumulation I)
  dsimp only [ε] at hyp hxy
  linarith [dist_pos.mpr hx]

namespace PacketBank
variable (G : PacketBank I Seed)

theorem localInput_at_accumulation (hd : 0<d) (m : ℕ) (hm : 0<m) (n : ℕ) :
    G.localInput m hm n (accumulation I)=0 := by
  by_contra h
  have hmem:=(G.localInput m hm n).tsupport_subset (subset_tsupport _ h)
  rw [G.localHost_eq_anchor] at hmem
  exact accumulation_not_anchor hd m hm hmem

end PacketBank
end RitzPk.Completion.Geometry.PersistentFrozen
