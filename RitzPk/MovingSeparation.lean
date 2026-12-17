import RitzPk.ClosedSiblings

/-!
# Separation after small, independent displacements of the sibling cells

Only the original points are compared by the inverse chart. The moved
points need not belong to that chart, and the maps need no regularity.
The tolerance is fixed before the levels, the maps and the actual bodies.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFrozen
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Analysis.ScaleSelection
open Set Metric Filter PersistentReference PersistentFixed
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {I : Grid.InitialReservoir R}

/-- A positive Lipschitz bound on the original closed reservoir. -/
def siblingCoordinateBound (I : Grid.InitialReservoir R) : ℝ :=
  1 + ‖(I.basis.coord (Fin.last d)).linear.toContinuousLinearMap‖ *
    FixedChart.commonChartBound R

theorem siblingCoordinateBound_pos (I : Grid.InitialReservoir R) :
    0 < siblingCoordinateBound I :=
  add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (norm_nonneg _) (FixedChart.commonChartBound_pos R).le)

theorem siblingCoordinate_dist {x y : E d} (hx : x ∈ I.support) (hy : y ∈ I.support) :
    |siblingCoordinate I x - siblingCoordinate I y| ≤ siblingCoordinateBound I * dist x y := by
  let a := I.basis.coord (Fin.last d)
  let T := I.subdivision.mesh.T I.cell
  have hL : dist (T.inverse x) (T.inverse y) ≤ FixedChart.commonChartBound R * dist x y :=
    (Host.closedCell_inverse_lipschitz T (I.subdivision.common_biLipschitz I.cell)).dist_le_mul
      x hx y hy
  have hv : a.linear.toContinuousLinearMap (T.inverse x - T.inverse y) =
      siblingCoordinate I x - siblingCoordinate I y := by
    change a.linear (T.inverse x - T.inverse y) = a (T.inverse x) - a (T.inverse y)
    simpa only [vsub_eq_sub] using a.linearMap_vsub (T.inverse x) (T.inverse y)
  rw [← hv,← Real.norm_eq_abs]
  refine (a.linear.toContinuousLinearMap.le_opNorm _).trans ?_
  rw [← dist_eq_norm]
  refine (mul_le_mul_of_nonneg_left hL (norm_nonneg _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) dist_nonneg

/-- A displacement allowance measured in multiples of the dyadic scale. -/
def movingTolerance (I : Grid.InitialReservoir R) : ℝ :=
  (1 / 4) / siblingCoordinateBound I

theorem movingTolerance_pos (I : Grid.InitialReservoir R) : 0 < movingTolerance I :=
  div_pos (by norm_num) (siblingCoordinateBound_pos I)

/-- If two points can move to the same point, their original coordinates
differ by at most one quarter of the sum of their level scales. -/
theorem moving_coordinate_loss {x y z : E d} {r s : ℝ}
    (hx : x ∈ I.support) (hy : y ∈ I.support)
    (hxz : dist z x ≤ movingTolerance I * r)
    (hyz : dist z y ≤ movingTolerance I * s) :
    siblingCoordinate I x - siblingCoordinate I y ≤ (r + s) / 4 := by
  have hxy : dist x y ≤ movingTolerance I * (r + s) := by
    rw [mul_add]
    exact (dist_triangle x z y).trans (add_le_add ((dist_comm x z).trans_le hxz) hyz)
  refine ((le_abs_self _).trans (siblingCoordinate_dist hx hy)).trans ?_
  refine (mul_le_mul_of_nonneg_left hxy (siblingCoordinateBound_pos I).le).trans_eq ?_
  rw [← mul_assoc,movingTolerance,mul_div_cancel₀ _ (siblingCoordinateBound_pos I).ne']
  ring

theorem movedAnchors_disjoint (hd : 0 < d) {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (gap : m + 2 ≤ n) {e f : E d → E d}
    (he : ∀ x ∈ (anchorCell I m hm).cell, dist (e x) x ≤ movingTolerance I * dyadic m)
    (hf : ∀ x ∈ (anchorCell I n hn).cell, dist (f x) x ≤ movingTolerance I * dyadic n) :
    Disjoint (e '' (anchorCell I m hm).cell) (f '' (anchorCell I n hn).cell) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨x,hx,hxz⟩ ⟨y,hy,hyz⟩
  have hx' := he x hx
  have hy' := hf y hy
  rw [hxz] at hx'
  rw [hyz] at hy'
  have hl := moving_coordinate_loss
    ((ReservoirState.start I).host_inside_support m hm hx)
    ((ReservoirState.start I).host_inside_support n hn hy) hx' hy'
  have hd2 : dyadic (m+2) = dyadic m / 4 := by rw [dyadic,dyadic,pow_add]; ring
  linarith only [hl,(anchor_interval hd hm hx).1,(anchor_interval hd hn hy).2,
    dyadic_le_of_le gap,hd2,dyadic_pos m]

theorem movedAnchors_avoid (hd : 0 < d) {m : ℕ} (hm : 0 < m) {e : E d → E d}
    (he : ∀ x ∈ (anchorCell I m hm).cell, dist (e x) x ≤ movingTolerance I * dyadic m) :
    accumulation I ∉ e '' (anchorCell I m hm).cell := by
  rintro ⟨x,hx,hxe⟩
  have hx' := he x hx
  rw [hxe] at hx'
  have h0 : accumulation I ∈ I.support :=
    (I.subdivision.mesh.T I.cell).mapsForward initial_origin_mem
  have hl := moving_coordinate_loss ((ReservoirState.start I).host_inside_support m hm hx)
    h0 hx' (s := 0) (by simp)
  rw [coordinate_accumulation I hd] at hl
  linarith only [hl,(anchor_interval hd hm hx).1,dyadic_pos m]

/-- A tail estimate using a retained corner of any earlier positive level. -/
theorem movedAnchor_tail {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (hmn : m < n)
    {e : E d → E d}
    (he : ∀ x ∈ (anchorCell I n hn).cell, dist (e x) x ≤ movingTolerance I * dyadic n)
    {z : E d} (hz : z ∈ e '' (anchorCell I n hn).cell) :
    dist z (accumulation I) ≤ (movingTolerance I + localizationConstant I) * dyadic m := by
  obtain ⟨y,hy,rfl⟩ := hz
  rw [add_mul]
  exact (dist_triangle _ y _).trans (add_le_add
    ((he y hy).trans (mul_le_mul_of_nonneg_left (dyadic_le_of_le hmn.le)
      (movingTolerance_pos I).le))
    (unfilled_distance m (later_anchor_subset_reservoir hm hn hmn hy)))

/-- The same limit point and all separation conclusions hold for arbitrary
compact subsets of the moved cells, with the original two-level gap. -/
def movingSeparatedHosts (I : Grid.InitialReservoir R) (hd : 0 < d)
    (level : ℕ → ℕ) (pos : ∀ j, 0 < level j)
    (gap : ∀ i j, i < j → level i + 2 ≤ level j)
    (e : ℕ → E d → E d)
    (move : ∀ j x, x ∈ (anchorCell I (level j) (pos j)).cell →
      dist (e j x) x ≤ movingTolerance I * dyadic (level j))
    (K : Set (E d)) (body : ℕ → Set (E d))
    (compact : ∀ j, IsCompact (body j)) (inside : ∀ j, body j ⊆ K)
    (image : ∀ j, body j ⊆ e j '' (anchorCell I (level j) (pos j)).cell) :
    SeparatedHosts D K body := by
  have hm : StrictMono level := fun i j hij => by have := gap i j hij; omega
  refine ⟨compact,inside,?_,accumulation I,accumulation_inside,?_,?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact (movedAnchors_disjoint hd (pos i) (pos j) (gap i j h)
        (move i) (move j)).mono (image i) (image j)
    · exact (movedAnchors_disjoint hd (pos j) (pos i) (gap j i h)
        (move j) (move i)).symm.mono (image i) (image j)
  · exact fun j h => movedAnchors_avoid hd (pos j) (move j) (image j h)
  · intro x hx
    let ε := dist x (accumulation I) / 3
    let C := movingTolerance I + localizationConstant I
    have hε : 0 < ε := div_pos (dist_pos.mpr hx) (by norm_num)
    have ht : Tendsto (fun m => C * dyadic m) atTop (𝓝 (0:ℝ)) := by
      simpa only [mul_zero] using dyadic_tendsto_zero.const_mul C
    obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
    let N := max M 1
    have hN : 0 < N := lt_of_lt_of_le (by norm_num : 0 < 1) (le_max_right _ _)
    have hsmall : C * dyadic N < ε := hM N (le_max_left _ _)
    have hfinite : {j : ℕ | level j ≤ N}.Finite :=
      (Set.finite_Iic N).preimage hm.injective.injOn
    refine ⟨ball x ε,isOpen_ball,mem_ball_self hε,hfinite.subset ?_⟩
    rintro j ⟨z,hz,hbody⟩
    by_contra hlarge
    have htail := movedAnchor_tail hN (pos j) (lt_of_not_ge hlarge)
      (move j) (image j hbody)
    have hyp : dist z (accumulation I) < ε := htail.trans_lt hsmall
    have hxz : dist x z < ε := by simpa only [mem_ball,dist_comm] using hz
    dsimp only [ε] at hyp hxz
    linarith only [hyp,hxz,dist_triangle x z (accumulation I),dist_pos.mpr hx]

end RitzPk.Completion.Geometry.PersistentFrozen
