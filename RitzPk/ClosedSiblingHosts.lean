import RitzPk.ClosedSiblings
import RitzPk.Completion.Geometry.PersistentFrozenFamily

/-! The literal level function of the fixed-map construction has the
gap required for closed, compact hosts. The limiting vertex is interior
to the original domain and every other point sees a finite subfamily. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.PersistentFrozen
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.SmoothCut
open RitzMain.Geometry.AffineInterpolation RitzMain.Analysis.ScaleSelection Set Metric Filter
open PersistentReference PersistentFixed
open scoped Classical Topology Distributions

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {I : Grid.InitialReservoir R} {Seed : EnclosedSeed d k}

def separatedSiblings (I : Grid.InitialReservoir R) (hd : 0 < d)
    (level : ℕ → ℕ) (pos : ∀ j, 0 < level j)
    (gap : ∀ i j, i < j → level i + 2 ≤ level j) :
    SeparatedHosts D I.support (fun j => (anchorCell I (level j) (pos j)).cell) := by
  have hm : StrictMono level := fun i j hij => by have := gap i j hij; omega
  refine ⟨fun _ => (anchorCell _ _ _).compactCell,
    fun j => (ReservoirState.start I).host_inside_support (level j) (pos j),
    ?_,accumulation I,accumulation_inside,?_,?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with lt | gt
    · exact anchors_separated hd (pos i) (pos j) (gap i j lt)
    · exact (anchors_separated hd (pos j) (pos i) (gap j i gt)).symm
  · intro j hx
    have h := (anchor_interval hd (pos j) hx).1
    rw [coordinate_accumulation I hd] at h
    exact (dyadic_pos _).not_ge h
  · intro x hx
    let ε := dist x (accumulation I)/3
    have hε : 0 < ε := div_pos (dist_pos.mpr hx) (by norm_num)
    have ht : Tendsto (fun m => localizationConstant I*dyadic m) atTop (𝓝 (0:ℝ)) := by
      simpa only [mul_zero] using dyadic_tendsto_zero.const_mul (localizationConstant I)
    obtain ⟨M,hM⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
    let N := max M 1
    have hN : 0 < N := lt_of_lt_of_le (by norm_num : 0 < 1) (le_max_right _ _)
    have hsmall : localizationConstant I*dyadic N < ε := hM N (le_max_left _ _)
    have hfinite : {j : ℕ | level j ≤ N}.Finite :=
      (Set.finite_Iic N).preimage hm.injective.injOn
    refine ⟨ball x ε,isOpen_ball,mem_ball_self hε,hfinite.subset ?_⟩
    rintro j ⟨y,hy,hhost⟩
    by_contra hlarge
    have hyr := later_anchor_subset_reservoir (I := I) hN (pos j) (lt_of_not_ge hlarge) hhost
    have hyp : dist y (accumulation I) < ε := (unfilled_distance N hyr).trans_lt hsmall
    have hxy : dist x y < ε := by simpa only [mem_ball,dist_comm] using hy
    have htri := dist_triangle x y (accumulation I)
    dsimp only [ε] at hyp hxy
    linarith [dist_pos.mpr hx]

end RitzPk.Completion.Geometry.PersistentFrozen

namespace RitzPk.Completion.PersistentFixed
open RitzMain.Analysis.Sobolev
variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}
  {C : Constants D} {Λ ν : ℝ} {start : ℕ}

theorem Clock.two_gap (W : Clock C Λ ν start) (i j : ℕ) (h : i < j) :
    W.level i + 2 ≤ W.level j := by
  apply le_trans _ (W.strictly_increasing.monotone (show i+1 ≤ j from h))
  change W.offset+W.slope*i+2 ≤ W.offset+W.slope*(i+1)
  rw [Nat.mul_succ]
  have := W.slope_ge_two
  omega

def Clock.unitRow (W : Clock C Λ ν start) : Geometry.PersistentFrozen.RowClock where
  level := W.level
  level_strict := W.strictly_increasing
  level_pos := W.level_positive
  depth := fun j => j+1
  depth_mono := fun _ _ h => Nat.add_le_add_right h _

end RitzPk.Completion.PersistentFixed
