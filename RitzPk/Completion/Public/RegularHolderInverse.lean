import RitzPk.Completion.Public.RegularHolderInverseScale
import RitzPk.Completion.Public.RegularFilteredFamilies

/-!
# Uniform Hölder constants on the normalized closed cells

The two centered inverse charts have a common linear scale. Undo that
scale on their difference by the existing one-point dilation theorem.
Pass to both boundaries by continuity. All constants are chosen before
the grading parameters and no objects of the instability family change.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.RegularPhysical
open RitzMain.Analysis.Sobolev Set Filter Metric
open RitzPk.Completion.Geometry FilteredLift
open PolynomialHistory.NodalImage
open scoped Topology Classical

variable {d m : ℕ} {α W C : ℝ} {Ω : TopologicalSpace.Opens (E d)}

namespace InverseScale

theorem undilate_pair {T : MappedCell d} (hh : 0 < diam T.cell) (hm : 1 ≤ m)
    (g : InverseRegularCellExtension T m)
    {x y : E d} (hx : x ∈ T.cell) (hy : y ∈ T.cell)
    (p : TailPair m C ((dist x y / diam T.cell)^α) (chart T x) 0 (chart T y) 0) :
    ‖iteratedFDeriv ℝ m T.inverse x - iteratedFDeriv ℝ m T.inverse y‖ ≤
      C * diam T.cell ^ (-((m:ℝ)+α)) * dist x y ^ α := by
  let v (u z : E d) := T.inverse (z + u)
  have hv (u : E d) (hu : u ∈ T.cell) : ContDiffAt ℝ m (v u) 0 := by
    have hg : ContDiffAt ℝ m T.inverse ((0 : E d) + u) := by
      rw [zero_add]
      exact g.regular.contDiffAt (g.neighborhood_open.mem_nhds (g.contains hu))
    have ha : ContDiffAt ℝ m (fun z : E d => z + u) 0 := contDiffAt_id.add contDiffAt_const
    exact hg.comp 0 ha
  let F := fun z => v x z - v y z
  have he : (fun z : E d => F (0 + diam T.cell • z)) =
      fun z => chart T x z - chart T y z := by
    funext z
    simp only [F,v,chart,zero_add,add_comm x,add_comm y]
  have hs : ‖iteratedFDeriv ℝ m (fun z : E d => F (0 + diam T.cell • z)) 0‖ ≤
      C * (dist x y / diam T.cell)^α := by
    rw [he,jet_sub_eq p.left.1 p.right.1]
    exact p.delta m hm le_rfl
  have h := undilate F 0 hh hs
  have htrans (u : E d) : iteratedFDeriv ℝ m (v u) 0 = iteratedFDeriv ℝ m T.inverse u := by
    simpa only [v,zero_add] using
      iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := T.inverse) m u (0 : E d)
  unfold F at h
  rw [jet_sub_eq (hv x hx) (hv y hy),htrans,htrans] at h
  apply h.trans_eq
  rw [Real.div_rpow dist_nonneg hh.le,Real.rpow_neg hh.le,Real.rpow_neg hh.le,
    Real.rpow_add hh,div_eq_mul_inv,mul_inv_rev]
  ring

/-- Keep the second point fixed during the first limit. The other
limit then has the same form after symmetry. -/
theorem closed_pair {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {K : Set (E d)} (hd : K ⊆ closure (interior K)) {f : E d → V} (hf : ContinuousOn f K)
    (ha : 0 ≤ α) (h : ∀ x ∈ interior K, ∀ y ∈ interior K,
      ‖f x - f y‖ ≤ C * dist x y ^ α) :
    ∀ x ∈ K, ∀ y ∈ K, ‖f x - f y‖ ≤ C * dist x y ^ α := by
  have move (x : E d) (hx : x ∈ K) (y : E d)
      (hb : ∀ z ∈ interior K, ‖f z - f y‖ ≤ C * dist z y ^ α) :
      ‖f x - f y‖ ≤ C * dist x y ^ α := by
    haveI : (𝓝[interior K] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (hd hx)
    have hi : Tendsto f (𝓝[interior K] x) (𝓝 (f x)) := (hf x hx).mono interior_subset
    have hr : Continuous (fun z : E d => C * dist z y ^ α) :=
      continuous_const.mul ((Real.continuous_rpow_const ha).comp (continuous_id.dist continuous_const))
    have hl : Tendsto (fun z => ‖f z - f y‖) (𝓝[interior K] x) (𝓝 ‖f x - f y‖) :=
      (hi.sub tendsto_const_nhds).norm
    apply le_of_tendsto_of_tendsto hl (hr.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hb z hz
  intro x hx y hy
  rw [norm_sub_rev,dist_comm]
  apply move y hy x
  intro z hz
  rw [norm_sub_rev,dist_comm]
  exact move x hx z (fun u hu => h u hu z hz)

theorem inverse_top (hd : 0 < d) (hm : 1 ≤ m) (G : RegularGeometryConstants)
    (ha : 0 < α) (ha' : α ≤ 1) (hW : 0 ≤ W) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : TopologicalSpace.Opens (E d)} (M : ℕ → MappedMesh Ω)
      (X : ForwardMaps M m G), (∀ j, (M j).maxDiameter ≤ 1) →
      ∀ j i, Variation m ((M j).T i).refCell α
        (W * diam ((M j).T i).cell ^ ((m:ℝ)+α)) ((M j).T i).forward →
      ∀ x ∈ ((M j).T i).cell, ∀ y ∈ ((M j).T i).cell,
        ‖iteratedFDeriv ℝ m ((M j).T i).inverse x - iteratedFDeriv ℝ m ((M j).T i).inverse y‖ ≤
          C * diam ((M j).T i).cell ^ (-((m:ℝ)+α)) * dist x y ^ α := by
  obtain ⟨C,hC,hp⟩ := chart_pair hd G (le_refl m) ha ha' hW
  refine ⟨C,hC,?_⟩
  intro Ω M X hs j i hf
  let T := (M j).T i
  let g := X.inverseRegular j i
  have hw : ContinuousOn (iteratedFDerivWithin ℝ m T.inverse g.neighborhood) g.neighborhood :=
    g.regular.continuousOn_iteratedFDerivWithin le_rfl g.neighborhood_open.uniqueDiffOn
  have hg : ContinuousOn (iteratedFDeriv ℝ m T.inverse) g.neighborhood :=
    hw.congr (iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := T.inverse) m g.neighborhood_open).symm
  apply closed_pair (physical_dense (M j) i (X.first.forwardRegular j i)) (hg.mono g.contains) ha.le
  intro x hx y hy
  exact undilate_pair (FixedChart.cell_diameter_pos hd (M j) i) hm g
    (interior_subset hx) (interior_subset hy) (hp M X hs j i hf x hx y hy)

end InverseScale

variable {a b κ D H K : ℝ}

theorem normal_top (M : MappedMesh Ω) (i : Fin M.n)
    (hα : 0 < α) (hW : 0 ≤ W) (hK : 0 < K) (hh : 0 < diam (M.T i).cell)
    (scale : ∀ x y, dist (toRaw M i x) (toRaw M i y) ≤ K * diam (M.T i).cell * dist x y)
    (hf : Variation m (M.T i).refCell α W (M.T i).forward) :
    Variation m ((normal M).T i).refCell α
      ((K^m * (W*K^α)) * diam ((normal M).T i).cell ^ ((m:ℝ)+α)) ((normal M).T i).forward := by
  let A := toRaw M i
  have hi : MapsTo A.toAffineMap ((normal M).T i).refCell (M.T i).refCell :=
    (Host.reparametrizeCell_parent (M.T i) A).1.mapsTo
  have h := hf.pull A.toAffineMap hi hα.le hW (mul_pos hK hh).le scale
  refine h.enlarge ?_
  change (K * diam (M.T i).cell)^m * (W * (K * diam (M.T i).cell)^α) ≤
    (K^m * (W*K^α)) * diam (M.T i).cell ^ ((m:ℝ)+α)
  rw [mul_pow,Real.mul_rpow hK.le hh.le,Real.rpow_add hh,Real.rpow_natCast]
  exact le_of_eq (by ring)

/-- Reserve the two Hölder slots without reducing any finite-order
bounds and without touching the motion constants. -/
def holderBudget (G : RegularGeometryConstants) (P Q : ℝ) : RegularGeometryConstants :=
  { G with
    forward := fun r => max (G.forward r) P
    inverse := fun r => max (G.inverse r) Q
    forward_pos := fun r => (G.forward_pos r).trans_le (le_max_left _ _)
    inverse_pos := fun r => (G.inverse_pos r).trans_le (le_max_left _ _) }

def reserveHolder {M : ℕ → MappedMesh Ω} {G : RegularGeometryConstants}
    (N : NormalizedRegularMaps M m G) (P Q : ℝ) :
    NormalizedRegularMaps M m (holderBudget G P Q) where
  forwardRegular := N.forwardRegular
  inverseRegular := N.inverseRegular
  metric := N.metric
  jacobian := N.jacobian
  forwardBound r hr hrm j i x hx := (N.forwardBound r hr hrm j i x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg diam_nonneg _))
  inverseBound r hr hrm j i x hx := (N.inverseBound r hr hrm j i x hx).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg diam_nonneg _))

set_option maxHeartbeats 2400000 in
/-- Raw reference seminorms suffice. Every global constant, including
the inverse seminorm, is chosen before the family parameters. -/
theorem holder_package (hd : 2 ≤ d) (hm : 1 ≤ m) (ha : 0 < a) (hκ : 0 < κ)
    (hD : 0 < D) (hH : 0 ≤ H) (hα : 0 < α) (hα1 : α ≤ 1) (hW : 0 ≤ W) :
    ∃ G : RegularGeometryConstants, ∀ {Ω : TopologicalSpace.Opens (E d)}
      {k : ℕ} {C : StructuralConstants d Ω} {ell Λ ν : ℝ} {R : FixedRealization Ω} {b : ℝ}
      {F : StrongFamily Ω k hd .nonnegative C ell Λ ν} (Y : Stages R m F a b),
      (∀ j, RefShape (Y.mesh j) κ) →
      (∀ j i, ClosedCellBiLipschitz ((Y.mesh j).T i) D) →
      (∀ j i r, 2 ≤ r → r ≤ m → ∀ x ∈ ((Y.mesh j).T i).refCell,
        ‖iteratedFDeriv ℝ r ((Y.mesh j).T i).forward x‖ ≤ H) →
      (∀ j i x, x ∈ ((Y.mesh j).T i).refCell → ∀ y ∈ ((Y.mesh j).T i).refCell,
        ‖iteratedFDeriv ℝ m ((Y.mesh j).T i).forward x -
          iteratedFDeriv ℝ m ((Y.mesh j).T i).forward y‖ ≤ W * dist x y ^ α) →
      ∃ U : StrongFamily Ω k hd .nonnegative C ell Λ ν, ∃ X : LocalReconstruction R m U G a b,
        X.changeMap = Y.changeMap ∧ X.mesh = (fun j => normal (Y.mesh j)) ∧
        (∀ j, (X.mesh j).maxDiameter ≤ 1) ∧ Nonempty (NormalizedHolderMaps X.mesh m α G) := by
  have hd' : 0 < d := by omega
  obtain ⟨G,ht,h⟩ := forward_package hd hm ha hκ hD hH
  obtain ⟨I,hi⟩ := inverse_package hd' hm G
  obtain ⟨K,hK,hscale⟩ := reparametrization_bound hd' hκ hD
  let P := K^m * (W*K^α)
  have hP : 0 ≤ P := by unfold P; positivity
  obtain ⟨Q,_,hq⟩ := InverseScale.inverse_top hd' hm G hα hα1 hP
  let G' := holderBudget (inverseBudget G I) P Q
  refine ⟨G',?_⟩
  intro Ω k C ell Λ ν R b F Y hs hbi hraw hdelta
  obtain ⟨U,X,_,he,⟨V⟩⟩ := h Y hs hbi hraw
  have hf : ∀ j i, Variation m ((X.mesh j).T i).refCell α
      (P * diam ((X.mesh j).T i).cell ^ ((m:ℝ)+α)) ((X.mesh j).T i).forward := by
    rw [he]
    intro j i
    refine normal_top (Y.mesh j) i hα hW hK (FixedChart.cell_diameter_pos hd' (Y.mesh j) i)
      (hscale (Y.mesh j) (hs j) (hbi j) i) ⟨?_,hdelta j i⟩
    intro x hx
    let u := Y.regular j i
    exact u.regular.contDiffAt (u.neighborhood_open.mem_nhds (u.contains hx))
  let N := V.complete I (hi X.mesh V X.small)
  have hN : Nonempty (NormalizedHolderMaps X.mesh m α G') := by
    refine ⟨⟨reserveHolder N P Q,?_,?_⟩⟩
    · intro j i x hx y hy
      exact ((hf j i).bound x hx y hy).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg diam_nonneg _))
          (Real.rpow_nonneg dist_nonneg _))
    · intro j i x hx y hy
      exact (hq X.mesh V X.small j i (hf j i) x hx y hy).trans
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg diam_nonneg _))
          (Real.rpow_nonneg dist_nonneg _))
  rw [he] at hN
  obtain ⟨Z⟩ := hN
  have hu : ∀ j, U.stage j = .mapped Ω (normal (Y.mesh j)) := by
    intro j
    rw [X.stage j,he]
  exact ⟨U,Y.normalWith G' Z.toNormalizedRegularMaps ht U hu,rfl,rfl,Y.small,⟨Z⟩⟩

end RitzPk.Completion.Public.RegularPhysical
