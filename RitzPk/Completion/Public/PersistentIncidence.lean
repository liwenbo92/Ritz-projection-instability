import RitzPk.Completion.Geometry.PlateauHistory
import RitzPk.Completion.Public.ProxyIncidentData
import RitzPk.Completion.Public.IncidentLayer
import RitzPk.Completion.Geometry.FixedChartOrder
import RitzPk.Completion.Geometry.FixedChartBounds
import RitzPk.Completion.Geometry.LayerCount
import RitzPk.Completion.Geometry.BoundaryTube
import RitzPk.Completion.Geometry.HeightBestSelection
import RitzPk.Completion.Public.FixedRealizations

/-!
# Fixed-map boundary incidence survives persistent replacement

It suffices to check affinity on boundary-free simplices of the original
ordered grids. No uniform lower diameter is imposed on interior insertions.
The hypothesis concerns a single fixed finite realization before the degree.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set Filter Metric MeasureTheory
open RitzPk.Completion.Geometry PersistentReference
open scoped Classical Topology ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- A condition only on restrictions of the original charts. No mesh
histories, count estimates or approximation properties are supplied. -/
def GridAffinity (R : FixedRealization Ω) (O : Order R.mesh) (N : ℕ) : Prop :=
  ∀ n, N ≤ n → ∀ (p : Fin R.mesh.n)
    (q : OrderedGridCellLabel d (2^n) (pow_pos (by norm_num) n)),
    let b := Grid.bases R.mesh O p (2^n) (pow_pos (by norm_num) n) q
    (∀ a, (R.mesh.T p).forward (b a) ∉ frontier (Ω : Set (E d))) →
      ∃ A : E d →ᵃ[ℝ] E d, EqOn (R.mesh.T p).forward A (affineBasisHull b)

namespace GridAffinity
variable {R : FixedRealization Ω} {O : Order R.mesh} {N : ℕ}
  {M : MappedMesh Ω} {U : Order M} {n : ℕ}

theorem vertex (h : GridAffinity R O N) (hn : N ≤ n)
    (he : Plateau.Exterior R O M U n) {i : Fin M.n} (hi : ¬ M.WholeMapAffine i) :
    ∃ a, (M.T i).forward (M.vertices i a) ∈ frontier (Ω : Set (E d)) := by
  obtain ⟨p,q,hf,hb⟩ := he i hi
  by_contra! hnone
  have hno (a) : (R.mesh.T p).forward
      (Grid.bases R.mesh O p (2^n) (pow_pos (by norm_num) n) q a) ∉
        frontier (Ω : Set (E d)) := by
    unfold Grid.bases
    rw [← hb,← hf,orderedReferenceBasis_apply]
    exact hnone _
  obtain ⟨A,hA⟩ := h n hn p q hno
  apply hi
  refine ⟨A,?_⟩
  rw [hf,← orderedReferenceBasis_hull M U i,hb]
  exact hA

theorem ready (h : GridAffinity R O N) (I : Grid.InitialReservoir R) (l : ℕ) :
    Plateau.Ready O I (N+l) 0 := by
  intro j _ M U he i hi
  by_contra hn
  obtain ⟨a,ha⟩ := h.vertex (by omega : N ≤ N+l+j) he hn
  rw [Ω.isOpen.frontier_eq] at ha
  exact ha.2 (I.support_inside (hi (FixedChart.physicalVertex_mem M i a)))

local instance incidenceFintype (N : ℕ) (hN : 0 < N) :
    Fintype (OrderedGridCellLabel d N hN) := by
  unfold OrderedGridCellLabel
  exact Fintype.ofFinite _

/-- The grid bound is used only on surviving nonaffine pieces. -/
theorem survivor_bound (hd : 0 < d) (R : FixedRealization Ω) (O : Order R.mesh) :
    ∃ a : ℝ, 0 < a ∧ ∀ n (M : MappedMesh Ω) (U : Order M),
      Plateau.Exterior R O M U n → ∀ i, ¬ M.WholeMapAffine i →
        a * heightScale n ≤ diam (M.T i).cell := by
  obtain ⟨a,b,κ,ha,_,_,hs⟩ := Grid.physical_bounds hd R O
  refine ⟨a,ha,?_⟩
  intro n M U he i hi
  obtain ⟨p,q,hf,hb⟩ := he i hi
  let r : ℕ := 2^n
  have hr : 0 < r := pow_pos (by norm_num) n
  let t : Grid.Index R.mesh O r hr :=
    ⟨p,basisTopIndex (Grid.bases R.mesh O p r hr)
      (macroGridBases_inter (orderedReferenceBasis R.mesh O p) r hr) q⟩
  have href : (M.T i).refCell = Grid.carrier R.mesh O r hr t := by
    rw [← orderedReferenceBasis_hull M U i,hb]
    change affineBasisHull (Grid.bases R.mesh O p r hr q) =
      simplicialTopCellHull (Grid.referenceMesh R.mesh O p r hr).complex
        (basisTopIndex (Grid.bases R.mesh O p r hr)
          (macroGridBases_inter (orderedReferenceBasis R.mesh O p) r hr) q)
    erw [basisTopIndex_hull] <;> rfl
  have hcell : (M.T i).cell = (Grid.cell R.mesh O r hr t).cell := by
    rw [← FixedChart.forward_image M i,hf,href] <;> rfl
  rw [hcell]
  have heq : heightScale n = (r : ℝ)⁻¹ := by
    simp only [r,heightScale,Nat.cast_pow,Nat.cast_ofNat,inv_pow,one_div]
  rw [heq]
  exact (hs r hr t).1

theorem layer (h : GridAffinity R O N) (hd : 2 ≤ d)
    (hv : LinearLayerVolume Ω) (l : ℕ) {b κ : ℝ} (hb : 0 < b) (hκ : 0 < κ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (level : ℕ → ℕ), StrictMono level →
      ∀ M : ℕ → MappedMesh Ω, (∀ J, (M J).maxDiameter ≤ b * heightScale (level J)) →
        (∀ J, (M J).ShapeBound κ) →
        (∀ J, ∃ U : Order (M J), Plateau.Exterior R O (M J) U (N+l+level J)) →
        ∃ L : BoundaryLayerGeometry M, L.constant ≤ A := by
  obtain ⟨a,ha,hs⟩ := survivor_bound (by omega : 0 < d) R O
  let t := a*heightScale (N+l)/b
  have ht : 0 < t := div_pos (mul_pos ha (heightScale_pos _)) hb
  obtain ⟨V,hV,hvol⟩ := hv
  obtain ⟨C,hC,hcount⟩ := layer_count hd ht hκ
  let A := max (C*V) V
  have hA : 0 < A := hV.trans_le (le_max_right _ _)
  refine ⟨A,hA,?_⟩
  intro level hm M hmax hshape he
  have hpos (J : ℕ) := (FixedChart.diameters_pos (by omega : 0 < d) (M J)).2
  have hver (J : ℕ) (i : Fin (M J).n) (hi : ¬ (M J).WholeMapAffine i) :
      ∃ a, ((M J).T i).forward ((M J).vertices i a) ∈ frontier (Ω : Set (E d)) := by
    obtain ⟨U,hU⟩ := he J
    exact h.vertex (by omega : N ≤ N+l+level J) hU hi
  have hnear (J : ℕ) (i : Fin (M J).n) (hi : ¬ (M J).WholeMapAffine i)
      (x : E d) (hx : x ∈ ((M J).T i).cell) :
      ∃ z ∈ frontier (Ω : Set (E d)), dist x z ≤ diam ((M J).T i).cell := by
    obtain ⟨v,hv'⟩ := hver J i hi
    exact ⟨_,hv',dist_le_diam_of_mem ((M J).T i).compactCell.isBounded hx
      (FixedChart.physicalVertex_mem (M J) i v)⟩
  have hvol' (J : ℕ) :
      (volume (⋃ i ∈ nonaffineCells (M J), ((M J).T i).cell)).toReal ≤ V*(M J).maxDiameter := by
    apply hvol _ (hpos J)
    · intro x hx
      obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp hx
      rw [(M J).cover]
      exact mem_iUnion.mpr ⟨i,hi⟩
    · intro x hx
      obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
      obtain ⟨z,hz,hz'⟩ := hnear J i (IncidentLayer.mem_nonaffine.mp hi) x hxi
      exact ⟨z,hz,hz'.trans (FixedChart.cell_diameter_bounds (M J) i).2⟩
  refine ⟨{
    constant := A
    positive := hA
    boundaryVertex := hver
    ownDiameterLayer := ?_
    countBound := ?_
    volumeBound := fun J _ => (hvol' J).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hpos J).le)
    eventuallyAffine := ?_ },le_rfl⟩
  · intro J i hi x hx
    obtain ⟨z,hz,hzx⟩ := hnear J i hi x hx
    exact (infDist_le_dist_of_mem hz).trans hzx
  · intro J _
    obtain ⟨U,hU⟩ := he J
    refine (hcount _ _ (hpos J) ?_ (hshape J) V (hvol' J)).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (hpos J).le _))
    intro i hi
    refine le_trans (mul_le_mul_of_nonneg_left (hmax J) ht.le) (le_trans ?_
      (hs _ _ U hU i (IncidentLayer.mem_nonaffine.mp hi)))
    unfold t heightScale
    simp only [pow_add]
    apply le_of_eq
    field_simp [hb.ne'] <;> ring
  · intro K hK hsub
    obtain ⟨r,hr,hball⟩ := hK.exists_cthickening_subset_open Ω.isOpen hsub
    have htend : Tendsto (fun j => b * heightScale (level j)) atTop (𝓝 0) := by
      simpa only [mul_zero] using! (heightScale_tendsto_zero.comp hm.tendsto_atTop).const_mul b
    filter_upwards [htend.eventually (Iio_mem_nhds hr)] with J hJ i hi
    obtain ⟨x,hx,hxK⟩ := Set.nonempty_iff_ne_empty.mpr hi
    by_contra hn
    obtain ⟨z,hz,hz'⟩ := hnear J i hn x hx
    have hz₀ : dist z x ≤ r := by
      rw [dist_comm]
      exact hz'.trans ((FixedChart.cell_diameter_bounds (M J) i).2.trans
        ((hmax J).trans (show b * heightScale (level J) < r from hJ).le))
    rw [Ω.isOpen.frontier_eq] at hz
    exact hz.2 (hball (mem_cthickening_of_dist_le z x r K hxK hz₀))

/-- All analytic and insertion conclusions for a given fixed grid. -/
theorem strong (h : GridAffinity R O N) (hd : 2 ≤ d) (hv : LinearLayerVolume Ω)
    (k : ℕ) (hk : 1 ≤ k) (ell : ℝ) (hell : 0 < ell) :
    ∃ A : ℝ, 0 < A ∧ StrongTheorem Ω k hd .nonnegative ell
      (fun C Λ ν F => ∃ X : FixedFamilyExtras R k hd C ell Λ ν F,
        ∃ L : BoundaryLayerGeometry X.mesh, L.constant ≤ A) := by
  obtain ⟨l,I,hinit⟩ := Plateau.reservoir (by omega : 0 < d) R O N
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  obtain ⟨C,κref,hκref,hproduce⟩ :=
    Geometry.PersistentFixed.plateau_histories hd R O I (N+l) 0 hinit (h.ready I l) S hk
  obtain ⟨A,hA,hL⟩ := h.layer hd hv l C.b_pos C.shape_pos
  refine ⟨A,hA,C.structural,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨W⟩ := RitzPk.Completion.PersistentFixed.clock_exists C Λ ν hΛ hν 0
  obtain ⟨H,he,raw,hsame,hshape⟩ :=
    hproduce W.level W.strictly_increasing (W.level_positive 0) (W.level_ready 0)
  obtain ⟨F,hF⟩ := RitzPk.Completion.PersistentFixed.History.strongFamily
    W H hd ell hell hΛ hν
  let Y : RitzPk.Completion.PersistentFixed.Selected R k C 0 hd ell Λ ν :=
    ⟨W,H,F,hF⟩
  have hconv := Y.convergence_of_raw raw hsame hκref hshape hk
  exact ⟨F,{
    mesh := H.mesh
    stage := hF
    unchanged := H.unchanged
    referenceRefinement := fun J => H.refinement J k
    approximation := hconv.1
    gradientConvergence := hconv.2.1
    H01Convergence := hconv.2.2 },
    hL W.level W.strictly_increasing H.mesh H.maximum H.shape he⟩

end GridAffinity
end RitzPk.Completion.Public
