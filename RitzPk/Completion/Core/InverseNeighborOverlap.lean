import RitzPk.Completion.Core.InverseNeighborVolume
import RitzPk.Completion.Core.CoordinateNecessitySummation

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.InverseNeighbor
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set MeasureTheory Filter Metric
open Public CompatibleNodal CoordinateNecessity Geometry.Host
open scoped Classical BigOperators ENNReal NNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

def neighborSet (M : MappedMesh Ω) (t : Fin M.n) : Finset (Fin M.n) :=
  Finset.univ.filter (VertexNeighbors M t)

@[simp] theorem mem_neighborSet (M : MappedMesh Ω) (t i : Fin M.n) :
    i∈neighborSet M t ↔ VertexNeighbors M t i := by
  simp only [neighborSet,Finset.mem_filter,Finset.mem_univ,true_and]

theorem vertexNeighbors_symm (M : MappedMesh Ω) {t i : Fin M.n}
    (hi : VertexNeighbors M t i) : VertexNeighbors M i t := by
  obtain ⟨a,b,hab⟩ := hi
  exact ⟨b,a,hab.symm⟩

theorem star_eq_biUnion (M : MappedMesh Ω) (t : Fin M.n) :
    star M t=⋃ i∈neighborSet M t,(M.T i).cell := by
  ext x
  simp only [mem_star,mem_iUnion,mem_neighborSet,exists_prop]

theorem star_integral_eq_sum (M : MappedMesh Ω) (t : Fin M.n)
    (g : E d → ℝ≥0∞) :
    (∫⁻ x in star M t,g x)=∑ i∈neighborSet M t,∫⁻ x in (M.T i).cell,g x := by
  rw [star_eq_biUnion]
  apply lintegral_biUnion_finset₀
  · exact fun i _ j _ hij => M.aeDisjoint hij
  · exact fun i _ => (M.T i).compactCell.measurableSet.nullMeasurableSet

def neighborPackingConstant (d : ℕ) (c Q : ℝ) : ℝ :=
  1+((2*(1+Q))^d*(volume (ball (0:E d) 1)).toReal)*Q^d/c

theorem neighborPackingConstant_ge_one {c Q : ℝ} (hc : 0<c) (hQ : 1≤Q) :
    1≤neighborPackingConstant d c Q := by
  unfold neighborPackingConstant
  have h0 : 0≤((2*(1+Q))^d*(volume (ball (0:E d) 1)).toReal)*Q^d/c := by
    positivity
  linarith

/-- Only the members of s need a volume lower bound.  This precise
form is what allows the same argument to bound overlap columns. -/
theorem card_neighbor_selection_le
    (hd : 0<d) (M : MappedMesh Ω) (t : Fin M.n)
    (s : Finset (Fin M.n)) {c Q : ℝ} (hc : 0<c) (hQ : 1≤Q)
    (hrel : ∀ i∈s,VertexNeighbors M t i)
    (hsize : ∀ i∈s,diam (M.T t).cell/Q≤diam (M.T i).cell ∧
      diam (M.T i).cell≤Q*diam (M.T t).cell)
    (hvol : ∀ i∈s,c*(diam (M.T i).cell)^d≤(volume (M.T i).cell).toReal) :
    (s.card:ℝ)≤neighborPackingConstant d c Q := by
  let h : ℝ := diam (M.T t).cell
  have hh : 0<h := Geometry.FixedChart.cell_diameter_pos hd M t
  have hQ0 : 0<Q := zero_lt_one.trans_le hQ
  let z := physicalVertex M t ⟨0,Nat.zero_lt_succ d⟩
  have hz : z∈(M.T t).cell := physicalVertex_mem M t _
  let B := ball z (2*(1+Q)*h)
  have hB : volume B≠⊤ := isBounded_ball.measure_lt_top.ne
  have hsub : ∀ i∈s,(M.T i).cell⊆B := by
    intro i hi x hxi
    obtain ⟨v,hvt,hvi⟩ := neighbor_intersection M (hrel i hi)
    have hdist : dist x z≤(1+Q)*h := by
      calc
        _≤dist x v+dist v z := dist_triangle _ _ _
        _≤diam (M.T i).cell+h := add_le_add
          (dist_le_diam_of_mem (M.T i).compactCell.isBounded hxi hvi)
          (dist_le_diam_of_mem (M.T t).compactCell.isBounded hvt hz)
        _≤Q*h+h := add_le_add (hsize i hi).2 le_rfl
        _=(1+Q)*h := by ring
    exact hdist.trans_lt (by nlinarith [mul_pos hQ0 hh])
  have hsum : (∑ i∈s,(volume (M.T i).cell).toReal)≤(volume B).toReal := by
    have he := ENNReal.toReal_mono hB (selected_cell_volumes_le M s hsub)
    rwa [ENNReal.toReal_sum (fun i _ => (M.T i).compactCell.measure_lt_top.ne)] at he
  have hlower : (s.card:ℝ)*(c*(h/Q)^d)≤∑ i∈s,(volume (M.T i).cell).toReal := by
    calc
      _=∑ _i∈s,c*(h/Q)^d := by simp only [Finset.sum_const,nsmul_eq_mul]
      _≤_ := Finset.sum_le_sum (fun i hi =>
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hh.le hQ0.le)
          (hsize i hi).1 d) hc.le).trans (hvol i hi))
  have hball : (volume B).toReal=
      ((2*(1+Q))^d*(volume (ball (0:E d) 1)).toReal)*h^d := by
    dsimp only [B]
    rw [ball_volume_center,ball_volume_scale (by positivity : 0<2*(1+Q)*h),mul_pow]
    ring
  have hbound := hlower.trans hsum
  rw [hball,div_pow] at hbound
  have hp : 0<h^d := pow_pos hh d
  have hQp : 0<Q^d := pow_pos hQ0 d
  have hbound' := mul_le_mul_of_nonneg_right hbound hQp.le
  have he : ((s.card:ℝ)*(c*(h^d/Q^d)))*Q^d=(s.card:ℝ)*c*h^d := by
    field_simp [hQp.ne']
  rw [he] at hbound'
  have hcancel : (s.card:ℝ)*c≤
      ((2*(1+Q))^d*(volume (ball (0:E d) 1)).toReal)*Q^d := by
    apply (mul_le_mul_iff_left₀ hp).mp
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hbound'
  have hcard := (le_div_iff₀ hc).mpr hcancel
  unfold neighborPackingConstant
  linarith

/-- Reverse the original central-cell comparisons algebraically.  No
new local-comparability quantifier is asserted for an unselected cell. -/
theorem selected_neighbor_column_bound
    (hd : 0<d) (M : MappedMesh Ω) (s : Finset (Fin M.n))
    {c Q : ℝ} (hc : 0<c) (hQ : 1≤Q)
    (hsize : ∀ t∈s,∀ i,VertexNeighbors M t i →
      diam (M.T t).cell/Q≤diam (M.T i).cell ∧
      diam (M.T i).cell≤Q*diam (M.T t).cell)
    (hvol : ∀ t∈s,c*(diam (M.T t).cell)^d≤(volume (M.T t).cell).toReal)
    (i : Fin M.n) :
    ((s.filter (fun t => VertexNeighbors M t i)).card:ℝ)≤neighborPackingConstant d c Q := by
  have hQ0 : 0<Q := zero_lt_one.trans_le hQ
  apply card_neighbor_selection_le hd M i _ hc hQ
  · intro t ht
    exact vertexNeighbors_symm M (Finset.mem_filter.mp ht).2
  · intro t ht
    obtain ⟨hts,hti⟩ := Finset.mem_filter.mp ht
    obtain ⟨hlo,hup⟩ := hsize t hts i hti
    constructor
    · exact (div_le_iff₀ hQ0).mpr (by simpa only [mul_comm] using hup)
    · have he := (div_le_iff₀ hQ0).mp hlo
      simpa only [mul_comm] using he
  · intro t ht
    exact hvol t (Finset.mem_filter.mp ht).1

/-- Arbitrary nonnegative densities are summed over entire physical
stars.  The overlap constant is the actual geometric packing constant. -/
theorem selected_star_integrals_le
    (hd : 0<d) (M : MappedMesh Ω) (s : Finset (Fin M.n))
    {c Q : ℝ} (hc : 0<c) (hQ : 1≤Q)
    (hsize : ∀ t∈s,∀ i,VertexNeighbors M t i →
      diam (M.T t).cell/Q≤diam (M.T i).cell ∧
      diam (M.T i).cell≤Q*diam (M.T t).cell)
    (hvol : ∀ t∈s,c*(diam (M.T t).cell)^d≤(volume (M.T t).cell).toReal)
    (g : E d → ℝ≥0∞) :
    (∑ t∈s,∫⁻ x in star M t,g x)≤
      ENNReal.ofReal (neighborPackingConstant d c Q)*(∫⁻ x,g x) := by
  let N := neighborPackingConstant d c Q
  have hcard (i : Fin M.n) :
      ((s.filter (fun t => VertexNeighbors M t i)).card:ℝ≥0∞)≤ENNReal.ofReal N := by
    rw [← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_mono (selected_neighbor_column_bound hd M s hc hQ hsize hvol i)
  calc
    _=∑ i : Fin M.n,
        ((s.filter (fun t => VertexNeighbors M t i)).card:ℝ≥0∞)*
          (∫⁻ x in (M.T i).cell,g x) := by
      simp_rw [star_integral_eq_sum,neighborSet,Finset.sum_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul]
    _≤∑ i : Fin M.n,ENNReal.ofReal N*(∫⁻ x in (M.T i).cell,g x) :=
      Finset.sum_le_sum (fun i _ => mul_le_mul_right' (hcard i) _)
    _=ENNReal.ofReal N*(∑ i : Fin M.n,∫⁻ x in (M.T i).cell,g x) :=
      (Finset.mul_sum _ _ _).symm
    _≤ENNReal.ofReal N*(∫⁻ x,g x) := by
      apply mul_le_mul_left'
      simpa only [setLIntegral_univ] using selected_cell_integrals_le M Finset.univ g
        (show ∀ i∈Finset.univ,(M.T i).cell⊆univ from fun _ _ => subset_univ _)

end RitzPk.Completion.InverseNeighbor
