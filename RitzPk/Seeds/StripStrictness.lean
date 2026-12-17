import RitzPk.Seeds.PhysicalStripPair

/-! Strictness of the *actual* vertical-energy strip minimization. A
vanishing directional derivative on a full-dimensional cell is a
polynomial identity. Bottom and whole-diagonal data kill its remaining
vertical constants. No short-side data are imposed on variations. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory Polynomial
open scoped ContDiff

/-- General directional energy kernel on a genuine compact cell. -/
theorem directional_zero_of_cellEnergy_zero {d k : ℕ} {p : E d → ℝ}
    (hp : p ∈ totalDegreeSpace d k) (v : E d) {S : Set (E d)}
    (hS : IsCompact S) (hne : (interior S).Nonempty)
    (hz : (∫ x in S, directional v p x * directional v p x)=0) :
    directional v p=0 := by
  have hm:=directional_totalDegree_mem v hp
  have hc:Continuous (directional v p):=(totalDegree_contDiff hm).continuous
  have hi:IntegrableOn (fun x=>directional v p x*directional v p x) S :=
    (hc.mul hc).continuousOn.integrableOn_compact hS
  have hae:=(integral_eq_zero_iff_of_nonneg (fun x:E d=>mul_self_nonneg (directional v p x)) hi).mp hz
  apply totalDegree_eq_of_ae_eq_on_cell hm (show (0:E d→ℝ)∈totalDegreeSpace d 0 from (totalDegreeSpace d 0).zero_mem)
    hS.isClosed.measurableSet hne
  filter_upwards [hae] with x hx
  exact (mul_eq_zero.mp hx).elim id id

namespace Strip

/-- Literal coordinate descriptions, including every closed edge. -/
theorem lower_mem_iff (x : Plane) : x∈lowerTriangle ↔
    (0≤x 0 ∧ x 0≤1) ∧ (0≤x 1 ∧ x 1≤1-x 0) := by
  unfold lowerTriangle physicalRegion
  constructor
  · rintro ⟨⟨t,r⟩,hz,rfl⟩
    simpa [region] using hz
  · intro hx
    refine ⟨(x 0,x 1),hx,?_⟩
    rw [toProd_symm_apply]
    ext i; fin_cases i <;> rfl

theorem upper_mem_iff (x : Plane) : x∈upperTriangle ↔
    (0≤x 0 ∧ x 0≤1) ∧ (1-x 0≤x 1 ∧ x 1≤1) := by
  unfold upperTriangle physicalRegion
  constructor
  · rintro ⟨⟨t,r⟩,hz,rfl⟩
    simpa [region] using hz
  · intro hx
    refine ⟨(x 0,x 1),hx,?_⟩
    rw [toProd_symm_apply]
    ext i; fin_cases i <;> rfl

def lowerOpen : Set Plane := {x | 0<x 0 ∧ x 0<1 ∧ 0<x 1 ∧ x 1<1-x 0}
def upperOpen : Set Plane := {x | 0<x 0 ∧ x 0<1 ∧ 1-x 0<x 1 ∧ x 1<1}

theorem lowerOpen_isOpen : IsOpen lowerOpen := by
  have h₀:Continuous (fun x:Plane=>x 0):=by fun_prop
  have h₁:Continuous (fun x:Plane=>x 1):=by fun_prop
  exact (isOpen_lt continuous_const h₀).inter ((isOpen_lt h₀ continuous_const).inter
    ((isOpen_lt continuous_const h₁).inter (isOpen_lt h₁ (continuous_const.sub h₀))))

theorem upperOpen_isOpen : IsOpen upperOpen := by
  have h₀:Continuous (fun x:Plane=>x 0):=by fun_prop
  have h₁:Continuous (fun x:Plane=>x 1):=by fun_prop
  exact (isOpen_lt continuous_const h₀).inter ((isOpen_lt h₀ continuous_const).inter
    ((isOpen_lt (continuous_const.sub h₀) h₁).inter (isOpen_lt h₁ continuous_const)))

theorem lowerOpen_subset : lowerOpen⊆lowerTriangle := by
  intro x hx
  exact (lower_mem_iff x).mpr ⟨⟨hx.1.le,hx.2.1.le⟩,⟨hx.2.2.1.le,hx.2.2.2.le⟩⟩

theorem upperOpen_subset : upperOpen⊆upperTriangle := by
  intro x hx
  exact (upper_mem_iff x).mpr ⟨⟨hx.1.le,hx.2.1.le⟩,⟨hx.2.2.1.le,hx.2.2.2.le⟩⟩

theorem lowerOpen_nonempty : lowerOpen.Nonempty := ⟨point (1/4) (1/4),by norm_num [lowerOpen]⟩
theorem upperOpen_nonempty : upperOpen.Nonempty := ⟨point (3/4) (3/4),by norm_num [upperOpen]⟩

theorem lower_interior_nonempty : (interior lowerTriangle).Nonempty :=
  lowerOpen_nonempty.mono (interior_maximal lowerOpen_subset lowerOpen_isOpen)
theorem upper_interior_nonempty : (interior upperTriangle).Nonempty :=
  upperOpen_nonempty.mono (interior_maximal upperOpen_subset upperOpen_isOpen)

theorem point_coordinates (x : Plane) : point (x 0) (x 1)=x := by ext i; fin_cases i <;> rfl

/-- The normal energy on the full bottom-zero, diagonally matched space
has trivial kernel. The conclusion concerns entire polynomial functions. -/
theorem normalPair_zero_fields {k : ℕ} (V : Field k) (h : normalPair V V=0) :
    V.lower.val=0 ∧ V.upper.val=0 := by
  let L:=∫ x in lowerTriangle,normalDerivative V.lower.val x*normalDerivative V.lower.val x
  let U:=∫ x in upperTriangle,normalDerivative V.upper.val x*normalDerivative V.upper.val x
  have hL:0≤L:=integral_nonneg (fun _=>mul_self_nonneg _)
  have hU:0≤U:=integral_nonneg (fun _=>mul_self_nonneg _)
  change L+U=0 at h
  have hzL:L=0:=by linarith
  have hzU:U=0:=by linarith
  have hdl:normalDerivative V.lower.val=0 :=
    directional_zero_of_cellEnergy_zero V.lower.property vertical lower_compact lower_interior_nonempty hzL
  have hdu:normalDerivative V.upper.val=0 :=
    directional_zero_of_cellEnergy_zero V.upper.property vertical upper_compact upper_interior_nonempty hzU
  have hl : V.lower.val=0 := by
    apply totalDegree_eq_zero_of_eqOn_open V.lower.property lowerOpen_isOpen lowerOpen_nonempty
    intro x hx
    have hm: x 0∈Icc (0:ℝ) 1:=⟨hx.1.le,hx.2.1.le⟩
    have hi:=normal_fibre_integral (totalDegree_contDiff V.lower.property) (x 0) 0 (x 1) hx.2.2.1.le
    rw [hdl,V.bottom _ hm,point_coordinates] at hi
    simpa using hi.symm
  have hu : V.upper.val=0 := by
    apply totalDegree_eq_zero_of_eqOn_open V.upper.property upperOpen_isOpen upperOpen_nonempty
    intro x hx
    have hm:x 0∈Icc (0:ℝ) 1:=⟨hx.1.le,hx.2.1.le⟩
    have hd:=V.diagonal _ hm
    rw [hl] at hd
    have hi:=normal_fibre_integral (totalDegree_contDiff V.upper.property) (x 0) (1-x 0) (x 1) hx.2.2.1.le
    rw [hdu,← hd,point_coordinates] at hi
    simpa using hi.symm
  exact ⟨hl,hu⟩

/-- Exact uniqueness on the original unrefined full two-cell strip. -/
theorem calibrated_unique {k : ℕ} (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k)
    (V : Field k) (ht : V.top=q) (he : normalPair V V=exactPair k q q) :
    V=calibratedField k hk q hq := by
  let U:=calibratedField k hk q hq
  have hUU:normalPair U U=exactPair k q q:=by
    rw [show U=calibratedField k hk q hq from rfl,calibrated_normalPair hk q hq,calibrated_top]
  have hUV:normalPair U V=exactPair k q q:=by
    rw [show U=calibratedField k hk q hq from rfl,calibrated_normalPair hk q hq,ht]
  have hd:normalPair (V.sub U) (V.sub U)=0:=by
    rw [normalPair_sub_left,normalPair_symm V (V.sub U),normalPair_symm U (V.sub U),
      normalPair_sub_left,normalPair_sub_left,normalPair_symm V U,hUU,hUV,he]
    ring
  obtain ⟨hl,hu⟩:=normalPair_zero_fields (V.sub U) hd
  have h₁:V.lower=U.lower:=by
    apply Subtype.ext
    exact sub_eq_zero.mp hl
  have h₂:V.upper=U.upper:=by
    apply Subtype.ext
    exact sub_eq_zero.mp hu
  have extFields (A B : Field k) (hl : A.lower = B.lower) (hu : A.upper = B.upper) :
      A = B := by
    cases A
    cases B
    exact Field.mk.injEq .. |>.mpr ⟨hl,hu⟩
  exact extFields V U h₁ h₂

/-- Positivity of the exact polynomial norm also follows from its
actual physical realization. Thus it does not depend on an additional
strict integral positivity assumption. -/
theorem exactPair_zero_iff {k : ℕ} (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) :
    exactPair k q q=0 ↔ q=0 := by
  constructor
  · intro he
    let U:=calibratedField k hk q hq
    have hU:normalPair U U=0:=by
      rw [show U=calibratedField k hk q hq from rfl,calibrated_normalPair hk q hq,calibrated_top,he]
    have h:= (normalPair_zero_fields U hU).2
    apply Polynomial.eq_of_infinite_eval_eq
    apply Set.infinite_univ.mono
    intro t _
    have ht:=U.top_eval t
    rw [show U.top=q from calibrated_top k hk q hq,h] at ht
    simpa using ht
  · rintro rfl; simp [exactPair,moment]

/-- Sharp equality case for the endpoint representer. -/
theorem endpointProfile_eq_case {k : ℕ} (hk : 0<k) (q : Polynomial ℝ) (hq : q.natDegree≤k) :
    exactPair k q q=(q.eval 0)^2/((k:ℝ)*(k+1:ℝ)) ↔
      q=C (q.eval 0)*endpointProfile k := by
  let v:=q-C (q.eval 0)*endpointProfile k
  have hv:v.natDegree≤k:=by
    apply (Polynomial.natDegree_sub_le _ _).trans
    apply max_le hq
    exact (Polynomial.natDegree_C_mul_le _ _).trans (endpointProfile_degree k hk)
  have he:=endpointProfile_defect k hk q hq
  change exactPair k v v=_ at he
  constructor
  · intro h
    have hz:exactPair k v v=0:=by rw [he,h,sub_self]
    exact sub_eq_zero.mp ((exactPair_zero_iff hk v hv).mp hz)
  · intro h
    have hz:v=0:=sub_eq_zero.mpr h
    have hz':exactPair k v v=0:=(exactPair_zero_iff hk v hv).mpr hz
    linarith only [he,hz']

end Strip
end RitzPk
