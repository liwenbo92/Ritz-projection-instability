import RitzPk.Seeds.PhysicalPacketPacking

/-! The literal positive parts of coordinate excess give the exact
max-norm distance to the projected box. The finite maximum here is
built recursively to avoid any noncomputable choice of a maximizing
coordinate in the definition of the thickness function. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.PacketPacking
open Set
open scoped BigOperators

/-- Maximum of zero and the values on all n coordinates. -/
def maxZero : (n : ℕ) → (Fin n→ℝ) → ℝ
  | 0, _ => 0
  | n+1, f => max (maxZero n (fun i=>f i.castSucc)) (f (Fin.last n))

theorem maxZero_nonneg (n : ℕ) (f : Fin n→ℝ) : 0 ≤ maxZero n f := by
  induction n with
  | zero => simp [maxZero]
  | succ n ih => exact (ih _).trans (le_max_left _ _)

theorem le_maxZero (n : ℕ) (f : Fin n→ℝ) (j : Fin n) : f j ≤ maxZero n f := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.lastCases ?_ (fun i=>?_) j
    · exact le_max_right _ _
    · exact (ih (fun i=>f i.castSucc) i).trans (le_max_left _ _)

theorem maxZero_le (n : ℕ) (f : Fin n→ℝ) (c : ℝ) (hc : 0≤c)
    (hf : ∀ j,f j≤c) : maxZero n f≤c := by
  induction n with
  | zero => exact hc
  | succ n ih => exact max_le (ih _ (fun i=>hf i.castSucc)) (hf (Fin.last n))

theorem continuous_maxZero {Z : Type*} [TopologicalSpace Z] (n : ℕ) (f : Fin n→Z→ℝ)
    (hf : ∀ j,Continuous (f j)) : Continuous (fun z=>maxZero n (fun j=>f j z)) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (ih (fun i=>f i.castSucc) (fun i=>hf i.castSucc)).max (hf (Fin.last n))

def coordinateExcess (p M : ℕ) (i : Fin (childCount p M)) (z : Fin (p+1)→ℝ) (j : Fin (p+1)) : ℝ :=
  |z j-(if j=0 then center p M i else 0)|-projectedWidth p M j

def boxExcess (p M : ℕ) (i : Fin (childCount p M)) (z : Fin (p+1)→ℝ) : ℝ :=
  maxZero (p+1) (coordinateExcess p M i z)

theorem boxExcess_le_iff {p M : ℕ} (i : Fin (childCount p M)) (z : Fin (p+1)→ℝ) (r : ℝ) (hr : 0≤r) :
    boxExcess p M i z≤r ↔ z∈projectedBox p M i r := by
  constructor
  · intro h j
    have he := (le_maxZero _ (coordinateExcess p M i z) j).trans h
    change coordinateExcess p M i z j≤r at he
    exact sub_le_iff_le_add'.mp he
  · intro h
    exact maxZero_le _ _ r hr (fun j=>sub_le_iff_le_add'.mpr (h j))

theorem boxExcess_continuous (p M : ℕ) (i : Fin (childCount p M)) : Continuous (boxExcess p M i) := by
  apply continuous_maxZero
  intro j
  unfold coordinateExcess
  fun_prop

/-- Coordinate clipping attains the distance and every other point in
that box is at least that far away in maximum norm. Thus this is the
source's actual max-distance formula, not a replacement L1 taper. -/
def clippedPoint (p M : ℕ) (i : Fin (childCount p M)) (z : Fin (p+1)→ℝ) : Fin (p+1)→ℝ :=
  fun j=> let c:=if j=0 then center p M i else 0
          c+ScaleCompression.clamp (projectedWidth p M j) (z j-c)

theorem projectedWidth_nonneg (p M : ℕ) (j : Fin (p+1)) : 0≤projectedWidth p M j := by
  unfold projectedWidth halfWidth scale; split_ifs <;> positivity

theorem clippedPoint_mem (p M : ℕ) (i : Fin (childCount p M)) (z : Fin (p+1)→ℝ) :
    clippedPoint p M i z∈projectedBox p M i 0 := by
  intro j
  have h := projectedWidth_nonneg p M j
  unfold clippedPoint ScaleCompression.clamp
  dsimp only
  rw [add_sub_cancel_left,add_zero,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

theorem clippedPoint_gap (p M : ℕ) (i : Fin (childCount p M)) (z : Fin (p+1)→ℝ) (j : Fin (p+1)) :
    |z j-clippedPoint p M i z j|=max 0 (coordinateExcess p M i z j) := by
  let c:=if j=0 then center p M i else 0
  let b:=projectedWidth p M j
  have hb : 0≤b:=projectedWidth_nonneg p M j
  change |z j-(c+ScaleCompression.clamp b (z j-c))|=max 0 (|z j-c|-b)
  by_cases h₁ : z j-c≤ -b
  · rw [ScaleCompression.clamp_below hb h₁,abs_of_nonpos (by linarith : z j-c≤0),abs_of_nonpos (by linarith : z j-(c+ -b)≤0),max_eq_right (by linarith)]
    ring
  · by_cases h₂ : z j-c≤b
    · rw [ScaleCompression.clamp_of_mem (by linarith : -b≤z j-c) h₂,
        show z j-(c+(z j-c))=0 by ring,abs_zero,max_eq_left (by have he:=abs_le.mpr ⟨by linarith,h₂⟩; linarith)]
    · rw [ScaleCompression.clamp_above hb (by linarith : b≤z j-c),abs_of_nonneg (by linarith : 0≤z j-c),abs_of_nonneg (by linarith : 0≤z j-(c+b)),max_eq_right (by linarith)]
      ring

theorem boxExcess_attained (p M : ℕ) (i : Fin (childCount p M)) (z : Fin (p+1)→ℝ) :
    maxZero (p+1) (fun j=>|z j-clippedPoint p M i z j|)=boxExcess p M i z := by
  apply le_antisymm
  · apply maxZero_le _ _ _ (maxZero_nonneg _ _)
    intro j; rw [clippedPoint_gap]
    exact max_le (maxZero_nonneg _ _) (le_maxZero _ (coordinateExcess p M i z) j)
  · apply maxZero_le _ _ _ (maxZero_nonneg _ _)
    intro j
    have h:=le_maxZero (p+1) (fun j=>|z j-clippedPoint p M i z j|) j
    rw [clippedPoint_gap] at h
    exact (le_max_right 0 _).trans h

theorem boxExcess_lower (p M : ℕ) (i : Fin (childCount p M)) (z v : Fin (p+1)→ℝ)
    (hv : v∈projectedBox p M i 0) : boxExcess p M i z ≤ maxZero (p+1) (fun j=>|z j-v j|) := by
  apply maxZero_le _ _ _ (maxZero_nonneg _ _)
  intro j
  let c:=if j=0 then center p M i else 0
  have h : |v j-c|≤projectedWidth p M j := by simpa [c] using hv j
  have htri := abs_add_le (z j-v j) (v j-c)
  rw [show z j-v j+(v j-c)=z j-c by ring] at htri
  change |z j-c|-projectedWidth p M j≤_
  exact (show |z j-c|-projectedWidth p M j≤|z j-v j| by linarith).trans (le_maxZero _ (fun i => |z i-v i|) j)

def bump (p M : ℕ) (i : Fin (childCount p M)) (z : Fin (p+1)→ℝ) : ℝ :=
  max 0 (1-boxExcess p M i z/(2*scale M))

theorem bump_nonneg (p M : ℕ) (i : Fin (childCount p M)) (z : Fin (p+1)→ℝ) : 0≤bump p M i z := le_max_left _ _

theorem bump_le_one (p M : ℕ) (i : Fin (childCount p M)) (z : Fin (p+1)→ℝ) : bump p M i z≤1 := by
  unfold bump
  have h : 0≤boxExcess p M i z/(2*scale M) := div_nonneg (maxZero_nonneg _ _) (by unfold scale; positivity)
  exact max_le zero_le_one (by linarith)

theorem bump_continuous (p M : ℕ) (i : Fin (childCount p M)) : Continuous (bump p M i) := by
  unfold bump; exact continuous_const.max (continuous_const.sub ((boxExcess_continuous p M i).div_const _))

theorem bump_eq_one (p M : ℕ) (i : Fin (childCount p M)) (z : Fin (p+1)→ℝ) (hz : z∈projectedBox p M i 0) : bump p M i z=1 := by
  have he : boxExcess p M i z=0 := le_antisymm ((boxExcess_le_iff i z 0 le_rfl).mpr hz) (maxZero_nonneg _ _)
  simp [bump,he]

theorem bump_pos_mem {p M : ℕ} (hM : 0<M) (i : Fin (childCount p M)) (z : Fin (p+1)→ℝ)
    (h : 0<bump p M i z) : z∈projectedBox p M i (2*scale M) := by
  have ht : 0<2*scale M := by unfold scale; positivity
  have he : 0<1-boxExcess p M i z/(2*scale M) := by
    unfold bump at h
    exact lt_of_not_ge (fun h' => (not_lt_of_ge (max_le le_rfl h')) h)
  have hr : boxExcess p M i z<2*scale M := (div_lt_one ht).mp (by linarith)
  exact (boxExcess_le_iff i z _ ht.le).mp hr.le

theorem bump_disjoint {p M : ℕ} (hM : 0<M) (i j : Fin (childCount p M)) (hij : i≠j)
    (z : Fin (p+1)→ℝ) (hi : 0<bump p M i z) : bump p M j z=0 := by
  apply le_antisymm _ (bump_nonneg p M j z)
  by_contra! hj
  exact Set.disjoint_left.mp (expanded_disjoint hM hij) (bump_pos_mem hM i z hi) (bump_pos_mem hM j z hj)

/-- The actual thickness on the tangential coordinates has the
complete child-box value and admits the compression homeomorphism. -/
def packedThickness (p M : ℕ) (a₀ : ℝ) : (Fin (p+1)→ℝ)→ℝ := thickness a₀ (scale M) (bump p M)

theorem packedThickness_bounds {p M : ℕ} (hM : 0<M) (a₀ : ℝ) (ha : 0<a₀) (z : Fin (p+1)→ℝ) :
    scale M*a₀≤packedThickness p M a₀ z ∧ packedThickness p M a₀ z≤a₀ := by
  have ht : 0<scale M := by unfold scale; positivity
  have ht' : scale M≤1 := by unfold scale; exact inv_le_one_of_one_le₀ (by exact_mod_cast hM)
  exact thickness_bounds a₀ _ _ ha ht ht' (bump_nonneg _ _) (bump_le_one _ _) (bump_disjoint hM) z

theorem packedThickness_on_child {p M : ℕ} (hM : 0<M) (a₀ : ℝ) (i : Fin (childCount p M)) (z : Fin (p+1)→ℝ)
    (hz : z∈projectedBox p M i 0) : packedThickness p M a₀ z=scale M*a₀ :=
  thickness_on_child a₀ _ _ (bump_disjoint hM) i z (bump_eq_one _ _ _ _ hz)

theorem packedThickness_continuous (p M : ℕ) (a₀ : ℝ) : Continuous (packedThickness p M a₀) := by
  unfold packedThickness thickness
  exact continuous_const.mul (continuous_const.sub (continuous_const.mul (continuous_finset_sum _ fun i _ => bump_continuous p M i)))

def packedCompression {p M : ℕ} (hM : 0<M) (a₀ h : ℝ) (ha : 0<a₀) (hh : 0<h) (hh' : h≤1) :
    ((Fin (p+1)→ℝ)×ℝ) ≃ₜ ((Fin (p+1)→ℝ)×ℝ) :=
  ScaleCompression.fibreHomeomorph (packedThickness p M a₀)
    (fun z => (by unfold scale; positivity : 0 ≤ scale M*a₀).trans (packedThickness_bounds hM a₀ ha z).1)
    (packedThickness_continuous p M a₀) h hh hh'

end RitzPk.PacketPacking
