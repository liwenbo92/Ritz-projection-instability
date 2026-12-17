import RitzPk.Completion.HighDim.PacketTangentialTrial

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set RitzPk.AffineExpressions RitzPk.Completion.HighDim
open scoped BigOperators Classical

variable {p M : ℕ}

def trialNormalRadius (M : ℕ) (s : ℝ) : ℝ := max 0 ((1-|s|)/(1-2*scale M))

def trialNormalRadiusExpr (p M : ℕ) : Expr (Ambient p) :=
  .maximum (.const 0) (.scale (1-2*scale M)⁻¹ ((Expr.const 1).sub (sCoord p).abs))

@[simp] theorem trialNormalRadiusExpr_eval (p M : ℕ) (x : Ambient p) :
    (trialNormalRadiusExpr p M).eval x=trialNormalRadius M x.2 := by
  simp [trialNormalRadiusExpr,Expr.eval,trialNormalRadius,div_eq_mul_inv,mul_comm]

theorem trialNormalRadius_nonneg (M : ℕ) (s : ℝ) : 0 ≤ trialNormalRadius M s :=
  le_max_left _ _

theorem trialNormalRadius_wide (hp : 0 < p) (hlarge : 100*100^p < M)
    {s : ℝ} (hs : |s| ≤ 2*scale M) : 1 ≤ trialNormalRadius M s := by
  have hd : 0 < 1-2*scale M := by linarith [(scale_small_of_large hp hlarge).2.1]
  apply (show 1 ≤ (1-|s|)/(1-2*scale M) from
    (le_div_iff₀ hd).mpr (by linarith)).trans
  exact le_max_right _ _

theorem trialNormalRadius_zero (hp : 0 < p) (hlarge : 100*100^p < M)
    {s : ℝ} (hs : 1 ≤ |s|) : trialNormalRadius M s=0 := by
  have hd : 0 ≤ 1-2*scale M := by linarith [(scale_small_of_large hp hlarge).2.1]
  exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) hd)

def fullTrialExpr (hp : 0 < p) (M : ℕ)
    (σ : Fin (childCount p M) → Bool) : Expr (Ambient p) :=
  (slabTrialExpr hp M σ).intervalClip (rootTrialExpr p) (trialNormalRadiusExpr p M)

def fullTrial (hp : 0 < p) (M : ℕ)
    (σ : Fin (childCount p M) → Bool) : Ambient p → ℝ := (fullTrialExpr hp M σ).eval

theorem fullTrial_formula (hp : 0 < p) (M : ℕ)
    (σ : Fin (childCount p M) → Bool) (x : Ambient p) :
    fullTrial hp M σ x=intervalClip (slabTrialValue hp M σ x.1)
      (PacketParameters.ridge (x.1 0)) (trialNormalRadius M x.2) := by
  simp only [fullTrial,fullTrialExpr,Expr.intervalClip_eval,slabTrialExpr_eval,
    rootTrialExpr_eval,trialNormalRadiusExpr_eval]

theorem fullTrial_continuous (hp : 0 < p) (M : ℕ)
    (σ : Fin (childCount p M) → Bool) : Continuous (fullTrial hp M σ) :=
  Expr.eval_continuous _

theorem fullTrial_mem_unit (hp : 0 < p) (hM : 0 < M)
    (σ : Fin (childCount p M) → Bool) (x : Ambient p) :
    fullTrial hp M σ x ∈ Icc (0 : ℝ) 1 := by
  rw [fullTrial_formula]
  exact intervalClip_mem_unit (slabTrialValue_mem_unit hp hM σ x.1)
    (packet_ridge_mem_unit _) (trialNormalRadius_nonneg M x.2)

/-- A whole slab identity, with no restriction to network cells. -/
theorem fullTrial_on_slab (hp : 0 < p) (hlarge : 100*100^p < M)
    (σ : Fin (childCount p M) → Bool) {x : Ambient p} (hx : |x.2| ≤ 2*scale M) :
    fullTrial hp M σ x=slabTrialValue hp M σ x.1 := by
  rw [fullTrial_formula]
  exact intervalClip_wide (slabTrialValue_mem_unit hp (by omega) σ x.1)
    (packet_ridge_mem_unit _) (trialNormalRadius_wide hp hlarge hx)

theorem fullTrial_on_moving_slab (hp : 0 < p) (hlarge : 100*100^p < M)
    (σ : Fin (childCount p M) → Bool) {a₀ : ℝ} (ha : a₀ ≤ scale M)
    {x : Ambient p} (hx : |x.2| ≤ 2*a₀) :
    fullTrial hp M σ x=slabTrialValue hp M σ x.1 :=
  fullTrial_on_slab hp hlarge σ (by linarith)

/-- Every true root boundary point: horizontal faces, all notch walls,
floor, roof and every interface edge. -/
theorem fullTrial_on_root_frontier (hp : 0 < p) (hlarge : 100*100^p < M)
    (σ : Fin (childCount p M) → Bool) {x : Ambient p}
    (hx : x ∈ frontier (rootOpen p M)) :
    fullTrial hp M σ x=PacketParameters.ridge (x.1 0) := by
  rw [fullTrial_formula]
  by_cases hs : 1 ≤ |x.2|
  · rw [trialNormalRadius_zero hp hlarge hs,intervalClip_zero]
  · have hz := frontier_projected_mem_rootSlabProjection hx
      (show |x.2| < 2 by linarith)
    rw [slabTrialValue_on_root_projection hp hlarge σ hz]
    exact intervalClip_self _ _ (trialNormalRadius_nonneg M x.2)

/-- Every point of the full closed child, stronger than just its trace. -/
theorem fullTrial_on_closed_child (hp : 0 < p) (hlarge : 100*100^p < M)
    (σ : Fin (childCount p M) → Bool) (i : Fin (childCount p M))
    {x : Ambient p} (hx : x ∈ closure (rootOpen p M)) :
    fullTrial hp M σ (childProduct hp hlarge i x)=
      (1/2 : ℝ)*PacketParameters.ridge (x.1 0)+(if σ i then 1/2 else 0) := by
  have hbox := closedChildProduct_subset_box hp hlarge i ⟨x,hx,rfl⟩
  have ht := (scale_small_of_large hp hlarge).1
  have hslab : |(childProduct hp hlarge i x).2| ≤ 2*scale M :=
    abs_le.mpr ⟨by linarith [hbox.2.1],hbox.2.2⟩
  rw [fullTrial_on_slab hp hlarge σ hslab,
    slabTrialValue_on_child_flat_box hp (by omega) σ i
      (fun j => by linarith [hbox.1 j]),
    childTrialValue_childProduct hp hlarge]

theorem fullTrial_on_child_frontier (hp : 0 < p) (hlarge : 100*100^p < M)
    (σ : Fin (childCount p M) → Bool) (i : Fin (childCount p M))
    {x : Ambient p} (hx : x ∈ frontier (rootOpen p M)) :
    fullTrial hp M σ (childProduct hp hlarge i x)=
      (1/2 : ℝ)*PacketParameters.ridge (x.1 0)+(if σ i then 1/2 else 0) :=
  fullTrial_on_closed_child hp hlarge σ i (frontier_subset_closure hx)

/-- The actual global trial is unchanged by every admissible compression
parameter.  This identity precedes any material-indexed blueprint. -/
theorem fullTrial_compression_invariant (hp : 0 < p) (hlarge : 100*100^p < M)
    (σ : Fin (childCount p M) → Bool) (a₀ r₀ h : ℝ)
    (ha : 0 < a₀) (ha' : a₀ ≤ scale M) (hr : 0 < r₀)
    (hh : 0 < h) (hh' : h ≤ 1) :
    fullTrial hp M σ ∘ (ambientCompression hp hlarge a₀ r₀ h ha hr hh hh').symm=
      fullTrial hp M σ := by
  apply central_trial_invariance
    (ambientRadius p M (parentWidth p M) a₀ r₀) a₀ h
    (fun z => (ambientRadius_bounds hp hlarge ha hr z).1)
    (fun z => (ambientRadius_bounds hp hlarge ha hr z).2)
    (ambientRadius_continuous p M _ a₀ r₀) hh hh' (fullTrial hp M σ)
  intro z s t hs ht
  rw [fullTrial_on_moving_slab hp hlarge σ ha' hs,
    fullTrial_on_moving_slab hp hlarge σ ha' ht]

end RitzPk.PacketPacking
