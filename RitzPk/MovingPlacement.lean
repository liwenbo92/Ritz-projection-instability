import RitzPk.MovingRun
import RitzPk.SeriesClock
import RitzPk.FamilyRates

/-!
# Source rates on the actual moving physical meshes

Every copy is made in physical coordinates after the local projection.
The radii may change within two uniform multiples of the coarse scale.
The bound for the variable radius loses only a fixed prefactor.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry Set
open Completion Completion.Public
open scoped Classical Topology Distributions

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {hd : 2 ≤ d}
    {C : StructuralConstants d Ω} {M : ℕ → MappedMesh Ω}
structure MovingPlacement (k : ℕ) (C : StructuralConstants d Ω) (hd : 2 ≤ d)
    (M : ℕ → MappedMesh Ω) where
  seed : EnclosedSeed d k
  degree : 0 < k
  catalogue : seed.CanonicalInputs degree
  rate : seed.SourceRate degree catalogue
  gain : C.growth = catalogue.growth
  factor : C.signal = catalogue.signal * catalogue.growth / catalogue.reaction
  offset : ℕ
  slope : ℕ
  gap : 2 ≤ slope
  intercept : slope ≤ offset
  lower : ℝ
  upper : ℝ
  positive : 0 < lower
  center : ℕ → E d
  radius : ℕ → ℝ
  lo : ∀ j, dyadic (offset+slope*j) * lower ≤ radius j
  hi : ∀ j, radius j ≤ dyadic (offset+slope*j) * upper
  packet : LocalizedSeries M k C.support catalogue.signal catalogue.growth
    catalogue.reaction (2*C.sourceEnergy)
  body : ∀ j, packet.body j = physicalSectionScale (center j)
    (radius j) '' closure (seed.geometry.outer : Set (E d))
  formula : ∀ j x, (packet.cert j).input x =
    (catalogue.input (j+1)).w ((radius j)⁻¹ • (x-center j))
  paired : ∀ j, H01_dirichlet Ω (H01_test Ω (packet.cert j).input) (packet.cert j).dual.val =
    catalogue.signal * catalogue.growth^(j+1)
  rates : FamilyRates packet.family ((2:ℝ)^slope / catalogue.ratio) hd

def MovingPlacement.plan (X : MovingPlacement k C hd M) : SourcePlan d k :=
  ⟨X.seed,X.degree,X.catalogue,X.rate,X.lower,X.upper⟩

theorem MovingPlacement.level (X : MovingPlacement k C hd M) (j : ℕ) :
    X.offset + X.slope*j = (X.offset-X.slope) + X.slope*(j+1) := by
  rw [Nat.mul_succ]
  have h := X.intercept
  omega

theorem MovingPlacement.actual (X : MovingPlacement k C hd M) (u : H01 Ω) (j : ℕ) :
    familyOutput X.packet.family hd u j =
      (physicalEssentialSup Ω (mappedRitz hd k (M j) u)).toReal := rfl

end RitzPk

namespace RitzPk.Completion.Public.RegularPhysical.Moving.Direct
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric Filter MeasureTheory
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference RitzPk.Completion.Geometry.PersistentFrozen
open PolynomialHistory PolynomialHistory.ClosedFaces
open scoped Classical NNReal Topology ENNReal Distributions

variable {d n k m j p : ℕ}
  {Ω : TopologicalSpace.Opens (E (n+1))} {P : ClosedFaces Ω m}
  {U : Grid.InitialReservoir P.realization} {W : SiblingBank U k}
  {G : BirthBudget U W} {D : Bounds G} {K : Buffer U} {Q : MappedCell (n+1) → Prop}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {I : S.CanonicalInputs hk}
  {A : Supply W I}

open RitzPk.Completion.PersistentFixed (Clock)
variable {Λ ν : ℝ} {s : ℕ} {M : ℕ → MappedMesh Ω}

theorem physical_norm (C : Clock (costs D K A) Λ ν s) (hd3 : 3 ≤ n+1)
    (j : ℕ) {e : ℝ} (he : 0 ≤ e)
    (hb : e^2 ≤ (Copy.energy I A.upper)^2 * dyadic (C.level j)^((n+1)-2) * Copy.base I ^ j) :
    e ≤ 2*(costs D K A).energy * (1/2:ℝ)^(j+1) := by
  rw [pow_succ,show 2*(costs D K A).energy*((1/2:ℝ)^j*(1/2)) =
    (costs D K A).energy*(1/2:ℝ)^j by ring]
  apply energy_norm_finish _ _ he (costs D K A).energy_nonneg j
  have hdy : dyadic (C.level j) ≤ 1 :=
    pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hp : (dyadic (C.level j))^((n+1)-2) ≤ dyadic (C.level j) := by
    simpa only [pow_one] using pow_le_pow_of_le_one
      (dyadic_pos (C.level j)).le hdy (by omega : 1 ≤ (n+1)-2)
  apply hb.trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hp (pow_nonneg (costs D K A).beta_nonneg _)).trans (C.energyBudget j))
    (sq_nonneg _)

theorem Locations.lipschitz (C : Clock (costs D K A) Λ ν s) (L : Locations K A C.level M)
    (h : S.SourceRate hk I) (w : ℕ → E (n+1) → ℝ)
    (hw : ∀ j x, w j x = (I.input (j+1)).w
      ((L.patch j).radius⁻¹ • (x - (L.patch j).center))) :
    ∃ B : ℝ, 0 < B ∧ ∀ j x y,
      |w j x - w j y| ≤ B * ((2:ℝ)^C.slope / I.ratio)^(j+1) * dist x y := by
  obtain ⟨B,hB,hLip⟩ := h.lip
  refine ⟨B * (2:ℝ)^C.offset * A.lower⁻¹, mul_pos (mul_pos hB (by positivity)) (inv_pos.mpr A.lo),?_⟩
  intro j x y
  have hlevel : C.level j ≤ coarse C.offset C.slope j :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.le_succ _)) _
  have hsmall := (mul_le_mul_of_nonneg_right (dyadic_le_of_le hlevel) A.lo.le).trans (L.lo j)
  have hinv := one_div_le_one_div_of_le (mul_pos (dyadic_pos _) A.lo) hsmall
  rw [one_div,one_div] at hinv
  rw [hw,hw]
  refine (hLip (j+1) _ _).trans ?_
  rw [scale_difference (L.patch j).pos,← mul_assoc,← dilation_cost]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv
    (mul_nonneg hB.le (pow_nonneg (inv_pos.mpr I.ratio_pos).le _))) dist_nonneg

set_option maxHeartbeats 2000000 in
theorem Locations.place (C : Clock (costs D K A) Λ ν s) (L : Locations K A C.level M)
    (hd : 2 ≤ n+1) (hd3 : 3 ≤ n+1) (h : S.SourceRate hk I)
    (hdly : C.slope ≤ C.offset) (faces : ∀ j, (M j).FaceToFace) :
    ∃ V : MovingPlacement k (costs D K A).structural hd M,
      V.plan = ⟨S,hk,I,h,A.lower,A.upper⟩ := by
  choose Z hl hw hs he using fun j => (L.patch j).certificate hd (faces j)
    (L.separated.inside j) K.inside A.hi (L.hi j)
  let Y : LocalizedSeries M k (costs D K A).support I.signal I.growth I.reaction
      (2*(costs D K A).energy) := {
    compact := K.compact
    inside := K.inside
    body := fun j => (L.patch j).body
    hosts := L.separated
    openSet := fun j => affinePlacedOpen (L.patch j).center (L.patch j).pos S.geometry.outer
    localSubset := fun j => Set.image_mono subset_closure
    cert := Z
    here := fun j => Classical.choice (hl j)
    c_pos := I.signal_pos
    growth := I.growth_gt_one
    reaction_pos := I.reaction_pos
    energy_nonneg := mul_nonneg (by norm_num) (costs D K A).energy_nonneg
    energy := fun j => physical_norm C hd3 j (norm_nonneg _) (he j) }
  have hLip := L.lipschitz C h (fun j x => (Z j).input x) hw
  have hgate : I.growth^2 < (2:ℝ)^C.slope / I.ratio := by
    apply h.gate.trans_le
    rw [div_eq_mul_inv]
    exact le_mul_of_one_le_left (inv_pos.mpr I.ratio_pos).le (one_le_pow₀ (by norm_num))
  have ha := (one_lt_pow₀ I.growth_gt_one (by decide : 2 ≠ 0)).trans hgate
  exact ⟨⟨S,hk,I,h,rfl,rfl,C.offset,C.slope,C.slope_ge_two,hdly,A.lower,A.upper,A.lo,
    fun j => (L.patch j).center,fun j => (L.patch j).radius,L.lo,L.hi,Y,fun _ => rfl,hw,hs,
    fixedFamilyRates Y.family _ hd ha hgate hLip⟩,rfl⟩

end RitzPk.Completion.Public.RegularPhysical.Moving.Direct
