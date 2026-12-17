import RitzPk.Completion.Planar.FiniteTrialStrip
import RitzPk.Completion.Core.CoordinateCompressionEnergy

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical

def planeCross (u v : E 2) : ℝ := u 0*v 1-u 1*v 0

def planeColumns (u v : E 2) : E 2 →ₗ[ℝ] E 2 where
  toFun x := x 0 • u+x 1 • v
  map_add' x y := by
    ext i
    change (x 0+y 0)*u i+(x 1+y 1)*v i =
      (x 0*u i+x 1*v i)+(y 0*u i+y 1*v i)
    ring
  map_smul' a x := by
    ext i
    change (a*x 0)*u i+(a*x 1)*v i = a*(x 0*u i+x 1*v i)
    ring

def planeCoordinates (u v : E 2) : E 2 →ₗ[ℝ] E 2 where
  toFun x := stripPoint (planeCross x v/planeCross u v)
    (planeCross u x/planeCross u v)
  map_add' x y := by
    ext i
    fin_cases i <;>
      simp [stripPoint,planeCross,PiLp.add_apply,add_div] <;> ring
  map_smul' a x := by
    ext i
    fin_cases i <;>
      simp [stripPoint,planeCross,PiLp.smul_apply] <;> ring

theorem planeCoordinates_columns (u v : E 2) (h : planeCross u v ≠ 0) (x : E 2) :
    planeCoordinates u v (planeColumns u v x) = x := by
  ext i
  fin_cases i
  · change ((x 0*u 0 + x 1*v 0)*v 1 - (x 0*u 1 + x 1*v 1)*v 0) /
        (u 0*v 1-u 1*v 0) = x 0
    apply (div_eq_iff (show u 0*v 1-u 1*v 0 ≠ 0 from h)).mpr
    ring
  · change (u 0*(x 0*u 1+x 1*v 1) - u 1*(x 0*u 0+x 1*v 0)) /
        (u 0*v 1-u 1*v 0) = x 1
    apply (div_eq_iff (show u 0*v 1-u 1*v 0 ≠ 0 from h)).mpr
    ring

theorem planeColumns_coordinates (u v : E 2) (h : planeCross u v ≠ 0) (x : E 2) :
    planeColumns u v (planeCoordinates u v x) = x := by
  have hleft : Function.LeftInverse (planeCoordinates u v) (planeColumns u v) :=
    planeCoordinates_columns u v h
  obtain ⟨z, rfl⟩ := LinearMap.surjective_of_injective hleft.injective x
  rw [hleft z]

theorem planeColumns_injective (u v : E 2) (h : planeCross u v ≠ 0) :
    Function.Injective (planeColumns u v) := by
  intro x y hxy
  have he := congrArg (planeCoordinates u v) hxy
  simpa only [planeCoordinates_columns u v h] using he

theorem planeCross_smul_left (u v : E 2) (a : ℝ) :
    planeCross (a • u) v = a*planeCross u v := by
  simp [planeCross,PiLp.smul_apply]
  ring

theorem planeCross_smul_right (u v : E 2) (a : ℝ) :
    planeCross u (a • v) = a*planeCross u v := by
  simp [planeCross,PiLp.smul_apply]
  ring

theorem planeCross_sub_self_right (u v : E 2) :
    planeCross u (v-u) = planeCross u v := by
  simp [planeCross,PiLp.sub_apply]
  ring

/-- The first and second derivative columns of the literal cell map. -/
def collarColumnT (edge : E 2) (epsilon : ℝ) (i : Fin 2) : E 2 :=
  if i = 0 then edge else (1-epsilon) • edge

def collarColumnR (edge D : E 2) (epsilon : ℝ) (i : Fin 2) : E 2 :=
  if i = 0 then epsilon • D else epsilon • (D-edge)

def collarOrigin (A edge : E 2) (epsilon : ℝ) (i : Fin 2) : E 2 :=
  if i = 0 then A else A+epsilon • edge

def collarCellLinear (edge D : E 2) (epsilon : ℝ) (i : Fin 2) : E 2 →ₗ[ℝ] E 2 :=
  planeColumns (collarColumnT edge epsilon i) (collarColumnR edge D epsilon i)

def collarCellMap (A edge D : E 2) (epsilon : ℝ) (i : Fin 2) : E 2 →ᵃ[ℝ] E 2 :=
  AffineMap.const ℝ _ (collarOrigin A edge epsilon i)+
    (collarCellLinear edge D epsilon i).toAffineMap

def collarCellInverse (A edge D : E 2) (epsilon : ℝ) (i : Fin 2) : E 2 →ᵃ[ℝ] E 2 :=
  (planeCoordinates (collarColumnT edge epsilon i) (collarColumnR edge D epsilon i)).toAffineMap.comp
    (AffineMap.id ℝ (E 2)-AffineMap.const ℝ _ (collarOrigin A edge epsilon i))

theorem collarColumns_cross (edge D : E 2) (epsilon : ℝ) (i : Fin 2) :
    planeCross (collarColumnT edge epsilon i) (collarColumnR edge D epsilon i) =
      (if i = 0 then epsilon else epsilon*(1-epsilon))*planeCross edge D := by
  by_cases hi : i = 0
  · simp only [collarColumnT,collarColumnR,if_pos hi,planeCross_smul_right]
  · simp only [collarColumnT,collarColumnR,if_neg hi,planeCross_smul_left,
      planeCross_smul_right,planeCross_sub_self_right]
    ring

theorem collarColumns_nonzero (edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1) (i : Fin 2) :
    planeCross (collarColumnT edge epsilon i) (collarColumnR edge D epsilon i) ≠ 0 := by
  rw [collarColumns_cross]
  apply mul_ne_zero _ hED
  split_ifs
  · exact he.ne'
  · exact mul_ne_zero he.ne' (sub_pos.mpr he').ne'

theorem collarCellInverse_map (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1) (i : Fin 2) (x : E 2) :
    collarCellInverse A edge D epsilon i (collarCellMap A edge D epsilon i x) = x := by
  change planeCoordinates _ _ ((collarOrigin A edge epsilon i+
    collarCellLinear edge D epsilon i x)-collarOrigin A edge epsilon i) = x
  rw [add_sub_cancel_left]
  exact planeCoordinates_columns _ _ (collarColumns_nonzero edge D hED he he' i) x

theorem collarCellMap_inverse (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1) (i : Fin 2) (x : E 2) :
    collarCellMap A edge D epsilon i (collarCellInverse A edge D epsilon i x) = x := by
  change collarOrigin A edge epsilon i+planeColumns _ _
    (planeCoordinates _ _ (x-collarOrigin A edge epsilon i)) = x
  rw [planeColumns_coordinates _ _ (collarColumns_nonzero edge D hED he he' i)]
  abel

theorem collarCellMap_injective (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1) (i : Fin 2) :
    Function.Injective (collarCellMap A edge D epsilon i) := by
  intro x y hxy
  have h := congrArg (collarCellInverse A edge D epsilon i) hxy
  simpa only [collarCellInverse_map A edge D hED he he'] using h

theorem collarCellMap_baseCoordinates (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    (epsilon : ℝ) (i : Fin 2) (x : E 2) :
    planeCoordinates edge D (collarCellMap A edge D epsilon i x-A) =
      stripPoint (if i=0 then x 0 else epsilon+(1-epsilon)*x 0-epsilon*x 1)
        (epsilon*x 1) := by
  have hm : collarCellMap A edge D epsilon i x-A = planeColumns edge D
      (stripPoint (if i=0 then x 0 else epsilon+(1-epsilon)*x 0-epsilon*x 1)
        (epsilon*x 1)) := by
    fin_cases i <;> ext j <;>
      simp [collarCellMap,collarOrigin,collarCellLinear,collarColumnT,collarColumnR,
        planeColumns,stripPoint,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply] <;> ring
  rw [hm,planeCoordinates_columns edge D hED]

/-- A point shared by the two image triangles has the SAME material
coordinate, on the full original diagonal. -/
theorem collarCellMap_cross_preimage (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1)
    {x y : E 2} (hx : x ∈ stripCell 0) (hy : y ∈ stripCell 1)
    (hxy : collarCellMap A edge D epsilon 0 x=collarCellMap A edge D epsilon 1 y) : x=y := by
  have hc := congrArg (fun z => planeCoordinates edge D (z-A)) hxy
  rw [collarCellMap_baseCoordinates A edge D hED,
    collarCellMap_baseCoordinates A edge D hED] at hc
  have hr : x 1=y 1 := by
    apply mul_left_cancel₀ he.ne'
    exact congrArg (fun z : E 2 => z 1) hc
  have ht : x 0=epsilon+(1-epsilon)*y 0-epsilon*y 1 :=
    congrArg (fun z : E 2 => z 0) hc
  have hl : x 0+x 1 ≤ 1 := hx.2.2
  have hu : 1 ≤ y 0+y 1 := hy.2.2
  have hp : 0 ≤ (1-epsilon)*(y 0+y 1-1) :=
    mul_nonneg (sub_pos.mpr he').le (by linarith)
  have hz : (1-epsilon)*(y 0+y 1-1)=0 := by
    rw [hr] at hl
    nlinarith
  have hyline : y 0+y 1=1 := by
    have h := (mul_eq_zero.mp hz).resolve_left (sub_pos.mpr he').ne'
    linarith
  ext i
  fin_cases i
  · change x 0 = y 0
    nlinarith [ht,congrArg (fun z : ℝ => epsilon*z) hyline]
  · exact hr

theorem collarCellMap_preimage_unique (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1)
    (i j : Fin 2) {x y : E 2} (hx : x ∈ stripCell i) (hy : y ∈ stripCell j)
    (hxy : collarCellMap A edge D epsilon i x=collarCellMap A edge D epsilon j y) : x=y := by
  fin_cases i <;> fin_cases j
  · exact collarCellMap_injective A edge D hED he he' 0 hxy
  · exact collarCellMap_cross_preimage A edge D hED he he' hx hy hxy
  · exact (collarCellMap_cross_preimage A edge D hED he he' hy hx hxy.symm).symm
  · exact collarCellMap_injective A edge D hED he he' 1 hxy

def physicalCollarCell (A edge D : E 2) (epsilon : ℝ) (i : Fin 2) : Set (E 2) :=
  collarCellMap A edge D epsilon i '' stripCell i

/-- Affine substitution preserves degree and whole-cell matching.
All field coefficients survive; no choice of a nodal representative is used. -/
def physicalCollarTransport {k : ℕ} (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1) (U : StripField k) :
    matchedLocalPk (fun _ : Fin 2 => k) (physicalCollarCell A edge D epsilon) := by
  refine ⟨fun i => ⟨fun x => (U.val i).val (collarCellInverse A edge D epsilon i x),
    totalDegree_comp_affine (U.val i).property (collarCellInverse A edge D epsilon i)⟩,?_⟩
  intro i j x hi hj
  obtain ⟨a,ha,rfl⟩ := hi
  obtain ⟨b,hb,hba⟩ := hj
  have hba' : b=a := collarCellMap_preimage_unique A edge D hED he he' j i hb ha hba
  subst b
  change (U.val i).val (collarCellInverse A edge D epsilon i
      (collarCellMap A edge D epsilon i a)) =
    (U.val j).val (collarCellInverse A edge D epsilon j
      (collarCellMap A edge D epsilon i a))
  rw [collarCellInverse_map A edge D hED he he']
  rw [← hba,collarCellInverse_map A edge D hED he he']
  exact U.property i j a ha hb

@[simp] theorem physicalCollarTransport_at_map {k : ℕ}
    (A edge D : E 2) (hED : planeCross edge D ≠ 0)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1)
    (U : StripField k) (i : Fin 2) (x : E 2) :
    ((physicalCollarTransport A edge D hED he he' U).val i).val
      (collarCellMap A edge D epsilon i x) = (U.val i).val x := by
  change (U.val i).val (collarCellInverse A edge D epsilon i
    (collarCellMap A edge D epsilon i x)) = _
  rw [collarCellInverse_map A edge D hED he he']

theorem collarCellMap_bottom (A edge D : E 2) (epsilon t : ℝ) :
    collarCellMap A edge D epsilon 0 (stripPoint t 0) = A+t • edge := by
  ext i
  simp [collarCellMap,collarOrigin,collarCellLinear,collarColumnT,collarColumnR,
    planeColumns,stripPoint,PiLp.add_apply,PiLp.smul_apply]

theorem collarCellMap_top (A edge D : E 2) (epsilon t : ℝ) :
    collarCellMap A edge D epsilon 1 (stripPoint t 1) =
      A+t • edge+epsilon • (D-t • edge) := by
  ext i
  simp [collarCellMap,collarOrigin,collarCellLinear,collarColumnT,collarColumnR,
    planeColumns,stripPoint,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]
  ring

theorem collarCellMap_left (A edge D : E 2) (epsilon r : ℝ) :
    collarCellMap A edge D epsilon 0 (stripPoint 0 r) = A+(epsilon*r) • D := by
  ext i
  simp [collarCellMap,collarOrigin,collarCellLinear,collarColumnT,collarColumnR,
    planeColumns,stripPoint,PiLp.add_apply,PiLp.smul_apply]
  ring

theorem collarCellMap_right (A edge D : E 2) (epsilon r : ℝ) :
    collarCellMap A edge D epsilon 1 (stripPoint 1 r) = A+edge+(epsilon*r) • (D-edge) := by
  ext i
  simp [collarCellMap,collarOrigin,collarCellLinear,collarColumnT,collarColumnR,
    planeColumns,stripPoint,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply]
  ring

def finitePhysicalCollarTrial {k : ℕ} (hk : 0 < k) (strip : FullStripLift k)
    (A edge D : E 2) (hED : planeCross edge D ≠ 0) (a : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1)
    (p d : totalDegreeSpace 1 k) :
    matchedLocalPk (fun _ : Fin 2 => k) (physicalCollarCell A edge D epsilon) :=
  physicalCollarTransport A edge D hED he he' (finiteMaterialStripTrial hk strip a epsilon p d)

theorem finitePhysicalCollarTrial_bottom {k : ℕ} (hk : 0 < k) (strip : FullStripLift k)
    (A edge D : E 2) (hED : planeCross edge D ≠ 0) (a : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1)
    (p d : totalDegreeSpace 1 k) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ((finitePhysicalCollarTrial hk strip A edge D hED a he he' p d).val 0).val
      (A+t • edge) = lineValue p t := by
  rw [← collarCellMap_bottom A edge D epsilon t]
  exact (physicalCollarTransport_at_map A edge D hED he he'
    (finiteMaterialStripTrial hk strip a epsilon p d) 0 (stripPoint t 0)).trans
      (finiteMaterialStripTrial_bottom hk strip a epsilon p d t ht)

theorem finitePhysicalCollarTrial_top {k : ℕ} (hk : 0 < k) (strip : FullStripLift k)
    (A edge D : E 2) (hED : planeCross edge D ≠ 0) (a : ℝ)
    {epsilon : ℝ} (he : 0 < epsilon) (he' : epsilon < 1)
    (p d : totalDegreeSpace 1 k) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    ((finitePhysicalCollarTrial hk strip A edge D hED a he he' p d).val 1).val
      (A+t • edge+epsilon • (D-t • edge)) = lineValue (p+epsilon • d) t := by
  rw [← collarCellMap_top A edge D epsilon t]
  exact (physicalCollarTransport_at_map A edge D hED he he'
    (finiteMaterialStripTrial hk strip a epsilon p d) 1 (stripPoint t 1)).trans
      (finiteMaterialStripTrial_top hk strip a epsilon p d t ht)

end RitzPk.Completion.Planar
