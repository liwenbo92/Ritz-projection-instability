import RitzPk.Completion.HighDim.Material

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators

variable {d k : ℕ} {p : PacketParameters d k} (Q : MaterialGeometry d k p)

private theorem smoothGradient_add {f g : E d → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : E d) :
    gradient (f+g) x = gradient f x+gradient g x := by
  unfold gradient
  change (InnerProductSpace.toDual ℝ (E d)).symm
    (fderiv ℝ (f+g) x) = _
  rw [((hf x).hasFDerivAt.add (hg x).hasFDerivAt).fderiv, map_add]

private theorem smoothGradient_smul {f : E d → ℝ}
    (hf : Differentiable ℝ f) (r : ℝ) (x : E d) :
    gradient (r • f) x = r • gradient f x := by
  unfold gradient
  change (InnerProductSpace.toDual ℝ (E d)).symm
    (fderiv ℝ (fun y => r*f y) x) = _
  rw [((hf x).hasFDerivAt.const_mul r).fderiv, map_smul]

def normalDerivativeLinear (i : Q.G.Cell) (x : E d) : Q.H →ₗ[ℝ] ℝ where
  toFun u := inner ℝ (gradient (u.val.val i).val x) Q.normalAxis
  map_add' u v := by
    change inner ℝ (gradient ((u.val.val i).val+(v.val.val i).val) x) Q.normalAxis = _
    rw [smoothGradient_add
      ((totalDegree_contDiff (u.val.val i).property).differentiable (by simp))
      ((totalDegree_contDiff (v.val.val i).property).differentiable (by simp)), inner_add_left]
  map_smul' r u := by
    change inner ℝ (gradient (r • (u.val.val i).val) x) Q.normalAxis = _
    rw [smoothGradient_smul
      ((totalDegree_contDiff (u.val.val i).property).differentiable (by simp)), real_inner_smul_left]
    rfl

theorem normalCell_integrable (u v : Q.H) (i : Q.G.Cell) :
    IntegrableOn (fun x => normalDerivativeLinear Q i x u * normalDerivativeLinear Q i x v)
      (Q.G.cells i) := by
  have hc (w : Q.H) : Continuous (fun x => normalDerivativeLinear Q i x w) := by
    change Continuous (fun x => inner ℝ (gradient (w.val.val i).val x) Q.normalAxis)
    exact (polynomialGradient_continuous (w.val.val i).property).inner continuous_const
  exact ((hc u).mul (hc v)).continuousOn.integrableOn_compact (Q.compactCells i)

def normalCellAction (i : Q.G.Cell) : RealAction Q.H where
  toFun u :=
    { toFun v := ∫ x in Q.G.cells i, normalDerivativeLinear Q i x u * normalDerivativeLinear Q i x v
      map_add' v w := by
        simp_rw [map_add, mul_add]
        exact integral_add (normalCell_integrable Q u v i) (normalCell_integrable Q u w i)
      map_smul' r v := by
        simp only [map_smul, smul_eq_mul]
        simp_rw [show ∀ x : E d,
          normalDerivativeLinear Q i x u*(r*normalDerivativeLinear Q i x v) =
            r*(normalDerivativeLinear Q i x u*normalDerivativeLinear Q i x v) by intro x; ring]
        exact integral_const_mul _ _ }
  map_add' u v := by
    ext w
    simp only [LinearMap.add_apply]
    simp_rw [map_add, add_mul]
    exact integral_add (normalCell_integrable Q u w i) (normalCell_integrable Q v w i)
  map_smul' r u := by
    ext v
    simp only [LinearMap.smul_apply, map_smul, smul_eq_mul]
    simp_rw [mul_assoc]
    exact integral_const_mul _ _

/-- Every selected thin cell occurs once: the network disjointness is
used in the subsequent comparison with total physical Dirichlet energy. -/
def normalAction : RealAction Q.H :=
  ∑ a : Fin 3, ∑ i ∈ Q.network a, normalCellAction Q i

theorem normalAction_formula (u v : Q.H) : normalAction Q u v = Q.normalPair u v := by
  simp only [normalAction, LinearMap.sum_apply]
  rfl

theorem normalAction_symmetric : actionSymmetric (normalAction Q) := by
  intro u v
  rw [normalAction_formula, normalAction_formula]
  unfold MaterialGeometry.normalPair
  simp only [mul_comm]

theorem normalAction_psd : actionPSD (normalAction Q) := by
  intro u
  rw [normalAction_formula]
  unfold MaterialGeometry.normalPair
  apply Finset.sum_nonneg
  intro a ha
  apply Finset.sum_nonneg
  intro i hi
  exact integral_nonneg (fun x => mul_self_nonneg _)

def normalMaterial (Q : MaterialGeometry d k p) : NormalMaterial Q where
  N := normalAction Q
  formula := normalAction_formula Q
  symmetric := normalAction_symmetric Q
  psd := normalAction_psd Q

theorem normalMaterial_exists (Q : MaterialGeometry d k p) :
    Nonempty (NormalMaterial Q) := ⟨normalMaterial Q⟩

end RitzPk.Completion.HighDim
