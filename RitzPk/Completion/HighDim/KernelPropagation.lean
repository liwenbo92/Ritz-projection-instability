import RitzPk.Completion.HighDim.PortReadout
import RitzPk.Polynomial.DerivativeDegree
import RitzPk.Seeds.PhysicalTraceSection

/-!
# Actual cell consequences of the normal kernel

Kernel membership first forces each selected nonnegative physical cell
integral to vanish. Polynomial continuation then makes the normal
directional derivative zero everywhere. Restriction to the normal-zero
slice gives an actual degree-k polynomial in all tangential variables.
Finally, a full projected common facet identifies adjacent representatives.

The global propagation and whole-port assembly are supplied in
`NetworkReadout`, using the shared selected-cell full-facet producer.
The cell results here do not assume a chain or a port identity.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators

variable {d k : ℕ} {p : PacketParameters d k}

/-- The signed tangential rotation does not read the normal coordinate. -/
theorem rotation_projection_lift (p : PacketParameters d k) (x : E d) :
    p.tangentialProjection (p.rotationFormula
      (p.tangentialLift (p.tangentialProjection x))) =
    p.tangentialProjection (p.rotationFormula x) := by
  ext j
  have hnormal : j.val ≠ d-1 := ne_of_lt j.isLt
  change (p.rotationFormula (p.tangentialLift (p.tangentialProjection x)))
      (PacketParameters.tangentialIndex j) =
    p.rotationFormula x (PacketParameters.tangentialIndex j)
  simp only [PacketParameters.rotationFormula, PacketParameters.tangentialIndex,
    hnormal, if_false]
  by_cases hzero : j.val = 0
  · simp only [hzero, if_true]
    exact p.tangentialLift_projection_apply x _ (by change d-2 < d-1; have := p.dimension; omega)
  · simp only [hzero, if_false]
    by_cases hone : j.val = 1
    · simp only [hone, if_true]
      congr 1
      exact p.tangentialLift_projection_apply x _ (by change 0 < d-1; have := p.dimension; omega)
    · simp only [hone, if_false]
      exact p.tangentialLift_projection_apply x _ (by change j.val-1 < d-1; have := j.isLt; omega)

/-- The child pullback is an actual affine map obtained from the physical
similarity and the normal-zero section, with its real translation retained. -/
def physicalTangentialPullback (Q : MaterialGeometry d k p) (i : Fin Q.G.count) :
    E (d-1) →ᵃ[ℝ] E (d-1) :=
  p.tangentialProjectionLinear.toAffineMap.comp
    ((Q.G.child i).affineMap.comp p.tangentialLiftLinear.toAffineMap)

theorem physicalTangentialPullback_represents (Q : MaterialGeometry d k p)
    (i : Fin Q.G.count) (x : E d) :
    p.tangentialProjection ((Q.G.child i).apply x) =
      physicalTangentialPullback Q i (p.tangentialProjection x) := by
  have hrot : p.tangentialProjection ((Q.G.child i).rotation x) =
      p.tangentialProjection ((Q.G.child i).rotation
        (p.tangentialLift (p.tangentialProjection x))) := by
    rw [Q.childRotation, Q.childRotation]
    exact (rotation_projection_lift p x).symm
  change p.tangentialProjectionLinear ((Q.G.child i).translation+
      (Q.G.child i).ratio • (Q.G.child i).rotation x) =
    p.tangentialProjectionLinear ((Q.G.child i).translation+
      (Q.G.child i).ratio • (Q.G.child i).rotation
        (p.tangentialLift (p.tangentialProjection x)))
  rw [map_add, map_add, map_smul, map_smul]
  exact congrArg (fun z => p.tangentialProjectionLinear (Q.G.child i).translation+
    (Q.G.child i).ratio • z) hrot

/-- Every selected cell contributes a nonnegative diagonal energy. -/
theorem normalCellAction_nonneg (Q : MaterialGeometry d k p) (u : Q.H)
    (i : Q.G.Cell) : 0 ≤ normalCellAction Q i u u :=
  integral_nonneg (fun x => mul_self_nonneg _)

/-- The zero action hypothesis is used as a kernel equality, and every
selected summand is isolated using its nonnegativity. -/
theorem normalCellAction_eq_zero_of_mem_kernel (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (u : LinearMap.ker N.N) (a : Fin 3)
    (i : Q.G.Cell) (hi : i ∈ Q.network a) : normalCellAction Q i u.val u.val = 0 := by
  have hNu : N.N u.val = 0 := u.property
  have hzero : N.N u.val u.val = 0 := by
    rw [hNu]
    rfl
  have hsum : (∑ b : Fin 3, ∑ j ∈ Q.network b,
      normalCellAction Q j u.val u.val) = 0 := by
    have hact : normalAction Q u.val u.val = 0 := by
      rw [normalAction_formula, ← N.formula]
      exact hzero
    simpa only [normalAction, LinearMap.sum_apply] using hact
  have hnetwork : (∑ j ∈ Q.network a, normalCellAction Q j u.val u.val) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg
      (fun b _ => Finset.sum_nonneg
        (fun j _ => normalCellAction_nonneg Q u.val j))).mp hsum a (Finset.mem_univ a)
  exact (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => normalCellAction_nonneg Q u.val j)).mp hnetwork i hi

/-- A physical zero normal energy implies a global polynomial derivative
identity. AE information is upgraded only by polynomial continuation on
the actual full-dimensional compact cell. -/
theorem normalDirectional_eq_zero_of_mem_kernel (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (u : LinearMap.ker N.N) (a : Fin 3)
    (i : Q.G.Cell) (hi : i ∈ Q.network a) :
    directional Q.normalAxis (u.val.val.val i).val = 0 := by
  have hz := normalCellAction_eq_zero_of_mem_kernel Q N u a i hi
  have hae := (integral_eq_zero_iff_of_nonneg
    (fun x : E d => mul_self_nonneg (normalDerivativeLinear Q i x u.val))
    (normalCell_integrable Q u.val u.val i)).mp hz
  apply totalDegree_eq_of_ae_eq_on_cell
    (directional_totalDegree_mem Q.normalAxis (u.val.val.val i).property)
    (show (0 : E d → ℝ) ∈ totalDegreeSpace d 0 from (totalDegreeSpace d 0).zero_mem)
    (Q.compactCells i).isClosed.measurableSet (Q.g.cellNonempty i)
  filter_upwards [hae] with x hx
  have hxzero : normalDerivativeLinear Q i x u.val = 0 :=
    (mul_eq_zero.mp hx).elim id id
  change fderiv ℝ (u.val.val.val i).val x Q.normalAxis = 0
  rw [← inner_gradient_left]
  exact hxzero

/-- A vanishing fixed directional derivative makes the original polynomial
constant along every complete affine line in that direction. The line
restriction is itself a total-degree polynomial, and its actual Fréchet
derivative is computed by the chain rule. -/
theorem totalDegree_translate_eq_of_directional_zero {f : E d → ℝ}
    (hf : f ∈ totalDegreeSpace d k) (v : E d) (hv : directional v f = 0)
    (a : E d) (t : ℝ) : f (a+t • v) = f a := by
  let L : E 1 →L[ℝ] E d :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 1 => ℝ) 0).smulRight v
  let A : E 1 →ᵃ[ℝ] E d :=
    { toFun := fun z => a+L z
      linear := L.toLinearMap
      map_vadd' z w := by
        change a+L (w+z) = L w+(a+L z)
        rw [map_add]
        abel }
  have hpoly : (fun z : E 1 => f (A z)) ∈ totalDegreeSpace 1 k :=
    totalDegree_comp_affine hf A
  have hdif : Differentiable ℝ f := (totalDegree_contDiff hf).differentiable (by simp)
  have hzero (z : E 1) : fderiv ℝ (fun w => f (A w)) z = 0 := by
    have hA : HasFDerivAt (A : E 1 → E d) L z := L.hasFDerivAt.const_add a
    change fderiv ℝ (f ∘ A) z = 0
    rw [((hdif (A z)).hasFDerivAt.comp z hA).fderiv]
    ext w
    change fderiv ℝ f (A z) (w 0 • v) = 0
    rw [map_smul]
    have hz : fderiv ℝ f (A z) v = 0 := congrFun hv (A z)
    rw [hz, smul_zero]
  have hconst := totalDegree_constant_of_fderiv_zero_on_open hpoly isOpen_univ
    (show (univ : Set (E 1)).Nonempty from ⟨0, mem_univ _⟩) (fun z _ => hzero z)
  have ht := hconst (WithLp.toLp 2 (fun _ : Fin 1 => t))
  simpa [A, L, ContinuousLinearMap.smulRight_apply, PiLp.proj_apply] using ht

/-- Every physical point is its normal-zero lift plus its literal normal
coordinate times the material normal axis. -/
theorem normal_decomposition (Q : MaterialGeometry d k p) (x : E d) :
    p.tangentialLift (p.tangentialProjection x)+p.normalCoordinate x • Q.normalAxis = x := by
  ext i
  by_cases hi : i.val < d-1
  · have hne : i ≠ p.normalIndex := by
      intro he
      have hv := congrArg Fin.val he
      simp only [PacketParameters.normalIndex] at hv
      omega
    have hind : PacketParameters.tangentialIndex (⟨i.val, hi⟩ : Fin (d-1)) = i :=
      Fin.ext rfl
    simp [PacketParameters.tangentialLift, PacketParameters.tangentialProjection,
      MaterialGeometry.normalAxis, hi, hne, hind, PiLp.add_apply, PiLp.smul_apply]
  · have he : i = p.normalIndex := by
      apply Fin.ext
      have hid := i.isLt
      change i.val = d-1
      omega
    subst i
    simp [PacketParameters.tangentialLift, PacketParameters.normalCoordinate,
      PacketParameters.normalIndex, MaterialGeometry.normalAxis, PiLp.add_apply,
      PiLp.smul_apply]

/-- The tangential representative is restriction of the actual cell
polynomial to the normal-zero slice, preserving its full total degree. -/
def cellTangentialPolynomial (Q : MaterialGeometry d k p) (u : Q.H)
    (i : Q.G.Cell) : totalDegreeSpace (d-1) k :=
  ⟨fun z => (u.val.val i).val (p.tangentialLift z),
    totalDegree_comp_affine (u.val.val i).property p.tangentialLiftLinear.toAffineMap⟩

/-- Normal independence is proved on the whole ambient space, hence also
on every closed selected simplex and every complete entrance facet. -/
theorem cellTangentialPolynomial_represents (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (u : LinearMap.ker N.N) (a : Fin 3)
    (i : Q.G.Cell) (hi : i ∈ Q.network a) (x : E d) :
    (u.val.val.val i).val x =
      (cellTangentialPolynomial Q u.val i).val (p.tangentialProjection x) := by
  have hline := totalDegree_translate_eq_of_directional_zero
    (u.val.val.val i).property Q.normalAxis
    (normalDirectional_eq_zero_of_mem_kernel Q N u a i hi)
    (p.tangentialLift (p.tangentialProjection x)) (p.normalCoordinate x)
  rw [normal_decomposition Q x] at hline
  exact hline

/-- Actual matching on a common facet and its nonempty open projection
force equality of all coefficients as polynomial functions. -/
theorem cellTangentialPolynomial_eq_of_facet (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (u : LinearMap.ker N.N) (a : Fin 3)
    (i : Q.G.Cell) (hi : i ∈ Q.network a)
    (j : Q.G.Cell) (hj : j ∈ Q.network a)
    (hfacet : ∃ s ∈ Q.G.frameMesh.complex.faces,
      s.card = d ∧ convexHull ℝ (s : Set (E d)) ⊆ Q.G.cells i ∩ Q.G.cells j) :
    cellTangentialPolynomial Q u.val i = cellTangentialPolynomial Q u.val j := by
  apply Subtype.ext
  apply totalDegree_eq_of_eqOn_open (cellTangentialPolynomial Q u.val i).property
    (cellTangentialPolynomial Q u.val j).property isOpen_interior
    (Q.fullProjection a i hi j hj hfacet)
  intro z hz
  obtain ⟨x, hx, hproj⟩ := interior_subset hz
  rw [← hproj, ← cellTangentialPolynomial_represents Q N u a i hi,
    ← cellTangentialPolynomial_represents Q N u a j hj]
  exact u.val.val.property i j x hx.1 hx.2

end RitzPk.Completion.HighDim
