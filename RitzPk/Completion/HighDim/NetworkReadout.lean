import RitzPk.Completion.HighDim.PacketPullbacks
import RitzPk.Completion.Core.FacetConnectivity

/-!
# Complete network polynomials and the whole-port identity

Normal-kernel cell representatives propagate on the actual selected
full-facet chains. The three network polynomials remain independent.
Every root and child port point is assigned using the exact material
contact identities; matching of complete fields then transfers its value
from any selected incident cell to the trace evaluation cell.

Child gauge constants are retained in the port representatives. They
cancel only in the difference of the two complete port polynomials.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.HighDim
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators Classical

variable {d k : ℕ} {p : PacketParameters d k}

def networkCell (Q : MaterialGeometry d k p) (a : Fin 3) :
    {i : Q.G.Cell // i ∈ Q.network a} :=
  ⟨Classical.choose (Q.networkNonempty a), Classical.choose_spec (Q.networkNonempty a)⟩

def networkPolynomial (Q : MaterialGeometry d k p) (u : Q.H) (a : Fin 3) :
    totalDegreeSpace (d-1) k := cellTangentialPolynomial Q u (networkCell Q a).val

/-- Complete coefficient equality follows along the actual selected-cell
facet path. No common polynomial is assumed of the three networks. -/
theorem cellTangentialPolynomial_eq_network (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (u : LinearMap.ker N.N) (a : Fin 3)
    (i : Q.G.Cell) (hi : i ∈ Q.network a) :
    cellTangentialPolynomial Q u.val i = networkPolynomial Q u.val a := by
  have hpath := selectedFullFacet_connected (by have := p.dimension; omega)
    Q.G.frameMesh (Q.network a) (Q.networkInteriorConnected a)
    ⟨i, hi⟩ (networkCell Q a)
  exact eq_of_facetPath
    (fun t : {j : Q.G.Cell // j ∈ Q.network a} => cellTangentialPolynomial Q u.val t.val)
    (fun s t h => cellTangentialPolynomial_eq_of_facet Q N u a
      s.val s.property t.val t.property h) hpath

theorem networkPolynomial_represents (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (u : LinearMap.ker N.N) (a : Fin 3)
    (i : Q.G.Cell) (hi : i ∈ Q.network a) (x : E d) :
    (u.val.val.val i).val x = (networkPolynomial Q u.val a).val
      (p.tangentialProjection x) := by
  rw [cellTangentialPolynomial_represents Q N u a i hi,
    cellTangentialPolynomial_eq_network Q N u a i hi]

theorem root_port_has_network_cell (Q : MaterialGeometry d k p)
    (a : Fin 2) (y : Q.G.Boundary) (hy : y.val ∈ p.port a) :
    ∃ i ∈ Q.network (rootNetwork a), y.val ∈ Q.G.cells i := by
  have hm : y.val ∈ (⋃ i ∈ Q.network (rootNetwork a), Q.G.cells i) ∩
      frontier (Q.G.parent : Set (E d)) := by
    rw [Q.networkRootContacts]
    exact mem_iUnion.mpr ⟨a, by simpa using hy⟩
  obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hm.1
  exact ⟨j, hj, hx⟩

theorem child_port_has_network_cell (Q : MaterialGeometry d k p)
    (i : Fin Q.G.count) (a : Fin 2) (y : Q.G.Boundary) (hy : y.val ∈ p.port a) :
    ∃ j ∈ Q.network (childNetwork (materialStage Q i) a),
      (Q.G.child i).apply y.val ∈ Q.G.cells j := by
  have hm : (Q.G.child i).apply y.val ∈
      (⋃ j ∈ Q.network (childNetwork (materialStage Q i) a), Q.G.cells j) ∩
        ((Q.G.child i).apply '' frontier (Q.G.parent : Set (E d))) := by
    rw [Q.networkChildContacts]
    refine mem_iUnion.mpr ⟨a, ?_⟩
    simpa only [materialStage, if_true] using
      (show (Q.G.child i).apply y.val ∈ (Q.G.child i).apply '' p.port a from
        ⟨y.val, hy, rfl⟩)
  obtain ⟨j, hj, hx⟩ := mem_iUnion₂.mp hm.1
  exact ⟨j, hj, hx⟩

theorem rawRoot_on_port (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (u : LinearMap.ker N.N)
    (a : Fin 2) (y : Q.G.Boundary) (hy : y.val ∈ p.port a) :
    Q.G.rawRoot Q.g k u.val y =
      (networkPolynomial Q u.val (rootNetwork a)).val (p.tangentialProjection y.val) := by
  obtain ⟨i, hi, hiy⟩ := root_port_has_network_cell Q a y hy
  change (u.val.val.val (Q.g.rootCell y)).val y.val = _
  rw [u.val.val.property (Q.g.rootCell y) i y.val (Q.g.rootIncident y) hiy]
  exact networkPolynomial_represents Q N u (rootNetwork a) i hi y.val

theorem rawChild_on_port (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (u : LinearMap.ker N.N)
    (i : Fin Q.G.count) (a : Fin 2) (y : Q.G.Boundary) (hy : y.val ∈ p.port a) :
    Q.G.rawChild Q.g k i u.val y =
      (networkPolynomial Q u.val (childNetwork (materialStage Q i) a)).val
        (physicalTangentialPullback Q i (p.tangentialProjection y.val)) := by
  obtain ⟨j, hj, hjy⟩ := child_port_has_network_cell Q i a y hy
  change (u.val.val.val (Q.g.childCell i y)).val ((Q.G.child i).apply y.val) = _
  rw [u.val.val.property (Q.g.childCell i y) j ((Q.G.child i).apply y.val)
    (Q.g.childIncident i y) hjy,
    networkPolynomial_represents Q N u (childNetwork (materialStage Q i) a) j hj,
    physicalTangentialPullback_represents]

def childPortPolynomial (Q : MaterialGeometry d k p) (u : Q.H)
    (i : Fin Q.G.count) (a : Fin 2) : totalDegreeSpace (d-1) k :=
  physicalPolynomialPullback Q i (networkPolynomial Q u (childNetwork (materialStage Q i) a))-
    ⟨fun _ => Q.G.rawChild Q.g k i u Q.g.anchor, const_mem _ _ _⟩

theorem childPortPolynomial_spec (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (u : LinearMap.ker N.N)
    (i : Fin Q.G.count) (a : Fin 2) (y : Q.G.Boundary) (hy : y.val ∈ p.port a) :
    (Q.frame.child i u.val).val y =
      (childPortPolynomial Q u.val i a).val (p.tangentialProjection y.val) := by
  change Q.G.rawChild Q.g k i u.val y-Q.G.rawChild Q.g k i u.val Q.g.anchor = _
  rw [rawChild_on_port Q N u i a y hy]
  rfl

def contrastPortPolynomial (Q : MaterialGeometry d k p) (u : Q.H) (a : Fin 2) :
    totalDegreeSpace (d-1) k :=
  (∑ i, Q.weight i • childPortPolynomial Q u i a)-
    (3/2 : ℝ) • networkPolynomial Q u (rootNetwork a)

theorem contrastPortPolynomial_spec (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (u : LinearMap.ker N.N)
    (a : Fin 2) (y : Q.G.Boundary) (hy : y.val ∈ p.port a) :
    (Q.contrast u.val).val y =
      (contrastPortPolynomial Q u.val a).val (p.tangentialProjection y.val) := by
  rw [Q.contrast_apply]
  simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul,
    Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    contrastPortPolynomial]
  congr 1
  · apply Finset.sum_congr rfl
    intro i hi
    rw [childPortPolynomial_spec Q N u i a y hy]
  · change (3/2 : ℝ)*Q.G.rawRoot Q.g k u.val y = _
    rw [rawRoot_on_port Q N u a y hy]

theorem contrast_wholePorts (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (u : LinearMap.ker N.N) :
    HasWholePortPolynomials Q (Q.contrast u.val) := by
  intro a
  exact ⟨contrastPortPolynomial Q u.val a, contrastPortPolynomial_spec Q N u a⟩

theorem contrast_mem_readout (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (R : FullPortReadout Q) (u : LinearMap.ker N.N) :
    Q.contrast u.val ∈ R.space :=
  (R.membership _).mpr (contrast_wholePorts Q N u)

/-- Exact finite algebra of the port contrast. Constants cancel here,
after both whole-port representatives have been constructed. -/
theorem contrastPortPolynomial_difference (Q : MaterialGeometry d k p) (u : Q.H) :
    contrastPortPolynomial Q u 1-contrastPortPolynomial Q u 0 =
      physicalStagePullback Q false (networkPolynomial Q u 1-networkPolynomial Q u 0)+
      physicalStagePullback Q true (networkPolynomial Q u 2-networkPolynomial Q u 1)-
      (3/2 : ℝ) • (networkPolynomial Q u 2-networkPolynomial Q u 0) := by
  have hchild (i : Fin Q.G.count) :
      Q.weight i • (childPortPolynomial Q u i 1-childPortPolynomial Q u i 0) =
        (if materialStage Q i = false then Q.weight i • physicalPolynomialPullback Q i
          (networkPolynomial Q u 1-networkPolynomial Q u 0) else 0)+
        (if materialStage Q i = true then Q.weight i • physicalPolynomialPullback Q i
          (networkPolynomial Q u 2-networkPolynomial Q u 1) else 0) := by
    cases hb : materialStage Q i <;>
      simp [childPortPolynomial, childNetwork, hb, map_sub, smul_sub]
  unfold contrastPortPolynomial
  simp only [rootNetwork, Fin.val_zero, Fin.val_one, if_true, if_neg (by decide : (1 : ℕ) ≠ 0)]
  have hs : (∑ i, Q.weight i • childPortPolynomial Q u i 1)-
      (∑ i, Q.weight i • childPortPolynomial Q u i 0) =
      physicalStagePullback Q false (networkPolynomial Q u 1-networkPolynomial Q u 0)+
      physicalStagePullback Q true (networkPolynomial Q u 2-networkPolynomial Q u 1) := by
    rw [← Finset.sum_sub_distrib]
    simp only [physicalStagePullback, LinearMap.sum_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    refine (smul_sub (Q.weight i) (childPortPolynomial Q u i 1)
      (childPortPolynomial Q u i 0)).symm.trans ((hchild i).trans ?_)
    split_ifs <;> rfl
  rw [show ((∑ i, Q.weight i • childPortPolynomial Q u i 1)-
      (3/2 : ℝ) • networkPolynomial Q u 2)-
      ((∑ i, Q.weight i • childPortPolynomial Q u i 0)-
        (3/2 : ℝ) • networkPolynomial Q u 0) =
      ((∑ i, Q.weight i • childPortPolynomial Q u i 1)-
        (∑ i, Q.weight i • childPortPolynomial Q u i 0))-
          (3/2 : ℝ) • (networkPolynomial Q u 2-networkPolynomial Q u 0) by
        rw [smul_sub]
        abel]
  rw [hs]

/-- The actual readout satisfies the complete packet identity on every
tangential point, hence in particular on the invariant compact box. -/
theorem kernel_whole_port_identity (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (R : FullPortReadout Q) (u : LinearMap.ker N.N)
    (z : E (d-1)) :
    (R.read ⟨Q.contrast u.val, contrast_mem_readout Q N R u⟩).val z =
      (∑ i, (Q.weight i/2)*(networkPolynomial Q u.val 2-networkPolynomial Q u.val 0).val
        (physicalTangentialPullback Q i z))-
      (3/2 : ℝ)*(networkPolynomial Q u.val 2-networkPolynomial Q u.val 0).val z := by
  rw [R.represents ⟨Q.contrast u.val, contrast_mem_readout Q N R u⟩
    (contrastPortPolynomial Q u.val 0) (contrastPortPolynomial Q u.val 1)
    (contrastPortPolynomial_spec Q N u 0) (contrastPortPolynomial_spec Q N u 1),
    contrastPortPolynomial_difference, physical_three_network_difference]
  simp only [Submodule.coe_sub, Pi.sub_apply, Submodule.coe_smul, Pi.smul_apply,
    smul_eq_mul, physicalFullPullback, LinearMap.sum_apply, LinearMap.smul_apply,
    Submodule.coe_sum, Finset.sum_apply]
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  change (1 / 2 : ℝ) * (Q.weight i *
    ((networkPolynomial Q u.val 2).val (physicalTangentialPullback Q i z) -
      (networkPolynomial Q u.val 0).val (physicalTangentialPullback Q i z))) = _
  ring

end RitzPk.Completion.HighDim
