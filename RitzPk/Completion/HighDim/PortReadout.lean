import RitzPk.Completion.HighDim.NormalForm
import RitzPk.Polynomial.LineIdentity

/-!
# Polynomial readout on the entire two ports

Each projected port contains a specified nonempty open box. Polynomial
uniqueness on that box makes the actual whole-port representatives unique.
Their difference is a linear map on precisely the traces admitting such
representatives. No boundary point sampling or extension to all traces is
used in the construction.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators

variable {d k : ℕ} {p : PacketParameters d k}

namespace PacketParameters

/-- The normal-zero right inverse of the tangential coordinate projection. -/
def tangentialLift (_p : PacketParameters d k) (z : E (d-1)) : E d :=
  WithLp.toLp 2 (fun i => if hi : i.val < d-1 then z ⟨i.val, hi⟩ else 0)

@[simp] theorem tangentialProjection_lift (p : PacketParameters d k)
    (z : E (d-1)) : p.tangentialProjection (p.tangentialLift z) = z := by
  ext j
  simp [tangentialProjection, tangentialLift, tangentialIndex, j.isLt]

@[simp] theorem normalCoordinate_lift (p : PacketParameters d k)
    (z : E (d-1)) : p.normalCoordinate (p.tangentialLift z) = 0 := by
  simp [normalCoordinate, normalIndex, tangentialLift]

/-- The actual coordinate lift is linear, so restriction to the normal-zero
slice preserves the entire total-degree polynomial space. -/
def tangentialLiftLinear (p : PacketParameters d k) : E (d-1) →ₗ[ℝ] E d where
  toFun := p.tangentialLift
  map_add' z w := by
    ext i
    by_cases hi : i.val < d-1 <;>
      simp [tangentialLift, hi, PiLp.add_apply]
  map_smul' c z := by
    ext i
    by_cases hi : i.val < d-1 <;>
      simp [tangentialLift, hi, PiLp.smul_apply]

def tangentialProjectionLinear (p : PacketParameters d k) : E d →ₗ[ℝ] E (d-1) where
  toFun := p.tangentialProjection
  map_add' x y := by ext i; rfl
  map_smul' c x := by ext i; rfl

theorem tangentialLift_projection_apply (p : PacketParameters d k)
    (x : E d) (i : Fin d) (hi : i.val < d-1) :
    p.tangentialLift (p.tangentialProjection x) i = x i := by
  have hind : tangentialIndex (⟨i.val, hi⟩ : Fin (d-1)) = i := Fin.ext rfl
  simp [tangentialLift, tangentialProjection, hi, hind]

/-- Compactness of the actual anisotropic invariant-box candidate. -/
theorem closedBox_compact (p : PacketParameters d k) : IsCompact p.closedBox := by
  let L : (Fin (d-1) → ℝ) →ₗ[ℝ] E (d-1) :=
    { toFun := WithLp.toLp 2
      map_add' x y := by ext i; rfl
      map_smul' c x := by ext i; rfl }
  let B : Set (Fin (d-1) → ℝ) :=
    Set.pi Set.univ (fun i => Set.Icc (-p.halfWidth i) (p.halfWidth i))
  have hB : IsCompact B := isCompact_univ_pi (fun _ => isCompact_Icc)
  have he : p.closedBox = L '' B := by
    ext z
    constructor
    · intro hz
      refine ⟨fun i => z i, ?_, ?_⟩
      · intro i hi
        exact abs_le.mp (hz i)
      · ext i
        rfl
    · rintro ⟨w, hw, rfl⟩
      intro i
      exact abs_le.mpr (hw i (mem_univ i))
  rw [he]
  exact hB.image L.toContinuousLinearMap.continuous

theorem closedBox_nonempty (p : PacketParameters d k) : p.closedBox.Nonempty := by
  refine ⟨0, ?_⟩
  intro i
  simpa using (p.halfWidth_pos i).le

/-- A strict box inside the projected closed port. Its full dimension is
what supplies polynomial uniqueness, including all tangential variables. -/
def portCore (_p : PacketParameters d k) (a : Fin 2) : Set (E (d-1)) :=
  {z | ∀ j : Fin (d-1),
    if j.val = 0 then |z j-portCenter a| < 1/8
    else if j.val+1 = d-1 then 3 < z j ∧ z j < 4
    else |z j| < 1/8}

theorem isOpen_portCore (p : PacketParameters d k) (a : Fin 2) :
    IsOpen (p.portCore a) := by
  have he : p.portCore a = ⋂ j : Fin (d-1),
      {z : E (d-1) | if j.val = 0 then |z j-portCenter a| < 1/8
        else if j.val+1 = d-1 then 3 < z j ∧ z j < 4
        else |z j| < 1/8} := by
    ext z
    simp only [portCore, mem_setOf_eq, mem_iInter]
  rw [he]
  apply isOpen_iInter_of_finite
  intro j
  have hj : Continuous (fun z : E (d-1) => z j) := PiLp.continuous_apply 2 _ j
  by_cases hzero : j.val = 0
  · simp only [hzero, if_true]
    exact isOpen_lt (hj.sub continuous_const).abs continuous_const
  · simp only [hzero, if_false]
    by_cases hlast : j.val+1 = d-1
    · simp only [hlast, if_true]
      exact (isOpen_lt continuous_const hj).inter (isOpen_lt hj continuous_const)
    · simp only [hlast, if_false]
      exact isOpen_lt hj.abs continuous_const

theorem portCore_nonempty (p : PacketParameters d k) (a : Fin 2) :
    (p.portCore a).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun j : Fin (d-1) =>
    if j.val = 0 then portCenter a else if j.val+1 = d-1 then 7/2 else 0), ?_⟩
  intro j
  by_cases hzero : j.val = 0
  · simp [hzero]
  · by_cases hlast : j.val+1 = d-1
    · norm_num [hzero, hlast]
    · norm_num [hzero, hlast]

theorem tangentialLift_mem_port (p : PacketParameters d k) (a : Fin 2)
    {z : E (d-1)} (hz : z ∈ p.portCore a) : p.tangentialLift z ∈ p.port a := by
  refine ⟨normalCoordinate_lift p z, ?_⟩
  intro j
  have hj := hz j
  have hlift : p.tangentialLift z (tangentialIndex j) = z j := by
    simp [tangentialLift, tangentialIndex, j.isLt]
  rw [hlift]
  by_cases hzero : j.val = 0
  · simp only [hzero, if_true] at hj ⊢
    exact hj.le
  · by_cases hlast : j.val+1 = d-1
    · simp only [hzero, if_false, hlast, if_true] at hj ⊢
      exact ⟨hj.1.le, hj.2.le⟩
    · simp only [hzero, if_false, hlast] at hj ⊢
      exact hj.le

end PacketParameters

/-- Every point in the open projected core is represented by an actual
boundary point of the material parent, on the entire prescribed port. -/
theorem portCore_boundary_lift (Q : MaterialGeometry d k p) (a : Fin 2)
    {z : E (d-1)} (hz : z ∈ p.portCore a) :
    ∃ y : Q.G.Boundary, y.val ∈ p.port a ∧ p.tangentialProjection y.val = z := by
  have hp := p.tangentialLift_mem_port a hz
  exact ⟨⟨p.tangentialLift z, Q.portBoundary a hp⟩, hp, p.tangentialProjection_lift z⟩

/-- A polynomial representative on each entire port, in actual material
coordinates. Membership is established before applying the readout. -/
def HasWholePortPolynomials (Q : MaterialGeometry d k p) (x : Q.X) : Prop :=
  ∀ a : Fin 2, ∃ q : totalDegreeSpace (d-1) k,
    ∀ y : Q.G.Boundary, y.val ∈ p.port a →
      x.val y = q.val (p.tangentialProjection y.val)

structure FullPortReadout (Q : MaterialGeometry d k p) where
  space : Submodule ℝ Q.X
  membership : ∀ x, x ∈ space ↔ HasWholePortPolynomials Q x
  read : space →ₗ[ℝ] totalDegreeSpace (d-1) k
  represents : ∀ x : space, ∀ q₀ q₁ : totalDegreeSpace (d-1) k,
    (∀ y : Q.G.Boundary, y.val ∈ p.port 0 →
      x.val.val y = q₀.val (p.tangentialProjection y.val)) →
    (∀ y : Q.G.Boundary, y.val ∈ p.port 1 →
      x.val.val y = q₁.val (p.tangentialProjection y.val)) →
    read x = q₁-q₀

/-- Equality on a whole material port determines the entire tangential
polynomial function. The proof uses a full open box, not finitely many nodes. -/
theorem wholePortPolynomial_unique (Q : MaterialGeometry d k p) (a : Fin 2)
    (x : Q.X) (q r : totalDegreeSpace (d-1) k)
    (hq : ∀ y : Q.G.Boundary, y.val ∈ p.port a →
      x.val y = q.val (p.tangentialProjection y.val))
    (hr : ∀ y : Q.G.Boundary, y.val ∈ p.port a →
      x.val y = r.val (p.tangentialProjection y.val)) : q = r := by
  apply Subtype.ext
  apply totalDegree_eq_of_eqOn_open q.property r.property
    (p.isOpen_portCore a) (p.portCore_nonempty a)
  intro z hz
  obtain ⟨y, hy, hproj⟩ := portCore_boundary_lift Q a hz
  rw [← hproj]
  exact (hq y hy).symm.trans (hr y hy)

def wholePortSpace (Q : MaterialGeometry d k p) : Submodule ℝ Q.X where
  carrier := HasWholePortPolynomials Q
  zero_mem' := by
    intro a
    exact ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    intro x y hx hy a
    obtain ⟨qx, hqx⟩ := hx a
    obtain ⟨qy, hqy⟩ := hy a
    refine ⟨qx+qy, ?_⟩
    intro z hz
    change x.val z+y.val z = qx.val (p.tangentialProjection z.val)+
      qy.val (p.tangentialProjection z.val)
    rw [hqx z hz, hqy z hz]
  smul_mem' := by
    intro c x hx a
    obtain ⟨q, hq⟩ := hx a
    refine ⟨c • q, ?_⟩
    intro z hz
    change c*x.val z = c*q.val (p.tangentialProjection z.val)
    rw [hq z hz]

def portPolynomial (Q : MaterialGeometry d k p) (x : wholePortSpace Q)
    (a : Fin 2) : totalDegreeSpace (d-1) k := Classical.choose (x.property a)

theorem portPolynomial_spec (Q : MaterialGeometry d k p) (x : wholePortSpace Q)
    (a : Fin 2) (y : Q.G.Boundary) (hy : y.val ∈ p.port a) :
    x.val.val y = (portPolynomial Q x a).val (p.tangentialProjection y.val) :=
  Classical.choose_spec (x.property a) y hy

/-- Uniqueness of actual representatives supplies additivity and homogeneity. -/
def portPolynomialLinear (Q : MaterialGeometry d k p) (a : Fin 2) :
    wholePortSpace Q →ₗ[ℝ] totalDegreeSpace (d-1) k where
  toFun x := portPolynomial Q x a
  map_add' x y := by
    apply wholePortPolynomial_unique Q a (x.val+y.val)
      (portPolynomial Q (x+y) a) (portPolynomial Q x a+portPolynomial Q y a)
      (portPolynomial_spec Q (x+y) a)
    intro z hz
    change x.val.val z+y.val.val z = (portPolynomial Q x a).val
      (p.tangentialProjection z.val)+(portPolynomial Q y a).val (p.tangentialProjection z.val)
    rw [portPolynomial_spec Q x a z hz, portPolynomial_spec Q y a z hz]
  map_smul' c x := by
    apply wholePortPolynomial_unique Q a (c • x.val)
      (portPolynomial Q (c • x) a) (c • portPolynomial Q x a)
      (portPolynomial_spec Q (c • x) a)
    intro z hz
    change c*x.val.val z = c*(portPolynomial Q x a).val (p.tangentialProjection z.val)
    rw [portPolynomial_spec Q x a z hz]

/-- The desired readout is the second whole-port polynomial minus the first. -/
def fullPortReadout (Q : MaterialGeometry d k p) : FullPortReadout Q where
  space := wholePortSpace Q
  membership _ := Iff.rfl
  read := portPolynomialLinear Q 1-portPolynomialLinear Q 0
  represents x q₀ q₁ h₀ h₁ := by
    have he₀ : portPolynomial Q x 0 = q₀ :=
      wholePortPolynomial_unique Q 0 x.val _ _ (portPolynomial_spec Q x 0) h₀
    have he₁ : portPolynomial Q x 1 = q₁ :=
      wholePortPolynomial_unique Q 1 x.val _ _ (portPolynomial_spec Q x 1) h₁
    change portPolynomial Q x 1-portPolynomial Q x 0 = q₁-q₀
    rw [he₀, he₁]

/-- The literal ridge is zero on the positive first-coordinate port and
one on the negative first-coordinate port. The other port coordinates
remain unrestricted within their specified whole closed box. -/
theorem ridge_on_port (p : PacketParameters d k) (a : Fin 2)
    {y : E d} (hy : y ∈ p.port a) :
    PacketParameters.ridge (y ⟨0, by have := p.dimension; omega⟩) = (a.val : ℝ) := by
  have hfirst := hy.2 (⟨0, by have := p.dimension; omega⟩ : Fin (d-1))
  have hb : |y ⟨0, by have := p.dimension; omega⟩-PacketParameters.portCenter a| ≤ 1/8 := by
    simpa only [PacketParameters.tangentialIndex, if_pos rfl, if_true] using hfirst
  fin_cases a
  · norm_num [PacketParameters.portCenter] at hb
    have hleft := (abs_le.mp hb).1
    have h₀ : ¬ y ⟨0, by have := p.dimension; omega⟩ ≤ -1/2 := by linarith
    have h₁ : ¬ y ⟨0, by have := p.dimension; omega⟩ ≤ 1/2 := by linarith
    rw [PacketParameters.ridge, if_neg h₀, if_neg h₁]
    norm_num
  · norm_num [PacketParameters.portCenter] at hb
    have hright := (abs_le.mp hb).2
    have h₀ : y ⟨0, by have := p.dimension; omega⟩ ≤ -1/2 := by linarith
    simp [PacketParameters.ridge, h₀]

/-- The signal is the actual root trace of the supplied admissible trial. -/
def materialSignal (Q : MaterialGeometry d k p) : Q.X := Q.frame.root Q.trial

theorem materialSignal_formula (Q : MaterialGeometry d k p) (y : Q.G.Boundary) :
    (materialSignal Q).val y =
      PacketParameters.ridge (y.val ⟨0, by have := p.dimension; omega⟩) -
      PacketParameters.ridge (Q.g.anchor.val ⟨0, by have := p.dimension; omega⟩) :=
  Q.trialRoot y

def signalPortPolynomial (Q : MaterialGeometry d k p) (a : Fin 2) :
    totalDegreeSpace (d-1) k :=
  ⟨fun _ => (a.val : ℝ)-PacketParameters.ridge
    (Q.g.anchor.val ⟨0, by have := p.dimension; omega⟩), const_mem _ _ _⟩

theorem signalPortPolynomial_spec (Q : MaterialGeometry d k p) (a : Fin 2)
    (y : Q.G.Boundary) (hy : y.val ∈ p.port a) :
    (materialSignal Q).val y =
      (signalPortPolynomial Q a).val (p.tangentialProjection y.val) := by
  rw [materialSignal_formula, ridge_on_port p a hy]
  rfl

theorem materialSignal_wholePorts (Q : MaterialGeometry d k p) :
    HasWholePortPolynomials Q (materialSignal Q) := by
  intro a
  exact ⟨signalPortPolynomial Q a, signalPortPolynomial_spec Q a⟩

theorem materialSignal_mem (Q : MaterialGeometry d k p) (R : FullPortReadout Q) :
    materialSignal Q ∈ R.space :=
  (R.membership _).mpr (materialSignal_wholePorts Q)

/-- Every whole-port readout satisfying the representation law reads the
actual signal as the constant polynomial one. -/
theorem materialSignal_read_one (Q : MaterialGeometry d k p) (R : FullPortReadout Q)
    (z : E (d-1)) :
    (R.read ⟨materialSignal Q, materialSignal_mem Q R⟩).val z = 1 := by
  have hread := R.represents ⟨materialSignal Q, materialSignal_mem Q R⟩
    (signalPortPolynomial Q 0) (signalPortPolynomial Q 1)
    (signalPortPolynomial_spec Q 0) (signalPortPolynomial_spec Q 1)
  rw [hread]
  simp [signalPortPolynomial]
  <;> ring

end RitzPk.Completion.HighDim
