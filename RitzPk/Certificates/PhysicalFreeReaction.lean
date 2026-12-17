import RitzPk.Interface.FiniteEvaluationBounds
import RitzPk.Geometry.CanonicalDualSobolev
import RitzPk.Analysis.PkEssentialSup

/-!
Produced depth-uniform reaction bounds for actual canonical dual fields.

The fixed frame's full nodal interpolant bounds the root upper form.
The fixed collar's full nodal interpolant bounds its actual mixed energy
against every collar field.  Reading an arbitrary completed field gives
its actual root trace minus one anchor value, bounded by twice the
whole-cell bound.  The positive ordinary-cap response then gives the
uniform core term.  No probe is minimized, and the free-field theorem
imposes no outer boundary condition.

The H01 specialization uses the existing same-domain equivalence and
derives the finite essential supremum and whole-cell pointwise bounds.
It retains the actual convex/regular-open outer hypotheses explicitly.
Constants are fixed for G, g, k and the chosen root/constant state;
they are independent of depth and of the probe.  No uniformity over
degrees, changing seed geometries, or arbitrary collars is asserted.

Source-written continuation; not kernel checked in this environment.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Classical ENNReal

variable {d : ℕ}
namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ)

/-- The actual frame-cardinal fields, after the same one-anchor gauge
projection used in meshResponseFrame.zeroChild. -/
def rootEvaluationGenerators
    (a : MassIndex ↥(topVertexFinset G.frameMesh.complex) k) : G.Gauge g k :=
  gaugeSplit (fun _ : G.Cell => k) G.cells (g.rootCell g.anchor) g.anchor.val
    (globalCardinalField (k := k) G.frameMesh.complex
      (topVertexFinset G.frameMesh.complex) a)

variable (hk : 0 < k)

def rootEvaluationConstant : ℝ :=
  finiteActionConstant (G.meshResponseFrame g k hk).bare
    (G.rootEvaluationGenerators g k)

theorem rootEvaluationConstant_nonneg : 0 ≤ G.rootEvaluationConstant g k hk :=
  finiteActionConstant_nonneg _ _

def rootEvaluationRadius : ℝ := 2 * Real.sqrt (G.rootEvaluationConstant g k hk)

theorem rootEvaluationRadius_nonneg : 0 ≤ G.rootEvaluationRadius g k hk := by
  unfold rootEvaluationRadius
  positivity

theorem rootData_abs_le (f : G.Boundary → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hf : ∀ x, |f x| ≤ M) (y : E d) : |G.rootData f y| ≤ M := by
  unfold rootData
  split_ifs with hy
  · exact hf ⟨y,hy⟩
  · simpa only [abs_zero] using hM

theorem zeroChild_finiteCoefficients (x : G.Trace g k) :
    (G.meshResponseFrame g k hk).zeroChild x =
      finiteCoefficientLift (G.rootEvaluationGenerators g k)
        (fun a => G.rootData x.val (globalLatticeNode
          (topVertexFinset G.frameMesh.complex) a)) := by
  change gaugeSplit (fun _ : G.Cell => k) G.cells (g.rootCell g.anchor) g.anchor.val
    (globalPkInterpolant G.frameMesh.complex (topVertexFinset G.frameMesh.complex)
      (G.rootData x.val)) = _
  rw [globalPkInterpolant_coefficients]
  simp [globalCoefficientInterpolation,finiteCoefficientLift,
    rootEvaluationGenerators,map_sum,map_smul]

/-- The fixed upper form is controlled by all actual boundary values.
Its finite matrix constant is computed from actual polynomial energies. -/
theorem rootUpper_of_trace_bound (x : G.Trace g k) (M : ℝ) (hM : 0 ≤ M)
    (hx : ∀ y, |x.val y| ≤ M) :
    (G.meshResponseFrame g k hk).upper x x ≤
      G.rootEvaluationConstant g k hk * (M*M) := by
  let q := fun a : MassIndex ↥(topVertexFinset G.frameMesh.complex) k => G.rootData x.val
    (globalLatticeNode (topVertexFinset G.frameMesh.complex) a)
  have hq (a : MassIndex ↥(topVertexFinset G.frameMesh.complex) k) : |q a| ≤ M :=
    G.rootData_abs_le x.val M hM hx _
  change (G.meshResponseFrame g k hk).bare
    ((G.meshResponseFrame g k hk).zeroChild x)
    ((G.meshResponseFrame g k hk).zeroChild x) ≤ _
  rw [G.zeroChild_finiteCoefficients g k hk x]
  exact (le_abs_self _).trans
    (finiteActionCoefficient_bound (G.meshResponseFrame g k hk).bare
      (G.rootEvaluationGenerators g k) q q M M hM hq hq)

theorem trace_anchor_zero (x : G.Trace g k) : x.val g.anchor = 0 := by
  obtain ⟨u,hu⟩ := x.property
  rw [← hu]
  exact u.property

/-- The true complete core-tree inverse supplies the quotient root.
Every full cap mode remains in the inverse's second component. -/
def coreReadRoot (n : ℕ) (p : meshMatchedPk (G.finiteCore n).val k) : G.Trace g k :=
  (G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk)
    (G.finiteCoreFullCapTreeEquiv g k hk n p).2.val

theorem coreReadRoot_value (n : ℕ) (p : meshMatchedPk (G.finiteCore n).val k)
    (x : G.Boundary) :
    (G.coreReadRoot g k hk n p).val x =
      G.coreRawTrace (G.finiteCore n) k p x -
        G.coreRawTrace (G.finiteCore n) k p g.anchor := by
  let Q := G.finiteCoreFullCapTreeEquiv g k hk n p
  have he (y : G.Boundary) : G.coreRawTrace (G.finiteCore n) k p y =
      (G.coreReadRoot g k hk n p).val y+Q.1 := by
    have h := G.assemblePhysicalCapTree_root g k hk n Q.1 Q.2 y
    rw [G.assemblePhysicalCapTree_read] at h
    exact h
  have hx := he x
  have ha := he g.anchor
  rw [G.trace_anchor_zero g k (G.coreReadRoot g k hk n p)] at ha
  linarith

theorem coreReadRoot_abs_le (n : ℕ) (p : meshMatchedPk (G.finiteCore n).val k)
    (M : ℝ)
    (hp : ∀ s y, y ∈ simplicialTopCellHull (G.finiteCore n).val.complex s →
      |(p.val s).val y| ≤ M) (x : G.Boundary) :
    |(G.coreReadRoot g k hk n p).val x| ≤ 2*M := by
  rw [G.coreReadRoot_value g k hk n p x]
  have hb (y : G.Boundary) : |G.coreRawTrace (G.finiteCore n) k p y| ≤ M :=
    hp (boundaryTopCell (G.finiteCore n).val y) y.val
      (boundaryTopCell_incident (G.finiteCore n).val y)
  calc
    _ ≤ |G.coreRawTrace (G.finiteCore n) k p x|+
        |G.coreRawTrace (G.finiteCore n) k p g.anchor| := abs_sub _ _
    _ ≤ M+M := add_le_add (hb x) (hb g.anchor)
    _ = _ := by ring

theorem coreReadRoot_upper (n : ℕ) (p : meshMatchedPk (G.finiteCore n).val k)
    (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ s y, y ∈ simplicialTopCellHull (G.finiteCore n).val.complex s →
      |(p.val s).val y| ≤ M) :
    (G.meshResponseFrame g k hk).upper
      (G.coreReadRoot g k hk n p) (G.coreReadRoot g k hk n p) ≤
      (G.rootEvaluationRadius g k hk * M)^2 := by
  have h := G.rootUpper_of_trace_bound g k hk (G.coreReadRoot g k hk n p)
    (2*M) (by positivity) (G.coreReadRoot_abs_le g k hk n p M hp)
  have he : G.rootEvaluationConstant g k hk * ((2*M)*(2*M)) =
      (G.rootEvaluationRadius g k hk*M)^2 := by
    unfold rootEvaluationRadius
    rw [mul_pow,mul_pow,Real.sq_sqrt (G.rootEvaluationConstant_nonneg g k hk)]
    ring
  exact h.trans_eq he

/-- Explicit finite coefficient constant for the actual fixed collar
functional.  It includes every collar field mode. -/
def collarPairingConstant (x : G.Trace g k) (c : ℝ) : ℝ :=
  finiteLinearConstant (G.collarEnergyAction k (G.collarRawSection g k (c,x)))
    (globalCardinalField (k := k) G.collarMesh.complex
      (topVertexFinset G.collarMesh.complex))

theorem collarPairingConstant_nonneg (x : G.Trace g k) (c : ℝ) :
    0 ≤ G.collarPairingConstant g k x c := finiteLinearConstant_nonneg _ _

include hk in
theorem collarPairing_bound (x : G.Trace g k) (c : ℝ)
    (p : meshMatchedPk G.collarMesh k) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ s y, y ∈ simplicialTopCellHull G.collarMesh.complex s →
      |(p.val s).val y| ≤ M) :
    |meshFieldEnergy G.collarMesh k (G.collarRawSection g k (c,x)) p| ≤
      G.collarPairingConstant g k x c * M :=
  matchedLinearEvaluation_bound G.collarMesh.complex
    (topVertexFinset G.collarMesh.complex) (subset_topVertexFinset _) hk
    (G.collarEnergyAction k (G.collarRawSection g k (c,x))) p M hM hp

theorem rootUpper_symmetric : actionSymmetric (G.meshResponseFrame g k hk).upper :=
  pullAction_symm _ (G.meshResponseFrame g k hk).bareSymm _

/-- The produced whole-root section is injective, so the actual bare
positive form pulls back to a positive form on the entire trace space. -/
theorem rootUpper_positive : actionPositive (G.meshResponseFrame g k hk).upper := by
  let F := G.meshResponseFrame g k hk
  intro x hx
  apply F.barePos
  intro hz
  apply hx
  have h := congrArg F.root hz
  change F.root (F.zeroChild x) = F.root 0 at h
  rwa [F.rootSection,map_zero] at h

theorem collarRawSection_zero_constant (x : G.Trace g k) :
    G.collarRawSection g k (0,x) = G.collarSection g k x := by
  have he : G.rootTraceWithConstant g k (0,x) = x.val := by
    funext y
    exact add_zero _
  change G.collarInterpolation k (G.rootTraceWithConstant g k (0,x)) =
    G.collarInterpolation k x.val
  rw [he]

/-- Pair a fixed actual collar-cardinal field against the actual linear
zero-constant collar extension of an arbitrary complete root trace. -/
def collarGeneratorFunctional
    (a : MassIndex ↥(topVertexFinset G.collarMesh.complex) k) : G.Trace g k →ₗ[ℝ] ℝ :=
  ((G.collarEnergyAction k).flip
    (globalCardinalField (k := k) G.collarMesh.complex
      (topVertexFinset G.collarMesh.complex) a)).comp (G.collarSection g k)

/-- One fixed collar constant works simultaneously for all root states.
The Riesz form is the actual positive upper form, not an assumed norm. -/
def collarUniformRadius : ℝ :=
  ∑ a : MassIndex ↥(topVertexFinset G.collarMesh.complex) k,
    positiveFunctionalRadius (G.meshResponseFrame g k hk).upper
      (G.rootUpper_positive g k hk) (G.collarGeneratorFunctional g k a)

theorem collarUniformRadius_nonneg : 0 ≤ G.collarUniformRadius g k hk :=
  Finset.sum_nonneg (fun _ _ => positiveFunctionalRadius_nonneg _ _ _)

theorem collarPairingConstant_zero_le (x : G.Trace g k) :
    G.collarPairingConstant g k x 0 ≤
      G.collarUniformRadius g k hk * Real.sqrt ((G.meshResponseFrame g k hk).upper x x) := by
  unfold collarPairingConstant finiteLinearConstant
  rw [G.collarRawSection_zero_constant g k x]
  calc
    _ ≤ ∑ a : MassIndex ↥(topVertexFinset G.collarMesh.complex) k,
        positiveFunctionalRadius (G.meshResponseFrame g k hk).upper
          (G.rootUpper_positive g k hk) (G.collarGeneratorFunctional g k a) *
            Real.sqrt ((G.meshResponseFrame g k hk).upper x x) := by
      apply Finset.sum_le_sum
      intro a ha
      exact positiveFunctional_bound (G.meshResponseFrame g k hk).upper
        (G.rootUpper_positive g k hk) (G.rootUpper_symmetric g k hk)
        (G.collarGeneratorFunctional g k a) x
    _ = _ := by rw [collarUniformRadius,Finset.sum_mul]

theorem collarPairing_uniform (x : G.Trace g k)
    (p : meshMatchedPk G.collarMesh k) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ s y, y ∈ simplicialTopCellHull G.collarMesh.complex s →
      |(p.val s).val y| ≤ M) :
    |meshFieldEnergy G.collarMesh k (G.collarRawSection g k (0,x)) p| ≤
      G.collarUniformRadius g k hk * Real.sqrt ((G.meshResponseFrame g k hk).upper x x) * M :=
  (G.collarPairing_bound g k hk x 0 p M hM hp).trans
    (mul_le_mul_of_nonneg_right (G.collarPairingConstant_zero_le g k hk x) hM)

/-- A fixed-state free reaction constant, independent of depth.  Raw
nonzero common constants have their full collar contribution retained. -/
def canonicalFreeReactionConstant (x : G.Trace g k) (c : ℝ) : ℝ :=
  G.rootEvaluationRadius g k hk * Real.sqrt ((G.meshResponseFrame g k hk).upper x x) +
    G.collarPairingConstant g k x c

theorem canonicalFreeReactionConstant_nonneg (x : G.Trace g k) (c : ℝ) :
    0 ≤ G.canonicalFreeReactionConstant g k hk x c :=
  add_nonneg (mul_nonneg (G.rootEvaluationRadius_nonneg g k hk) (Real.sqrt_nonneg _))
    (G.collarPairingConstant_nonneg g k x c)

variable (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
  (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)

/-- Produced uniform free-probe bound.  The quantifier is over the whole
completed matched space; no condition is imposed on its outer trace,
its core energy, or its terminal cap kernel. -/
theorem canonicalDualField_freeReaction (hd : 2 ≤ d) (n : ℕ) (hn : 0 < n)
    (x : G.Trace g k) (c : ℝ) (p : meshMatchedPk (G.completedMesh n) k)
    (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ s y, y ∈ G.completedCells n s → |(p.val s).val y| ≤ M) :
    |meshFieldEnergy (G.completedMesh n) k
      (G.canonicalDualField g k hk hconn n x c) p| ≤
      G.canonicalFreeReactionConstant g k hk x c * M := by
  let P := (G.completedFieldAssembly n k).symm p
  let F := G.meshResponseFrame g k hk
  let C := G.ordinaryCapResponse g k hk hconn
  let hC := G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn
  let A := (F.responseIter C hC n).val
  let y := G.coreReadRoot g k hk n P.val.1
  have hs : actionSymmetric C :=
    G.capResponse_symm g k hk G.capCells_compact G.capCells_interior_nonempty hconn
  have hpcore : ∀ s z, z ∈ simplicialTopCellHull (G.finiteCore n).val.complex s →
      |(P.val.1.val s).val z| ≤ M := by
    intro s z hz
    change |(((G.completedFieldAssembly n k).symm p).val.1.val s).val z| ≤ M
    rw [G.completedFieldAssembly_restrict_core n k p s]
    apply hp
    unfold completedCells
    rw [← G.completedSumIndex_cell n (Sum.inl s)]
    exact hz
  have hpcollar : ∀ s z, z ∈ simplicialTopCellHull G.collarMesh.complex s →
      |(P.val.2.val s).val z| ≤ M := by
    intro s z hz
    change |(((G.completedFieldAssembly n k).symm p).val.2.val s).val z| ≤ M
    rw [G.completedFieldAssembly_restrict_collar n k p s]
    apply hp
    unfold completedCells
    rw [← G.completedSumIndex_cell n (Sum.inr s)]
    exact hz
  have hroot : F.upper y y ≤ (G.rootEvaluationRadius g k hk*M)^2 :=
    G.coreReadRoot_upper g k hk n P.val.1 M hM hpcore
  have hupper (z : G.Trace g k) : A z z ≤ F.upper z z := by
    obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    dsimp [A]
    rw [hm]
    exact (F.response_bounds _ (F.responseIter_symm C hC hs m) _).2 z
  have hAy : 0 ≤ A y y := (F.responseIter C hC n).property y
  have hUx : 0 ≤ F.upper x x := ((F.responseIter C hC n).property x).trans (hupper x)
  have hcs := action_cauchy_sq A (F.responseIter_symm C hC hs n)
    (F.responseIter C hC n).property x y
  have hsqbound := hcs.trans (mul_le_mul (hupper x) ((hupper y).trans hroot) hAy hUx)
  have he : (G.rootEvaluationRadius g k hk * Real.sqrt (F.upper x x) * M)^2 =
      F.upper x x * (G.rootEvaluationRadius g k hk*M)^2 := by
    rw [mul_pow,mul_pow,Real.sq_sqrt hUx]
    ring
  rw [← he,← sq_abs (A x y)] at hsqbound
  have hpos : 0 ≤ G.rootEvaluationRadius g k hk * Real.sqrt (F.upper x x) * M :=
    mul_nonneg (mul_nonneg (G.rootEvaluationRadius_nonneg g k hk) (Real.sqrt_nonneg _)) hM
  have hresponse : |A x y| ≤ G.rootEvaluationRadius g k hk * Real.sqrt (F.upper x x) * M := by
    nlinarith [abs_nonneg (A x y)]
  rw [G.canonicalDualField_allProbe_pairing g k hk hconn hd n x c p]
  change |A x y+meshFieldEnergy G.collarMesh k (G.collarRawSection g k (c,x)) P.val.2| ≤ _
  calc
    _ ≤ |A x y|+|meshFieldEnergy G.collarMesh k (G.collarRawSection g k (c,x)) P.val.2| :=
      abs_add_le _ _
    _ ≤ G.rootEvaluationRadius g k hk * Real.sqrt (F.upper x x) * M+
        G.collarPairingConstant g k x c*M :=
      add_le_add hresponse (G.collarPairing_bound g k hk x c P.val.2 M hM hpcollar)
    _ = _ := by dsimp [canonicalFreeReactionConstant,F]; ring

/-- The normalized form needed by the existing PhysicalTreeDepth
consumer, now with both fixed constants produced from actual fields. -/
theorem canonicalDualField_freeReaction_uniform (hd : 2 ≤ d) (n : ℕ) (hn : 0 < n)
    (x : G.Trace g k) (p : meshMatchedPk (G.completedMesh n) k)
    (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ s y, y ∈ G.completedCells n s → |(p.val s).val y| ≤ M) :
    |meshFieldEnergy (G.completedMesh n) k
      (G.canonicalDualField g k hk hconn n x 0) p| ≤
      (G.rootEvaluationRadius g k hk+G.collarUniformRadius g k hk) *
        Real.sqrt ((G.meshResponseFrame g k hk).upper x x) * M := by
  apply (G.canonicalDualField_freeReaction g k hk hconn hd n hn x 0 p M hM hp).trans
  apply mul_le_mul_of_nonneg_right _ hM
  unfold canonicalFreeReactionConstant
  rw [add_mul]
  exact add_le_add le_rfl (G.collarPairingConstant_zero_le g k hk x)

/-- Two fixed root states use a single nonnegative depth-independent
constant.  Each individual state still retains its own collar energy. -/
def canonicalFreeReactionPairConstant (x y : G.Trace g k) : ℝ :=
  max (G.canonicalFreeReactionConstant g k hk x 0)
    (G.canonicalFreeReactionConstant g k hk y 0)

theorem canonicalFreeReactionPairConstant_nonneg (x y : G.Trace g k) :
    0 ≤ G.canonicalFreeReactionPairConstant g k hk x y :=
  (G.canonicalFreeReactionConstant_nonneg g k hk x 0).trans (le_max_left _ _)

theorem canonicalDualField_freeReaction_pair (hd : 2 ≤ d) (n : ℕ) (hn : 0 < n)
    (x y z : G.Trace g k) (hz : z = x ∨ z = y)
    (p : meshMatchedPk (G.completedMesh n) k) (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ s w, w ∈ G.completedCells n s → |(p.val s).val w| ≤ M) :
    |meshFieldEnergy (G.completedMesh n) k
      (G.canonicalDualField g k hk hconn n z 0) p| ≤
      G.canonicalFreeReactionPairConstant g k hk x y * M := by
  apply (G.canonicalDualField_freeReaction g k hk hconn hd n hn z 0 p M hM hp).trans
  apply mul_le_mul_of_nonneg_right _ hM
  rcases hz with rfl | rfl
  · exact le_max_left _ _
  · exact le_max_right _ _

variable (hconv : Convex ℝ (closure (G.outer : Set (E d))))
  (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))

/-- The actual dual's weak gradient is its complete polynomial gradient
on each closed cell, up to the null cell frontier. -/
theorem canonicalDualH01_cellGradient (n : ℕ) (x : G.Trace g k) (c : ℝ)
    (s : G.CompletedCell n) :
    H01_gradient G.outer (G.canonicalDualH01 hconv hactual g k hk hconn n x c)
      =ᵐ[volume.restrict (G.completedCells n s)]
        gradient ((G.canonicalDualField g k hk hconn n x c).val s).val := by
  obtain ⟨a,ha⟩ := (mem_totalDegreeSpace_iff
    ((G.canonicalDualField g k hk hconn n x c).val s).val).mp
      ((G.canonicalDualField g k hk hconn n x c).val s).property
  have h := H01_gradient_eq_polynomialGradient_on_convex G.outer
    (G.canonicalDualH01 hconv hactual g k hk hconn n x c) (G.completedCells n s)
    (convex_convexHull ℝ _) a (by
      rw [ha]
      exact G.canonicalDualH01_cellRep hconv hactual g k hk hconn n x c s)
  rw [ha] at h
  exact h

/-- Exact host-input pairing with a free polynomial probe.  Only the
dual belongs to H01; the probe keeps every actual outer trace. -/
theorem canonicalDualH01_freeFieldPairing (n : ℕ) (x : G.Trace g k) (c : ℝ)
    (p : meshMatchedPk (G.completedMesh n) k) :
    (∑ s : G.CompletedCell n, ∫ y in G.completedCells n s,
      inner ℝ (gradient (p.val s).val y)
        (H01_gradient G.outer (G.canonicalDualH01 hconv hactual g k hk hconn n x c) y)) =
      meshFieldEnergy (G.completedMesh n) k (G.canonicalDualField g k hk hconn n x c) p := by
  change _ = matchedEnergy (G.canonicalDualField g k hk hconn n x c) p
  rw [matchedEnergy_symm]
  unfold matchedEnergy
  apply Finset.sum_congr rfl
  intro s hs
  apply integral_congr_ae
  filter_upwards [G.canonicalDualH01_cellGradient g k hk hconn hconv hactual n x c s] with y hy
  rw [hy]

/-- The literal sum-of-cells inequality required by CanonicalHostInput,
proved from the produced free-field bound and the actual H01 gradient.
No zero-trace condition is imposed on p. -/
theorem canonicalDualH01_freeFieldReaction (hd : 2 ≤ d) (n : ℕ) (hn : 0 < n)
    (x : G.Trace g k) (c : ℝ) (p : meshMatchedPk (G.completedMesh n) k)
    (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ s y, y ∈ G.completedCells n s → |(p.val s).val y| ≤ M) :
    |∑ s : G.CompletedCell n, ∫ y in G.completedCells n s,
      inner ℝ (gradient (p.val s).val y)
        (H01_gradient G.outer (G.canonicalDualH01 hconv hactual g k hk hconn n x c) y)| ≤
      G.canonicalFreeReactionConstant g k hk x c * M := by
  rw [G.canonicalDualH01_freeFieldPairing g k hk hconn hconv hactual]
  exact G.canonicalDualField_freeReaction g k hk hconn hd n hn x c p M hM hp

theorem canonicalDualH01_freeFieldReaction_uniform (hd : 2 ≤ d) (n : ℕ) (hn : 0 < n)
    (x : G.Trace g k) (p : meshMatchedPk (G.completedMesh n) k)
    (M : ℝ) (hM : 0 ≤ M)
    (hp : ∀ s y, y ∈ G.completedCells n s → |(p.val s).val y| ≤ M) :
    |∑ s : G.CompletedCell n, ∫ y in G.completedCells n s,
      inner ℝ (gradient (p.val s).val y)
        (H01_gradient G.outer (G.canonicalDualH01 hconv hactual g k hk hconn n x 0) y)| ≤
      (G.rootEvaluationRadius g k hk+G.collarUniformRadius g k hk) *
        Real.sqrt ((G.meshResponseFrame g k hk).upper x x) * M := by
  rw [G.canonicalDualH01_freeFieldPairing g k hk hconn hconv hactual]
  exact G.canonicalDualField_freeReaction_uniform g k hk hconn hd n hn x p M hM hp

/-- The forward same-domain equivalence has the actual cell polynomial
representatives needed for whole-cell essential-sup bounds. -/
theorem completedSobolevEquiv_cellRep (n : ℕ) (u : G.completedFullPk n k)
    (s : G.CompletedCell n) :
    H01_value G.outer (u : H01 G.outer) =ᵐ[volume.restrict (G.completedCells n s)]
      (((G.completedSobolevEquiv hconv hactual n k u).val).val s).val :=
  (G.completedConvexCellCover hconv hactual n).fullBoundaryEquiv_cellRep
    (fun _ : G.CompletedCell n => k) u s

include hconv hactual in
theorem completedFullPk_essentialSup_ne_top (n : ℕ) (u : G.completedFullPk n k) :
    physicalEssentialSup G.outer (u : H01 G.outer) ≠ ⊤ :=
  fullAffineP_essentialSup_ne_top G.outer (fun _ : G.CompletedCell n => k)
    (G.completedCells n) (simplicialTopCellHull_measurableSet (G.completedMesh n).complex)
    (simplicialTopCellHull_isBounded (G.completedMesh n).complex)
    (G.completedConvexCellCover hconv hactual n).ae_cover u

theorem completedSobolevEquiv_abs_le_essentialSup (n : ℕ) (u : G.completedFullPk n k)
    (s : G.CompletedCell n) (y : E d) (hy : y ∈ G.completedCells n s) :
    |(((G.completedSobolevEquiv hconv hactual n k u).val).val s).val y| ≤
      (physicalEssentialSup G.outer (u : H01 G.outer)).toReal := by
  apply H01_polynomial_abs_le_essentialSup G.outer (u : H01 G.outer)
    (((G.completedSobolevEquiv hconv hactual n k u).val).val s).property
    (simplicialTopCellHull_measurableSet (G.completedMesh n).complex s)
    ((G.completedConvexCellCover hconv hactual n).cell_subset_closure_interior s)
    ((G.completedMesh n).interior_fit s)
    (G.completedSobolevEquiv_cellRep k hconv hactual n u s)
    (G.completedFullPk_essentialSup_ne_top k hconv hactual n u) hy

/-- Actual H01 reaction on the same outer domain, for every member of
the whole fullAffinePk space.  Its true essential supremum is proved
finite before toReal is used. -/
theorem canonicalDualH01_freeReaction (hd : 2 ≤ d) (n : ℕ) (hn : 0 < n)
    (x : G.Trace g k) (c : ℝ) (u : G.completedFullPk n k) :
    |H01_dirichlet G.outer (G.canonicalDualH01 hconv hactual g k hk hconn n x c)
      (u : H01 G.outer)| ≤ G.canonicalFreeReactionConstant g k hk x c *
        (physicalEssentialSup G.outer (u : H01 G.outer)).toReal := by
  have he := G.completedSobolevEquiv_energy hconv hactual n k
    (G.canonicalDualFull hconv hactual g k hk hconn n x c) u
  have hread : G.completedSobolevEquiv hconv hactual n k
      (G.canonicalDualFull hconv hactual g k hk hconn n x c) =
      G.canonicalDualOuterZero g k hk hconn n x c :=
    (G.completedSobolevEquiv hconv hactual n k).apply_symm_apply _
  rw [hread,G.canonicalDualOuterZero_val] at he
  rw [he]
  apply G.canonicalDualField_freeReaction g k hk hconn hd n hn x c
    (G.completedSobolevEquiv hconv hactual n k u).val _ ENNReal.toReal_nonneg
  exact G.completedSobolevEquiv_abs_le_essentialSup k hconv hactual n u

theorem canonicalDualH01_freeReaction_uniform (hd : 2 ≤ d) (n : ℕ) (hn : 0 < n)
    (x : G.Trace g k) (u : G.completedFullPk n k) :
    |H01_dirichlet G.outer (u : H01 G.outer)
      (G.canonicalDualH01 hconv hactual g k hk hconn n x 0)| ≤
      (G.rootEvaluationRadius g k hk+G.collarUniformRadius g k hk) *
        Real.sqrt ((G.meshResponseFrame g k hk).upper x x) *
          (physicalEssentialSup G.outer (u : H01 G.outer)).toReal := by
  rw [show H01_dirichlet G.outer (u : H01 G.outer)
      (G.canonicalDualH01 hconv hactual g k hk hconn n x 0) =
      H01_dirichlet G.outer (G.canonicalDualH01 hconv hactual g k hk hconn n x 0)
        (u : H01 G.outer) from real_inner_comm _ _]
  apply (G.canonicalDualH01_freeReaction g k hk hconn hconv hactual hd n hn x 0 u).trans
  apply mul_le_mul_of_nonneg_right _ ENNReal.toReal_nonneg
  unfold canonicalFreeReactionConstant
  rw [add_mul]
  exact add_le_add le_rfl (G.collarPairingConstant_zero_le g k hk x)

end PhysicalFrameGeometry
end RitzPk
