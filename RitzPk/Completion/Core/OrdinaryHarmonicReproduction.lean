import RitzPk.Completion.Core.HarmonicMeshEnergy
import RitzPk.Completion.Core.OrdinaryFrameRestrictions
import RitzPk.Completion.Core.OrdinaryLiftRate
import RitzPk.Completion.Core.StationaryHarmonicExclusion

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set MeasureTheory Filter
open scoped BigOperators ENNReal Topology

namespace PhysicalFrameGeometry
variable {d k : ℕ} (G : RitzPk.PhysicalFrameGeometry d) (g : G.TraceGeometry)

/-- The one common anchor is removed from the ambient polynomial. -/
def anchorPolynomial (P : totalDegreeSpace d k) : totalDegreeSpace d k :=
  ⟨P.val-(fun _ => P.val g.anchor.val),
    (totalDegreeSpace d k).sub_mem P.property (const_mem d k _)⟩

theorem anchorPolynomial_harmonic (P : totalDegreeSpace d k)
    (hP : polynomialLaplacian P.val = 0) :
    polynomialLaplacian (anchorPolynomial G g P).val = 0 := by
  rw [anchorPolynomial,polynomialLaplacian_sub P.property (const_mem d k _),
    hP,polynomialLaplacian_const,sub_zero]

def polynomialGauge : totalDegreeSpace d k →ₗ[ℝ] G.Gauge g k :=
  (gaugeSplit (fun _ : G.Cell => k) G.cells (g.rootCell g.anchor) g.anchor.val).comp
    (globalPolynomialMatched G.cells)

def polynomialRoot : totalDegreeSpace d k →ₗ[ℝ] G.Trace g k :=
  (G.root g k).comp (polynomialGauge G g)

@[simp] theorem polynomialGauge_value (P : totalDegreeSpace d k) (s : G.Cell) (x : E d) :
    ((polynomialGauge G g P).val.val s).val x = P.val x-P.val g.anchor.val := rfl

@[simp] theorem polynomialRoot_value (P : totalDegreeSpace d k) (x : G.Boundary) :
    (polynomialRoot G g P).val x = P.val x.val-P.val g.anchor.val := rfl

theorem trace_anchor_zero (x : G.Trace g k) : x.val g.anchor = 0 := by
  obtain ⟨u,hu⟩ := x.property
  rw [← hu]
  exact u.property

variable (hk : 0 < k)

theorem coreRoot_zero_of_rawTrace_zero (n : ℕ)
    (q : meshMatchedPk (G.finiteCore n).val k)
    (hq : G.coreRawTrace (G.finiteCore n) k q = 0) :
    (G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk)
      (G.finiteCoreFullCapTreeEquiv g k hk n q).2.val = 0 := by
  let t := G.finiteCoreFullCapTreeEquiv g k hk n q
  let x := (G.meshResponseFrame g k hk).fullTreeRoot (G.capRoot g k hk) t.2.val
  have he (y : G.Boundary) : x.val y+t.1=0 := by
    have h := G.assemblePhysicalCapTree_root g k hk n t.1 t.2 y
    rw [G.assemblePhysicalCapTree_read] at h
    exact h.symm.trans (congrFun hq y)
  have hc : t.1=0 := by simpa only [trace_anchor_zero G g x,zero_add] using he g.anchor
  apply Subtype.ext
  funext y
  simpa only [hc,add_zero] using! he y

/-- Whole selected root trace zero implies zero on every incident cell
at every frontier point, including any internal crack. -/
theorem coreRawTrace_zero_outside (M : G.CoreMesh)
    (q : meshMatchedPk M.val k) (hq : G.coreRawTrace M k q=0)
    (s : simplicialTopCells M.val.complex) (x : E d)
    (hs : x ∈ simplicialTopCellHull M.val.complex s)
    (hx : x ∉ (G.parent : Set (E d))) : (q.val s).val x=0 := by
  have hcl : x ∈ closure (G.parent : Set (E d)) := by
    rw [← boundaryFittedTopCellUnion_eq_closure M.val]
    exact mem_iUnion.mpr ⟨s,hs⟩
  have hb : x ∈ G.Boundary := by
    change x ∈ closure (G.parent : Set (E d)) \ interior (G.parent : Set (E d))
    rw [G.parent.isOpen.interior_eq]
    exact ⟨hcl,hx⟩
  let y : G.Boundary := ⟨x,hb⟩
  exact (q.property s (boundaryTopCell M.val y) x hs
    (boundaryTopCell_incident M.val y)).trans (congrFun hq y)

variable (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
  (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)

/-- Every genuine filled-core minimizer reproduces every global harmonic
polynomial, on every full cell and at every finite depth. -/
theorem ordinaryCapCoreField_harmonic (hd : 2 ≤ d) (n : ℕ)
    (P : totalDegreeSpace d k) (hP : polynomialLaplacian P.val=0) :
    G.ordinaryCapCoreField g k hk hconn n (polynomialRoot G g P) 0 =
      globalPolynomialMatched (simplicialTopCellHull (G.finiteCore n).val.complex)
        (anchorPolynomial G g P) := by
  let M := (G.finiteCore n).val
  letI : Fintype (simplicialTopCells M.complex) :=
    (simplicialTopCells_finite _ M.finite_faces).fintype
  let cells := simplicialTopCellHull M.complex
  let u := G.ordinaryCapCoreField g k hk hconn n (polynomialRoot G g P) 0
  let p := globalPolynomialMatched cells (anchorPolynomial G g P)
  let q := u-p
  have hroot : G.coreRawTrace (G.finiteCore n) k q=0 := by
    funext y
    change G.coreRawTrace (G.finiteCore n) k u y-
      (P.val y.val-P.val g.anchor.val)=0
    unfold u
    rw [G.ordinaryCapCoreField_root]
    simp only [polynomialRoot_value,add_zero,sub_self]
  have hzero := coreRawTrace_zero_outside G (G.finiteCore n) q hroot
  have hc : ∀ s, IsCompact (cells s) := simplicialTopCellHull_isCompact M.complex
  have hconv : ∀ s, Convex ℝ (cells s) := fun _ => convex_convexHull ℝ _
  have hcover : (G.parent : Set (E d)) ⊆ ⋃ s, cells s := by
    rw [boundaryFittedTopCellUnion_eq_closure M]
    exact subset_closure
  have hinside : (⋃ s, cells s) ⊆ (G.outer : Set (E d)) := by
    rw [boundaryFittedTopCellUnion_eq_closure M]
    exact G.parentCompactInOuter
  have hpq : matchedEnergy p q=0 := harmonicMatched_pairing_zero cells G.outer G.parent
    G.outerBounded hc hconv (boundaryFittedTopCells_aeDisjoint M) hcover hinside
    (anchorPolynomial G g P) (anchorPolynomial_harmonic G g P hP) q hzero
  have huq : matchedEnergy u q=0 := by
    change meshFieldEnergy M k u q=0
    rw [G.ordinaryCapCoreField_pairing g k hk hconn hd,
      coreRoot_zero_of_rawTrace_zero G g hk n q hroot,map_zero]
  have hqq : matchedEnergy q q=0 := by
    have h := matchedEnergy_add_left hc q p q
    have hqp : q + p = u := sub_add_cancel u p
    rw [hqp,huq,hpq,add_zero] at h
    exact h.symm
  have he : q=0 := boundaryZeroMatched_eq_zero_of_energy_zero cells G.outer G.parent
    G.outerBounded hc hconv (boundaryFittedTopCells_aeDisjoint M) hcover hinside
    hd (topCellInterior_nonempty M.complex) q hzero hqq
  exact sub_eq_zero.mp he

theorem ordinaryCapCoreField_first_frame (n : ℕ) (x : G.Trace g k) (s : G.Cell) :
    (G.ordinaryCapCoreField g k hk hconn (n+1) x 0).val (G.coreFrameTopIndex n s) =
      (G.ordinaryFrameLift g k hk hconn (n+1) x).val.val s := by
  unfold RitzPk.PhysicalFrameGeometry.ordinaryCapCoreField
    RitzPk.PhysicalFrameGeometry.assemblePhysicalCapTree
  rw [G.recursiveCoreFieldEquiv_frame_polynomial]
  change (G.restoreFrame g k (G.ordinaryFrameLift g k hk hconn (n+1) x) 0).val s = _
  simp only [RitzPk.PhysicalFrameGeometry.restoreFrame,restoreGauge,map_zero,add_zero]

theorem ordinaryFrameLift_harmonic (hd : 2 ≤ d) (n : ℕ)
    (P : totalDegreeSpace d k) (hP : polynomialLaplacian P.val=0) :
    G.ordinaryFrameLift g k hk hconn n (polynomialRoot G g P)=polynomialGauge G g P := by
  have hall (m : ℕ) : G.ordinaryFrameLift g k hk hconn (m+1)
      (polynomialRoot G g P)=polynomialGauge G g P := by
    apply Subtype.ext
    apply Subtype.ext
    funext s
    rw [← ordinaryCapCoreField_first_frame G g hk hconn m (polynomialRoot G g P) s,
      ordinaryCapCoreField_harmonic G g hk hconn hd (m+1) P hP] <;> rfl
  cases n with
  | zero => exact hall 0
  | succ n => exact hall n

end PhysicalFrameGeometry

namespace EnclosedSeed
variable {d k : ℕ} (S : EnclosedSeed d k) (hk : 0 < k)

/-- The same exact harmonic field is the limit of all finite ordinary
lifts. The geometric decay is for complete fields, prior to quotienting. -/
theorem stationaryLift_harmonic (hd : 2 ≤ d)
    (P : totalDegreeSpace d k) (hP : polynomialLaplacian P.val=0) :
    (S.canonicalFrame hk).lift (S.canonicalFrame hk).stationaryResponse.S
      (S.canonicalFrame hk).stationaryResponse.psd
      (PhysicalFrameGeometry.polynomialRoot S.geometry S.traceGeometry P) =
      PhysicalFrameGeometry.polynomialGauge S.geometry S.traceGeometry P := by
  let F := S.canonicalFrame hk
  let A := F.stationaryResponse
  let x := PhysicalFrameGeometry.polynomialRoot S.geometry S.traceGeometry P
  let p := PhysicalFrameGeometry.polynomialGauge S.geometry S.traceGeometry P
  let C := S.geometry.ordinaryCapResponse S.traceGeometry k hk S.capConnected
  let hC := S.geometry.capResponse_psd S.traceGeometry k hk
    S.geometry.capCells_compact S.geometry.capCells_interior_nonempty S.capConnected
  have hCs : actionSymmetric C := S.geometry.capResponse_symm S.traceGeometry k hk
    S.geometry.capCells_compact S.geometry.capCells_interior_nonempty S.capConnected
  obtain ⟨θ,hθ,hθ1,hfloor⟩ := F.fixedFloor_exists A
  obtain ⟨c,hc,hdom⟩ := F.fixed_capDomination_exists A C
  obtain ⟨K,hK,hlift⟩ := OrdinaryLiftRate.lift_sqrt_error_exists F A θ c hθ.le hθ1.le
    hc hfloor C hC hCs hdom
  have hp (n : ℕ) : F.lift (F.responseIter C hC n).val
      (F.responseIter C hC n).property x=p :=
    PhysicalFrameGeometry.ordinaryFrameLift_harmonic S.geometry S.traceGeometry hk
      S.capConnected hd (n+1) P hP
  have hbound (n : ℕ) : Real.sqrt (F.bare (p-F.lift A.S A.psd x) (p-F.lift A.S A.psd x)) ≤
      K*θ^n*Real.sqrt (A.S x x) := by simpa only [hp n] using hlift n x
  have hdecay : Tendsto (fun n : ℕ => K*θ^n*Real.sqrt (A.S x x)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1)).mul_const
        (Real.sqrt (A.S x x))
  have hle : Real.sqrt (F.bare (p-F.lift A.S A.psd x) (p-F.lift A.S A.psd x)) ≤ 0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hdecay (Filter.Eventually.of_forall hbound)
  have hsqrt := le_antisymm hle (Real.sqrt_nonneg _)
  have hz : F.bare (p-F.lift A.S A.psd x) (p-F.lift A.S A.psd x)=0 := by
    have h := Real.sq_sqrt (actionPositive_psd _ F.barePos (p-F.lift A.S A.psd x))
    rw [hsqrt] at h
    simpa using h.symm
  have he : p-F.lift A.S A.psd x=0 := by
    by_contra hn
    have hpos := F.barePos (p-F.lift A.S A.psd x) hn
    rw [hz] at hpos
    exact (lt_irrefl 0) hpos
  exact (sub_eq_zero.mp he).symm

end EnclosedSeed
end RitzPk.Completion
