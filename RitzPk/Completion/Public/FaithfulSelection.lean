import RitzPk.Completion.Public.FaithfulBackground
import RitzPk.Completion.Geometry.FaithfulLift

/-!
# Select and lift the completed meshes themselves

The lift is built after replacement. The background affine mesh is
used only for the preserved contact-face identities and size estimates.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Filter Metric MeasureTheory
open RitzPk.Completion.Geometry
open scoped Topology NNReal Classical

variable {d k : ℕ} {Ω : TopologicalSpace.Opens (E d)} {P : FixedFlowHeight Ω}
  {Q : SurfaceP1Hierarchy P.proxy} {e shift : ℕ → ℝ} {f : ℕ → ℕ}

namespace FaithfulBackground
variable (Z : FaithfulBackground P Q e shift f)

theorem tail_windows (N : ℕ) (hw : ∀ t, f 0 ≤ t → ∃ i, t ≤ f i ∧ f i ≤ 2*t+N)
    (hf : StrictMono f) :
    ∀ t, Z.grid.level 0 ≤ t → ∃ i, t ≤ Z.grid.level i ∧ Z.grid.level i ≤ 2*t+N := by
  intro t h
  rw [Z.level, Nat.add_zero] at h
  obtain ⟨j,hj,hj'⟩ := hw t ((hf.monotone (Nat.zero_le _)).trans h)
  have hi := hf.le_iff_le.mp (h.trans hj)
  refine ⟨j-Z.offset,?_⟩
  rw [Z.level, Nat.add_sub_of_le hi]
  exact ⟨hj,hj'⟩

theorem lift_family (hd : 2 ≤ d) (hk : 1 ≤ k) {ell Λ ν : ℝ}
    {S : MovingSupply Z.grid k} (A : MovingChoice S ell Λ ν) :
    ∃ X : FaithfulInnerExtras P e Z.bounds k hd S.constants ell Λ ν (A.family hd),
      X.level = Z.grid.level ∘ A.index ∧
      ∀ J x, X.height J x = Q.nodal (X.level J) P.height x - shift (X.level J) := by
  have hf (j : ℕ) : ∀ x y, dist (Z.W j x) (Z.W j y) ≤ Z.bounds.mapLip*dist x y := by
    rw [Z.map_eq]
    exact (Z.composite j).mapLipschitz
  have hb (j : ℕ) : ∀ x y, dist ((Z.W j).symm x) ((Z.W j).symm y) ≤
      Z.bounds.mapLip*dist x y := by
    rw [Z.map_eq]
    exact (Z.composite j).inverseLipschitz
  have lift (J : ℕ) := FaithfulLift.exists_lift (A.stageData J).mesh Z.grid.bounded
    (Z.grid.domain_nonempty (A.index J)) (Z.W (A.index J)) (Z.composite _).domainImage
    Z.bounds.mapLip_pos (hf _) (hb _)
  choose N T hval hmem using lift
  let level := Z.grid.level ∘ A.index
  have hsize (J : ℕ) :
      Z.bounds.a*heightScale (level J) ≤ (A.stageData J).mesh.maxDiameter ∧
      (A.stageData J).mesh.maxDiameter ≤ Z.bounds.b*heightScale (level J) := by
    rw [Z.a_eq,Z.b_eq]
    exact A.size J
  have hcontact (J : ℕ) (s : simplicialTopCells (A.stageData J).mesh.complex)
      (hs : (simplicialTopCellHull _ s ∩
        frontier (Z.grid.domain (A.index J) : Set (E d))).Nonempty) :
      Z.bounds.a*heightScale (level J) ≤ diam (simplicialTopCellHull _ s) := by
    rw [Z.a_eq]
    exact S.boundary_lower _ (A.ready J) J s hs
  let X : FaithfulInnerExtras P e Z.bounds k hd S.constants ell Λ ν (A.family hd) := {
    toInnerExtras := A.inner hd hk
    level := level
    level_mono := Z.grid.increasing.monotone.comp A.mono
    level_cofinal := Z.grid.increasing.tendsto_atTop.comp A.cofinal
    domainAtSameLevel := fun _ _ h => congrArg Z.grid.domain (Z.grid.increasing.injective h)
    scale := hsize
    strictWhenAdvanced := fun _ _ h => Z.grid.strict_of_lt (Z.grid.increasing.lt_iff_lt.mp h)
    homeomorphism := Z.W ∘ A.index
    domainImage := fun J => (Z.composite (A.index J)).domainImage
    displacement := fun J => (Z.composite (A.index J)).displacement
    inverseDisplacement := fun J => (Z.composite (A.index J)).inverseDisplacement
    mapLipschitz := fun J => hf (A.index J)
    inverseLipschitz := fun J => hb (A.index J)
    charts := fun J => Z.charts (A.index J)
    hausdorff := fun J => (Z.composite (A.index J)).hausdorff
    coreInclusion := fun J => (Z.composite (A.index J)).coreInclusion
    mesh := fun J => (A.stageData J).mesh
    actualMesh := fun _ => rfl
    boundaryCellsCoarse := hcontact
    intermediate := Z.intermediate ∘ A.index
    height := fun J x => Q.nodal (level J) P.height x - shift (level J)
    heightRange := fun J => Z.range (A.index J)
    heightLipschitz := fun J => Z.slope (A.index J)
    intermediate_eq := fun J => Z.subgraph (A.index J)
    secant := Z.secant ∘ A.index
    secantImage := fun J => Z.image (A.index J)
    secantDisplacement := fun J => Z.displacement (A.index J)
    secantLipschitz := fun J => Z.residual (A.index J)
    wholeIntermediateClearance := fun J => Z.clearance (A.index J)
    lifted := N
    toComputed := T
    transportedValue := hval
    fullSpaceEquality := fun J => hmem J k }
  exact ⟨X,rfl,fun _ _ => rfl⟩

theorem strong (hd : 2 ≤ d) (hk : 1 ≤ k) {ell : ℝ} (hell : 0 < ell)
    (hf : StrictMono f) (hw : ∃ N : ℕ, ∀ t, f 0 ≤ t → ∃ i, t ≤ f i ∧ f i ≤ 2*t+N)
    (seed : EnclosedSeed d k) :
    StrongTheorem Ω k hd .nonnegative ell
      (fun C Λ ν F => ∃ X : FaithfulInnerExtras P e Z.bounds k hd C ell Λ ν F,
        (∃ j : ℕ → ℕ, Monotone j ∧ Tendsto j atTop atTop ∧ ∀ J, X.level J = f (j J)) ∧
        (f = id → StrictMono X.level) ∧
        ∀ J x, X.height J x = Q.nodal (X.level J) P.height x - shift (X.level J)) := by
  obtain ⟨N,hN⟩ := hw
  obtain ⟨S⟩ := Z.grid.supply hd hk seed
  refine ⟨S.constants,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨A⟩ := S.choose_levels N (Z.tail_windows N hN hf) hell hΛ hν
  obtain ⟨X,hlevel,hheight⟩ := Z.lift_family hd hk A
  refine ⟨A.family hd,X,?_,?_,hheight⟩
  · refine ⟨fun J => Z.offset+A.index J,fun _ _ h => Nat.add_le_add_left (A.mono h) _,?_,?_⟩
    · exact tendsto_atTop_mono (fun J => Nat.le_add_left _ _) A.cofinal
    · intro J
      rw [hlevel]
      exact Z.level _
  · intro heq
    rw [hlevel]
    apply Z.grid.increasing.comp
    apply A.strict
    intro t ht
    have hid (i : ℕ) : f i = i := congrFun heq i
    rw [Z.level,hid,Nat.add_zero] at ht
    exact ⟨t-Z.offset,by rw [Z.level,hid,Nat.add_sub_of_le ht]⟩

end FaithfulBackground
end RitzPk.Completion.Public
