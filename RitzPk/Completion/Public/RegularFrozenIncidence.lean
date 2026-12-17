import RitzPk.Completion.Public.AffineCommonInput
import RitzPk.Completion.Public.RegularBoundaryVolume
import RitzPk.Completion.Public.AnnularIncidence
import RitzPk.Completion.Inputs.FixedRealizationCatalogueProducer

/-!
# Incidence on the actual frozen sibling rows

The exterior predicate concerns the order inherited by a particular
subdivision.  The frozen recursion takes a specified insertion and its
source depth is independent of the absolute grid level.  Consequently
one cannot import the exterior proof for a different chosen insertion.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFrozen
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set
open PersistentReference PersistentFixed
open scoped Topology Classical

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {O : Order R.mesh} {I : Grid.InitialReservoir R} {base : ℕ}

/-- A specified legal packet, including its entire filling, leaves
the exterior invariant intact. This requires no depth/level equality. -/
theorem exterior_after_packet (hd : 2 ≤ d) (hready : Plateau.Ready O I base 0)
    {B : SiblingBank I k} {A : BirthBudget I B} {J level : ℕ}
    (X : ConstructionState I B A J level) (hX : Plateau.Maintained O base X)
    (n : ℕ) (hn : J ≤ n) (gap : ℕ) (hg : 0 < gap)
    (P : HostInsertion (X.state.fine gap).realization (X.state.host gap hg) k
      (dyadic (level+gap)) n B.a B.rho B.energy B.normBase
      B.signal B.gamma B.reaction B.kappaRef) :
    Plateau.Maintained O base
      (advanceWithInsertion hd X n hn gap hg P).target.toConstructionState := by
  let S := X.state
  have hf : Plateau.Exterior R O (S.fine gap).mesh (S.fineOrder gap) (base+(level+gap)) := by
    rw [← Nat.add_assoc]
    exact Plateau.Exterior.grid (V := S.subdivision.realization) (U := S.order) hX gap
  have ha := hready _ (Nat.zero_le _) _ _ hf _ (S.host_inside_support gap hg)
  exact Plateau.Exterior.replace (V := (S.fine gap).realization) (U := S.fineOrder gap)
    hf (S.host gap hg) P.filling P.boundary ha

set_option maxHeartbeats 650000 in
/-- The order stored in the recursive state is the exterior witness.
The arithmetic transports at the first step and at every later step
preserve that witness. -/
theorem exterior_on_row (hd : 2 ≤ d) (hready : Plateau.Ready O I base 0)
    (hinit : Plateau.Exterior R O I.subdivision.mesh I.order base)
    {Seed : EnclosedSeed d k} (G : PacketBank I Seed)
    (A : BirthBudget I (G.toSiblingBank hd)) (C : RowClock) (J : ℕ) :
    Plateau.Maintained O base (states hd G A C J).toConstructionState := by
  induction J with
  | zero =>
    rw [states_zero]
    unfold first
    apply Plateau.relevel_ok
    exact exterior_after_packet hd hready (B := G.toSiblingBank hd) (A := A)
      (ConstructionState.initial (I := I) (B := G.toSiblingBank hd) (A := A)) hinit
      (C.depth 0) (Nat.zero_le _) (C.level 0) (C.level_pos 0)
      (G.insertion hd (ReservoirState.start I) (C.level 0) (C.level_pos 0) (C.depth 0))
  | succ J ih =>
    let X := states hd G A C J
    let q := C.level (J+1)-C.level J
    have hinc := C.level_strict (Nat.lt_succ_self J)
    have hq : 0 < q := Nat.sub_pos_of_lt hinc
    have he : C.level J+q = C.level (J+1) := Nat.add_sub_of_le hinc.le
    let P := G.insertion hd X.state q hq (C.depth (J+1))
    have hdepth := C.depth_mono (Nat.le_succ J)
    exact Plateau.relevel_ok
      (advanceWithInsertion hd X.toConstructionState (C.depth (J+1)) hdepth q hq P).target he
      (exterior_after_packet hd hready X.toConstructionState ih (C.depth (J+1)) hdepth q hq P)

end RitzPk.Completion.Geometry.PersistentFrozen

namespace RitzPk.Completion.Public.GridAffinity
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection Set
open Geometry Geometry.PersistentReference Geometry.PersistentFixed Geometry.PersistentFrozen
open Inputs
open scoped Topology Classical ENNReal

variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {R : FixedRealization Ω} {O : Order R.mesh} {N : ℕ}

/-- The layer constant is chosen before the row clock, so selection of
a row after the grading request cannot affect the constant. -/
theorem layer_on_frozen_rows (h : GridAffinity R O N) (hd : 2 ≤ d)
    (hv : LinearLayerVolume Ω) (l : ℕ) {I : Grid.InitialReservoir R}
    (hinit : Plateau.Exterior R O I.subdivision.mesh I.order (N+l))
    {k : ℕ} {Seed : EnclosedSeed d k} {G : PacketBank I Seed}
    {A : BirthBudget I (G.toSiblingBank hd)} (P : FamilyData hd G A) :
    ∃ V : ℝ, 0 < V ∧ ∀ W : RowClock,
      ∃ L : BoundaryLayerGeometry (fun J => (raw hd G A W J).mesh), L.constant ≤ V := by
  obtain ⟨V,hV,hL⟩ := h.layer hd hv l P.b_pos P.shape_pos
  refine ⟨V,hV,?_⟩
  intro W
  apply hL W.level W.level_strict (fun J => (raw hd G A W J).mesh) (P.maximum W) (P.shapeBound W)
  exact fun J => ⟨(states hd G A W J).state.order,
    exterior_on_row hd (h.ready I l) hinit G A W J⟩

/-- One continuous input before k. Its selected family carries both
growth assertions and the complete boundary layer on the same stages.
The proof retains the row selector of fixedRealizationCommonInput_at
until the incidence assertions have been attached. -/
theorem common_input (h : GridAffinity R O N) (hd3 : 3 ≤ d)
    (hv : LinearLayerVolume Ω) (ell ε : ℝ) (hell : 0 < ell) (hε : 0 < ε) :
    ∃ U : CommonInput Ω ε, ∀ k : ℕ, 1 ≤ k →
      ∃ C : StructuralConstants d Ω, tsupport U.value ⊆ C.support ∧
      ∃ V : ℝ, 0 < V ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
        ∃ F : StrongFamily Ω k (by omega) .nonnegative C ell Λ ν,
          FixedInputGrowth F U.u ∧ ∃ X : FixedFamilyExtras R k (by omega) C ell Λ ν F,
            ∃ L : BoundaryLayerGeometry X.mesh, L.constant ≤ V := by
  obtain ⟨l,I,hinit⟩ := Plateau.reservoir (by omega : 0 < d) R O N
  let hd : 2 ≤ d := by omega
  obtain ⟨G⟩ := degreeBanks_exists hd I
  let ε₀ : ℝ := min ε 1
  have hε₀ : 0 < ε₀ := lt_min hε (by norm_num)
  have hε₀one : ε₀ ≤ 1 := min_le_right _ _
  have hsmall : ε₀ / 3 ≤ ε := by
    have hle : ε₀ ≤ ε := min_le_left _ _
    linarith
  let U := G.commonInput hd3 ε₀ ε hε₀ hε₀one hε.le hsmall
  refine ⟨U, ?_⟩
  intro k hk
  cases k with
  | zero => omega
  | succ s =>
    obtain ⟨P⟩ := familyData_exists hd (G.bank s) (G.birth s)
    obtain ⟨V,hV,hL⟩ := h.layer_on_frozen_rows hd hv l hinit P
    refine ⟨P.constants, G.commonInput_support hd3 ε₀ ε hε₀ hε₀one hε.le hsmall, V,hV,?_⟩
    intro Λ ν hΛ hν
    obtain ⟨M,hM⟩ := rowSlopeThreshold_exists (G.bank s).frozen.rho ν
    obtain ⟨t,ht⟩ := retainedRow_unbounded (G.shifts ε₀ hε₀) s M
    let row := retainedRow (G.shifts ε₀ hε₀) s t
    have hslope : RowSlopeAdmissible (G.bank s).frozen.rho ν row := hM row ht
    have henergy : RowEnergyAdmissible (G.bank s).frozen.energy
        (G.bank s).frozen.normBase ε₀ row :=
      energyRowShift_admissible (fun i => (G.bank i).frozen.energy)
        (fun i => (G.bank i).frozen.normBase)
        (fun i => (zero_lt_one.trans (G.bank i).frozen.normBase_gt_one).le)
        ε₀ hε₀ s t
    obtain ⟨mStar,hmStar,hStar⟩ := exists_admissible_start P.b 0
    obtain ⟨Ngrade,hNgrade⟩ := tail_grading_threshold
      (a := P.a) (b := P.b) (Λ := Λ)
      (G.bank s).frozen.rho_pos (G.bank s).frozen.rho_lt_one hν
      mStar row hslope
    obtain ⟨Ngrowth,hNgrowth⟩ :=
      G.row_fixedInput_growth_tail hd3 ε₀ ε hε₀ hε₀one hε.le hsmall s t
    let N := max Ngrade Ngrowth
    obtain ⟨S⟩ := P.selected_exists row N mStar ell Λ ν ε₀ hell hΛ hν
      hε₀.le hε₀one henergy hStar (hNgrade N (le_max_left _ _))
    refine ⟨S.family, ?_, S.extras hk, hL (tailClock row N)⟩
    intro J hJ
    have hstage : S.family.stage J = G.rowStage ε₀ hε₀ s t N J := S.stage_eq J
    change ((G.bank s).frozen.signal / (G.bank s).frozen.reaction) *
      (G.bank s).frozen.gamma ^ J ≤ _
    -- The domain inclusion depends on the stage. Transport both
    -- together before evaluating the common input.
    have hop (A B : PhysicalStage d (s+1)) (he : A = B)
        (hA : A.trial.D ≤ Ω) (hB : B.trial.D ≤ Ω) :
        A.ambientOperator Ω hA hd = B.ambientOperator Ω hB hd := by
      cases he
      rfl
    rw [hop _ _ hstage (S.family.inner J) (le_refl Ω)]
    exact hNgrowth N (le_max_right _ _) J

end RitzPk.Completion.Public.GridAffinity

namespace RitzPk.Completion.Public
open RitzMain.Analysis.Sobolev Set
open Inputs Geometry.PersistentReference
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- The ordered chart condition suffices even on a supplied complex
without a one-sided graph. The layer-volume estimate is automatic. -/
theorem G04_joint_from_supplied_grid (hd : 2 ≤ d) (R : FixedRealization Ω)
    (O : Geometry.PersistentReference.Order R.mesh) (N : ℕ)
    (hg : GridAffinity R O N) :
    (∀ k : ℕ, 1 ≤ k → ∀ ell : ℝ, 0 < ell →
      ∃ b : ℝ, 0 < b ∧ StrongTheorem Ω k hd .nonnegative ell (fun C Λ ν F =>
        ∃ X : FixedFamilyExtras R k hd C ell Λ ν F,
          ∃ L : BoundaryLayerGeometry X.mesh, L.constant ≤ b)) ∧
    (3 ≤ d → ∀ ell ε : ℝ, 0 < ell → 0 < ε →
      ∃ U : Inputs.CommonInput Ω ε, ∀ k : ℕ, 1 ≤ k →
        ∃ C : StructuralConstants d Ω, tsupport U.value ⊆ C.support ∧
        ∃ b : ℝ, 0 < b ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
          ∃ F : StrongFamily Ω k hd .nonnegative C ell Λ ν,
            Inputs.FixedInputGrowth F U.u ∧ ∃ X : FixedFamilyExtras R k hd C ell Λ ν F,
              ∃ L : BoundaryLayerGeometry X.mesh, L.constant ≤ b) :=
  let hv := RegularBoundaryVolume.linear R
  ⟨hg.strong hd hv,fun hd3 => hg.common_input hd3 hv⟩

/-- A concrete specialization where there is no annular-chart premise.
The initial fitted mesh supplies the identity realization. The geometric
labels below are mapped stages, with affine charts on every final cell. -/
theorem G04_fitted_common (hd3 : 3 ≤ d) (M : BoundaryFittedMesh Ω)
    (hne : (Ω : Set (E d)).Nonempty) :
    ∃ R : FixedRealization Ω, (∀ i, (R.mesh.T i).forward = id) ∧
      ∀ ell ε : ℝ, 0 < ell → 0 < ε →
        ∃ U : CommonInput Ω ε, ∀ k : ℕ, 1 ≤ k →
          ∃ C : StructuralConstants d Ω, tsupport U.value ⊆ C.support ∧
          ∃ b : ℝ, 0 < b ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
            ∃ F : StrongFamily Ω k (by omega) .nonnegative C ell Λ ν,
              FixedInputGrowth F U.u ∧
              ∃ X : FixedFamilyExtras R k (by omega) C ell Λ ν F,
                (∀ J i, (X.mesh J).WholeMapAffine i) ∧
                ∃ L : BoundaryLayerGeometry X.mesh, L.constant ≤ b := by
  obtain ⟨R,hR⟩ := identity_fixed_realization M hne
  have ha : ∀ i, R.mesh.WholeMapAffine i := by
    intro i
    refine ⟨AffineMap.id ℝ (E d),?_⟩
    intro x _
    exact congrFun (hR i) x
  have hv := RegularBoundaryVolume.linear R
  have hg := affine_grid (R := R) (initialOrder R.mesh) ha
  refine ⟨R,hR,?_⟩
  intro ell ε hell hε
  obtain ⟨U,hU⟩ := hg.common_input hd3 hv ell ε hell hε
  refine ⟨U,?_⟩
  intro k hk
  obtain ⟨C,hC,b,hb,hfam⟩ := hU k hk
  refine ⟨C,hC,b,hb,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,hF,X,hX⟩ := hfam Λ ν hΛ hν
  exact ⟨F,hF,X,fun J => identity_refinement_affine hR (X.unchanged J),hX⟩

/-- Original signature. The boundedness and graph assumptions are
unnecessary for this fitted specialization. -/
theorem G04_affine_common (hd3 : 3 ≤ d) (M : BoundaryFittedMesh Ω)
    (hΩ : Bornology.IsBounded (Ω : Set (E d))) (hne : (Ω : Set (E d)).Nonempty)
    (hLip : HasOneSidedLipschitzBoundary (Ω : Set (E d))) :
    ∃ R : FixedRealization Ω, (∀ i, (R.mesh.T i).forward = id) ∧
      ∀ ell ε : ℝ, 0 < ell → 0 < ε →
        ∃ U : CommonInput Ω ε, ∀ k : ℕ, 1 ≤ k →
          ∃ C : StructuralConstants d Ω, tsupport U.value ⊆ C.support ∧
          ∃ b : ℝ, 0 < b ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
            ∃ F : StrongFamily Ω k (by omega) .nonnegative C ell Λ ν,
              FixedInputGrowth F U.u ∧
              ∃ X : FixedFamilyExtras R k (by omega) C ell Λ ν F,
                (∀ J i, (X.mesh J).WholeMapAffine i) ∧
                ∃ L : BoundaryLayerGeometry X.mesh, L.constant ≤ b :=
  G04_fitted_common hd3 M hne

end RitzPk.Completion.Public
