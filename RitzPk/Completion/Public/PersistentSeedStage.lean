import RitzPk.Completion.Public.PersistentSeedInsertion
import RitzPk.Completion.Public.PersistentGridLedger

/-! Calibrate the numerical ledger once. At stage zero the exterior is
also fresh. The extra lower bound on that exterior uses its actual
preliminary reservoir grid, without assuming it is part of the collar. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.SeedGrid
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry
open RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentFixed
open RitzPk.Completion.Geometry.PersistentReference
open Set Metric MeasureTheory
open scoped Classical

variable {n k : ℕ} {Ω B : TopologicalSpace.Opens (E (n+1))}
  {R : FixedRealization Ω} {I : Grid.InitialReservoir R}
  {S : EnclosedSeed (n+1) k} {hk : 0 < k} {K : S.CanonicalInputs hk}

open PersistentFrozen GridLedger
variable {D : Bank I K}

structure Budget (D : Bank I K) where
  (a b κ c : ℝ)
  a_pos : 0 < a
  b_pos : 0 < b
  κ_pos : 0 < κ
  c_pos : 0 < c
  min_ok : a ≤ D.floor
  max_ok : diam (affineBasisHull I.basis) ≤ b
  shape_ok : D.chart.C^2 * D.κ ≤ κ
  initial : MeshBirthInvariant (initialLineage I.subdivision.realization I.order)
    0 a b (K.ratio^(2*K.slope)) κ
  rates : Rates D
  zero_ok : rates.creation ≤ c*a
  compare : ∀ {j q : ℕ} (X : ReservoirState I q)
    (L : MeshLineage X.subdivision.realization X.order q),
    MeshBirthInvariant L j a b (K.ratio^(2*K.slope)) κ →
    ∀ t : Fin X.subdivision.mesh.n,
      rates.descendant * diam (X.subdivision.mesh.T t).cell ≤ dyadic q * (c * (stamp (L t)).2) ∧
      dyadic q * (c * (stamp (L t)).2) ≤ diam (X.subdivision.mesh.T t).cell

theorem budget_exists (D : Bank I K) : Nonempty (Budget D) := by
  obtain ⟨a,b,κ,ha,hb,hκ,hinit⟩ := exists_initial_birth_invariant (by omega : 0 < n+1)
    I.subdivision.realization I.order
  let ρ := K.ratio^(2*K.slope)
  have hρ : 0 < ρ := pow_pos K.ratio_pos _
  have hdiam : diam (affineBasisHull I.basis) ≤ b := by
    simpa only [initialLineage,CellLineage.root,dyadic,pow_zero,mul_one,
      Grid.InitialReservoir.basis] using! (hinit ρ I.cell).maximum
  let κ' := max κ (D.chart.C^2 * D.κ)
  obtain ⟨u,c,hu,hc,hsize⟩ := lineage_sizes (by omega : 0 < n+1) R κ'
    (hκ.trans_le (le_max_left _ _))
  let a' := min a D.floor
  have ha' : 0 < a' := lt_min ha D.floor_pos
  let s := AffineInsertionScale.minConstant (D.η*K.minimum) K.ratio K.intercept
  have hs : 0 < s := AffineInsertionScale.minConstant_pos _ (mul_pos D.η_pos K.minimum_pos)
    K.ratio_pos
  let L : Rates D := {
    creation := min (min s D.w) (c*a'), descendant := u
    creation_pos := lt_min (lt_min hs D.w_pos) (mul_pos hc ha'), descendant_pos := hu
    seed := (min_le_left _ _).trans (min_le_left _ _)
    collar := (min_le_left _ _).trans (min_le_right _ _) }
  refine ⟨{
    a := a', b := b, κ := κ', c := c, a_pos := ha', b_pos := hb
    κ_pos := hκ.trans_le (le_max_left _ _), c_pos := hc
    min_ok := min_le_right _ _, max_ok := hdiam, shape_ok := le_max_right _ _
    initial := (hinit ρ).weaken (min_le_left _ _) le_rfl (le_max_left _ _) hρ.le
    rates := L, zero_ok := min_le_right _ _, compare := ?_ }⟩
  intro j q X Y hy
  exact hsize X.subdivision X.order Y hy

structure State (U : Budget D) (j q : ℕ) where
  grid : ReservoirState I q
  lineage : MeshLineage grid.subdivision.realization grid.order q
  invariant : MeshBirthInvariant lineage j U.a U.b (K.ratio^(2*K.slope)) U.κ

def State.start (U : Budget D) : State U 0 0 where
  grid := ReservoirState.start I
  lineage := initialLineage I.subdivision.realization I.order
  invariant := U.initial

variable {U : Budget D} {i j q u : ℕ}

/-- This estimate is for first-stage records, including every descendant
whose root stamp is still zero. -/
theorem State.zero_lower (X : State U j q) (t : Fin X.grid.subdivision.mesh.n)
    (he : (X.lineage t).birthStage = 0) :
    U.rates.creation * dyadic q ≤ diam (X.grid.subdivision.mesh.T t).cell := by
  let Y := X.lineage t
  have h : U.a ≤ (stamp Y).2 := by
    change U.a ≤ diam (affineBasisHull Y.birth) / dyadic Y.birthLevel
    apply (le_div_iff₀ (dyadic_pos _)).mpr
    have hm := (X.invariant t).minimum
    rw [show (X.lineage t).birthStage = 0 from he,pow_zero,mul_one] at hm
    exact hm
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left
    (U.zero_ok.trans (mul_le_mul_of_nonneg_left h U.c_pos.le)) (dyadic_pos q).le).trans
      (U.compare X.grid X.lineage X.invariant t).2

/-- A genuine returned stage, including the actual closed cells of the
placed body and the closed host of every later fresh cell. -/
structure Stage (U : Budget D) (hi : I.support ⊆ (B : Set (E (n+1))))
    (P : Parameters) (j q : ℕ) extends State U j q where
  positive : 0 < q
  patch : RetainedPatch (U.rates.bounds.calibration I hi P) j q
    grid.subdivision.mesh grid.subdivision.mesh (Equiv.refl _)
  inserted : ∀ t ∈ range patch.embed, (lineage t).birthStage = j
  wrapper : ∀ t, (lineage t).birthStage = j → t ∉ range patch.embed →
    U.rates.creation * dyadic q ≤ diam (grid.subdivision.mesh.T t).cell
  core : ∀ t ∈ range patch.embed,
    (grid.subdivision.mesh.T t).cell ⊆ (anchorOpen I q positive : Set (E (n+1)))
  allocation : 0 < j → ∀ t, (lineage t).birthStage = j →
    (grid.subdivision.mesh.T t).cell ⊆ (anchorCell I q positive).cell

structure Edge (X : State U i q) (Y : State U j u) where
  step : Between k X.grid.subdivision.mesh Y.grid.subdivision.mesh
  keep : ∀ t, (Y.lineage t).birthStage ≠ j →
    stamp (X.lineage (step.parent t)) = stamp (Y.lineage t)

set_option maxHeartbeats 1600000 in
/-- Advance using exactly the returned filling, at an arbitrary new
absolute level. Generalizing that level avoids casts of individual cells. -/
def advance (hi : I.support ⊆ (B : Set (E (n+1)))) (P : Parameters)
    (X : State U i q) (j : ℕ) (hij : i ≤ j) (hstrict : 0 < j → i < j)
    (g : ℕ) (hg : 0 < g) (u : ℕ) (he : q+g = u) :
    Σ Y : Stage U hi P j u, Edge X Y.toState := by
  subst u
  let Z := X.grid
  let M := (Z.fine g).realization
  let O := Z.fineOrder g
  let h := Z.host g hg
  let N := D.filling Z g hg j
  let hb := D.outer Z g hg j
  let L := Grid.lineageRefine Z.subdivision.realization Z.order X.lineage g
  let L' := replacementLineage M O L j h N hb
  have hold := X.invariant.grid g
  have hnew : MeshBirthInvariant L' j U.a U.b (K.ratio^(2*K.slope)) U.κ := by
    apply replacement_birthInvariant M O L j h N hb (hold.monoStage hij)
    · exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right U.min_ok (dyadic_pos _).le)
        (pow_nonneg (pow_pos K.ratio_pos _).le _)).trans (D.estimates Z g hg j).1
    · change diam ((Z.fine g).mesh.T (Z.host g hg)).refCell ≤ _
      rw [host_referenceDiameter,mul_comm]
      exact mul_le_mul_of_nonneg_right U.max_ok (dyadic_pos _).le
    · intro s
      have hs := (D.estimates Z g hg j).2 s
      exact ⟨hs.1,hs.2.trans U.shape_ok⟩
  let Y : State U j (q+g) :=
    ⟨Z.step (by omega : 0 < n+1) g hg N hb,L',hnew⟩
  have hfresh (hj : 0 < j) (t : Fin (D.output Z g hg j).n) (ht : (L' t).birthStage = j) :
      t ∈ D.born Z g hg j := by
    rcases FixedHost.index_cases M h N t with ⟨a,ha,rfl⟩ | ⟨s,rfl⟩
    · change (replacementLineage M O L j h N hb (FixedHost.exteriorIndex M h N a ha)).birthStage =
        j at ht
      rw [replacementLineage_exterior_birthStage] at ht
      have he : (L a).birthStage < j := (hold a).stage.trans_lt (hstrict hj)
      exact (he.ne ht).elim
    · exact ⟨s,rfl⟩
  let W : Stage U hi P j (q+g) := {
    toState := Y
    positive := by omega
    patch := D.patch Z g hg j U.rates hi P
    inserted := by
      intro t ht
      obtain ⟨s,hs⟩ := D.embedded_born Z g hg j ht
      subst t
      exact replacementLineage_inserted_birthStage M O L j h N hb s
    wrapper := by
      intro t ht hn
      by_cases hj : j = 0
      · exact Y.zero_lower t (ht.trans hj)
      · exact (mul_le_mul_of_nonneg_right U.rates.collar (dyadic_pos _).le).trans
          (D.remaining Z g hg j (hfresh (Nat.pos_of_ne_zero hj) t ht) hn)
    core := fun _ ht => D.embedded_inside Z g hg j ht
    allocation := fun hj t ht => D.born_inside Z g hg j (hfresh hj t ht) }
  refine ⟨W,⟨Z.stepSubdivision (by omega : 0 < n+1) g hg N hb k,?_⟩⟩
  intro t ht
  exact (grid_stamp Z.subdivision.realization Z.order X.lineage g
    (FixedHost.parent M h N t)).trans (replacement_stamp M O L j h N hb t ht)

end RitzPk.Completion.Public.PolynomialHistory.SeedGrid
