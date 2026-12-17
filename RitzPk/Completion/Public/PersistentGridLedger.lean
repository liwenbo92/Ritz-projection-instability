import RitzPk.Completion.Public.PersistentReferenceLineage
import RitzPk.Completion.Geometry.PersistentFixedRecursion

/-!
# A ledger for the actual persistent fixed grid

The original ordered dyadic grid and whole-host replacement retain a
simplex and its birth level. This gives an exactly conserved normalized
size for every surviving cell, including old insertion descendants.
The comparison here concerns the actual mapped cells on the fixed
domain. This one-clock construction does not choose the two different
boundary and coarse clocks of a moving-domain polynomial history.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.PolynomialHistory.GridLedger
open RitzMain.Analysis.Sobolev RitzMain.Analysis.ScaleSelection RitzMain.Geometry RitzMain.Geometry.Collar
open RitzPk.Completion.Geometry RitzPk.Completion.Geometry.PersistentReference
open RitzPk.Completion.Geometry.PersistentFixed
open Set Metric
open scoped Classical

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {I : Grid.InitialReservoir R}

/-- Both entries are unchanged under a grid refinement. In particular
the diameter is taken on the birth simplex, before later permutations. -/
def stamp {q : ℕ} {b : AffineBasis (Fin (d+1)) ℝ (E d)}
    (L : CellLineage q b) : ℕ × ℝ :=
  (L.birthStage, diam (affineBasisHull L.birth) / dyadic L.birthLevel)

theorem grid_stamp (S : FixedRealization D) (O : PersistentReference.Order S.mesh)
    {q : ℕ} (L : MeshLineage S O q) (gap : ℕ)
    (i : Fin (Grid.rawMesh S O (2^gap) (pow_pos (by norm_num) gap)).n) :
    stamp (L (Grid.rawParent S O (2^gap) (pow_pos (by norm_num) gap) i)) =
      stamp (Grid.lineageRefine S O L gap i) := rfl

/-- The inserted branch really starts a new record. On the other branch
even the numerical size is inherited exactly from the actual parent. -/
theorem replacement_stamp (S : FixedRealization D) (O : PersistentReference.Order S.mesh)
    {q : ℕ} (L : MeshLineage S O q) (n : ℕ) (host : Fin S.mesh.n)
    (N : BoundaryFittedMesh (FixedHost.referenceOpen S.mesh host))
    (hb : simplexBoundaryComplex (FixedChart.referenceBasis S.mesh host) ≤ N.complex)
    (t : Fin (FixedHost.mesh S host N).n) :
    (replacementLineage S O L n host N hb t).birthStage ≠ n →
      stamp (L (FixedHost.parent S host N t)) =
        stamp (replacementLineage S O L n host N hb t) := by
  rcases FixedHost.index_cases S host N t with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
  · intro _
    rw [FixedHost.parent_exterior]
    change stamp (L i) = stamp (replacementLineageAt S O L n host N
      ((FixedHost.enumeration S host N).symm ((FixedHost.enumeration S host N) (.inl ⟨i,hi⟩))))
    rw [Equiv.symm_apply_apply]
    rfl
  · intro h
    exact (h (replacementLineage_inserted_birthStage S O L n host N hb s)).elim

section SingleStep
variable {j n q u : ℕ} {B : SiblingBank I k} {A : BirthBudget I B}

def Carries (X : ConstructionState I B A j q) (Y : CertifiedState I B A n u) : Prop :=
  ∀ (P : Between k X.state.subdivision.mesh Y.state.subdivision.mesh) t,
    (Y.lineage t).birthStage ≠ n →
      stamp (X.lineage (P.parent t)) = stamp (Y.lineage t)

theorem carries_relevel (X : ConstructionState I B A j q)
    (Y : CertifiedState I B A n u) (h : Carries X Y) {v : ℕ} (he : u = v) :
    Carries X (Y.relevel he) := by
  subst v
  exact h

set_option maxHeartbeats 800000 in
/-- This uses the very filling selected in the certified recursion.
Parent uniqueness lets the assertion survive transport of the level index. -/
theorem advance_carries (hd : 2 ≤ d) (X : ConstructionState I B A j q)
    (n : ℕ) (hn : j ≤ n) (gap : ℕ) (hg : 0 < gap) :
    Carries X (advance hd X n hn gap hg).target := by
  let S := X.state
  let P := Classical.choice (B.insert q S gap hg n)
  let L := Grid.lineageRefine S.subdivision.realization S.order X.lineage gap
  intro Q t ht
  rw [parent_unique (U := X.state.subdivision.mesh)
    (V := (advance hd X n hn gap hg).target.state.subdivision.mesh) (k := k)
    Q ((advance hd X n hn gap hg).refinement k) t]
  have h := replacement_stamp (S.fine gap).realization (S.fineOrder gap) L n
    (S.host gap hg) P.filling P.boundary t ht
  exact (grid_stamp S.subdivision.realization S.order X.lineage gap
    (FixedHost.parent (S.fine gap).realization (S.host gap hg) P.filling t)).trans h

/-- At a successor index the new records are exactly the images of
the inserted top cells of this filling. The surviving raw grid has no
artificial reset, even if some of its cells happen to have the same size. -/
theorem replacement_new_iff (S : FixedRealization D) (O : PersistentReference.Order S.mesh)
    (L : MeshLineage S O q) (j : ℕ) (host : Fin S.mesh.n)
    (N : BoundaryFittedMesh (FixedHost.referenceOpen S.mesh host))
    (hb : simplexBoundaryComplex (FixedChart.referenceBasis S.mesh host) ≤ N.complex)
    (hold : ∀ i, (L i).birthStage ≤ j) (t : Fin (FixedHost.mesh S host N).n) :
    (replacementLineage S O L (j+1) host N hb t).birthStage = j+1 ↔
      t ∈ range (FixedHost.insertedIndex S host N) := by
  constructor
  · intro ht
    rcases FixedHost.index_cases S host N t with ⟨i,hi,rfl⟩ | ⟨s,rfl⟩
    · rw [replacementLineage_exterior_birthStage] at ht
      have hs := hold i
      rw [ht] at hs
      exact (Nat.not_succ_le_self j hs).elim
    · exact ⟨s,rfl⟩
  · rintro ⟨s,rfl⟩
    exact replacementLineage_inserted_birthStage S O L (j+1) host N hb s

set_option maxHeartbeats 800000 in
theorem advance_new_iff (hd : 2 ≤ d) (X : ConstructionState I B A j q)
    (gap : ℕ) (hg : 0 < gap) :
    let S := X.state
    let P := Classical.choice (B.insert q S gap hg (j+1))
    ∀ t : Fin (FixedHost.mesh (S.fine gap).realization (S.host gap hg) P.filling).n,
      ((advance hd X (j+1) (Nat.le_succ j) gap hg).target.lineage t).birthStage = j+1 ↔
        t ∈ range (FixedHost.insertedIndex (S.fine gap).realization (S.host gap hg) P.filling) := by
  let S := X.state
  let P := Classical.choice (B.insert q S gap hg (j+1))
  let L := Grid.lineageRefine S.subdivision.realization S.order X.lineage gap
  exact replacement_new_iff (S.fine gap).realization (S.fineOrder gap) L j
    (S.host gap hg) P.filling P.boundary (fun i => (MeshBirthInvariant.grid X.invariant gap i).stage)

end SingleStep

/-- Uniform comparison with the actual mapped diameter. The one original
chart constant enters on both sides, independently of the number of steps. -/
theorem lineage_sizes (hd : 0 < d) (R : FixedRealization D) (κ : ℝ) (hκ : 0 < κ) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
      ∀ {j q : ℕ} {lo hi ρ : ℝ} (S : RawSubdivision R) (O : PersistentReference.Order S.mesh)
        (L : MeshLineage S.realization O q), MeshBirthInvariant L j lo hi ρ κ →
        ∀ t : Fin S.mesh.n,
          a * diam (S.mesh.T t).cell ≤ dyadic q * (c * (stamp (L t)).2) ∧
          dyadic q * (c * (stamp (L t)).2) ≤ diam (S.mesh.T t).cell := by
  obtain ⟨m,M,_,hm,hM,_,hdesc⟩ := exists_birth_descendant_bounds hd κ hκ
  let L := FixedChart.commonChartBound R
  have hL : 0 < L := FixedChart.commonChartBound_pos R
  let c := m/L
  have hc : 0 < c := div_pos hm hL
  refine ⟨c/(L*M),c,div_pos hc (mul_pos hL hM),hc,?_⟩
  intro j q lo hi ρ S O L₀ hinv t
  let Y := L₀ t
  let z := Y.descendant.coordinates.scale * diam (affineBasisHull Y.birth)
  have h := hdesc Y.birth (hinv t).inradius (hinv t).shape Y.descendant
  rw [Y.basis_eq, orderedReferenceBasis_hull] at h
  have hsize := FixedChart.image_diameter_bounds (R.mesh.T (S.parent t))
    (FixedChart.common_biLipschitz R (S.parent t)) (S.referenceInto t)
    (Host.chart_ref_compact (S.mesh.T t))
  rw [S.original_image t] at hsize
  have he : dyadic q * (c * (stamp Y).2) = c * z := by
    change dyadic q * (c * (diam (affineBasisHull Y.birth) / dyadic Y.birthLevel)) =
      c * (Y.descendant.coordinates.scale * diam (affineBasisHull Y.birth))
    rw [← Y.scale_mul_birthLevel]
    field_simp [(dyadic_pos Y.birthLevel).ne'] <;> ring
  rw [he]
  constructor
  · calc
      _ ≤ (c/(L*M)) * (L * (M*z)) :=
        mul_le_mul_of_nonneg_left
          (hsize.2.trans (mul_le_mul_of_nonneg_left h.2.1 hL.le)) (div_pos hc (mul_pos hL hM)).le
      _ = c*z := by rw [← mul_assoc L M z, ← mul_assoc, div_mul_cancel₀ _ (mul_pos hL hM).ne']
  · calc
      c*z = m*z/L := by unfold c; ring
      _ ≤ diam (S.mesh.T t).refCell / L := div_le_div_of_nonneg_right h.1 hL.le
      _ ≤ _ := hsize.1

theorem uniform_sizes (hd : 0 < d) (B : SiblingBank I k) (A : BirthBudget I B) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧
      ∀ {j q : ℕ} (X : ConstructionState I B A j q) (t : Fin X.state.subdivision.mesh.n),
        a * diam (X.state.subdivision.mesh.T t).cell ≤ dyadic q * (c * (stamp (X.lineage t)).2) ∧
        dyadic q * (c * (stamp (X.lineage t)).2) ≤ diam (X.state.subdivision.mesh.T t).cell := by
  obtain ⟨a,c,ha,hc,hsize⟩ := lineage_sizes hd R A.kappa A.kappa_pos
  refine ⟨a,c,ha,hc,?_⟩
  intro j q X
  exact hsize X.state.subdivision X.state.order X.lineage X.invariant

section Sequence
variable (hd : 2 ≤ d) (B : SiblingBank I k) (A : BirthBudget I B)
  (r : ℕ → ℕ) (hm : StrictMono r) (hs : 1 ≤ r 0)

def meshes (j : ℕ) : MappedMesh D := (stages hd B A r hm hs j).state.subdivision.mesh

def adjacent : Adjacent k (meshes hd B A r hm hs) where
  step j := stagesSubdivision hd B A r hm hs j k

def entry (j : ℕ) (t : Fin (meshes hd B A r hm hs j).n) : ℕ × ℝ :=
  stamp ((stages hd B A r hm hs j).lineage t)

set_option maxHeartbeats 800000 in
theorem successor_carries (j : ℕ) :
    Carries (stages hd B A r hm hs j).toConstructionState (stages hd B A r hm hs (j+1)) := by
  rw [stages_succ]
  dsimp only [successor]
  let X := (stages hd B A r hm hs j).toConstructionState
  let gap := r (j+1) - r j
  have hg : 0 < gap := Nat.sub_pos_of_lt (hm (Nat.lt_succ_self j))
  have he : r j + gap = r (j+1) := Nat.add_sub_of_le (hm (Nat.lt_succ_self j)).le
  exact carries_relevel X (advance hd X (j+1) (Nat.le_succ j) gap hg).target
    (advance_carries hd X (j+1) (Nat.le_succ j) gap hg) he

theorem survives (j : ℕ) (t : Fin (meshes hd B A r hm hs (j+1)).n)
    (h : (entry hd B A r hm hs (j+1) t).1 ≠ j+1) :
    entry hd B A r hm hs j (((adjacent hd B A r hm hs).step j).parent t) =
      entry hd B A r hm hs (j+1) t :=
  successor_carries hd B A r hm hs j ((adjacent hd B A r hm hs).step j) t h

end Sequence

/-- On a segment after the last birth, every parent has the same data.
This uses the chosen all-level parent, even when its affine map was chosen
independently of the stored one-step subdivision. -/
theorem segment {U : ℕ → MappedMesh D} (L : Adjacent k U)
    (e : ∀ j, Fin (U j).n → ℕ × ℝ)
    (keep : ∀ j t, (e (j+1) t).1 ≠ j+1 → e j ((L.step j).parent t) = e (j+1) t)
    (i j : ℕ) (hij : i ≤ j) (t : Fin (U j).n)
    (last : ∀ l (hl : l ≤ j), i < l → (e l ((L.between l j hl).parent t)).1 ≠ l) :
    e i ((L.between i j hij).parent t) = e j t := by
  induction j, hij using Nat.le_induction with
  | base => rw [L.self]
  | succ j hj ih =>
    have hn := last (j+1) le_rfl (Nat.lt_succ_of_le hj)
    rw [L.self] at hn
    rw [L.follow i j hj]
    refine (ih ((L.step j).parent t) ?_).trans (keep j t hn)
    intro l hl hil
    have h := last l (hl.trans (Nat.le_succ j)) hil
    rw [L.follow l j hl] at h
    exact h

/-- A single positive comparison constant works for every admissible level
schedule. The last fresh stage selected by the public ledger coincides
with the actual birth in the old geometric recursion. -/
theorem fixed_grid_ledgers (hd : 2 ≤ d) (B : SiblingBank I k) (A : BirthBudget I B) :
    ∃ a : ℝ, 0 < a ∧ ∀ (r : ℕ → ℕ) (hm : StrictMono r) (hs : 1 ≤ r 0),
      ∃ V : Ledger (adjacent hd B A r hm hs) r a,
        ∀ j t, (t ∈ V.fresh j ↔ (entry hd B A r hm hs j t).1 = j) ∧
          (V.origin j t).val = (entry hd B A r hm hs j t).1 ∧
          entry hd B A r hm hs (V.origin j t).val (V.ancestor j t) =
            entry hd B A r hm hs j t := by
  obtain ⟨a,c,ha,_,hsize⟩ := uniform_sizes (by omega : 0 < d) B A
  refine ⟨a,ha,?_⟩
  intro r hm hs
  let X := stages hd B A r hm hs
  let e := entry hd B A r hm hs
  let L := adjacent hd B A r hm hs
  let V : Ledger L r a := {
    fresh := fun j => {t | (e j t).1 = j}
    initial := fun t => Nat.eq_zero_of_le_zero ((X 0).invariant t).stage
    size := fun j t => c * (e j t).2
    lower := fun j t => (hsize (X j).toConstructionState t).1
    upper := fun j t => (hsize (X j).toConstructionState t).2
    inherited := by
      intro j t ht
      exact le_of_eq (congrArg (fun p : ℕ × ℝ => c * p.2) (survives hd B A r hm hs j t ht)) }
  refine ⟨V,?_⟩
  intro j t
  have he : e (V.origin j t).val (V.ancestor j t) = e j t :=
    segment L e (survives hd B A r hm hs) _ _ (Nat.le_of_lt_succ (V.origin j t).isLt) t
      (V.spec j t).2.1
  have hf : (e (V.origin j t).val (V.ancestor j t)).1 = (V.origin j t).val :=
    (V.spec j t).1
  exact ⟨Iff.rfl,hf.symm.trans (congrArg Prod.fst he),he⟩

/-- The reference birth minimum loses no further geometric factor
at later stages. The exponent remains the actual birth stage. -/
theorem uniform_birth_bound (hd : 0 < d) (B : SiblingBank I k) (A : BirthBudget I B) :
    ∃ b : ℝ, 0 < b ∧
      ∀ {j q : ℕ} (X : ConstructionState I B A j q) (t : Fin X.state.subdivision.mesh.n),
        b * dyadic q * B.rho^(X.lineage t).birthStage ≤
          diam (X.state.subdivision.mesh.T t).cell := by
  obtain ⟨_,c,_,hc,hsize⟩ := uniform_sizes hd B A
  refine ⟨c*A.a,mul_pos hc A.a_pos,?_⟩
  intro j q X t
  let Y := X.lineage t
  have hz : A.a * B.rho^Y.birthStage ≤ (stamp Y).2 := by
    change A.a * B.rho^Y.birthStage ≤ diam (affineBasisHull Y.birth) / dyadic Y.birthLevel
    apply (le_div_iff₀ (dyadic_pos _)).mpr
    rw [mul_right_comm]
    exact (X.invariant t).minimum
  calc
    _ = dyadic q * (c * (A.a * B.rho^Y.birthStage)) := by dsimp only [Y]; ring
    _ ≤ dyadic q * (c * (stamp Y).2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hc.le) (dyadic_pos _).le
    _ ≤ _ := (hsize X t).2

/-- The grid, insertion bank, birth budget and positive constants are
all produced before the schedule. Both ancestor and descendant bounds
hold on the stages carrying the original signed certificates. -/
theorem fixed_grid_of_seed (hd : 2 ≤ d) (R : FixedRealization D)
    (seed : EnclosedSeed d k) (hk : 1 ≤ k) :
    ∃ (I : Grid.InitialReservoir R) (B : SiblingBank I k) (A : BirthBudget I B)
      (a b : ℝ), 0 < a ∧ 0 < b ∧
      ∀ (r : ℕ → ℕ) (hm : StrictMono r) (hs : 1 ≤ r 0),
      ∃ V : Ledger (adjacent hd B A r hm hs) r a,
        ∀ j t,
          let i := (V.origin j t).val
          let p := V.ancestor j t
          let U := meshes hd B A r hm hs
          (t ∈ V.fresh j ↔ (entry hd B A r hm hs j t).1 = j) ∧
          i = (entry hd B A r hm hs j t).1 ∧
          b * dyadic (r i) * B.rho^i ≤ diam ((U i).T p).cell ∧
          a * (dyadic (r j) / dyadic (r i)) * diam ((U i).T p).cell ≤ diam ((U j).T t).cell ∧
          b * dyadic (r j) * B.rho^i ≤ diam ((U j).T t).cell := by
  have hd' : 0 < d := by omega
  let I := Grid.initialReservoir hd' R
  obtain ⟨B⟩ := siblingBank_of_seed I seed hd hk
  obtain ⟨A⟩ := birthBudget_exists hd' I B
  obtain ⟨a,ha,ledgers⟩ := fixed_grid_ledgers hd B A
  obtain ⟨b,hb,bound⟩ := uniform_birth_bound hd' B A
  refine ⟨I,B,A,a,b,ha,hb,?_⟩
  intro r hm hs
  obtain ⟨V,hV⟩ := ledgers r hm hs
  refine ⟨V,?_⟩
  intro j t
  let i := (V.origin j t).val
  let p := V.ancestor j t
  let U := meshes hd B A r hm hs
  let e := entry hd B A r hm hs
  have hf : (e i p).1 = i := (hV i p).1.mp (V.spec j t).1
  have ho : i = (e j t).1 := (hV j t).2.1
  have floorAt (l : ℕ) (s : Fin (U l).n) :
      b * dyadic (r l) * B.rho^(e l s).1 ≤ diam ((U l).T s).cell :=
    bound (stages hd B A r hm hs l).toConstructionState s
  refine ⟨(hV j t).1,ho,?_,V.descendant j t,?_⟩
  · simpa only [hf] using floorAt i p
  · simpa only [← ho] using floorAt j t

end RitzPk.Completion.Public.PolynomialHistory.GridLedger
