import RitzPk.Completion.Geometry.PersistentFrozenStep
import RitzPk.Completion.Geometry.PersistentFrozenBank
import RitzPk.Completion.Geometry.PersistentFixedApproximation

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFrozen
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Analysis.ScaleSelection Set Metric Filter
open PersistentReference PersistentFixed PersistentCommonInput
open scoped Classical Topology ENNReal Distributions

/-- These are only scalar construction instructions. In particular the
source depth is not silently replaced by the family enumeration index. -/
structure RowClock where
  (level depth : ℕ→ℕ)
  level_strict : StrictMono level
  level_pos : ∀J,0<level J
  depth_mono : Monotone depth

namespace RowClock

/-- The literal catalogue rows with a positive source-depth convention.
Stride one/offset zero gives n=J+1. Stride two gives a linear tail while
retaining the same previously frozen packets. -/
def sibling (row offset stride : ℕ) (hstride : 0<stride) : RowClock where
  level J:=2^(row+1)*(2*(stride*J+offset)+1)
  depth J:=stride*J+offset+1
  level_strict:=by
    intro i j hij
    have hpow : 0<2^(row+1) := pow_pos (by norm_num) _
    have hmul : stride*i<stride*j := Nat.mul_lt_mul_of_pos_left hij hstride
    apply Nat.mul_lt_mul_of_pos_left _ hpow
    omega
  level_pos J:=Nat.mul_pos (pow_pos (by norm_num) _) (by omega)
  depth_mono:=by
    intro i j hij
    have hmul := Nat.mul_le_mul_left stride hij
    exact Nat.add_le_add_right (Nat.add_le_add_right hmul _) _

theorem level_tends (C : RowClock) : Tendsto C.level atTop atTop := by
  exact C.level_strict.tendsto_atTop

end RowClock

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)} {R : FixedRealization D}
  {I : Grid.InitialReservoir R} {Seed : EnclosedSeed d k}

section Recursion
variable (hd : 2≤d) (G : PacketBank I Seed)
  (A : BirthBudget I (G.toSiblingBank hd)) (C : RowClock)

def first : CertifiedState I (G.toSiblingBank hd) A (C.depth 0) (C.level 0) :=
  (advanceWithInsertion hd
    (ConstructionState.initial (I:=I) (B:=G.toSiblingBank hd) (A:=A))
    (C.depth 0) (Nat.zero_le _) (C.level 0) (C.level_pos 0)
    (G.insertion hd (ReservoirState.start I) (C.level 0) (C.level_pos 0) (C.depth 0))).target.relevel
    (Nat.zero_add _)

/-- The next mesh and its subdivision are constructed together from
the preceding mesh, using the displayed frozen packet. -/
def next (J : ℕ) (X : CertifiedState I (G.toSiblingBank hd) A (C.depth J) (C.level J)) :
    Σ Y : CertifiedState I (G.toSiblingBank hd) A (C.depth (J+1)) (C.level (J+1)),
      ∀l,MappedSubdivision (fun _=>l) X.state.subdivision.mesh.T
        (fun _=>l) Y.state.subdivision.mesh.T := by
  let gap:=C.level (J+1)-C.level J
  have hlt : C.level J<C.level (J+1) := C.level_strict (Nat.lt_succ_self J)
  have hgap : 0<gap := Nat.sub_pos_of_lt hlt
  let T:=advanceWithInsertion hd X.toConstructionState (C.depth (J+1))
    (C.depth_mono (Nat.le_succ J)) gap hgap
    (G.insertion hd X.state gap hgap (C.depth (J+1)))
  have he : C.level J+gap=C.level (J+1) := by dsimp only [gap]; omega
  refine ⟨T.target.relevel he,?_⟩
  intro l
  rw [CertifiedState.relevel_mesh]
  exact T.refinement l

def states : ∀J,CertifiedState I (G.toSiblingBank hd) A (C.depth J) (C.level J) :=
  Nat.rec (first hd G A C) (fun J X=>(next hd G A C J X).1)

@[simp] theorem states_zero : states hd G A C 0=first hd G A C := rfl

@[simp] theorem states_succ (J : ℕ) :
    states hd G A C (J+1)=(next hd G A C J (states hd G A C J)).1 := rfl

@[simp] theorem first_input :
    (first hd G A C).certificate.input=G.input (C.level 0) (C.level_pos 0) (C.depth 0) := by
  simp only [first,relevel_input,advanceWithInsertion_input,PacketBank.insertion_input,Nat.zero_add]

@[simp] theorem first_dual :
    ((first hd G A C).certificate.dual.val:H01 D)=
      G.dual (C.level 0) (C.level_pos 0) (C.depth 0) := by
  simp only [first,relevel_dual,advanceWithInsertion_dual,PacketBank.insertion_dual,Nat.zero_add]

@[simp] theorem next_input (J : ℕ)
    (X : CertifiedState I (G.toSiblingBank hd) A (C.depth J) (C.level J)) :
    (next hd G A C J X).1.certificate.input=
      G.input (C.level (J+1)) (C.level_pos (J+1)) (C.depth (J+1)) := by
  have he : C.level J+(C.level (J+1)-C.level J)=C.level (J+1) := by
    exact Nat.add_sub_of_le (C.level_strict.monotone (Nat.le_succ J))
  simp only [next,relevel_input,advanceWithInsertion_input,PacketBank.insertion_input,he]

@[simp] theorem next_dual (J : ℕ)
    (X : CertifiedState I (G.toSiblingBank hd) A (C.depth J) (C.level J)) :
    ((next hd G A C J X).1.certificate.dual.val:H01 D)=
      G.dual (C.level (J+1)) (C.level_pos (J+1)) (C.depth (J+1)) := by
  have he : C.level J+(C.level (J+1)-C.level J)=C.level (J+1) := by
    exact Nat.add_sub_of_le (C.level_strict.monotone (Nat.le_succ J))
  simp only [next,relevel_dual,advanceWithInsertion_dual,PacketBank.insertion_dual,he]

theorem states_input (J : ℕ) :
    (states hd G A C J).certificate.input=G.input (C.level J) (C.level_pos J) (C.depth J) := by
  cases J with
  | zero => exact first_input hd G A C
  | succ J => exact next_input hd G A C J (states hd G A C J)

theorem states_dual (J : ℕ) :
    ((states hd G A C J).certificate.dual.val:H01 D)=
      G.dual (C.level J) (C.level_pos J) (C.depth J) := by
  cases J with
  | zero => exact first_dual hd G A C
  | succ J => exact next_dual hd G A C J (states hd G A C J)

def raw (J : ℕ) : RawSubdivision R := (states hd G A C J).state.subdivision

def subdivision (J l : ℕ) :
    MappedSubdivision (fun _=>l) (raw hd G A C J).mesh.T
      (fun _=>l) (raw hd G A C (J+1)).mesh.T :=
  (next hd G A C J (states hd G A C J)).2 l

theorem fullSpace_monotone (l : ℕ) :
    Monotone (fun J => (show Submodule ℝ (H01 D) from ((raw hd G A C J).mesh.pkStage l).V)) := by
  apply monotone_nat_of_le_succ
  intro J
  exact (subdivision hd G A C J l).fullSpace_le D

theorem original_fullSpace_le (J l : ℕ) :
    (R.mesh.pkStage l).V≤((raw hd G A C J).mesh.pkStage l).V :=
  (raw hd G A C J).fixedRefinement.fullSpace_le l

theorem source_supported (J : ℕ) :
    SupportedDual D (H01_test D (states hd G A C J).certificate.input)
      (G.localHost (C.level J) (C.level_pos J):Set (E d)) := by
  rw [states_input]
  exact G.input_supported (C.level J) (C.level_pos J) (C.depth J)

theorem dual_supported (J : ℕ) :
    SupportedDual D ((states hd G A C J).certificate.dual.val:H01 D)
      (G.localHost (C.level J) (C.level_pos J):Set (E d)) := by
  rw [states_dual]
  exact G.dual_supported (C.level J) (C.level_pos J) (C.depth J)

/-- The frozen whole dual is a member of this actual completed full
space, not only of its local host space. -/
theorem frozen_dual_mem (J : ℕ) :
    G.dual (C.level J) (C.level_pos J) (C.depth J)∈((raw hd G A C J).mesh.pkStage k).V := by
  rw [←states_dual hd G A C J]
  exact (states hd G A C J).certificate.dual.property

include A in
theorem frozen_signal (J : ℕ) :
    G.frozen.signal*G.frozen.gamma^(C.depth J)≤
      |H01_dirichlet D
        (H01_test D (G.input (C.level J) (C.level_pos J) (C.depth J)))
        (G.dual (C.level J) (C.level_pos J) (C.depth J))| := by
  have h:=(states hd G A C J).certificate.signal_bound
  rw [states_input,states_dual] at h
  exact h

/-- The all-probe estimate is fresh for the full current space. No
reaction estimate for an old dual is inferred merely from refinement. -/
theorem frozen_allProbe (J : ℕ) (v : ((raw hd G A C J).mesh.pkStage k).V) :
    |H01_dirichlet D v.val (G.dual (C.level J) (C.level_pos J) (C.depth J))|≤
      G.frozen.reaction*(physicalEssentialSup D v.val).toReal := by
  have h:=(states hd G A C J).certificate.allProbe v
  rw [states_dual] at h
  exact h

end Recursion

section Bounds
variable (hd : 2≤d) (G : PacketBank I Seed)
  (A : BirthBudget I (G.toSiblingBank hd))

/-- Constants precede every level/source-depth schedule. The proof uses
every retained cell's actual birth invariant; the lower bound is not
computed solely from the newest inserted packet. -/
theorem exists_geometry_bounds :
    ∃ a b κphysical κreference : ℝ,
      0<a ∧ 0<b ∧ 0<κphysical ∧ 0<κreference ∧
      ∀ C : RowClock,∀J,
        a*dyadic (C.level J)*G.frozen.rho^(C.depth J)≤(raw hd G A C J).mesh.minDiameter ∧
        (raw hd G A C J).mesh.maxDiameter≤b*dyadic (C.level J) ∧
        (raw hd G A C J).mesh.ShapeBound κphysical ∧
        ∀ i,0<physicalInradius ((raw hd G A C J).mesh.T i).refCell ∧
          diam ((raw hd G A C J).mesh.T i).refCell /
            physicalInradius ((raw hd G A C J).mesh.T i).refCell≤κreference := by
  obtain ⟨c,b,κ,hc,hb,hκ,href⟩ :=
    exists_lineage_reference_bounds (D:=D) (by omega : 0<d) A.kappa A.kappa_pos
  let L0:=FixedChart.commonChartBound R
  have hL0 : 0<L0 := FixedChart.commonChartBound_pos R
  refine ⟨(c*A.a)/L0,L0*(b*A.b),2*L0^2*κ,κ,
    div_pos (mul_pos hc A.a_pos) hL0,mul_pos hL0 (mul_pos hb A.b_pos),
    by positivity,hκ,?_⟩
  intro C J
  let X:=states hd G A C J
  have hr : ∀ i : Fin (raw hd G A C J).mesh.n,
      (c*A.a)*dyadic (C.level J)*G.frozen.rho^(C.depth J)≤
        diam ((raw hd G A C J).mesh.T i).refCell ∧
      diam ((raw hd G A C J).mesh.T i).refCell≤(b*A.b)*dyadic (C.level J) ∧
      0<physicalInradius ((raw hd G A C J).mesh.T i).refCell ∧
      diam ((raw hd G A C J).mesh.T i).refCell /
        physicalInradius ((raw hd G A C J).mesh.T i).refCell≤κ :=
    href (raw hd G A C J).realization X.state.order (C.level J) (C.depth J)
      X.lineage A.a A.b G.frozen.rho A.a_pos.le G.frozen.rho_pos.le
      G.frozen.rho_lt_one.le X.invariant.data
  have hp:=raw_physical_bounds (by omega : 0<d) R (raw hd G A C J) hκ.le hr
  refine ⟨?_,?_,hp.2.2,fun i=>(hr i).2.2⟩
  · convert hp.1 using 1 <;> dsimp only [L0] <;> ring
  · convert hp.2.1 using 1 <;> dsimp only [L0] <;> ring

theorem maximum_tends (C : RowClock) :
    Tendsto (fun J=>(raw hd G A C J).mesh.maxDiameter) atTop (𝓝 0) := by
  obtain ⟨a,b,κp,κr,ha,hb,hκp,hκr,hbounds⟩ := exists_geometry_bounds hd G A
  apply squeeze_zero
    (fun J=>(FixedChart.diameters_pos (by omega : 0<d) (raw hd G A C J).mesh).2.le)
    (fun J=>(hbounds C J).2.1)
  simpa only [mul_zero] using! (dyadic_tendsto_zero.comp C.level_tends).const_mul b

/-- The actual row meshes, including all retained inserted descendants,
approximate every original H01 datum at every sufficiently late stage. -/
theorem allLater_H01Approximation (C : RowClock) (l : ℕ) (hl : 1≤l) :
    ∀u : H01 D,∀ε : ℝ,0<ε → ∀ᶠ J in atTop,
      ∃v : ((raw hd G A C J).mesh.pkStage l).V,‖u-(show H01 D from v.val)‖<ε := by
  obtain ⟨a,b,κp,κr,ha,hb,hκp,hκr,hbounds⟩ := exists_geometry_bounds hd G A
  exact PersistentFixed.allLater_H01Approximation (by omega : 0<d) R
    (raw hd G A C) hκr (fun J=>(hbounds C J).2.2.2) (maximum_tends hd G A C) l hl

end Bounds

/-- All finite preparation data are constructed before any requested
row clock. The row functions above then construct the actual sequence,
including source/dual identity and all-later approximation. -/
theorem prepared_rows_of_seed (hd : 2≤d) (I : Grid.InitialReservoir R)
    (Seed : EnclosedSeed d k) (hk : 1≤k) :
    ∃G : PacketBank I Seed,Nonempty (BirthBudget I (G.toSiblingBank hd)) := by
  obtain ⟨G⟩ := packetBank_of_seed I Seed hd hk
  exact ⟨G,birthBudget_exists (by omega : 0<d) I (G.toSiblingBank hd)⟩

end RitzPk.Completion.Geometry.PersistentFrozen
