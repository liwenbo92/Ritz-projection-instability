import RitzPk.Completion.Geometry.PlateauExterior

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.Plateau
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Geometry.Collar
open RitzMain.Geometry.OrderedRefinement Set Metric PersistentReference
open scoped Classical Topology
variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)}

open PersistentReference.Grid in
theorem reservoir (hd : 0 < d) (R : FixedRealization D) (O : Order R.mesh) (shift : ℕ) :
    ∃ (l : ℕ) (I : InitialReservoir R),
      Exterior R O I.subdivision.mesh I.order (shift+l) := by
  let parent : Fin R.mesh.n := ⟨0,R.mesh.nPos⟩
  classical
  have hne : (interior (R.mesh.T parent).refCell).Nonempty := by
    rw [← orderedReferenceBasis_hull R.mesh O parent]
    exact affineBasisHull_interior_nonempty (orderedReferenceBasis R.mesh O parent)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  obtain ⟨a,b,κ,ha,hb,hκ,hsize⟩ := reference_bounds hd R.mesh O
  obtain ⟨l,hl⟩ := exists_nat_gt (max (b/r) 0)
  let m := shift+l
  let N : ℕ := 2^m
  have hNgt : max (b/r) 0 < (N : ℝ) := by
    apply hl.trans_le
    have hpow : ∀ j : ℕ, j < (2 : ℕ)^j := by
      intro j
      induction j with
      | zero => norm_num
      | succ j ih => rw [pow_succ]; omega
    exact_mod_cast (show l ≤ N from (Nat.le_add_left l shift).trans (hpow m).le)
  have hNreal : (0 : ℝ) < N := lt_of_le_of_lt (le_max_right _ _) hNgt
  have hN : 0 < N := by exact_mod_cast hNreal
  have hsmall : b*(N : ℝ)⁻¹ < r := by
    have hquot : b/r < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hNgt
    have hprod : b < (N : ℝ)*r := (div_lt_iff₀ hr).mp hquot
    rw [← div_eq_mul_inv]
    exact (div_lt_iff₀ hNreal).mpr (by simpa only [mul_comm] using hprod)
  have hxcover : x ∈ ⋃ s : simplicialTopCells (referenceMesh R.mesh O parent N hN).complex,
      simplicialTopCellHull (referenceMesh R.mesh O parent N hN).complex s := by
    rw [referenceCover]
    exact interior_subset hx
  obtain ⟨s,hxs⟩ := mem_iUnion.mp hxcover
  let index : Index R.mesh O N hN := ⟨parent,s⟩
  have hin : carrier R.mesh O N hN index ⊆ interior (R.mesh.T parent).refCell := by
    intro y hy
    apply hball
    have hdist : dist y x ≤ diam (carrier R.mesh O N hN index) :=
      dist_le_diam_of_mem (carrier_compact R.mesh O N hN index).isBounded hy hxs
    exact (hdist.trans (hsize N hN index).2.2.1).trans_lt hsmall
  refine ⟨l,⟨rawFixedSubdivision R O N hN,inheritedOrder R O N hN,
    enumeration R.mesh O N hN index,?_,?_⟩,Exterior.start R O m⟩
  · simpa only [rawFixedSubdivision, rawMesh, rawParent, cell, Host.restrictCell,
      Equiv.symm_apply_apply, index] using hin
  · change (cell R.mesh O N hN
      ((enumeration R.mesh O N hN).symm (enumeration R.mesh O N hN index))).cell ⊆ _
    rw [Equiv.symm_apply_apply]
    rintro y ⟨z,hz,rfl⟩
    exact R.mesh.interiorsFit parent
      (FixedChart.maps_referenceInterior R.mesh R.faceToFace R.boundaryFitted parent (hin hz))

open PersistentFixed
variable {R : FixedRealization D} {O : Order R.mesh} {I : Grid.InitialReservoir R}
  {B : SiblingBank I k} {A : BirthBudget I B} {base start : ℕ}

def Ready (O : Order R.mesh) (I : Grid.InitialReservoir R) (base start : ℕ) : Prop :=
  ∀ n, start ≤ n → ∀ (M : MappedMesh D) (U : Order M),
    Exterior R O M U (base+n) → ∀ i, (M.T i).cell ⊆ I.support → M.WholeMapAffine i

def Maintained (O : Order R.mesh) (base : ℕ) {J level : ℕ}
    (X : ConstructionState I B A J level) : Prop :=
  Exterior R O X.state.subdivision.mesh X.state.order (base+level)

theorem advance_ok (hd : 2 ≤ d) (hready : Ready O I base start)
    {J level : ℕ} (X : ConstructionState I B A J level) (hX : Maintained O base X)
    (n : ℕ) (hn : J ≤ n) (gap : ℕ) (hg : 0 < gap) (hstart : start ≤ level+gap) :
    Maintained O base (advance hd X n hn gap hg).target.toConstructionState := by
  let S := X.state
  let P := Classical.choice (B.insert level S gap hg n)
  have hf : Exterior R O (S.fine gap).mesh (S.fineOrder gap) (base+(level+gap)) := by
    rw [← Nat.add_assoc]
    exact Exterior.grid (V := S.subdivision.realization) (U := S.order) hX gap
  have ha := hready _ hstart _ _ hf _ (S.host_inside_support gap hg)
  exact Exterior.replace (V := (S.fine gap).realization) (U := S.fineOrder gap)
    hf (S.host gap hg) P.filling P.boundary ha

theorem relevel_ok {J level next : ℕ} (X : CertifiedState I B A J level) (he : level = next)
    (hX : Maintained O base X.toConstructionState) :
    Maintained O base (X.relevel he).toConstructionState := by
  subst next
  exact hX

theorem stages_ok (hd : 2 ≤ d) (hready : Ready O I base start)
    (hinit : Exterior R O I.subdivision.mesh I.order base)
    (B : SiblingBank I k) (A : BirthBudget I B) (level : ℕ → ℕ)
    (hmono : StrictMono level) (hstart : 1 ≤ level 0) (hlate : start ≤ level 0) (J : ℕ) :
    Maintained O base (stages hd B A level hmono hstart J).toConstructionState := by
  induction J with
  | zero =>
    rw [stages_zero]
    unfold first
    apply relevel_ok
    exact advance_ok hd hready ConstructionState.initial hinit 0 le_rfl _ hstart (by omega)
  | succ J ih =>
    let X := stages hd B A level hmono hstart J
    let q := level (J+1) - level J
    have hinc : level J < level (J+1) := hmono (Nat.lt_succ_self J)
    have hq : 0 < q := Nat.sub_pos_of_lt hinc
    have he : level J+q = level (J+1) := Nat.add_sub_of_le hinc.le
    have hs : start ≤ level J + q := by
      rw [he]
      exact hlate.trans (hmono.monotone (Nat.zero_le _))
    exact relevel_ok (advance hd X.toConstructionState (J+1) (Nat.le_succ J) q hq).target he
      (advance_ok hd hready X.toConstructionState ih (J+1) (Nat.le_succ J) q hq hs)

end RitzPk.Completion.Geometry.Plateau

namespace RitzPk.Completion.Geometry.PersistentFixed
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Analysis.ScaleSelection Set Metric
open PersistentReference
open scoped Classical Topology ENNReal Distributions

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- All objects are constructed from the original realization and seed.
The outer structural constants and reference shape precede every chosen
increasing level sequence. No density or successful hierarchy is an
input. The raw sequence is the literal sequence in the returned history. -/
theorem plateau_histories (hd : 2≤d) (R : FixedRealization D)
    (O : Order R.mesh) (I : Grid.InitialReservoir R) (base start : ℕ)
    (hinit : Plateau.Exterior R O I.subdivision.mesh I.order base)
    (hready : Plateau.Ready O I base start)
    (Seed : EnclosedSeed d k) (hk : 1≤k) :
    ∃ C : RitzPk.Completion.PersistentFixed.Constants D,
      ∃ κref : ℝ,0<κref ∧
      ∀ level : ℕ→ℕ,StrictMono level → 1≤level 0 → start ≤ level 0 →
        ∃ H : RitzPk.Completion.PersistentFixed.History R k C level,
          (∀ J, ∃ U : Order (H.mesh J), Plateau.Exterior R O (H.mesh J) U (base+level J)) ∧
          ∃ raw : ℕ→RawSubdivision R,
            (∀J,(raw J).mesh=H.mesh J) ∧
            (∀J a,0<physicalInradius ((raw J).mesh.T a).refCell ∧
              diam ((raw J).mesh.T a).refCell /
                physicalInradius ((raw J).mesh.T a).refCell≤κref) := by
  obtain ⟨B⟩ := siblingBank_of_seed I Seed hd hk
  obtain ⟨A⟩ := birthBudget_exists (by omega : 0<d) I B
  obtain ⟨c,b,κref,hc,hb,hκref,href⟩ :=
    exists_lineage_reference_bounds (D:=D) (by omega : 0<d) A.kappa A.kappa_pos
  let L0 := FixedChart.commonChartBound R
  have hL0 : 0<L0 := FixedChart.commonChartBound_pos R
  let a : ℝ := min ((c*A.a)/L0) 1
  have ha : 0<a := lt_min (div_pos (mul_pos hc A.a_pos) hL0) zero_lt_one
  let C : RitzPk.Completion.PersistentFixed.Constants D := {
    support:=I.support,compact:=I.support_compact,inside:=I.support_inside
    a:=a,b:=L0*(b*A.b),rho:=B.rho,beta:=B.normBase^2
    signal:=B.signal,gamma:=B.gamma,reaction:=B.reaction
    shape:=2*L0^2*κref,energy:=B.energy
    a_pos:=ha,a_le_one:=min_le_right _ _
    b_pos:=mul_pos hL0 (mul_pos hb A.b_pos)
    rho_pos:=B.rho_pos,rho_lt_one:=B.rho_lt_one,beta_nonneg:=sq_nonneg _
    signal_pos:=B.signal_pos,gamma_gt_one:=B.gamma_gt_one
    reaction_pos:=B.reaction_pos,shape_pos:=by positivity
    energy_nonneg:=B.energy_pos.le }
  refine ⟨C,κref,hκref,?_⟩
  intro level hmono hstart hlate
  let X := stages hd B A level hmono hstart
  let raw : ℕ→RawSubdivision R := fun J=>(X J).state.subdivision
  have hreference (J : ℕ) : ∀ i : Fin (raw J).mesh.n,
      (c*A.a)*dyadic (level J)*B.rho^J≤diam ((raw J).mesh.T i).refCell ∧
      diam ((raw J).mesh.T i).refCell≤(b*A.b)*dyadic (level J) ∧
      0<physicalInradius ((raw J).mesh.T i).refCell ∧
      diam ((raw J).mesh.T i).refCell / physicalInradius ((raw J).mesh.T i).refCell≤κref :=
    href (raw J).realization (X J).state.order (level J) J (X J).lineage
      A.a A.b B.rho A.a_pos.le B.rho_pos.le B.rho_lt_one.le (X J).invariant.data
  have hphysical (J : ℕ) :
      ((c*A.a)*dyadic (level J)*B.rho^J)/L0≤(raw J).mesh.minDiameter ∧
      (raw J).mesh.maxDiameter≤L0*((b*A.b)*dyadic (level J)) ∧
      (raw J).mesh.ShapeBound (2*L0^2*κref) :=
    raw_physical_bounds (by omega : 0<d) R (raw J) hκref.le (hreference J)
  let H : RitzPk.Completion.PersistentFixed.History R k C level := {
    mesh:=fun J=>(raw J).mesh
    unchanged:=fun J=>(raw J).fixedRefinement
    refinement:=fun J l=>stagesSubdivision hd B A level hmono hstart J l
    shape:=fun J=>(hphysical J).2.2
    minimum:=by
      intro J
      change a*dyadic (level J)*B.rho^J≤_
      calc
        _≤((c*A.a)/L0)*dyadic (level J)*B.rho^J :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (min_le_left _ _) (dyadic_pos _).le)
            (pow_nonneg B.rho_pos.le J)
        _=((c*A.a)*dyadic (level J)*B.rho^J)/L0 := by ring
        _≤_ := (hphysical J).1
    maximum:=by
      intro J
      change _≤(L0*(b*A.b))*dyadic (level J)
      simpa only [mul_assoc] using (hphysical J).2.1
    certificate:=fun J=>(X J).certificate
    positive:=fun J=>(X J).positive
    energySquared:=by
      intro J
      have h := (X J).energySquared
      change _≤B.energy^2*(dyadic (level J))^(d-2)*(B.normBase^2)^J
      have he : (B.energy*B.normBase^J)^2=B.energy^2*(B.normBase^2)^J := by
        rw [mul_pow,←pow_mul, Nat.mul_comm J 2, pow_mul]
      calc
        _≤(dyadic (level J))^(d-2)*(B.energy*B.normBase^J)^2 := h
        _=_ := by rw [he]; ring }
  refine ⟨H,?_,raw,fun _=>rfl,fun J i=>(hreference J i).2.2⟩

  exact fun J => ⟨(X J).state.order,
    Plateau.stages_ok hd hready hinit B A level hmono hstart hlate J⟩

end RitzPk.Completion.Geometry.PersistentFixed
