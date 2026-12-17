import RitzPk.Completion.Geometry.PersistentFixedRecursion
import RitzPk.Completion.Core.PersistentFixedData

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.PersistentFixed
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzMain.Analysis.ScaleSelection Set Metric
open PersistentReference
open scoped Classical Topology ENNReal Distributions

variable {d k : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- All objects are constructed from the original realization and seed.
The outer structural constants and reference shape precede every chosen
increasing level sequence. The preliminary reservoir is retained exactly.
The raw sequence is the literal sequence in the returned history. -/
theorem exists_persistent_raw_histories_at (hd : 2≤d) (R : FixedRealization D)
    (I : Grid.InitialReservoir R)
    (Seed : EnclosedSeed d k) (hk : 1≤k) :
    ∃ C : RitzPk.Completion.PersistentFixed.Constants D,
      C.support = I.support ∧ ∃ κref : ℝ,0<κref ∧
      ∀ level : ℕ→ℕ,StrictMono level → 1≤level 0 →
        ∃ H : RitzPk.Completion.PersistentFixed.History R k C level,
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
  refine ⟨C,rfl,κref,hκref,?_⟩
  intro level hmono hstart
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
  exact ⟨H,raw,fun _=>rfl,fun J i=>(hreference J i).2.2⟩

/-- Original fixed-realization API with the default preliminary reservoir. -/
theorem exists_persistent_raw_histories (hd : 2≤d) (R : FixedRealization D)
    (Seed : EnclosedSeed d k) (hk : 1≤k) :
    ∃ C : RitzPk.Completion.PersistentFixed.Constants D,
      ∃ κref : ℝ,0<κref ∧
      ∀ level : ℕ→ℕ,StrictMono level → 1≤level 0 →
        ∃ H : RitzPk.Completion.PersistentFixed.History R k C level,
          ∃ raw : ℕ→RawSubdivision R,
            (∀J,(raw J).mesh=H.mesh J) ∧
            (∀J a,0<physicalInradius ((raw J).mesh.T a).refCell ∧
              diam ((raw J).mesh.T a).refCell /
                physicalInradius ((raw J).mesh.T a).refCell≤κref) := by
  obtain ⟨C,_,hC⟩ := exists_persistent_raw_histories_at hd R
    (Grid.initialReservoir (by omega : 0<d) R) Seed hk
  exact ⟨C,hC⟩

end RitzPk.Completion.Geometry.PersistentFixed
