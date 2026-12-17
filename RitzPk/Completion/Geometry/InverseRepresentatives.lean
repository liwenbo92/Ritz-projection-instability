import RitzPk.Completion.Geometry.ScalarImplicit
import RitzPk.Completion.Geometry.HostNullTransport
import RitzPk.Completion.Geometry.PieceNormalCofactorAlgebra
import RitzPk.Completion.Core.Domains

/-!
# Genuine inverse extensions with unchanged trial spaces

A global inverse of a glued cellwise map may have different derivatives
across adjacent cells. Work with one specified forward representative
at a time. Compactness of the product of the closed cell with itself
upgrades local injectivity on the diagonal and separation elsewhere
to injectivity on a neighborhood. The inverse is set to zero outside
an open set. Only values on the physical closed cell enter the trial space.
-/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.InversePatch
open RitzMain.Analysis.Sobolev Filter Set MeasureTheory
open scoped Topology Classical

variable {d q : ℕ} {n : WithTop ℕ∞} {Ω : TopologicalSpace.Opens (E d)}

theorem injective_near_at {K : Set (E d)} (hc : IsCompact K) {f : E d → E d}
    (hf : ∀ x ∈ K, ContinuousAt f x) (hi : InjOn f K)
    (hl : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ U : Set (E d), IsOpen U ∧ K ⊆ U ∧ InjOn f U := by
  let W := {p : E d × E d | f p.1 = f p.2 → p.1 = p.2}
  have hk : K ×ˢ K ⊆ interior W := by
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    apply mem_interior_iff_mem_nhds.mpr
    by_cases he : f x = f y
    · have hxy : x = y := hi hx hy he
      subst y
      obtain ⟨U,hU,h⟩ := hl x hx
      refine mem_of_superset (prod_mem_nhds hU hU) ?_
      rintro ⟨u,v⟩ ⟨hu,hv⟩
      exact fun huv => h hu hv huv
    · have hu : ContinuousAt (fun p : E d × E d => f p.1 - f p.2) (x,y) :=
        ((hf x hx).comp continuousAt_fst).sub ((hf y hy).comp continuousAt_snd)
      have hn : ∀ᶠ p : E d × E d in 𝓝 (x,y), f p.1 - f p.2 ≠ 0 :=
        hu.eventually_ne (sub_ne_zero.mpr he)
      exact hn.mono fun p hp heq => (hp (sub_eq_zero.mpr heq)).elim
  obtain ⟨U,V,hU,hV,hu,hv,h⟩ := generalized_tube_lemma hc hc isOpen_interior hk
  refine ⟨U ∩ V,hU.inter hV,subset_inter hu hv,?_⟩
  intro x hx y hy
  exact interior_subset (h (show (x,y) ∈ U ×ˢ V from ⟨hx.1,hy.2⟩))

theorem injective_near {K : Set (E d)} (hc : IsCompact K) {f : E d → E d}
    (hf : Continuous f) (hi : InjOn f K)
    (hl : ∀ x ∈ K, ∃ U ∈ 𝓝 x, InjOn f U) :
    ∃ U : Set (E d), IsOpen U ∧ K ⊆ U ∧ InjOn f U :=
  injective_near_at hc (fun _ _ => hf.continuousAt) hi hl

structure Data (T : MappedCell d) (n : WithTop ℕ∞) where
  g : E d → E d
  V : Set (E d)
  op : IsOpen V
  contains : T.cell ⊆ V
  regular : ContDiffOn ℝ n g V
  eqOn : EqOn g T.inverse T.cell
  measurable : Measurable g
  right : ∀ y ∈ V, T.forward (g y) = y

/-- Record the second inverse identity on a neighborhood as well.
This permits using the chart on the exterior side of a boundary facet. -/
structure Reversible (T : MappedCell d) (n : WithTop ℕ∞) extends Data T n where
  localLeft : ∀ x ∈ T.refCell, ∀ᶠ z in 𝓝 x, g (T.forward z) = z

theorem exists_reversible_on (T : MappedCell d) (hn : 1 ≤ n) {O : Set (E d)}
    (ho' : IsOpen O) (hin : T.refCell ⊆ O) (hf : ContDiffOn ℝ n T.forward O)
    (hns : ∀ x ∈ T.refCell, ∃ A : E d ≃L[ℝ] E d,
      fderiv ℝ T.forward x = A.toContinuousLinearMap) :
    Nonempty (Reversible T n) := by
  let f := T.forward
  let S := interior {x | x ∈ O ∧ (fderiv ℝ f x).det ≠ 0}
  have hS : IsOpen S := isOpen_interior
  have hK : T.refCell ⊆ S := by
    intro x hx
    obtain ⟨A,hA⟩ := hns x hx
    have hd : (fderiv ℝ f x).det ≠ 0 := by
      change (fderiv ℝ T.forward x).det ≠ 0
      rw [hA]
      exact PieceNormal.det_ne_zero_of_continuousLinearEquiv A
    have hxo := ho'.mem_nhds (hin hx)
    have hcont : ContinuousAt (fun x => (fderiv ℝ f x).det) x :=
      ContinuousLinearMap.continuous_det.continuousAt.comp
        ((hf.continuousOn_fderiv_of_isOpen ho' hn).continuousAt hxo)
    exact mem_interior_iff_mem_nhds.mpr (inter_mem hxo (hcont.eventually_ne hd))
  have hn' : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have hlocal (x : E d) (hx : x ∈ S) :
      ∃ J : OpenPartialHomeomorph (E d) (E d), (J : E d → E d) = f ∧
        x ∈ J.source ∧ ContDiffAt ℝ n J.symm (f x) := by
    have hx' := interior_subset hx
    change x ∈ O ∧ (fderiv ℝ f x).det ≠ 0 at hx'
    let D := fderiv ℝ f x
    let A : E d ≃L[ℝ] E d :=
      (D.toLinearMap.equivOfDetNeZero (show D.det ≠ 0 from hx'.2)).toContinuousLinearEquiv
    have h : ContDiffAt ℝ n f x := hf.contDiffAt (ho'.mem_nhds hx'.1)
    have hD : HasFDerivAt f A.toContinuousLinearMap x :=
      (h.differentiableAt hn').hasFDerivAt
    let J := ContDiffAt.toOpenPartialHomeomorph f (f' := A) h hD hn'
    exact ⟨J,rfl,ContDiffAt.mem_toOpenPartialHomeomorph_source (f' := A) h hD hn',
      ContDiffAt.to_localInverse (f' := A) h hD hn'⟩
  have hi : InjOn f T.refCell := by
    intro x hx y hy he
    exact (T.leftInverse hx).symm.trans
      ((congrArg T.inverse he).trans (T.leftInverse hy))
  obtain ⟨W,hW,hKW,hI⟩ := injective_near_at (Host.chart_ref_compact T)
    (fun _ hx => (hf.contDiffAt (ho'.mem_nhds (hin hx))).continuousAt) hi (by
    intro x hx
    obtain ⟨J,hJ,hx',_⟩ := hlocal x (hK hx)
    exact ⟨J.source,J.open_source.mem_nhds hx',by change InjOn f J.source; rw [← hJ]; exact J.injOn⟩)
  let U := W ∩ S
  have ho : IsOpen U := hW.inter hS
  have hu : T.refCell ⊆ U := subset_inter hKW hK
  let V := f '' U
  let g (y : E d) := if h : y ∈ V then Classical.choose
    (show ∃ x, x ∈ U ∧ f x = y from h) else 0
  have hleft (x : E d) (hx : x ∈ U) : g (f x) = x := by
    have hm : f x ∈ V := ⟨x,hx,rfl⟩
    have he : ∃ z, z ∈ U ∧ f z = f x := hm
    unfold g
    rw [dif_pos hm]
    exact hI he.choose_spec.1.1 hx.1 he.choose_spec.2
  have hnear (x : E d) (hx : x ∈ U) :
      V ∈ 𝓝 (f x) ∧ ContDiffAt ℝ n g (f x) := by
    obtain ⟨J,hJ,hx',hc⟩ := hlocal x hx.2
    have he (z : E d) : J z = f z := congrFun hJ z
    have ht : f x ∈ J.target := he x ▸ J.map_source hx'
    have hb : J.symm (f x) = x := by rw [← he x,J.left_inv hx']
    have hp : ∀ᶠ y in 𝓝 (f x), J.symm y ∈ U :=
      hc.continuousAt.eventually (ho.mem_nhds (hb.symm ▸ hx))
    have heq : ∀ᶠ y in 𝓝 (f x), y ∈ V ∧ g y = J.symm y := by
      filter_upwards [hp,J.open_target.mem_nhds ht] with y hy hy'
      have hr : f (J.symm y) = y := (he _).symm.trans (J.right_inv hy')
      exact ⟨⟨_,hy,hr⟩,(congrArg g hr.symm).trans (hleft _ hy)⟩
    exact ⟨heq.mono fun _ h => h.1,hc.congr_of_eventuallyEq (heq.mono fun _ h => h.2)⟩
  have hV : IsOpen V := isOpen_iff_mem_nhds.mpr (by
    rintro y ⟨x,hx,rfl⟩
    exact (hnear x hx).1)
  have hreg : ContDiffOn ℝ n g V := by
    rintro y ⟨x,hx,rfl⟩
    exact (hnear x hx).2.contDiffWithinAt
  have hm : T.cell ⊆ V := fun y hy => ⟨_,hu (T.mapsInverse hy),T.rightInverse hy⟩
  let b := V.piecewise g (fun _ => 0)
  have he : EqOn b g V := fun y hy => by simp [b,hy]
  refine ⟨⟨⟨b,V,hV,hm,hreg.congr he,?_,hreg.continuousOn.measurable_piecewise
    (show ContinuousOn (fun _ : E d => (0 : E d)) Vᶜ from continuousOn_const)
    hV.measurableSet,?_⟩,?_⟩⟩
  · intro y hy
    exact (he (hm hy)).trans ((congrArg g (T.rightInverse hy).symm).trans
      (hleft _ (hu (T.mapsInverse hy))))
  · rintro y ⟨x,hx,rfl⟩
    have hv : f x ∈ V := ⟨x,hx,rfl⟩
    exact congrArg f ((he hv).trans (hleft x hx))

  · intro x hx
    filter_upwards [ho.mem_nhds (hu hx)] with z hz
    exact (he (show f z ∈ V from ⟨z,hz,rfl⟩)).trans (hleft z hz)

theorem exists_reversible (T : MappedCell d) (hn : 1 ≤ n) (hf : ContDiff ℝ n T.forward)
    (hns : ∀ x ∈ T.refCell, ∃ A : E d ≃L[ℝ] E d,
      fderiv ℝ T.forward x = A.toContinuousLinearMap) :
    Nonempty (Reversible T n) :=
  exists_reversible_on T hn isOpen_univ (subset_univ _) hf.contDiffOn hns

theorem exists_data (T : MappedCell d) (hn : 1 ≤ n) (hf : ContDiff ℝ n T.forward)
    (hns : ∀ x ∈ T.refCell, ∃ A : E d ≃L[ℝ] E d,
      fderiv ℝ T.forward x = A.toContinuousLinearMap) :
    Nonempty (Data T n) := by
  obtain ⟨D⟩ := exists_reversible T hn hf hns
  exact ⟨D.toData⟩

namespace Data

def cell {T : MappedCell d} (D : Data T n) : MappedCell d :=
  { T with
    inverse := D.g
    mapsInverse := fun _ hy => (D.eqOn hy).symm ▸ T.mapsInverse hy
    leftInverse := fun _ hx => (D.eqOn (T.mapsForward hx)).trans (T.leftInverse hx)
    rightInverse := fun _ hy => (congrArg T.forward (D.eqOn hy)).trans (T.rightInverse hy)
    inverseCont := T.inverseCont.congr D.eqOn
    inverseMeasurable := D.measurable }

end Data

def mesh (M : MappedMesh Ω) (D : ∀ i, Data (M.T i) n) : MappedMesh Ω :=
  { M with T := fun i => (D i).cell }

/-- Equality of complete cellwise polynomial spaces is pointwise on
the physical cells before it is passed to H₀¹. -/
theorem range_eq (M : MappedMesh Ω) (D : ∀ i, Data (M.T i) n) (k : Fin M.n → ℕ) :
    fullMappedP Ω k (mesh M D).T = fullMappedP Ω k M.T := by
  ext u
  rw [mem_fullMappedP_iff,mem_fullMappedP_iff]
  apply forall_congr'
  intro i
  apply exists_congr
  intro c
  have he : ((mesh M D).T i).physicalPolynomial c =ᵐ[volume.restrict (M.T i).cell]
      (M.T i).physicalPolynomial c := by
    filter_upwards [ae_restrict_mem (M.T i).compactCell.measurableSet] with y hy
    exact congrArg (evalPolynomial c) ((D i).eqOn hy)
  exact ⟨fun h => h.trans he,fun h => h.trans he.symm⟩

def boundary (R : BoundaryRegularRealization Ω q) (D : ∀ i, Data (R.mesh.T i) n) :
    BoundaryRegularRealization Ω q :=
  { R with
    toRegularRealization :=
      { toFixedRealization := { R.toRegularRealization.toFixedRealization with mesh := mesh R.mesh D }
        regularCell := fun i =>
          { neighborhood := (R.regularCell i).neighborhood
            neighborhood_open := (R.regularCell i).neighborhood_open
            contains := (R.regularCell i).contains
            regular := (R.regularCell i).regular
            nonsingular := (R.regularCell i).nonsingular } }
    boundaryRegular := fun i s h =>
      { map := (R.boundaryRegular i s h).map
        neighborhood := (R.boundaryRegular i s h).neighborhood
        neighborhood_open := (R.boundaryRegular i s h).neighborhood_open
        contains := (R.boundaryRegular i s h).contains
        regular := (R.boundaryRegular i s h).regular
        agrees := (R.boundaryRegular i s h).agrees } }

end RitzPk.Completion.Geometry.InversePatch
