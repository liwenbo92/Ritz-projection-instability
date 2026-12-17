import RitzPk.Completion.Public.PolynomialLiftedRun
import RitzPk.Completion.Geometry.HigherHolder

/-! Uniform inverse rates for the actual normalized nodal stages.

Normalize output by subtracting one point and dividing by the physical
cell diameter. The node values then lie in a fixed compact ball.
The closed lower metric inequality cuts out a compact subfamily on
which inversion of the forward derivative is smooth at every reference
point. Differentiate observables along the chosen inverse germ. Each
step produces one reciprocal diameter and a new smooth observable on
that same compact set. No global inverse outside the patch is used. -/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Public.PolynomialHistory.NodalImage
open RitzMain.Analysis.Sobolev RitzMain.Geometry
open RitzPk.Completion.Geometry Set Metric Filter
open scoped Topology Classical BigOperators NNReal

namespace Rate
variable {d q : ℕ} {R F : Type} [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def dx (G : R × E d → F) (p : R × E d) : E d →L[ℝ] F :=
  (fderiv ℝ G p).comp (ContinuousLinearMap.inr ℝ R (E d))

theorem slice {G : R × E d → F} {a : R} {x : E d}
    (hG : DifferentiableAt ℝ G (a,x)) :
    HasFDerivAt (fun z => G (a,z)) (dx G (a,x)) x := by
  have h : HasFDerivAt (fun z => (a,z)) (ContinuousLinearMap.inr ℝ R (E d)) x :=
    (hasFDerivAt_const a x).prodMk (hasFDerivAt_id x)
  exact hG.hasFDerivAt.comp x h

theorem smooth_dx {n : ℕ} {G : R × E d → F} {p : R × E d}
    (hG : ContDiffAt ℝ (↑(n+1 : ℕ)) G p) :
    ContDiffAt ℝ n (dx G) p := by
  have hc : ContDiff ℝ n (fun v : ((R × E d) →L[ℝ] F) × (E d →L[ℝ] (R × E d)) =>
      v.1.comp v.2) := contDiff_fst.clm_comp contDiff_snd
  have hr : ContDiffAt ℝ n (fun _ : R × E d => ContinuousLinearMap.inr ℝ R (E d)) p :=
    contDiffAt_const
  exact hc.contDiffAt.comp p ((HigherHolder.derivative hG).prodMk hr)

/-- The scalar r is free so the induction can accumulate physical scale
without a separate commutation lemma for higher derivatives. -/
theorem pullback (K : Set (R × E d)) (hK : IsCompact K)
    (A : R × E d → E d →L[ℝ] E d)
    (hA : ∀ p ∈ K, ∀ n : ℕ, ContDiffAt ℝ n A p)
    (n : ℕ) (G : R × E d → F) (hG : ∀ p ∈ K, ContDiffAt ℝ n G p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (a : R) (u : E d → E d) (y : E d) (s r : ℝ),
      (a,u y) ∈ K → 0 < s →
      (∀ᶠ t in 𝓝 y, HasFDerivAt u (s • A (a,u t)) t) →
      ‖iteratedFDeriv ℝ n (fun t => r • G (a,u t)) y‖ ≤ C * |r| * s^n := by
  induction n generalizing F with
  | zero =>
    have hc : ContinuousOn G K := fun p hp => (hG p hp).continuousAt.continuousWithinAt
    obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hc
    refine ⟨max 1 C, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
    intro a u y s r hp _ _
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      LinearIsometryEquiv.norm_map, norm_smul, Real.norm_eq_abs, pow_zero, mul_one]
    rw [mul_comm (max 1 C)]
    exact mul_le_mul_of_nonneg_left ((hC _ hp).trans (le_max_right _ _)) (abs_nonneg r)
  | succ n ih =>
    let H := fun p => (dx G p).comp (A p)
    have hH (p) (hp : p ∈ K) : ContDiffAt ℝ n H p := by
      have hc : ContDiff ℝ n (fun v : (E d →L[ℝ] F) × (E d →L[ℝ] E d) => v.1.comp v.2) :=
        contDiff_fst.clm_comp contDiff_snd
      exact hc.contDiffAt.comp p ((smooth_dx (hG p hp)).prodMk (hA p hp n))
    obtain ⟨C,hC,hi⟩ := ih H hH
    refine ⟨C,hC,?_⟩
    intro a u y s r hp hs hu
    have ht : Tendsto (fun t => (a,u t)) (𝓝 y) (𝓝 (a,u y)) :=
      tendsto_const_nhds.prodMk_nhds hu.self_of_nhds.continuousAt
    have he : fderiv ℝ (fun t => r • G (a,u t)) =ᶠ[𝓝 y] (fun t => (r*s) • H (a,u t)) := by
      filter_upwards [hu, ht.eventually (HigherHolder.diff (hG _ hp))] with t hut hgt
      have hh : HasFDerivAt (fun z => r • G (a,u z))
          (r • (dx G (a,u t)).comp (s • A (a,u t))) t :=
        ((slice hgt).comp t hut).const_smul r
      rw [hh.fderiv]
      apply ContinuousLinearMap.ext
      intro v
      simp only [H, smul_apply, ContinuousLinearMap.comp_apply, map_smul,
        smul_smul]
    have hb := hi a u y s (r*s) hp hs hu
    simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.norm_map]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he n).self_of_nhds]
    apply hb.trans
    rw [abs_mul, abs_of_pos hs, pow_succ]
    exact le_of_eq (by ring)

abbrev Nodes (d q : ℕ) := BaryIndex d q → E d

def cube (d q : ℕ) : Set (Nodes d q) := closedBall 0 1

def ref (d : ℕ) := affineBasisHull (FixedGrid.canonicalBasis d)

theorem in_cube (a : Nodes d q) (ha : ∀ j, ‖a j‖ ≤ 1) : a ∈ cube d q := by
  rw [cube, mem_closedBall, dist_zero_right]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr ha

/-- Joint evaluation, with actual Lagrange coefficients. -/
def model (p : Nodes d q × E d) : E d :=
  ∑ a, (latticeCardinal (FixedGrid.canonicalBasis d) a).val p.2 • p.1 a

theorem smooth : ContDiff ℝ ⊤ (model (d := d) (q := q)) := by
  unfold model
  exact ContDiff.sum fun a _ =>
    ((PolynomialNodal.top_polynomial (latticeCardinal (FixedGrid.canonicalBasis d) a).property).comp
      contDiff_snd).smul ((contDiff_apply ℝ (E d) a).comp contDiff_fst)

def values (q : ℕ) (f : E d → E d) : Nodes d q :=
  fun a => f (latticeNode (FixedGrid.canonicalBasis d) a)

theorem reproduce (hq : 0 < q) (f : E d → E d)
    (hf : ∀ l, (fun x => f x l) ∈ totalDegreeSpace d q) (x : E d) :
    model (values q f,x) = f x := by
  ext l
  let b := FixedGrid.canonicalBasis d
  let P : totalDegreeSpace d q := ⟨fun x => f x l, hf l⟩
  let L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) l
  have he : (∑ a : BaryIndex d q, f (latticeNode b a) l * (latticeCardinal b a).val x) =
      f x l := by
    have h := congrArg (fun p : totalDegreeSpace d q => p.val x) (lattice_reproduce b hq P)
    simpa only [latticeLift, latticeEval, LinearMap.coe_mk, AddHom.coe_mk, P,
      Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul] using h
  change L (model (values q f,x)) = _
  rw [model, map_sum]
  simp only [map_smul, smul_eq_mul, values, L, PiLp.proj_apply]
  exact (Finset.sum_congr rfl (fun _ _ => mul_comm _ _)).trans he

end Rate

/-- The forward interpolation bound is uniform in the vector polynomial.
No assertion of simultaneous uniformity over all degrees q is needed. -/
theorem canonical_node_rates {d q : ℕ} (hq : 0 < q) :
    ∃ F : ℕ → ℝ, (∀ j, 0 < F j) ∧ ∀ f : E d → E d,
      (∀ l, (fun x => f x l) ∈ totalDegreeSpace d q) →
      (∀ a : BaryIndex d q, ‖f (latticeNode (FixedGrid.canonicalBasis d) a)‖ ≤ 1) →
      ∀ j : ℕ, ∀ x ∈ affineBasisHull (FixedGrid.canonicalBasis d),
        ‖iteratedFDeriv ℝ j f x‖ ≤ F j := by
  let K := Rate.cube d q ×ˢ Rate.ref d
  have hc : IsCompact K :=
    (isCompact_closedBall (0 : Rate.Nodes d q) 1).prod
      (affineBasisHull_isCompact (FixedGrid.canonicalBasis d))
  let A := fun _ : Rate.Nodes d q × E d => ContinuousLinearMap.id ℝ (E d)
  have hA : ∀ p ∈ K, ∀ n : ℕ, ContDiffAt ℝ n A p := fun _ _ _ => contDiffAt_const
  have h := fun j : ℕ => Rate.pullback K hc A hA j Rate.model
    (fun _ _ => (Rate.smooth.of_le le_top).contDiffAt)
  choose F hF hf using h
  refine ⟨F,hF,?_⟩
  intro f hp hn j x hx
  have h₁ : Rate.values q f ∈ Rate.cube d q := Rate.in_cube _ hn
  have hu : ∀ᶠ t in 𝓝 x, HasFDerivAt (@id (E d)) ((1:ℝ) • A (Rate.values q f,t)) t :=
    Eventually.of_forall fun t => by
      rw [one_smul]
      exact hasFDerivAt_id t
  have hh := hf j (Rate.values q f) id x 1 1 ⟨h₁,hx⟩ zero_lt_one hu
  simpa only [id_eq, one_smul, Rate.reproduce hq f hp, abs_one, one_pow, mul_one] using hh

namespace Rate
variable {d q : ℕ} {L : ℝ}

/-- Closed constraints on the entire normalized simplex keep the
derivative invertible even at a vertex of a limiting polynomial. -/
def family (d q : ℕ) (L : ℝ) : Set (Nodes d q) :=
  cube d q ∩ {a | ∀ x ∈ ref d, ∀ y ∈ ref d,
    dist x y ≤ L * dist (model (a,x)) (model (a,y))}

theorem family_compact (d q : ℕ) (L : ℝ) : IsCompact (family d q L) := by
  have h (x : E d) : Continuous (fun a : Nodes d q => model (a,x)) :=
    smooth.continuous.comp (continuous_id.prodMk continuous_const)
  unfold family
  refine (isCompact_closedBall (0 : Nodes d q) 1).inter_right ?_
  have he : {a : Nodes d q | ∀ x ∈ ref d, ∀ y ∈ ref d,
      dist x y ≤ L * dist (model (a,x)) (model (a,y))} =
      ⋂ x ∈ ref d, ⋂ y ∈ ref d, {a : Nodes d q |
        dist x y ≤ L * dist (model (a,x)) (model (a,y))} := by
    ext a
    simp only [mem_setOf_eq,mem_iInter]
  rw [he]
  exact isClosed_iInter fun x => isClosed_iInter fun _ =>
    isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_const.mul ((h x).dist (h y)))

def invD (p : Nodes d q × E d) : E d →L[ℝ] E d := Ring.inverse (dx model p)

theorem invD_smooth (p : Nodes d q × E d) (hp : p ∈ family d q L ×ˢ ref d) (n : ℕ) :
    ContDiffAt ℝ n invD p := by
  have hf : ContDiff ℝ 1 (fun z => model (p.1,z)) :=
    (smooth.of_le le_top).comp (contDiff_const.prodMk contDiff_id)
  obtain ⟨A,hA⟩ := CellwiseLift.nonsingular_on_closed_cell
    (affineBasisHull_subset_closure_interior (FixedGrid.canonicalBasis d))
    isOpen_univ (subset_univ _) hf.contDiffOn hp.1.2 hp.2
  have hm : DifferentiableAt ℝ model (p.1,p.2) :=
    (smooth.of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)).differentiable one_ne_zero _
  have he : dx model p = A.toContinuousLinearMap := (slice hm).fderiv.symm.trans hA
  let U : (E d →L[ℝ] E d)ˣ :=
    ⟨A.toContinuousLinearMap,A.symm.toContinuousLinearMap,
      by apply ContinuousLinearMap.ext; intro x; exact A.apply_symm_apply x,
      by apply ContinuousLinearMap.ext; intro x; exact A.symm_apply_apply x⟩
  have hr : ContDiffAt ℝ n Ring.inverse (dx model p) := by
    rw [he]
    exact contDiffAt_ringInverse ℝ U
  exact hr.comp p (smooth_dx (smooth.of_le le_top).contDiffAt)

/-- A scaled right inverse suffices. This uses equal finite dimensions
only at the linear-algebra step and applies off the compact set as well. -/
theorem right_linear {A B : E d →L[ℝ] E d} {s : ℝ} (hs : 0 < s)
    (he : A.comp B = s • ContinuousLinearMap.id ℝ (E d)) :
    B = s • Ring.inverse A := by
  let C := s⁻¹ • B
  have hr (x : E d) : A (C x) = x := by
    have h : A (B x) = s • x := congrArg (fun D : E d →L[ℝ] E d => D x) he
    rw [show C x = s⁻¹ • B x from rfl,map_smul,h,inv_smul_smul₀ hs.ne']
  have hsur : Function.Surjective A.toLinearMap := fun x => ⟨C x,hr x⟩
  have hinj : Function.Injective A.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rfl)).mpr hsur
  have h₁ : A.comp C = ContinuousLinearMap.id ℝ (E d) := by
    apply ContinuousLinearMap.ext
    exact hr
  have h₂ : C.comp A = ContinuousLinearMap.id ℝ (E d) := by
    apply ContinuousLinearMap.ext
    intro x
    exact hinj (hr (A x))
  let U : (E d →L[ℝ] E d)ˣ := ⟨A,C,h₁,h₂⟩
  have hi : Ring.inverse A = C := Ring.inverse_unit U
  rw [hi, show C = s⁻¹ • B from rfl, smul_inv_smul₀ hs.ne']

theorem inverse_germ (a : Nodes d q) (g : E d → E d) {y o : E d} {s : ℝ} (hs : 0 < s)
    (hg : ContDiffAt ℝ 1 g y) (he : ∀ᶠ t in 𝓝 y, model (a,g t) = s • (t-o)) :
    ∀ᶠ t in 𝓝 y, HasFDerivAt g (s • invD (a,g t)) t := by
  have hn : ∀ᶠ t in 𝓝 y, t ∈ interior {w | model (a,g w) = s • (w-o)} :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr he)
  have hd : ∀ᶠ t in 𝓝 y, DifferentiableAt ℝ g t :=
    (hg.eventually (fun h => ENat.one_ne_top (WithTop.coe_injective h))).mono
      (fun _ h => h.differentiableAt one_ne_zero)
  filter_upwards [hn,hd] with t ht hgt
  have hf : DifferentiableAt ℝ model (a,g t) :=
    (smooth.of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)).differentiable one_ne_zero _
  have he' : (fun u => model (a,g u)) =ᶠ[𝓝 t] (fun u => s • (u-o)) :=
    mem_interior_iff_mem_nhds.mp ht
  have hs' : HasFDerivAt (fun u => model (a,g u)) (s • ContinuousLinearMap.id ℝ (E d)) t :=
    (((hasFDerivAt_id t).sub_const o).const_smul s).congr_of_eventuallyEq he'
  have h := right_linear hs (((slice hf).comp t hgt.hasFDerivAt).unique hs')
  rw [invD, ← h]
  exact hgt.hasFDerivAt

/-- Centering at a point of the physical cell bounds all nodal values
by one. The metric inequality is used on every pair of reference points. -/
theorem cell_data (T : MappedCell d) (hq : 0 < q) (hL : 0 < L)
    (hlow : ∀ x ∈ T.refCell, ∀ y ∈ T.refCell,
      diam T.cell / L * dist x y ≤ dist (T.forward x) (T.forward y))
    (hh : 0 < diam T.cell) (href : T.refCell = ref d)
    (hp : ∀ l, (fun z => T.forward z l) ∈ totalDegreeSpace d q)
    (o : E d) (ho : o ∈ T.cell) :
    ∃ a ∈ family d q L, ∀ z, model (a,z) =
      (diam T.cell)⁻¹ • (T.forward z-o) := by
  let h := diam T.cell
  let f := fun z => h⁻¹ • (T.forward z-o)
  have hf (l : Fin d) : (fun z => f z l) ∈ totalDegreeSpace d q := by
    have hcoord : (fun z => f z l) =
        h⁻¹ • ((fun z => T.forward z l) - fun _ => o l) := by
      funext z
      simp only [f, PiLp.smul_apply, PiLp.sub_apply, Pi.smul_apply, Pi.sub_apply]
    rw [hcoord]
    exact (totalDegreeSpace d q).smul_mem _
      ((totalDegreeSpace d q).sub_mem (hp l) (const_mem d q (o l)))
  have he := reproduce hq f hf
  refine ⟨values q f, ⟨in_cube _ ?_, ?_⟩, he⟩
  · intro a
    have ht : latticeNode (FixedGrid.canonicalBasis d) a ∈ T.refCell := by
      rw [href]
      exact latticeNode_mem _ hq a
    unfold values f
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), ← div_eq_inv_mul,
      div_le_iff₀ hh, one_mul, ← dist_eq_norm]
    exact dist_le_diam_of_mem T.compactCell.isBounded (T.mapsForward ht) ho
  · intro x hx y hy
    rw [← href] at hx hy
    have hn := hlow x hx y hy
    rw [he, he, dist_eq_norm (f x) (f y), show f x - f y =
        h⁻¹ • ((T.forward x-o) - (T.forward y-o)) from
          (smul_sub _ _ _).symm,
      norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh), ← dist_eq_norm, dist_sub_right]
    have hl := hL
    calc
      dist x y = L * (h⁻¹ * (h / L * dist x y)) := by
        have hpos : 0 < h := hh
        field_simp [hpos.ne',hl.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hn (inv_pos.mpr hh).le) hl.le

theorem chart_data {Ω : TopologicalSpace.Opens (E d)} (M : MappedMesh Ω)
    (hq : 0 < q) (hm : M.MetricBounds L) (i : Fin M.n)
    (hh : 0 < diam (M.T i).cell) (href : (M.T i).refCell = ref d)
    (hp : ∀ l, (fun z => (M.T i).forward z l) ∈ totalDegreeSpace d q)
    (o : E d) (ho : o ∈ (M.T i).cell) :
    ∃ a ∈ family d q L, ∀ z, model (a,z) =
      (diam (M.T i).cell)⁻¹ • ((M.T i).forward z-o) :=
  cell_data (M.T i) hq hm.1 (fun x hx y hy => (hm.2 i x hx y hy).1) hh href hp o ho

/-- Uniform estimates for germs of all orders. Differentiability on a
neighborhood is enough because the normalized inverse derivative is
itself a smooth observable along that same germ. -/
theorem inverse_constants (d q : ℕ) (L : ℝ) :
    ∃ I : ℕ → ℝ, (∀ j, 0 < I j) ∧ ∀ (a : Nodes d q) (g : E d → E d)
      (y o : E d) (s : ℝ), a ∈ family d q L → g y ∈ ref d → 0 < s →
      ContDiffAt ℝ 1 g y → (∀ᶠ t in 𝓝 y, model (a,g t) = s • (t-o)) →
      ∀ j : ℕ, ‖iteratedFDeriv ℝ j g y‖ ≤ I j * s^j := by
  let K := family d q L ×ˢ ref d
  have hk : IsCompact K :=
    (family_compact d q L).prod (affineBasisHull_isCompact (FixedGrid.canonicalBasis d))
  have h := fun j : ℕ => pullback K hk invD invD_smooth j Prod.snd
    (fun _ _ => contDiff_snd.contDiffAt)
  choose I hI hi using h
  refine ⟨I,hI,?_⟩
  intro a g y o s ha hy hs hg he j
  simpa only [one_smul, abs_one, mul_one] using
    hi j a g y s 1 ⟨ha,hy⟩ hs (inverse_germ a g hs hg he)

end Rate

/-- Estimate one physical inverse representative before any cells are
glued. The constant is uniform in the choice of cell and representative. -/
theorem cell_inverse_rates {d q : ℕ} (hq : 0 < q) {L : ℝ} (hL : 0 < L) :
    ∃ I : ℕ → ℝ, (∀ j, 0 < I j) ∧ ∀ (T : MappedCell d),
      T.refCell = Rate.ref d → 0 < diam T.cell →
      (∀ l, (fun z => T.forward z l) ∈ totalDegreeSpace d q) →
      (∀ x ∈ T.refCell, ∀ y ∈ T.refCell,
        diam T.cell / L * dist x y ≤ dist (T.forward x) (T.forward y)) →
      ∀ (D : InversePatch.Reversible T ↑(q+1 : ℕ)) (x : E d), x ∈ T.cell →
        ∀ j : ℕ, ‖iteratedFDeriv ℝ j D.g x‖ ≤ I j * diam T.cell ^ (-(j : ℝ)) := by
  obtain ⟨I,hI,hi⟩ := Rate.inverse_constants d q L
  refine ⟨I,hI,?_⟩
  intro T href hh hp hl D x hx j
  obtain ⟨a,ha,he⟩ := Rate.cell_data T hq hL hl hh href hp x hx
  have hV := D.op.mem_nhds (D.contains hx)
  have hc : ContDiffAt ℝ 1 D.g x := HigherHolder.low (D.regular.contDiffAt hV)
  have hg : D.g x ∈ Rate.ref d := by
    rw [← href,D.eqOn hx]
    exact T.mapsInverse hx
  have hr : ∀ᶠ t in 𝓝 x, Rate.model (a,D.g t) = (diam T.cell)⁻¹ • (t-x) := by
    filter_upwards [hV] with t ht
    rw [he,D.right t ht]
  rw [Real.rpow_neg hh.le, Real.rpow_natCast, ← inv_pow]
  exact hi a D.g x x _ ha hg (inv_pos.mpr hh) hc hr j

/-- One sequence of positive constants for every stage with the same
normalized lower metric bound. The inverse is the actual representative
chosen by Stage.patch. Its ambient right-inverse identity is essential
at physical boundary points. -/
theorem stage_inverse_rates_with (J : ℝ≥0) {d q : ℕ} (hd : 0 < d) (hq : 0 < q) {L : ℝ} (hL : 0 < L) :
    ∃ I : ℕ → ℝ, (∀ j, 0 < I j) ∧
      ∀ {Ω : TopologicalSpace.Opens (E d)} {U : FixedRealization Ω} (Y : Stage U q J),
        Y.mesh.MetricBounds L → ∀ j : ℕ, 1 ≤ j → j ≤ q+1 →
        ∀ i x, x ∈ (Y.mesh.T i).cell →
          ‖iteratedFDeriv ℝ j (Y.mesh.T i).inverse x‖ ≤
            I j * diam (Y.mesh.T i).cell ^ (-(j : ℝ)) := by
  obtain ⟨I,hI,hi⟩ := cell_inverse_rates (d := d) hq hL
  refine ⟨I,hI,?_⟩
  intro Ω U Y hm j _ _ i x hx
  exact hi ((normal Y.raw).T i) (Y.mesh.refSimplex i) (FixedChart.cell_diameter_pos hd Y.mesh i)
    (Y.degree i) (fun z hz w hw => (hm.2 i z hz w hw).1) (Y.patch i) x hx j

theorem stage_inverse_rates {d q : ℕ} (hd : 0 < d) (hq : 0 < q) {L : ℝ} (hL : 0 < L) :
    ∃ I : ℕ → ℝ, (∀ j, 0 < I j) ∧
      ∀ {Ω : TopologicalSpace.Opens (E d)} {U : FixedRealization Ω} (Y : Stage U q),
        Y.mesh.MetricBounds L → ∀ j : ℕ, 1 ≤ j → j ≤ q+1 →
        ∀ i x, x ∈ (Y.mesh.T i).cell →
          ‖iteratedFDeriv ℝ j (Y.mesh.T i).inverse x‖ ≤
            I j * diam (Y.mesh.T i).cell ^ (-(j : ℝ)) :=
  stage_inverse_rates_with 2 hd hq hL

end RitzPk.Completion.Public.PolynomialHistory.NodalImage
