import RitzPk.Completion.Public.RegularSecondOscillation
import RitzPk.Completion.Public.RegularFilteredJets
import RitzPk.Completion.Public.PolynomialTaylorExistence

/-! The derivative of a barycentric coordinate is used at most once.
Only the two highest orders of its companion are needed. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FilteredLift
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open RitzPk.Completion.Geometry BoundaryProjection CompatibleNodal
open PolynomialHistory.NodalImage
open scoped Classical BigOperators NNReal Topology

variable {d n q : ℕ} {Ω : TopologicalSpace.Opens (E d)}
  {V W : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {f g : E d → V} {x : E d}

theorem jet_add (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun z => f z + g z) x‖ ≤
      ‖iteratedFDeriv ℝ n f x‖ + ‖iteratedFDeriv ℝ n g x‖ := by
  induction n generalizing V with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.norm_map]
    exact norm_add_le _ _
  | succ n ih =>
    have he : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 x]
        fun z => fderiv ℝ f z + fderiv ℝ g z := by
      filter_upwards [HigherHolder.diff hf,HigherHolder.diff hg] with z hz hz'
      exact (hz.hasFDerivAt.add hz'.hasFDerivAt).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.norm_map]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he n).self_of_nhds]
    exact ih (HigherHolder.derivative hf) (HigherHolder.derivative hg)

theorem jet_sub (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun z => f z - g z) x‖ = JetEstimate.gap n f g x := by
  induction n generalizing V with
  | zero =>
    rw [JetEstimate.gap_zero]
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.norm_map]
  | succ n ih =>
    have he : fderiv ℝ (fun z => f z - g z) =ᶠ[𝓝 x]
        fun z => fderiv ℝ f z - fderiv ℝ g z := by
      filter_upwards [HigherHolder.diff hf,HigherHolder.diff hg] with z hz hz'
      exact (hz.hasFDerivAt.sub hz'.hasFDerivAt).fderiv
    rw [JetEstimate.gap_succ,iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,
      LinearIsometryEquiv.norm_map,(Filter.EventuallyEq.iteratedFDeriv ℝ he n).self_of_nhds]
    exact ih (HigherHolder.derivative hf) (HigherHolder.derivative hg)

/-- Carry a fixed bound through each currying step, including a
rank-deficient affine pullback. -/
theorem jet_linear (A : E d →ᵃ[ℝ] E d) (T : V →L[ℝ] W)
    {B K : ℝ} (hb : 0 ≤ B) (hk : 0 ≤ K) (hT : ∀ v, ‖T v‖ ≤ B * ‖v‖)
    (hA : ‖A.linear.toContinuousLinearMap‖ ≤ K)
    (hf : ContDiffAt ℝ n f (A x)) :
    ‖iteratedFDeriv ℝ n (fun z => T (f (A z))) x‖ ≤
      B * K^n * ‖iteratedFDeriv ℝ n f (A x)‖ := by
  induction n generalizing V W B with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.norm_map,
      pow_zero,mul_one]
    exact hT _
  | succ n ih =>
    let D := A.linear.toContinuousLinearMap
    let L : (E d →L[ℝ] V) →ₗ[ℝ] (E d →L[ℝ] W) := {
      toFun := fun M => T.comp (M.comp D)
      map_add' := by
        intro M N
        apply ContinuousLinearMap.ext
        intro v
        exact map_add T (M (D v)) (N (D v))
      map_smul' := by
        intro a M
        apply ContinuousLinearMap.ext
        intro v
        exact map_smul T a (M (D v)) }
    have hL (M : E d →L[ℝ] V) : ‖L.toContinuousLinearMap M‖ ≤ B*K*‖M‖ := by
      apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      intro v
      apply (hT (M (D v))).trans
      have hD := (D.le_opNorm v).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
      exact (mul_le_mul_of_nonneg_left ((M.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hD (norm_nonneg _))) hb).trans_eq (by ring)
    have he : fderiv ℝ (fun z => T (f (A z))) =ᶠ[𝓝 x]
        fun z => L.toContinuousLinearMap (fderiv ℝ f (A z)) := by
      have ha := (RegularPhysical.Osc.affine_deriv A x).continuousAt
      filter_upwards [ha.eventually (HigherHolder.diff hf)] with z hz
      exact (T.hasFDerivAt.comp z
        (hz.hasFDerivAt.comp z (RegularPhysical.Osc.affine_deriv A z))).fderiv
    simp only [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.norm_map]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he n).self_of_nhds]
    have h := ih L.toContinuousLinearMap (mul_nonneg hb hk) hL (HigherHolder.derivative hf)
    exact h.trans_eq (by rw [pow_succ]; ring)

theorem jet_weight (c : E d →ᵃ[ℝ] ℝ) (hf : ContDiffAt ℝ n f x) :
    ‖iteratedFDeriv ℝ n (fun y => c y • f y) x‖ ≤
      ‖c x‖ * ‖iteratedFDeriv ℝ n f x‖ +
      (n:ℝ) * ‖c.linear.toContinuousLinearMap‖ * ‖iteratedFDeriv ℝ (n-1) f x‖ := by
  induction n generalizing V with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,LinearIsometryEquiv.norm_map,
      norm_smul,Nat.cast_zero,zero_mul,add_zero,le_refl]
  | succ n ih =>
    let D := c.linear.toContinuousLinearMap
    let L : V →ₗ[ℝ] (E d →L[ℝ] V) := {
      toFun := fun v => D.smulRight v
      map_add' := by
        intro v w
        apply ContinuousLinearMap.ext
        intro z
        exact smul_add (D z) v w
      map_smul' := by
        intro a v
        apply ContinuousLinearMap.ext
        intro z
        exact smul_comm (D z) a v }
    let T := L.toContinuousLinearMap
    have hT (v : V) : ‖T v‖ ≤ ‖D‖ * ‖v‖ := by
      change ‖D.smulRight v‖ ≤ _
      rw [ContinuousLinearMap.norm_smulRight_apply] <;> exact le_rfl
    have he : fderiv ℝ (fun y => c y • f y) =ᶠ[𝓝 x]
        fun y => c y • fderiv ℝ f y + T (f y) := by
      filter_upwards [HigherHolder.diff hf] with y hy
      erw [((RegularPhysical.Osc.affine_deriv c y).smul hy.hasFDerivAt).fderiv] <;>
        first | rfl | exact add_comm (D.smulRight (f y)) (c y • fderiv ℝ f y)
    have hI : ‖(AffineMap.id ℝ (E d)).linear.toContinuousLinearMap‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro v
      rw [one_mul] <;> exact le_rfl
    have hf' : ContDiffAt ℝ n f x := hf.of_le (by exact_mod_cast Nat.le_succ n)
    have hpost : ‖iteratedFDeriv ℝ n (fun y => T (f y)) x‖ ≤
        ‖D‖ * ‖iteratedFDeriv ℝ n f x‖ := by
      simpa only [AffineMap.id_apply,one_pow,mul_one] using
        (jet_linear (x := x) (f := f) (AffineMap.id ℝ (E d)) T (norm_nonneg D)
          zero_le_one hT hI hf')
    have hc : ContDiffAt ℝ n (fun y => c y) x :=
      ((PolynomialHistory.FaceJet.affine_smooth c).of_le le_top).contDiffAt
    have hd := HigherHolder.derivative hf
    have hpost' : ContDiffAt ℝ n (fun y => T (f y)) x :=
      T.contDiff.contDiffAt.comp x hf'
    have hsum := jet_add (hc.smul hd) hpost'
    have hprev : (n:ℝ) * ‖D‖ * ‖iteratedFDeriv ℝ (n-1) (fderiv ℝ f) x‖ =
        (n:ℝ) * ‖D‖ * ‖iteratedFDeriv ℝ n f x‖ := by
      cases n with
      | zero => simp
      | succ j =>
        simp only [Nat.succ_sub_one,iteratedFDeriv_succ_eq_comp_right,
          Function.comp_apply,LinearIsometryEquiv.norm_map] <;> rfl
    rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.norm_map,
      (Filter.EventuallyEq.iteratedFDeriv ℝ he n).self_of_nhds]
    apply (hsum.trans (add_le_add (ih hd) hpost)).trans_eq
    change ‖c x‖ * ‖iteratedFDeriv ℝ n (fderiv ℝ f) x‖ +
      (n:ℝ) * ‖D‖ * ‖iteratedFDeriv ℝ (n-1) (fderiv ℝ f) x‖ + _ = _
    rw [hprev]
    simp only [D,Nat.succ_sub_one,Nat.cast_succ,
      iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.norm_map]
    ring!

/-- The two powers cancel before taking any maximum over a mesh. -/
theorem weight_bound (c : E d →ᵃ[ℝ] ℝ) (hf : ContDiffAt ℝ (↑(q+1:ℕ)) f x)
    {B A K H : ℝ} (hA : 0 ≤ A) (hc : ‖c x‖ ≤ 1)
    (hk : ‖c.linear.toContinuousLinearMap‖ * H ≤ K)
    (ht : ‖iteratedFDeriv ℝ (q+1) f x‖ ≤ B)
    (hl : ‖iteratedFDeriv ℝ q f x‖ ≤ A * H) :
    ‖iteratedFDeriv ℝ (q+1) (fun y => c y • f y) x‖ ≤ B + ((q+1:ℕ):ℝ)*K*A := by
  apply (jet_weight c hf).trans
  rw [Nat.add_sub_cancel]
  refine add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hc).trans ht) ?_
  apply (mul_le_mul_of_nonneg_left hl (by positivity)).trans
  calc
    _ = ((q+1:ℕ):ℝ) * (‖c.linear.toContinuousLinearMap‖*H) * A := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by positivity)) hA

theorem last_lip {S : Set (E d)} {L : ℝ} (hs : Convex ℝ S)
    (hf : ∀ z ∈ S, ContDiffAt ℝ (↑(n+1:ℕ)) f z)
    (hb : ∀ z ∈ S, ‖iteratedFDeriv ℝ (n+1) f z‖ ≤ L) :
    ∀ y ∈ S, ∀ z ∈ S, ‖iteratedFDeriv ℝ n f y - iteratedFDeriv ℝ n f z‖ ≤ L * dist y z := by
  induction n generalizing V with
  | zero =>
    have hd (y : E d) (hy : y ∈ S) : HasFDerivWithinAt f (fderiv ℝ f y) S y :=
      (HigherHolder.diff (hf y hy)).self_of_nhds.hasFDerivAt.hasFDerivWithinAt
    have he (y : E d) (hy : y ∈ S) : ‖fderiv ℝ f y‖ ≤ L := by
      have h : ‖iteratedFDeriv ℝ 1 f y‖ ≤ L := hb y hy
      rwa [norm_iteratedFDeriv_one] at h
    intro y hy z hz
    simp only [iteratedFDeriv_zero_eq_comp,Function.comp_apply,← map_sub,
      LinearIsometryEquiv.norm_map,dist_eq_norm]
    exact hs.norm_image_sub_le_of_norm_hasFDerivWithin_le hd he hz hy
  | succ n ih =>
    have hb' (y : E d) (hy : y ∈ S) : ‖iteratedFDeriv ℝ (n+1) (fderiv ℝ f) y‖ ≤ L := by
      have h := hb y hy
      rw [iteratedFDeriv_succ_eq_comp_right,Function.comp_apply,LinearIsometryEquiv.norm_map] at h
      exact h
    intro y hy z hz
    have he : ‖iteratedFDeriv ℝ (n+1) f y - iteratedFDeriv ℝ (n+1) f z‖ =
        ‖iteratedFDeriv ℝ n (fderiv ℝ f) y - iteratedFDeriv ℝ n (fderiv ℝ f) z‖ := by
      simp only [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, ← dist_eq_norm]
      exact (continuousMultilinearCurryRightEquiv' ℝ n (E d) V).symm.isometry.dist_eq _ _
    rw [he]
    exact ih (fun y hy => HigherHolder.derivative (hf y hy)) hb' y hy z hz

theorem trace_model {S : Set (E d)} {A : ℝ} {u : E d → E d}
    (hs : Convex ℝ S) (hb : Bornology.IsBounded S) (hne : S.Nonempty) (ha : 0 ≤ A)
    (hr : ∀ z ∈ S, ContDiffAt ℝ (↑(q+1:ℕ)) u z)
    (ht : ∀ z ∈ S, ‖iteratedFDeriv ℝ (q+1) u z‖ ≤ A) :
    ∃ p : E d → E d, VectorPolynomial q p ∧
      (∀ y ∈ S, dist (u y) (p y) ≤ A * diam S ^ (q+1)) ∧
      ∀ y ∈ S, JetEstimate.gap q p u y ≤ A * diam S := by
  obtain ⟨z,hz⟩ := hne
  have hu (y : E d) (hy : y ∈ S) : ContDiffAt ℝ q u y :=
    (hr y hy).of_le (by exact_mod_cast Nat.le_succ q)
  obtain ⟨p,hp,hm,hk⟩ := PolynomialJets.of_contDiffAt hu z hz
  have htop (y : E d) (hy : y ∈ S) : JetEstimate.gap q p u y ≤ A * diam S := by
    rw [JetEstimate.gap,hk y hy,hm q le_rfl]
    exact (last_lip hs hr ht z hz y hy).trans
      (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hb hz hy) ha)
  refine ⟨p,hp,?_,htop⟩
  have hmatch (j : ℕ) (hj : j ≤ q) : JetEstimate.gap j p u z = 0 := by
    rw [JetEstimate.gap,hm j hj,sub_self,norm_zero]
  intro y hy
  have h := JetEstimate.descend hs hb hz ha p u (fun _ _ => (hp.smooth.of_le le_top).contDiffAt)
    hu hmatch htop 0 (Nat.zero_le _) y hy
  rwa [JetEstimate.gap_zero,← dist_eq_norm,dist_comm,Nat.sub_zero] at h

end RitzPk.Completion.Public.FilteredLift
