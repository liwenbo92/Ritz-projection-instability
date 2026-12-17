import RitzPk.Response.QuadraticMinimization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
set_option autoImplicit false
namespace RitzPk.BandPerturb

open Set Metric Module
variable (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

abbrev auxGroup : NormedAddCommGroup E :=
  NormedAddCommGroup.induced E _ (Module.finBasis ℝ E).equivFun
    (Module.finBasis ℝ E).equivFun.injective
abbrev auxSpace : letI := auxGroup E; NormedSpace ℝ E :=
  NormedSpace.induced ℝ E _ (Module.finBasis ℝ E).equivFun

variable {X Y Z P : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [TopologicalSpace P] {K : Set P}

/-- Divided energy at fixed trace x. -/
def Minimum (A : RealAction (X × Y)) (x : X) (y : Y) :=
  ∀ z : Y, A (x,y) (x,y) ≤ A (x,z) (x,z)

def Stationary (A : RealAction (X × Y)) (x : X) (y : Y) :=
  ∀ z : Y, A (x,y) (0,z) = 0

private theorem station [FiniteDimensional ℝ Y] (A : RealAction (X × Y)) (x : X)
    (hp : ∀ y : Y, y ≠ 0 → 0 < A (0,y) (0,y)) :
    ∃ y, Stationary A x y := by
  let l := LinearMap.inr ℝ X Y
  let H := pullAction A l
  have hH : actionPositive H := hp
  let u := -((A (x,0)).comp l)
  let e := positiveActionEquiv H hH
  let y := e.symm u
  refine ⟨y,fun z => ?_⟩
  have h : A (0,y) (0,z) = -A (x,0) (0,z) :=
    congrArg (fun f : Module.Dual ℝ Y => f z) (e.apply_symm_apply u)
  rw [show (x,y) = (x,(0:Y)) + ((0:X),y) by simp, map_add, LinearMap.add_apply, h, add_neg_cancel]

theorem Stationary.is_min {A : RealAction (X × Y)} {x : X} {y : Y}
    (h : Stationary A x y) (hs : actionSymmetric A)
    (hp : ∀ z : Y, z ≠ 0 → 0 < A (0,z) (0,z)) : Minimum A x y := by
  intro z
  by_cases he : z=y
  · exact le_of_eq (by rw [he])
  have e : (x,z)-(x,y)=((0:X),z-y) := by simp
  rw [action_pythagoras A hs (x,y) (x,z) (by rw [e]; exact h _),e]
  exact le_add_of_nonneg_right (hp _ (sub_ne_zero.mpr he)).le

theorem Stationary.unique {A : RealAction (X × Y)} {x : X} {y z : Y}
    (h : Stationary A x y) (hs : actionSymmetric A)
    (hp : ∀ u : Y, u ≠ 0 → 0 < A (0,u) (0,u)) (hz : Minimum A x z) : z = y := by
  by_contra he
  have e : (x,z)-(x,y)=((0:X),z-y) := by simp
  have H := hz y
  rw [action_pythagoras A hs (x,y) (x,z) (by rw [e]; exact h _),e] at H
  exact (not_lt_of_ge H) (lt_add_of_pos_right _ (hp _ (sub_ne_zero.mpr he)))

private theorem scale_bound (A : RealAction Z) {c : ℝ}
    (h : ∀ z : Z, ‖z‖ = 1 → ∀ w : Z, ‖w‖ = 1 → |A z w| ≤ c) (z w : Z) :
    |A z w| ≤ c*‖z‖*‖w‖ := by
  by_cases hz : z = 0
  · simp [hz]
  by_cases hw : w = 0
  · simp [hw]
  have hn (v : Z) (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have H := h _ (hn z hz) _ (hn w hw)
  rw [map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,smul_eq_mul,abs_mul,abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),abs_of_nonneg (inv_nonneg.mpr (norm_nonneg z)),
    inv_mul_le_iff₀ (norm_pos_iff.mpr hw),inv_mul_le_iff₀ (norm_pos_iff.mpr hz)] at H
  exact H.trans_eq (by ring)

variable [FiniteDimensional ℝ Z]

private def mix (f : Z → ℝ) (z w : Z) : ℝ :=
  let b := Module.finBasis ℝ Z
  ∑ i, ∑ j, (b.coord i z * b.coord j w) * ((f (b i+b j)-f (b i)-f (b j))/2)

private theorem mix_eq (A : RealAction Z) (hs : actionSymmetric A) (z w : Z) :
    mix (fun u => A u u) z w = A z w := by
  let b := Module.finBasis ℝ Z
  have h (u v : Z) : (A (u+v) (u+v)-A u u-A v v)/2 = A u v := by
    simp only [map_add,LinearMap.add_apply,hs v u]
    ring
  unfold mix
  change ∑ i, ∑ j, (b.coord i z * b.coord j w) *
    ((A (b i+b j) (b i+b j)-A (b i) (b i)-A (b j) (b j))/2) = _
  simp_rw [h, Basis.coord_apply]
  conv_rhs => rw [← b.sum_repr z, ← b.sum_repr w]
  simp only [map_sum,map_smul,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem mix_cont {f : P → Z → ℝ}
    (hc : ∀ z, ContinuousOn (fun p => f p z) K)
    {U : Type*} [TopologicalSpace U] {s : Set U} {p : U → P} {v w : U → Z}
    (hp : Continuous p) (hmem : MapsTo p s K) (hv : Continuous v) (hw : Continuous w) :
    ContinuousOn (fun u => mix (f (p u)) (v u) (w u)) s := by
  let b := Module.finBasis ℝ Z
  have h (z : Z) : ContinuousOn (fun u => f (p u) z) s :=
    (hc z).comp hp.continuousOn hmem
  unfold mix
  apply continuousOn_finsetSum
  intro i _
  apply continuousOn_finsetSum
  intro j _
  exact (((b.coord i).continuous_of_finiteDimensional.comp hv).mul
    ((b.coord j).continuous_of_finiteDimensional.comp hw)).continuousOn.mul
    ((((h _).sub (h _)).sub (h _)).div_const _)

omit [FiniteDimensional ℝ Z] in
theorem bilinear_of_diagonal (A : RealAction Z) (hs : actionSymmetric A) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ z : Z, |A z z| ≤ c*‖z‖^2) (z w : Z) : |A z w| ≤ 3*c*‖z‖*‖w‖ := by
  apply scale_bound
  intro u hu v hv
  have e : 2*A u v = A (u+v) (u+v) - A u u - A v v := by
    simp only [map_add,LinearMap.add_apply,hs v u]; ring
  have ht : ‖u+v‖ ≤ 2 := by simpa [hu,hv,one_add_one_eq_two] using norm_add_le u v
  have a := h u
  have b := h v
  rw [hu,one_pow,mul_one] at a
  rw [hv,one_pow,mul_one] at b
  have d := (h (u+v)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) hc)
  have aa := abs_sub ((A (u+v)) (u+v) - A u u) (A v v)
  rw [← e,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at aa
  linarith [abs_sub (A (u+v) (u+v)) (A u u)]

private theorem compact_mix (hK : IsCompact K) (f : P → Z → ℝ)
    (hc : ∀ z, ContinuousOn (fun p => f p z) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ v : Z, ‖v‖ = 1 → ∀ w : Z, ‖w‖ = 1 →
      |mix (f p) v w| ≤ C := by
  have hS := isCompact_sphere (0:Z) 1
  obtain ⟨C,h⟩ := (hK.prod (hS.prod hS)).exists_bound_of_continuousOn
    (mix_cont hc continuous_fst (fun _ hx => hx.1)
      (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd))
  refine ⟨max 1 C,lt_of_lt_of_le one_pos (le_max_left _ _),fun p hp v hv w hw => ?_⟩
  simpa only [Function.comp_apply,Real.norm_eq_abs] using
    (h (p,v,w) ⟨hp,by simpa using hv,by simpa using hw⟩).trans (le_max_right 1 C)

theorem compact_bound (hK : IsCompact K) (A : P → RealAction Z)
    (hs : ∀ p ∈ K, actionSymmetric (A p)) (hc : ∀ z, ContinuousOn (fun p => A p z z) K) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ z w : Z, |A p z w| ≤ C*‖z‖*‖w‖ := by
  obtain ⟨C,hC,h⟩ := compact_mix hK (fun p z => A p z z) hc
  refine ⟨C,hC,fun p hp => scale_bound _ ?_⟩
  intro v hv w hw
  exact (mix_eq (A p) (hs p hp) v w) ▸ h p hp v hv w hw

omit [TopologicalSpace P] in
theorem bounded_form (K : Set P) (A : P → RealAction Z)
    (h : ∀ z w : Z, ∃ C : ℝ, ∀ p ∈ K, |A p z w| ≤ C) :
    ∃ C : ℝ, 0 < C ∧ ∀ p ∈ K, ∀ z w : Z, |A p z w| ≤ C*‖z‖*‖w‖ := by
  let b := Module.finBasis ℝ Z
  let f := fun i => (b.coord i).toContinuousLinearMap
  choose c hc using h
  let d := fun i j => ‖f i‖ * (‖f j‖ * |c (b i) (b j)|)
  refine ⟨max 1 (∑ i, ∑ j, d i j), one_pos.trans_le (le_max_left _ _), fun p hp => scale_bound _ ?_⟩
  intro v hv w hw
  apply le_trans _ (le_max_right _ _)
  have bound (x : Z) (hx : ‖x‖ = 1) (i) : |b.repr x i| ≤ ‖f i‖ := by
    change |f i x| ≤ ‖f i‖
    simpa only [hx,mul_one,Real.norm_eq_abs] using (f i).le_opNorm x
  conv_lhs => rw [← b.sum_repr v, ← b.sum_repr w]
  simp only [map_sum,map_smul,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro j _
  simp only [abs_mul]
  have hl := (hc (b i) (b j) p hp).trans (le_abs_self _)
  unfold d
  calc
    _ = |b.repr v i| * (|b.repr w j| * |A p (b i) (b j)|) := by ring
    _ ≤ _ := mul_le_mul (bound v hv i)
      (mul_le_mul (bound w hw j) hl (abs_nonneg _) (norm_nonneg _)) (by positivity) (norm_nonneg _)

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]

theorem compact_coercive (hK : IsCompact K) (A : P → RealAction (X × Y))
    (hs : ∀ p ∈ K, actionSymmetric (A p)) (hp : ∀ p ∈ K, ∀ y : Y, y ≠ 0 → 0 < A p (0,y) (0,y))
    (hc : ∀ z, ContinuousOn (fun p => A p z z) K) :
    ∃ a : ℝ, 0 < a ∧ ∀ p ∈ K, ∀ y : Y, a * ‖y‖^2 ≤ A p (0,y) (0,y) := by
  let T := sphere (0:Y) 1
  let v := fun u : P × Y => ((0:X),u.2)
  have hv : Continuous v := continuous_const.prodMk continuous_snd
  have H : ContinuousOn (fun u : P × Y => A u.1 (v u) (v u)) (K ×ˢ T) := by
    apply (mix_cont (f := fun p z => A p z z) hc continuous_fst
      (show MapsTo Prod.fst (K ×ˢ T) K from fun _ hx => hx.1) hv hv).congr
    exact fun u hu => (mix_eq _ (hs u.1 hu.1) _ _).symm
  have pos : ∀ u ∈ K ×ˢ T, 0 < A u.1 (v u) (v u) := by
    intro u hu
    apply hp _ hu.1
    have hy : ‖u.2‖ = 1 := by simpa [T] using hu.2
    exact norm_ne_zero_iff.mp (hy ▸ one_ne_zero)
  obtain ⟨a,ha,h⟩ := (hK.prod (isCompact_sphere (0:Y) 1)).exists_forall_le' H pos
  refine ⟨a,ha,fun p hP y => ?_⟩
  by_cases he : y = 0
  · simp [he,show ((0:X),(0:Y)) = 0 from rfl]
  have hn := norm_pos_iff.mpr he
  have hm : ‖‖y‖⁻¹ • y‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀ hn.ne']
  have hh : a ≤ A p (‖y‖⁻¹ • ((0:X),y)) (‖y‖⁻¹ • ((0:X),y)) := by
    simpa [v] using h (p,‖y‖⁻¹ • y) ⟨hP,by simpa [T] using hm⟩
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at hh
  rw [le_inv_mul_iff₀ hn,le_inv_mul_iff₀ hn] at hh
  exact le_trans (le_of_eq (by ring)) hh

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private theorem norm_pair {A : RealAction (X × Y)} {a M : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M)
    (hp : ∀ y : Y, a * ‖y‖^2 ≤ A (0,y) (0,y))
    (hm : ∀ z w, |A z w| ≤ M*‖z‖*‖w‖)
    {x : X} {y : Y} (h : Stationary A x y) :
    ‖(x,y)‖ ≤ (1 + M/a)*‖x‖ := by
  rw [Prod.norm_def]
  apply max_le
  · exact le_mul_of_one_le_left (norm_nonneg _) (by simp [div_nonneg hM ha.le])
  change ‖y‖ ≤ _
  by_cases he : y = 0
  · rw [he,norm_zero]; positivity
  have hx := h y
  rw [show (x,y) = (x,(0:Y)) + ((0:X),y) by simp, map_add,LinearMap.add_apply] at hx
  have h1 := hm (x,0) (0,y)
  rw [Prod.norm_def,Prod.norm_def] at h1
  simp only [norm_zero,max_eq_left (norm_nonneg _),max_eq_right (norm_nonneg _)] at h1
  have h2 : a*‖y‖*‖y‖ ≤ M*‖x‖*‖y‖ := by
    linarith [hp y,neg_le_abs (A (x,0) (0,y))]
  have h3 := le_of_mul_le_mul_right h2 (norm_pos_iff.mpr he)
  have h4 : ‖y‖ ≤ M*‖x‖/a := (le_div_iff₀ ha).mpr (by rwa [mul_comm])
  rw [div_eq_mul_inv] at h4 ⊢
  linarith [norm_nonneg x]

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private theorem deviation {A D : RealAction (X × Y)} {a L : ℝ}
    (ha : 0 < a) (hL : 0 ≤ L)
    (hp : ∀ y : Y, a * ‖y‖^2 ≤ A (0,y) (0,y))
    (diff : ∀ z w, |D z w - A z w| ≤ L*‖z‖*‖w‖)
    {x : X} {y₀ y : Y} (h0 : Stationary A x y₀) (h : Stationary D x y) :
    ‖y-y₀‖ ≤ L*‖(x,y)‖/a := by
  by_cases he : y-y₀ = 0
  · rw [he,norm_zero]; positivity
  have e : ((0:X),y-y₀) = (x,y) - (x,y₀) := by simp
  have hl : a * ‖y-y₀‖^2 ≤ A (x,y) (0,y-y₀) := by
    apply (hp _).trans
    have hv := congrArg (fun z => A z (0,y-y₀)) e
    simp only [map_sub,LinearMap.sub_apply,h0 _,sub_zero] at hv
    exact hv.le
  have hu := diff (x,y) (0,y-y₀)
  rw [h _,zero_sub,abs_neg] at hu
  have heq : ‖((0:X),y-y₀)‖ = ‖y-y₀‖ := by simp [Prod.norm_def]
  rw [heq] at hu
  have hm := (hl.trans (le_abs_self _)).trans hu
  rw [sq,← mul_assoc] at hm
  exact (le_div_iff₀ ha).mpr (by rw [mul_comm]; exact le_of_mul_le_mul_right hm (norm_pos_iff.mpr he))

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] in
private theorem energy {A D : RealAction (X × Y)} {B R : ℝ}
    (hB : 0 ≤ B) (diff : ∀ z, |D z z - A z z| ≤ B*‖z‖^2)
    {x : X} {y₀ y : Y} (h0 : Minimum A x y₀) (h : Minimum D x y)
    (h1 : ‖(x,y₀)‖ ≤ R*‖x‖) (h2 : ‖(x,y)‖ ≤ R*‖x‖) :
    |D (x,y) (x,y) - A (x,y₀) (x,y₀)| ≤ B*(R*‖x‖)^2 := by
  apply abs_sub_le_iff.mpr
  constructor
  · exact (sub_le_sub_right (h y₀) _).trans (le_abs_self _) |>.trans
      ((diff _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h1 2) hB))
  · apply (sub_le_sub_right (h0 y) _).trans
    apply (le_abs_self _).trans
    rw [abs_sub_comm]
    exact (diff _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 2) hB)

/-- Uniform first-order control of both the minimizing deviation and the divided energy.
Only the unperturbed coefficients need be continuous in the compact parameter. -/
theorem uniform_unique (hK : IsCompact K) (Q : P → ℝ → RealAction (X × Y))
    {r : ℝ} (hr : 0 < r)
    (hs : ∀ p ∈ K, ∀ t ∈ Set.Icc 0 r, actionSymmetric (Q p t))
    (hp : ∀ p ∈ K, ∀ y : Y, y ≠ 0 → 0 < Q p 0 (0,y) (0,y))
    (hc : ∀ z : X × Y, ContinuousOn (fun p => Q p 0 z z) K)
    {B : ℝ} (hB : 0 < B)
    (hd : ∀ p ∈ K, ∀ t ∈ Set.Icc 0 r, ∀ z, |Q p t z z - Q p 0 z z| ≤ B*t*‖z‖^2) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ δ ≤ r ∧ ∀ p ∈ K, ∀ x : X, ∃ y₀ : Y,
      Minimum (Q p 0) x y₀ ∧ (∀ z, Minimum (Q p 0) x z → z = y₀) ∧
      ∀ t ∈ Set.Icc 0 δ, ∃ y : Y, Minimum (Q p t) x y ∧
      (∀ z, Minimum (Q p t) x z → z = y) ∧ ‖y-y₀‖ ≤ C*t*‖x‖ ∧
      |Q p t (x,y) (x,y) - Q p 0 (x,y₀) (x,y₀)| ≤ C*t*‖x‖^2 := by
  have hs0 : ∀ p ∈ K, actionSymmetric (Q p 0) := fun p k => hs p k 0 ⟨le_rfl,hr.le⟩
  obtain ⟨a,ha,hl⟩ := compact_coercive hK (fun p => Q p 0) hs0 hp hc
  obtain ⟨M,hM,hu⟩ := compact_bound hK (fun p => Q p 0) hs0 hc
  let N := M + 3*B*r
  let R := 1 + N/(a/2)
  have hN : 0 < N := by unfold N; positivity
  have hR : 0 < R := by unfold R; positivity
  let C := max (3*B*R/a) (B*R^2)
  refine ⟨min r (a/(2*B)),C,by positivity,by unfold C; positivity,min_le_left _ _,?_⟩
  intro p k x
  obtain ⟨y₀,hy₀⟩ := station (Q p 0) x (hp p k)
  have hmin₀ := hy₀.is_min (hs0 p k) (hp p k)
  refine ⟨y₀,hmin₀,fun _ => hy₀.unique (hs0 p k) (hp p k),?_⟩
  intro t ht
  have htr := ht.2.trans (min_le_left _ _)
  have hbt : B*t ≤ a/2 := by
    have hw := (le_div_iff₀ (by positivity : 0 < 2*B)).mp (ht.2.trans (min_le_right _ _))
    linarith
  have hsd := hs p k t ⟨ht.1,htr⟩
  have hd' := hd p k t ⟨ht.1,htr⟩
  have hL := mul_nonneg hB.le ht.1
  have hp' (v : Y) : a/2 * ‖v‖^2 ≤ Q p t (0,v) (0,v) := by
    have H := (abs_le.mp (hd' (0,v))).1
    rw [show ‖((0:X),v)‖ = ‖v‖ by simp [Prod.norm_def]] at H
    linarith only [H,hl p k v,mul_le_mul_of_nonneg_right hbt (sq_nonneg ‖v‖)]
  have hdiff (z w) : |Q p t z w - Q p 0 z w| ≤ 3*(B*t)*‖z‖*‖w‖ :=
    bilinear_of_diagonal (Q p t-Q p 0)
      (by intro u v; simp only [LinearMap.sub_apply,hsd u v,hs0 p k u v]) hL hd' z w
  have h0b (z w) : |Q p 0 z w| ≤ N*‖z‖*‖w‖ :=
    (hu p k z w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (norm_nonneg _))
      (norm_nonneg _))
  have htb (z w) : |Q p t z w| ≤ N*‖z‖*‖w‖ := by
    have H := (hdiff z w).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left htr hB.le) (by norm_num)) (norm_nonneg _)) (norm_nonneg _))
    unfold N
    linarith only [H,hu p k z w,abs_sub_abs_le_abs_sub (Q p t z w) (Q p 0 z w)]
  have hpos (v : Y) (hv : v ≠ 0) : 0 < Q p t (0,v) (0,v) :=
    lt_of_lt_of_le (mul_pos (half_pos ha) (pow_pos (norm_pos_iff.mpr hv) 2)) (hp' v)
  obtain ⟨y,hy⟩ := station (Q p t) x hpos
  have hmin := hy.is_min hsd hpos
  have h0' (v : Y) : a/2 * ‖v‖^2 ≤ Q p 0 (0,v) (0,v) :=
    (mul_le_mul_of_nonneg_right (half_le_self ha.le) (sq_nonneg _)).trans (hl p k v)
  have h1 := norm_pair (half_pos ha) hN.le h0' h0b hy₀
  have h2 := norm_pair (half_pos ha) hN.le hp' htb hy
  refine ⟨y,hmin,fun _ => hy.unique hsd hpos,?_,?_⟩
  · calc
      _ ≤ _ := deviation ha (mul_nonneg (by norm_num) hL) (hl p k) hdiff hy₀ hy
      _ ≤ 3*(B*t)*(R*‖x‖)/a := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (by positivity)) ha.le
      _ = (3*B*R/a)*t*‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ht.1) (norm_nonneg _)
  · calc
      _ ≤ B*t*(R*‖x‖)^2 := energy hL hd' hmin₀ hmin h1 h2
      _ = B*R^2*t*‖x‖^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) ht.1) (sq_nonneg _)

end RitzPk.BandPerturb
