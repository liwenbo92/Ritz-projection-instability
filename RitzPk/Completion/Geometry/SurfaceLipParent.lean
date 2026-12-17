import RitzPk.Completion.Geometry.FixedChartBounds
import RitzMain.Analysis.BarycentricStiffness

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Geometry.SurfaceParent
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

/-- An oscillation bound at pairs in a homothetic copy of a parent
inball bounds an affine map in every direction. -/
theorem slope_from_copy (a : E d →ᵃ[ℝ] ℝ) (c w : E d)
    {ρ t M : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (hbound : ∀ v ∈ closedBall w ρ,
      dist (a ((1-t) • c + t • v)) (a ((1-t) • c + t • w)) ≤ M*t)
    (x y : E d) : dist (a x) (a y) ≤ (M/ρ)*dist x y := by
  by_cases hxy : x = y
  · subst y
    simp
  have hd : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  let s := ρ/‖x-y‖
  have hs : 0 < s := div_pos hρ hd
  let v := w + s • (x-y)
  have hv : v ∈ closedBall w ρ := by
    rw [mem_closedBall,dist_eq_norm,show v-w=s • (x-y) from add_sub_cancel_left _ _,
      norm_smul,Real.norm_eq_abs,abs_of_pos hs]
    exact (div_mul_cancel₀ _ hd.ne').le
  have hdif : ((1-t) • c+t • v)-((1-t) • c+t • w) = t • (s • (x-y)) := by
    rw [add_sub_add_left_eq_sub,← smul_sub]
    simp only [v,add_sub_cancel_left]
  have hlin (p q : E d) : a.linear (p-q) = a p-a q := by
    simpa only [vsub_eq_sub] using a.linearMap_vsub p q
  have hb := hbound v hv
  rw [dist_eq_norm,← hlin,hdif,map_smul,map_smul,hlin,norm_smul,norm_smul,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos ht,abs_of_pos hs,mul_comm M] at hb
  have h := (mul_le_mul_iff_right₀ ht).mp hb
  rw [dist_eq_norm,dist_eq_norm,div_mul_eq_mul_div,le_div_iff₀ hρ]
  change ρ / ‖x-y‖ * ‖a x-a y‖ ≤ M at h
  rw [div_mul_eq_mul_div,div_le_iff₀ hd] at h
  rwa [mul_comm _ ρ]

/-- A radius exceeding half the true inradius always exists. The
supremum is not assumed attained. -/
theorem find_ball {S : Set (E d)} (hne : S.Nonempty)
    {κ : ℝ} (hκ : 0 < κ) (hp : 0 < physicalInradius S)
    (hs : diam S / physicalInradius S ≤ κ) :
    ∃ (r : ℝ) (z : E d), 0 < r ∧ closedBall z r ⊆ S ∧ diam S ≤ 2*κ*r := by
  have hlt : physicalInradius S / 2 < physicalInradius S := half_lt_self hp
  have hex : ∃ r ∈ inscribedRadii S, physicalInradius S / 2 < r := by
    by_contra! h
    exact (not_le_of_gt hlt) (csSup_le (inscribedRadii_nonempty hne) h)
  obtain ⟨r,hr,hr'⟩ := hex
  obtain ⟨_,z,hz⟩ := hr
  refine ⟨r,z,(half_pos hp).trans hr',hz,?_⟩
  calc
    diam S ≤ κ*physicalInradius S := (div_le_iff₀ hp).mp hs
    _ ≤ κ*(2*r) := mul_le_mul_of_nonneg_left (by linarith) hκ.le
    _ = 2*κ*r := by ring

/-- One constant for every physical subset of the original cell with
the stated shape ratio, and every affine function measured in the
original parent coordinates. -/
theorem chart_bound (hd : 0 < d) (R : FixedRealization D)
    (i : Fin R.mesh.n) {κ : ℝ} (hκ : 0 < κ) (L : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ (S : Set (E d)) (a : E d →ᵃ[ℝ] ℝ),
      S ⊆ (R.mesh.T i).cell → S.Nonempty →
      0 < physicalInradius S → diam S / physicalInradius S ≤ κ →
      (∀ x ∈ S, ∀ y ∈ S, dist (a ((R.mesh.T i).inverse x))
        (a ((R.mesh.T i).inverse y)) ≤ 2*(L : ℝ)*diam S) →
      LipschitzOnWith K (a ∘ (R.mesh.T i).inverse) S := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (E d) := inferInstance
  let T := R.mesh.T i
  let A := R.chartBound i
  have hA : 0 < A := (R.chartBiLipschitz i).1
  have hbi := (R.chartBiLipschitz i).2
  have hrb : Bornology.IsBounded T.refCell := (Host.chart_ref_compact T).isBounded
  have hcv : Convex ℝ T.refCell := by
    rw [show T.refCell = convexHull ℝ (range (R.mesh.vertices i)) from R.mesh.refSimplex i]
    exact convex_convexHull ℝ _
  have hi : (interior T.refCell).Nonempty := by
    rw [show T.refCell = affineBasisHull (FixedChart.referenceBasis R.mesh i) from
      (FixedChart.referenceBasis_hull R.mesh i).symm]
    exact affineBasisHull_interior_nonempty _
  obtain ⟨w,hw⟩ := hi
  obtain ⟨ρ,hρ,hball⟩ := nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hw)
  let C := 1 + diam T.cell + A * diam T.refCell
  have hTdia : 0 ≤ diam T.cell := diam_nonneg
  have hRdia : 0 ≤ diam T.refCell := diam_nonneg
  have hC : 0 < C := by unfold C; positivity
  let M := 4*(L : ℝ)*κ*C
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨⟨M/ρ*A,by positivity⟩,?_⟩
  intro S a hsub hne hp hs hosc
  obtain ⟨r,z,hr,hz,hdS⟩ := find_ball hne hκ hp hs
  have hrle : r ≤ C := by
    have h := two_mul_radius_le_diam (S := T.cell) T.compactCell.isBounded
      (r := r) ⟨hr.le,z,hz.trans hsub⟩
    unfold C
    linarith [mul_nonneg hA.le hRdia]
  let t := r/C
  have ht : 0 < t := div_pos hr hC
  have ht1 : t ≤ 1 := (div_le_one hC).mpr hrle
  have htC : t*C = r := div_mul_cancel₀ _ hC.ne'
  have hzT : z ∈ T.cell := hsub (hz (mem_closedBall_self hr.le))
  let c := T.inverse z
  have hc : c ∈ T.refCell := T.mapsInverse hzT
  let p := fun v : E d => (1-t) • c + t • v
  have hcopy (v : E d) (hv : v ∈ closedBall w ρ) :
      p v ∈ T.refCell ∧ T.forward (p v) ∈ S := by
    have hvT := hball hv
    have hpT : p v ∈ T.refCell :=
      hcv hc hvT (sub_nonneg.mpr ht1) ht.le (sub_add_cancel _ _)
    refine ⟨hpT,hz ?_⟩
    rw [mem_closedBall]
    have he : p v - c = t • (v-c) := by
      simp only [p,sub_smul,one_smul,smul_sub]
      abel
    calc
      dist (T.forward (p v)) z = dist (T.forward (p v)) (T.forward c) := by
        rw [show T.forward c = z from T.rightInverse hzT]
      _ ≤ A*dist (p v) c := (hbi _ hpT _ hc).2
      _ = t*(A*dist v c) := by
        rw [dist_eq_norm,he,norm_smul,Real.norm_eq_abs,abs_of_pos ht,dist_eq_norm]
        ring
      _ ≤ t*(A*diam T.refCell) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hrb hvT hc) hA.le) ht.le
      _ ≤ t*C := mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (add_nonneg zero_le_one diam_nonneg)) ht.le
      _ = r := htC
  have hbound (v : E d) (hv : v ∈ closedBall w ρ) :
      dist (a (p v)) (a (p w)) ≤ M*t := by
    obtain ⟨hvT,hvS⟩ := hcopy v hv
    obtain ⟨hwT,hwS⟩ := hcopy w (mem_closedBall_self hρ.le)
    have ho : dist (a (T.inverse (T.forward (p v)))) (a (T.inverse (T.forward (p w)))) ≤
        2*(L : ℝ)*diam S := hosc _ hvS _ hwS
    rw [T.leftInverse hvT,T.leftInverse hwT] at ho
    calc
      _ ≤ 2*(L : ℝ)*diam S := ho
      _ ≤ 2*(L : ℝ)*(2*κ*r) := mul_le_mul_of_nonneg_left hdS (by positivity)
      _ = M*t := by rw [← htC]; unfold M; ring
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hinv : dist (T.inverse x) (T.inverse y) ≤ A*dist x y := by
    have hh := (hbi _ (T.mapsInverse (hsub hx)) _ (T.mapsInverse (hsub hy))).1
    rw [T.rightInverse (hsub hx),T.rightInverse (hsub hy)] at hh
    exact ((div_le_iff₀ hA).mp hh).trans_eq (mul_comm _ _)
  calc
    _ ≤ (M/ρ)*dist (T.inverse x) (T.inverse y) :=
      slope_from_copy a c w hρ ht hbound _ _
    _ ≤ (M/ρ)*(A*dist x y) := mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (M/ρ*A)*dist x y := (mul_assoc _ _ _).symm

end RitzPk.Completion.Geometry.SurfaceParent
