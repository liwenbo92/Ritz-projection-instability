import RitzPk.Completion.HighDim.LocalizedShear

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim.ShearDirection
open Set Metric
open scoped Classical

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- An explicit short segment supplies a nonzero point of the affine
function inside any nonempty open set. -/
theorem affine_nonzero_in_open (a : V →ᵃ[ℝ] ℝ) (ha : a ≠ 0)
    (U : Set V) (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, a x ≠ 0 := by
  obtain ⟨x,hx⟩ := hne
  by_cases hax : a x=0
  · obtain ⟨y,hy⟩ : ∃ y : V, a y ≠ 0 := by
      by_contra h
      apply ha
      ext y
      by_contra hy
      exact h ⟨y,hy⟩
    obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    let t := r/(‖y-x‖+1)
    have hden : 0 < ‖y-x‖+1 := by positivity
    have ht : 0 < t := div_pos hr hden
    let z := t • (y-x)+x
    have hz : z ∈ U := by
      apply hball
      rw [mem_ball,dist_eq_norm]
      change ‖t • (y-x)+x-x‖ < r
      rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
      change r/(‖y-x‖+1)*‖y-x‖ < r
      rw [div_mul_eq_mul_div,div_lt_iff₀ hden]
      nlinarith
    have hlin : a.linear (y-x)=a y := by
      have h := a.map_vadd x (y-x)
      simpa only [vadd_eq_add,sub_add_cancel,hax,add_zero] using h.symm
    have haz : a z=t*a y := by
      have h := a.map_vadd x (t • (y-x))
      simpa only [z,vadd_eq_add,map_smul,hlin,hax,add_zero,smul_eq_mul] using h
    refine ⟨z,hz,?_⟩
    rw [haz]
    exact mul_ne_zero ht.ne' hy
  · exact ⟨x,hx,hax⟩

theorem finite_affine_avoidance [FiniteDimensional ℝ V]
    {ι : Type*} (s : Finset ι) (a : ι → V →ᵃ[ℝ] ℝ) :
    (∀ i ∈ s, a i ≠ 0) → ∀ U : Set V, IsOpen U → U.Nonempty →
      ∃ x ∈ U, ∀ i ∈ s, a i x ≠ 0 := by
  induction s using Finset.induction_on with
  | empty =>
      intro _ U _ hne
      obtain ⟨x,hx⟩ := hne
      exact ⟨x,hx,by simp⟩
  | @insert i s hi ih =>
      intro ha U hU hne
      have hai : a i ≠ 0 := ha i (Finset.mem_insert_self i s)
      obtain ⟨x,hx,hax⟩ := affine_nonzero_in_open (a i) hai U hU hne
      have hV : IsOpen (U ∩ {x | a i x ≠ 0}) :=
        hU.inter (isOpen_ne_fun (a i).continuous_of_finiteDimensional continuous_const)
      obtain ⟨y,hy,hys⟩ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
        (U ∩ {x | a i x ≠ 0}) hV ⟨x,hx,hax⟩
      refine ⟨y,hy.1,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact hy.2
      · exact hys j hj

/-- A common arbitrarily small vector is chosen for the complete finite
family. Every additional geometric budget can be included in `epsilon`
before this selection. -/
theorem exists_small_avoiding_vector [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] (a : ι → V →ᵃ[ℝ] ℝ) (ha : ∀ i, a i ≠ 0)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ v : V, ‖v‖ < epsilon ∧ ∀ i, a i v ≠ 0 := by
  obtain ⟨v,hv,havoid⟩ := finite_affine_avoidance Finset.univ a
    (fun i _ => ha i) (ball (0 : V) epsilon) isOpen_ball
      ⟨0,by simpa only [mem_ball,dist_self] using hepsilon⟩
  exact ⟨v,by simpa only [mem_ball,dist_zero_right] using hv,
    fun i => havoid i (Finset.mem_univ i)⟩

/-- The actual post-shear normal coefficient of a hyperplane. -/
def normalTest (l : V →ₗ[ℝ] ℝ) (c : ℝ) : V →ᵃ[ℝ] ℝ :=
  AffineMap.const ℝ V c-l.toAffineMap

@[simp] theorem normalTest_apply (l : V →ₗ[ℝ] ℝ) (c : ℝ) (v : V) :
    normalTest l c v=c-l v := rfl

theorem normalTest_ne_zero (l : V →ₗ[ℝ] ℝ) (c : ℝ) (hnormal : l ≠ 0 ∨ c ≠ 0) :
    normalTest l c ≠ 0 := by
  intro hz
  have hc : c=0 := by
    have h := congrArg (fun a : V →ᵃ[ℝ] ℝ => a 0) hz
    change c-l 0=0 at h
    simpa only [map_zero,sub_zero] using h
  have hl : l=0 := by
    ext x
    have h := congrArg (fun a : V →ᵃ[ℝ] ℝ => a x) hz
    change c-l x=0 at h
    rw [hc,zero_sub] at h
    exact neg_eq_zero.mp h
  exact hnormal.elim (fun h => h hl) (fun h => h hc)

/-- The requested vector exists for any finite collection of actual
nonzero hyperplane normals, including already nonvertical hyperplanes. -/
theorem exists_small_nonvertical_direction [FiniteDimensional ℝ V]
    {ι : Type*} [Fintype ι] (l : ι → V →ₗ[ℝ] ℝ) (c : ι → ℝ)
    (hnormal : ∀ i, l i ≠ 0 ∨ c i ≠ 0) {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ v : V, ‖v‖ < epsilon ∧ ∀ i, c i-l i v ≠ 0 :=
  exists_small_avoiding_vector (fun i => normalTest (l i) (c i))
    (fun i => normalTest_ne_zero (l i) (c i) (hnormal i)) hepsilon

end RitzPk.Completion.HighDim.ShearDirection

namespace RitzPk.PacketPacking
open Set

/-- Exact transformation of the whole affine carrier equation. -/
theorem sourceThinShear_hyperplane_equation {n : ℕ}
    (v : Z n) (l : Z n →ₗ[ℝ] ℝ) (c : ℝ) (x : Ambient n) :
    l (sourceThinShear v x).1+(c-l v)*(sourceThinShear v x).2=l x.1+c*x.2 := by
  simp only [sourceThinShear,map_add,map_smul,smul_eq_mul]
  ring

/-- A nonvanishing normal test makes the transported whole affine
carrier an actual graph. No bounded-face interior claim is made here. -/
theorem sourceThinShear_hyperplane_graph {n : ℕ}
    (v : Z n) (l : Z n →ₗ[ℝ] ℝ) (b c : ℝ) (h : c-l v ≠ 0) :
    sourceThinShear v '' {x : Ambient n | l x.1+c*x.2=b}=
      {y : Ambient n | y.2=(b-l y.1)/(c-l v)} := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    apply (eq_div_iff h).mpr
    have he := sourceThinShear_hyperplane_equation v l c x
    change l x.1+c*x.2=b at hx
    nlinarith
  · intro hy
    let x := sourceThinShear (-v) y
    have he : sourceThinShear v x=y := (sourceThinShearLinearEquiv v).apply_symm_apply y
    refine ⟨x,?_,he⟩
    have hgraph : y.2*(c-l v)=b-l y.1 := (eq_div_iff h).mp hy
    have ht := sourceThinShear_hyperplane_equation v l c x
    rw [he] at ht
    change l x.1+c*x.2=b
    nlinarith

end RitzPk.PacketPacking
