import RitzPk.ObstacleCalculus

/-! Transfer the uniform sequence of difference bounds through scalar
roots and compact localization. Adapted from Completion.Geometry's
HolderImplicit and CompactHolderBound estimates. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Obstacle.Sparse
open Set RitzPk.Completion.Public
open scoped Classical Topology

open RitzMain.Analysis.Sobolev Filter Metric Completion.Geometry
variable {W : Family} {d : ℕ} {F : E d × ℝ → ℝ} {x : E d} {t : ℝ}

private theorem implicit_tangent_difference
    {A B : E d × ℝ →L[ℝ] ℝ} {L M : E d →L[ℝ] ℝ}
    {b K : ℝ} (hb : 0 < b) (hA : b ≤ ‖A (0,1)‖)
    (hM : ‖M‖ ≤ K) (hK : 1 ≤ K)
    (hu : ∀ v, A (v,L v) = 0) (hw : ∀ v, B (v,M v) = 0) :
    ‖L-M‖ ≤ ‖B-A‖ * K / b := by
  have hK₀ := zero_le_one.trans hK
  apply ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (mul_nonneg (norm_nonneg _) hK₀) hb.le)
  intro v
  have hvec : (L-M) v • ((0,1) : E d × ℝ) = (v,L v) - (v,M v) := by
    apply Prod.ext <;> simp
  have hdiff : (L-M) v * A (0,1) = (B-A) (v,M v) := by
    rw [← smul_eq_mul,← map_smul,hvec,map_sub,hu,sub_apply,hw]
  have hnorm : ‖((v,M v) : E d × ℝ)‖ ≤ K * ‖v‖ := by
    rw [Prod.norm_def]
    exact max_le (le_mul_of_one_le_left (norm_nonneg v) hK)
      ((M.le_opNorm v).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg v)))
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  calc
    ‖(L-M) v‖ * b ≤ ‖(L-M) v‖ * ‖A (0,1)‖ :=
      mul_le_mul_of_nonneg_left hA (norm_nonneg _)
    _ = ‖(B-A) (v,M v)‖ := by rw [← norm_mul,hdiff]
    _ ≤ ‖B-A‖ * ‖((v,M v) : E d × ℝ)‖ := (B-A).le_opNorm _
    _ ≤ ‖B-A‖ * (K * ‖v‖) := mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
    _ = ‖B-A‖ * K * ‖v‖ := (mul_assoc _ _ _).symm

/-- The derivative of any given C¹ local scalar root inherits the full
modulus of the ambient derivative. The constants are local to the root. -/
theorem implicit_jet (hF : Jet W F (x,t))
    (hder : deriv (fun s => F (x,s)) t ≠ 0)
    {g : E d → ℝ} (hg : ContDiffAt ℝ 1 g x) (hgt : g x = t)
    (he : ∀ᶠ y in 𝓝 x, F (y,g y) = 0) : Jet W g x := by
  obtain ⟨b,hb,hB⟩ := implicit_vertical_bound hF.1 hder
  let p := fun y => (y,g y)
  have hp : ContDiffAt ℝ 1 p x := contDiffAt_id.prodMk hg
  have hpx : p x = (x,t) := Prod.ext rfl hgt
  have hA : Germ W (fderiv ℝ F) (p x) := by
    rw [hpx]
    exact hF.2
  obtain ⟨C,hC,U,hU,hpair⟩ := hA.comp_C1 hp
  have hb' : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ F (p y) ∧
      b ≤ ‖fderiv ℝ F (p y) (0,1)‖ := by
    rw [← hpx] at hB
    exact hp.continuousAt.eventually hB
  obtain ⟨L,V,hV,hL⟩ := hg.exists_lipschitzOnWith
  let K := max 1 (L:ℝ)
  have hK : 1 ≤ K := le_max_left _ _
  have hLK : (L:ℝ) ≤ K := le_max_right _ _
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hd : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 1 g y :=
    hg.eventually (fun heq => ENat.one_ne_top (WithTop.coe_injective heq))
  have hV' : ∀ᶠ y in 𝓝 x, y ∈ interior V :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hV)
  have hz : ∀ᶠ y in 𝓝 x, y ∈ interior {z | F (z,g z) = 0} :=
    isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr he)
  let S := {y | y ∈ U ∧ b ≤ ‖fderiv ℝ F (p y) (0,1)‖ ∧
    ‖fderiv ℝ g y‖ ≤ K ∧ ∀ v, fderiv ℝ F (p y) (v,fderiv ℝ g y v) = 0}
  have hS : S ∈ 𝓝 x := by
    filter_upwards [hU,hb',hd,hV',hz] with y hy hby hgy hv hyz
    refine ⟨hy,hby.2,?_,?_⟩
    · exact (norm_fderiv_le_of_lipschitzOn ℝ (mem_interior_iff_mem_nhds.mp hv) hL).trans hLK
    · exact implicit_tangent_zero (F := F) (g := g) (y := y) hby.1
        (hgy.differentiableAt one_ne_zero) (mem_interior_iff_mem_nhds.mp hyz)
  refine ⟨hg,C * K / b,div_nonneg (mul_nonneg hC hK₀) hb.le,S,hS,?_⟩
  intro y hy z hz' n
  obtain ⟨hyU,hyb,_,hyD⟩ := hy
  obtain ⟨hzU,_,hzK,hzD⟩ := hz'
  have hdiff : ‖fderiv ℝ F (p z) - fderiv ℝ F (p y)‖ ≤ C * W.rho n (dist y z) := by
    rw [dist_comm y z]
    exact hpair z hzU y hyU n
  refine (implicit_tangent_difference hb hyb hzK hK hyD hzD).trans ?_
  calc
    ‖fderiv ℝ F (p z) - fderiv ℝ F (p y)‖ * K / b ≤ C * W.rho n (dist y z) * K / b :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiff hK₀) hb.le
    _ = C * K / b * W.rho n (dist y z) := by ring

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] {f : X → Y} {s : Set X}

theorem Germ.compact (hs : IsCompact s)
    (hc : ContinuousOn f s) (h : ∀ x ∈ s, Germ W f x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ s, ∀ z ∈ s, ∀ n : ℕ, ‖f y - f z‖ ≤ C * W.rho n (dist y z) := by
  classical
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuousOn hc
  have hlocal (i : s) : ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧
      ∀ y ∈ ball i.val r, y ∈ s → ∀ z ∈ s, ∀ n : ℕ, ‖f y - f z‖ ≤ C * W.rho n (dist y z) := by
    obtain ⟨A,hA,U,hU,hu⟩ := h i.val i.property
    obtain ⟨R,hR,hr⟩ := Metric.mem_nhds_iff.mp hU
    let r := R/2
    have hp : 0 < r := half_pos hR
    let C := max A ((M+M)/r)
    have hC : 0 ≤ C := hA.trans (le_max_left _ _)
    refine ⟨r,C,hp,hC,?_⟩
    intro y hy hys z hzs n
    have hnear := mem_ball.mp hy
    by_cases hd : dist y z < r
    · have hy' : y ∈ U := hr (mem_ball.mpr (hnear.trans (half_lt_self hR)))
      have hz' : z ∈ U := by
        apply hr
        rw [mem_ball]
        calc
          dist z i.val ≤ dist z y + dist y i.val := dist_triangle _ _ _
          _ < r+r := add_lt_add ((dist_comm _ _).trans_lt hd) hnear
          _ = R := add_halves R
      exact (hu y hy' z hz' n).trans (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (W.rho_nonneg n dist_nonneg))
    · have hsep := (le_of_not_gt hd).trans (W.rho_dom n dist_nonneg)
      calc
        ‖f y - f z‖ ≤ ‖f y‖ + ‖f z‖ := norm_sub_le _ _
        _ ≤ M+M := add_le_add (hM y hys) (hM z hzs)
        _ ≤ C * r := (div_le_iff₀ (hp)).mp (le_max_right _ _)
        _ ≤ C * W.rho n (dist y z) := mul_le_mul_of_nonneg_left hsep hC
  choose r C hr hC hb using hlocal
  let V := fun i : s => ball i.val (r i)
  have hcover : s ⊆ ⋃ i, V i :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨t,ht⟩ := hs.elim_finite_subcover V (fun _ => isOpen_ball) hcover
  refine ⟨∑ i ∈ t, C i,Finset.sum_nonneg (fun i _ => hC i),?_⟩
  intro y hy z hz n
  obtain ⟨i,hi,hiy⟩ := mem_iUnion₂.mp (ht hy)
  exact (hb i y hiy hy z hz n).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun j _ => hC j) hi) (W.rho_nonneg n dist_nonneg))

end RitzPk.Obstacle.Sparse
