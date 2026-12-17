import RitzPk.FitV8Reading

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Public.FixedFlowHeight
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped NNReal Classical
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem height_ball (P : FixedFlowHeight Ω) :
    ∃ b : ℝ, ∀ h : E d → ℝ, (∀ p ∈ frontier (P.proxy : Set (E d)), h p ≤ P.upper) →
      P.subgraph h ⊆ closedBall 0 b := by
  have hc := isCompact_iff_isClosed_bounded.mpr ⟨isClosed_closure,P.proxyBounded.closure⟩
  have ht := (hc.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod
    (isCompact_Icc (a := -P.a) (b := P.R))
  obtain ⟨b,hb⟩ := (isBounded_iff_subset_closedBall 0).mp
    (P.coreCompact.union (ht.image_of_continuousOn
      (P.smooth.continuousOn.mono P.smoothNeighborhood_contains))).isBounded
  refine ⟨b,fun h hh => Set.Subset.trans ?_ hb⟩
  rintro x (hx|⟨y,hy,rfl⟩)
  · exact Or.inl hx
  · exact Or.inr ⟨y,⟨hy.1,hy.2.1.le,hy.2.2.le.trans
      ((hh _ hy.1).trans P.upper_R.le)⟩,rfl⟩

theorem extend_outside {S : Set (E d)} {b t m l : ℝ} (hb : S ⊆ closedBall 0 b)
    (ht : 0 < t) (hm : 0 ≤ m) (hl : 0 ≤ l) (hml : m ≤ l*t)
    (Y : E d → E d) (hv : ∀ x ∈ S, dist (Y x) x ≤ m)
    (hr : ∀ x ∈ S, ∀ y ∈ S, dist (Y x-x) (Y y-y) ≤ l*dist x y) :
    ∃ Z : E d → E d, EqOn Z Y S ∧ EqOn Z id (ball 0 (b+t))ᶜ ∧
      (∀ x ∈ S ∪ (ball 0 (b+t))ᶜ, dist (Z x) x ≤ m) ∧
      (∀ x ∈ S ∪ (ball 0 (b+t))ᶜ, ∀ y ∈ S ∪ (ball 0 (b+t))ᶜ,
        dist (Z x-x) (Z y-y) ≤ l*dist x y) := by
  let Z := fun x => if x ∈ S then Y x else x
  have h₁ : EqOn Z Y S := fun _ hx => if_pos hx
  have h₂ : EqOn Z id (ball 0 (b+t))ᶜ := by
    intro x hx
    exact if_neg (fun h => hx (mem_ball.mpr
      ((mem_closedBall.mp (hb h)).trans_lt (lt_add_of_pos_right _ ht))))
  have cross (x) (hx : x ∈ S) (y) (hy : y ∈ (ball 0 (b+t))ᶜ) :
      dist (Z x-x) (Z y-y) ≤ l*dist x y := by
    rw [h₁ hx,h₂ hy,id_eq,sub_self,dist_zero_right,← dist_eq_norm]
    have h : b+t ≤ dist y 0 := le_of_not_gt hy
    apply (hv x hx).trans (hml.trans (mul_le_mul_of_nonneg_left _ hl))
    linarith only [mem_closedBall.mp (hb hx),h,dist_triangle y x 0,dist_comm y x]
  refine ⟨Z,h₁,h₂,?_,?_⟩
  · rintro x (hx|hx)
    · rw [h₁ hx]; exact hv x hx
    · simpa only [h₂ hx,id_eq,dist_self] using hm
  · rintro x (hx|hx) y (hy|hy)
    · rw [h₁ hx,h₁ hy]; exact hr x hx y hy
    · exact cross _ hx _ hy
    · rw [dist_comm,dist_comm x y]; exact cross _ hy _ hx
    · rw [h₂ hx,h₂ hy,id_eq,id_eq,sub_self,sub_self,dist_self]
      exact mul_nonneg hl dist_nonneg

variable (P : FixedFlowHeight Ω)
theorem small_compact (hd : 0 < d) (K : ℝ) (hK : 0 < K) :
    ∃ a M : ℝ, 0 < a ∧ 0 < M ∧ ∀ (r c : ℝ), 0 ≤ r → r ≤ a → 0 ≤ c →
      ∀ (h u : E d → ℝ) (F : E d → E d), F '' P.subgraph h = P.subgraph u →
        (∀ x ∈ P.subgraph h, dist (F x) x ≤ K*c) →
        (∀ x ∈ P.subgraph h, ∀ y ∈ P.subgraph h,
          dist (F x-x) (F y-y) ≤ K*r*dist x y) →
        ∀ (b t : ℝ), P.subgraph h ⊆ closedBall 0 b → 0 < t → c ≤ r*t →
        ∃ W : E d ≃ₜ E d, EqOn W id (ball 0 (b+t))ᶜ ∧ W '' P.subgraph h = P.subgraph u ∧
          (∀ x, dist (W x) x ≤ M*c) ∧
          (∀ x y, dist (W x) (W y) ≤ 2*dist x y) ∧
          (∀ x y, dist (W.symm x) (W.symm y) ≤ 2*dist x y) ∧
          EqOn W F (P.subgraph h) := by
  letI : NeZero d := ⟨hd.ne'⟩
  obtain ⟨B,hB,hext⟩ := exists_bounded_lipschitz_extension_constant (E := E d)
  let M := (B : ℝ)*K
  have hM : 0 < M := mul_pos (show 0 < (B : ℝ) from hB) hK
  refine ⟨(1/2)/M,M,div_pos (by norm_num) hM,hM,?_⟩
  intro r c hr ha hc h u F him hmove hres R t hR ht hct
  obtain ⟨Z,hs,hout,hv,hl⟩ := extend_outside hR ht (mul_nonneg hK.le hc)
    (mul_nonneg hK.le hr) (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hct hK.le) F hmove hres
  let S := P.subgraph h ∪ (ball 0 (R+t))ᶜ
  let g : E d → E d := fun x => Z x-x
  let b : ℝ≥0 := ⟨K*r,mul_nonneg hK.le hr⟩
  let m : ℝ≥0 := ⟨K*c,mul_nonneg hK.le hc⟩
  have hlip : LipschitzOnWith b g S := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    exact hl x hx y hy
  have hnorm : ∀ x ∈ S, ‖g x‖ ≤ (m : ℝ) := by
    intro x hx
    simpa only [dist_eq_norm] using! hv x hx
  obtain ⟨e,heq,he,hebound⟩ := hext S g b m hlip hnorm
  have hhalf : LipschitzWith (1/2 : ℝ≥0) e := by
    apply he.weaken
    change ((B*b : ℝ≥0) : ℝ) ≤ ((1/2 : ℝ≥0) : ℝ)
    rw [NNReal.coe_mul,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
    change (B : ℝ)*(K*r) ≤ 1/2
    rw [← mul_assoc,mul_comm _ r]
    exact (le_div_iff₀ hM).mp ha
  obtain ⟨W,hW,hforward,hback⟩ :=
    RitzMain.Geometry.Collar.exists_halfLipschitz_ambientHomeomorph hhalf
  have hagree (x : E d) (hx : x ∈ P.subgraph h) : W x = F x := by
    rw [hW,heq (Or.inl hx)]
    dsimp only [g]
    rw [hs hx]
    abel
  refine ⟨W,?_,?_,?_,?_,?_,by intro x hx; exact hagree x hx⟩
  · intro x hx
    rw [hW,heq (Or.inr hx)]
    simp only [g,hout hx,id_eq,sub_self,add_zero]
  · rw [← him]
    apply Set.Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,(hagree x hx).symm⟩
    · rintro _ ⟨x,hx,rfl⟩
      exact ⟨x,hx,hagree x hx⟩
  · intro x
    rw [dist_eq_norm,hW,add_sub_cancel_left]
    apply (hebound x).trans_eq
    rw [NNReal.coe_mul]
    exact (mul_assoc (B : ℝ) K c).symm
  · intro x y
    have h₂ : LipschitzWith (2 : ℝ≥0) W := hforward.weaken (by
      rw [← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat]
      norm_num)
    simpa only [NNReal.coe_ofNat] using h₂.dist_le_mul x y
  · intro x y
    simpa only [NNReal.coe_ofNat] using hback.dist_le_mul x y

end RitzPk.Completion.Public.FixedFlowHeight
