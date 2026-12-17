import RitzPk.ObstacleWidth
noncomputable section
set_option autoImplicit false

namespace RitzPk.Obstacle
open Set Metric RitzMain.Analysis.Sobolev RitzMain.Geometry ResolvedDomain
open scoped Classical Topology

variable {d : ℕ} {D : TopologicalSpace.Opens (E d)}

theorem strip_shift (v₀ : E d) {V : Set (E d)} (hv : V.Nonempty)
    (i j : Fin d) (hij : i ≠ j) (u w : ℝ)
    (h : ∀ x ∈ V, |(x i-v₀ i) - u * (x j-v₀ j)| ≤ w) :
    physicalInradius (convexHull ℝ V) ≤ w := by
  have hc : Convex ℝ {x : E d | |(x i-v₀ i) - u * (x j-v₀ j)| ≤ w} := by
    intro x hx y hy a b ha hb hab
    change |(x i-v₀ i) - u * (x j-v₀ j)| ≤ w at hx
    change |(y i-v₀ i) - u * (y j-v₀ j)| ≤ w at hy
    change |((a • x + b • y) i-v₀ i) - u * ((a • x + b • y) j-v₀ j)| ≤ w
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [show a*x i+b*y i-v₀ i-u*(a*x j+b*y j-v₀ j) = a*((x i-v₀ i)-u*(x j-v₀ j))+b*((y i-v₀ i)-u*(y j-v₀ j)) by linear_combination (v₀ i - u*v₀ j) * hab]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
    exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
      (mul_le_mul_of_nonneg_left hy hb)).trans_eq (by rw [← add_mul,hab,one_mul])
  have hcv := convexHull_min (show V ⊆ {x : E d | |(x i-v₀ i) - u * (x j-v₀ j)| ≤ w} from fun x => h x) hc
  apply csSup_le (inscribedRadii_nonempty (convexHull_nonempty_iff.mpr hv))
  rintro r ⟨hr,c,hc'⟩
  let v : E d := EuclideanSpace.single i r
  have hn : ‖v‖ = r := by simp [v, abs_of_nonneg hr]
  have hu := abs_le.mp (show |((c+v) i-v₀ i)-u*((c+v) j-v₀ j)| ≤ w from
    hcv (hc' (show c+v ∈ closedBall c r by simp [mem_closedBall,dist_eq_norm,hn])))
  have hl := abs_le.mp (show |((c-v) i-v₀ i)-u*((c-v) j-v₀ j)| ≤ w from
    hcv (hc' (show c-v ∈ closedBall c r by simp [mem_closedBall,hn])))
  simp [v,hij.symm] at hu hl
  linarith

theorem strip_pair_shift (v₀ : E d) {s : Finset (E d)} (z : E d)
    {i j : Fin d} (hij : i ≠ j) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ x ∈ s, |(x i-v₀ i)| ≤ w ∧ |(x j-v₀ j)| ≤ w) :
    physicalInradius (convexHull ℝ (insert z (s : Set (E d)))) ≤ 2*w := by
  suffices hb : ∀ p q : Fin d, p ≠ q → |(z p-v₀ p)| ≤ |(z q-v₀ q)| →
      (∀ x ∈ s, |(x p-v₀ p)| ≤ w ∧ |(x q-v₀ q)| ≤ w) →
      physicalInradius (convexHull ℝ (insert z (s : Set (E d)))) ≤ 2*w by
    rcases le_total |(z i-v₀ i)| |(z j-v₀ j)| with hle|hle
    · exact hb i j hij hle h
    · exact hb j i hij.symm hle (fun x hx => (h x hx).symm)
  intro p q hpq hz hs
  have hz' : |(z p-v₀ p)/(z q-v₀ q)| ≤ 1 := by
    by_cases hq : (z q-v₀ q) = 0
    · simp [hq]
    rw [abs_div]
    exact (div_le_one (abs_pos.mpr hq)).mpr hz
  apply strip_shift v₀ (insert_nonempty _ _) p q hpq ((z p-v₀ p)/(z q-v₀ q))
  intro x hx
  rcases hx with rfl|hx
  · by_cases hq : (x q-v₀ q) = 0
    · rw [hq,abs_zero] at hz
      simpa [hq] using hz.trans (by positivity : (0:ℝ) ≤ 2*w)
    rw [div_mul_cancel₀ _ hq,sub_self,abs_zero]
    positivity
  · apply (abs_sub _ _).trans
    rw [abs_mul,two_mul]
    exact add_le_add (hs x hx).1 ((mul_le_of_le_one_left (abs_nonneg _) hz').trans (hs x hx).2)

theorem radius_on_face_shift (v₀ : E d) (M : BoundaryFittedMesh D)
    (hne : (D : Set (E d)).Nonempty) {κ : ℝ} (hk : 0 < κ)
    (hs : M.ShapeBound κ) {f : Finset (E d)} (hf : f ∈ M.complex.faces) (hc : f.card = d)
    {i j : Fin d} (hij : i ≠ j) {w : ℝ} (hw : 0 ≤ w)
    (h : ∀ x ∈ f, |(x i-v₀ i)| ≤ w ∧ |(x j-v₀ j)| ≤ w) :
    M.minDiameter ≤ κ * (2*w) := by
  obtain ⟨t,ht⟩ := face_in_topCell M hf
  have hst : f ⊂ t.val := ⟨ht,fun he => by
    have := Finset.card_le_card he
    rw [t.property.2,hc] at this
    omega⟩
  obtain ⟨z,hz,hzf⟩ := Finset.exists_of_ssubset hst
  have heq : insert z f = t.val := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hz ht) (by rw [Finset.card_insert_of_notMem hzf,t.property.2,hc])
  have hh := strip_pair_shift v₀ z hij hw h
  rw [← Finset.coe_insert,heq] at hh
  exact ((M.minDiameter_isLeast hne).2 (mem_range_self t)).trans
    (((div_le_iff₀ (hs t).1).mp (hs t).2).trans (mul_le_mul_of_nonneg_left hh hk.le))

end RitzPk.Obstacle
