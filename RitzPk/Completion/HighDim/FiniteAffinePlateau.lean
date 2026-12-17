import RitzPk.Completion.HighDim.PacketTrialExpressions
import RitzPk.Completion.HighDim.FinitePolyhedralNeighborhoods

noncomputable section
set_option autoImplicit false

namespace RitzPk.PacketPacking
open Set Metric RitzPk.AffineExpressions
open RitzPk.Completion.PolyhedralNeighborhoods
open scoped Classical

def cubeDistanceExpr (p : ℕ) (c : Z p) : Expr (Ambient p) :=
  Expr.maxZero (p+1) (fun j => ((zCoord p j).sub (.const (c j))).abs)

theorem maxZero_abs_eq_dist (p : ℕ) (z c : Z p) :
    maxZero (p+1) (fun j => |z j-c j|)=dist z c := by
  rw [dist_eq_norm]
  apply le_antisymm
  · apply maxZero_le _ _ _ (norm_nonneg _)
    intro j
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using norm_le_pi_norm (z-c) j
  · apply (pi_norm_le_iff_of_nonneg (maxZero_nonneg _ _)).mpr
    intro j
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      le_maxZero (p+1) (fun j => |z j-c j|) j

@[simp] theorem cubeDistanceExpr_eval (p : ℕ) (c : Z p) (x : Ambient p) :
    (cubeDistanceExpr p c).eval x=dist x.1 c := by
  simp only [cubeDistanceExpr,Expr.maxZero_eval,Expr.abs_eval,Expr.sub_eval,
    zCoord_eval,Expr.const_eval,maxZero_abs_eq_dist]

def cubePlateau (p : ℕ) (c : Z p) (r : ℝ) (z : Z p) : ℝ :=
  max 0 (min 1 (2-dist z c/r))

def cubePlateauExpr (p : ℕ) (c : Z p) (r : ℝ) : Expr (Ambient p) :=
  .maximum (.const 0) (.minimum (.const 1)
    ((Expr.const 2).sub (.scale r⁻¹ (cubeDistanceExpr p c))))

@[simp] theorem cubePlateauExpr_eval (p : ℕ) (c : Z p) (r : ℝ) (x : Ambient p) :
    (cubePlateauExpr p c r).eval x=cubePlateau p c r x.1 := by
  simp [cubePlateauExpr,Expr.eval,cubePlateau,div_eq_mul_inv,mul_comm]

theorem cubePlateau_mem_unit (p : ℕ) (c : Z p) (r : ℝ) (z : Z p) :
    cubePlateau p c r z ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem cubePlateau_one {p : ℕ} {c z : Z p} {r : ℝ}
    (hr : 0 < r) (hz : dist z c ≤ r) : cubePlateau p c r z=1 := by
  have hdiv : dist z c/r ≤ 1 := (div_le_one hr).mpr hz
  rw [cubePlateau,min_eq_left (by linarith),max_eq_right zero_le_one]

theorem cubePlateau_pos_dist {p : ℕ} {c z : Z p} {r : ℝ}
    (hr : 0 < r) (hz : 0 < cubePlateau p c r z) : dist z c < 2*r := by
  have hmin : 0 < min 1 (2-dist z c/r) := by
    apply lt_of_not_ge
    intro h
    exact (not_lt_of_ge (max_le le_rfl h)) hz
  have hdiv : dist z c/r < 2 := by linarith [hmin.trans_le (min_le_right _ _)]
  exact (div_lt_iff₀ hr).mp hdiv

def finitePlateauExpr (p : ℕ) (S : Finset (Z p)) (r : ℝ) : Expr (Ambient p) :=
  Expr.maxZero (Fintype.card S) (fun j =>
    cubePlateauExpr p ((Fintype.equivFin S).symm j).val r)

def finitePlateau (p : ℕ) (S : Finset (Z p)) (r : ℝ) (z : Z p) : ℝ :=
  maxZero (Fintype.card S) (fun j =>
    cubePlateau p ((Fintype.equivFin S).symm j).val r z)

@[simp] theorem finitePlateauExpr_eval (p : ℕ) (S : Finset (Z p)) (r : ℝ)
    (x : Ambient p) : (finitePlateauExpr p S r).eval x=finitePlateau p S r x.1 := by
  simp only [finitePlateauExpr,Expr.maxZero_eval,cubePlateauExpr_eval,finitePlateau]

theorem finitePlateau_mem_unit (p : ℕ) (S : Finset (Z p)) (r : ℝ) (z : Z p) :
    finitePlateau p S r z ∈ Icc (0 : ℝ) 1 :=
  ⟨maxZero_nonneg _ _,maxZero_le _ _ _ zero_le_one
    (fun j => (cubePlateau_mem_unit p _ r z).2)⟩

theorem cubePlateau_le_finitePlateau {p : ℕ} (S : Finset (Z p)) (r : ℝ)
    (c : S) (z : Z p) : cubePlateau p c.val r z ≤ finitePlateau p S r z := by
  have h := le_maxZero (Fintype.card S)
    (fun j => cubePlateau p ((Fintype.equivFin S).symm j).val r z)
    ((Fintype.equivFin S) c)
  simpa only [finitePlateau,Equiv.symm_apply_apply] using h

theorem finitePlateau_one_on_cubes {p : ℕ} (S : Finset (Z p)) {r : ℝ}
    (hr : 0 < r) {z : Z p} (hz : z ∈ openCubes S r) : finitePlateau p S r z=1 := by
  obtain ⟨c,hc⟩ := mem_iUnion.mp hz
  apply le_antisymm (finitePlateau_mem_unit p S r z).2
  have h := cubePlateau_le_finitePlateau S r c z
  rwa [cubePlateau_one hr (mem_ball.mp hc).le] at h

theorem finitePlateau_pos_cube {p : ℕ} (S : Finset (Z p)) {r : ℝ}
    (hr : 0 < r) {z : Z p} (hz : 0 < finitePlateau p S r z) :
    ∃ c : S, dist z c.val < 2*r := by
  by_contra hn
  have hzero : finitePlateau p S r z ≤ 0 := by
    apply maxZero_le _ _ _ le_rfl
    intro j
    apply le_of_not_gt
    intro hp
    exact hn ⟨(Fintype.equivFin S).symm j,cubePlateau_pos_dist hr hp⟩
  exact (not_lt_of_ge hzero) hz

/-- A constructive finite-expression plateau, independent of the normal
coordinate.  Compactness chooses only finitely many actual cube centres. -/
theorem finite_affine_plateau_exists {p : ℕ} (K U : Set (Z p))
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ e : Expr (Ambient p), ∃ V : Set (Z p), IsOpen V ∧ K ⊆ V ∧
      (∀ z s t, e.eval (z,s)=e.eval (z,t)) ∧
      (∀ x, e.eval x ∈ Icc (0 : ℝ) 1) ∧
      (∀ z ∈ V, ∀ s, e.eval (z,s)=1) ∧
      (∀ x, 0 < e.eval x → x.1 ∈ U) := by
  obtain ⟨δ,hδ,hδU⟩ := hK.exists_cthickening_subset_open hU hKU
  let r := δ/4
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨S,hcentres,hcover⟩ := exists_finite_cube_cover hK hr
  refine ⟨finitePlateauExpr p S r,openCubes S r,openCubes_open S r,hcover,?_,?_,?_,?_⟩
  · intro z s t
    simp only [finitePlateauExpr_eval]
  · intro x
    rw [finitePlateauExpr_eval]
    exact finitePlateau_mem_unit p S r x.1
  · intro z hz s
    rw [finitePlateauExpr_eval]
    exact finitePlateau_one_on_cubes S hr hz
  · intro x hx
    rw [finitePlateauExpr_eval] at hx
    obtain ⟨c,hc⟩ := finitePlateau_pos_cube S hr hx
    apply hδU
    apply mem_cthickening_of_dist_le x.1 c.val δ K (hcentres c.val c.property)
    exact hc.le.trans (by dsimp [r]; linarith)

end RitzPk.PacketPacking
