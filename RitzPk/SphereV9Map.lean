import RitzPk.SphereV9Skin
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace RitzPk.FitV9.Shell.Radial
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion Completion.Geometry Completion.Public Presentation
open RitzMain.Geometry.AffineInterpolation RitzMain.Geometry.OrderedRefinement
open scoped Classical Topology RealInnerProductSpace NNReal ContDiff
variable {d : ℕ}
local notation "P" => Fin d → ℝ
local notation "Perm" => Equiv.Perm (Fin d)

def plane (d : ℕ) : Param d →ᵃ[ℝ] E d :=
  (2:ℝ) • ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap.comp (decode d)).toAffineMap +
    AffineMap.const ℝ (Param d) (WithLp.toLp 2 (fun _ : Fin d => (-1:ℝ)))

theorem coord (t : Param d) (i : Fin d) : plane d t i = 2 * decode d t i - 1 := by
  change (2:ℝ)*decode d t i + -1 = _
  ring

def proj (x : E d) := ((d+3:ℝ)/‖x‖) • x

theorem proj_sphere {x : E d} (hx : x ∈ skin d) : proj x ∈ sphere 0 (d+3:ℝ) := by
  have h := norm_pos_iff.mpr (skin_ne hx)
  rw [mem_sphere,dist_zero_right,proj,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (d+3:ℝ)/‖x‖),
    div_mul_cancel₀ _ h.ne']

theorem proj_inj : InjOn proj (skin d) := by
  have le (x y : E d) (hx : x ∈ skin d) (hy : y ∈ skin d) (h : proj x = proj y) :
      (d+3:ℝ)/‖x‖ ≤ (d+3:ℝ)/‖y‖ := by
    obtain ⟨i,hi⟩ := hx.2
    have he := congrArg (fun z : E d => |z i|) h
    change |(d+3:ℝ)/‖x‖*x i| = |(d+3:ℝ)/‖y‖*y i| at he
    rw [abs_mul,abs_mul,hi,mul_one,abs_of_nonneg (by positivity : 0 ≤ (d+3:ℝ)/‖x‖),
      abs_of_nonneg (by positivity : 0 ≤ (d+3:ℝ)/‖y‖)] at he
    exact he.le.trans (mul_le_of_le_one_right (by positivity) (hy.1 i))
  intro x hx y hy h
  have he := le_antisymm (le x y hx hy h) (le y x hy hx h.symm)
  have hp := norm_pos_iff.mpr (skin_ne hy)
  unfold proj at h
  rw [he] at h
  exact smul_right_injective _ (by positivity : (d+3:ℝ)/‖y‖ ≠ 0) h

theorem proj_surj [NeZero d] {x : E d} (hx : x ∈ sphere 0 (d+3:ℝ)) :
    ∃ y ∈ skin d, proj y = x := by
  rw [mem_sphere,dist_zero_right] at hx
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |x j|) Finset.univ_nonempty
  have hp : 0 < |x i| := by
    by_contra! h
    have he : x = 0 := by
      ext j
      exact abs_nonpos_iff.mp ((hi j (Finset.mem_univ _)).trans h)
    rw [he,norm_zero] at hx
    linarith
  refine ⟨|x i|⁻¹ • x,⟨fun j => ?_,i,?_⟩,?_⟩
  · change abs (|x i|⁻¹*x j) ≤ 1
    rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_le_iff₀ hp,mul_one]
    exact hi _ (Finset.mem_univ _)
  · change abs (|x i|⁻¹*x i) = 1
    rw [abs_mul,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
  rw [proj,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),hx,smul_smul,
    show (d+3:ℝ)/(|x i|⁻¹*(d+3))*|x i|⁻¹ = 1 by field_simp,one_smul]

theorem plane_skin [NeZero d] {o : Bool} {σ : Perm} {u : Bool} {t : Param d}
    (ht : t ∈ face (wall o σ u)) : plane d t ∈ skin d := by
  have hm := sorted (face_mono (Finset.erase_subset _ _) ht)
  obtain ⟨i,c,hc,h⟩ := bit (σ := σ) (u := u) (o := o)
  refine ⟨fun j => ?_,i,?_⟩
  · rw [coord,abs_le]
    constructor <;> linarith [(hm.1 j).1,(hm.1 j).2]
  rw [coord,h _ ht]
  rcases hc with rfl|rfl <;> norm_num

theorem plane_surj (o : Bool) {x : E d} (hx : x ∈ skin d) :
    ∃ (σ : Perm) (u : Bool) (t : Param d), t ∈ face (wall o σ u) ∧ plane d t = x := by
  obtain ⟨i,hi⟩ := hx.2
  obtain ⟨σ,u,t,ht,he⟩ := covers o (fun j => (x j+1)/2)
    (fun j => by constructor <;> linarith [(abs_le.mp (hx.1 j)).1,(abs_le.mp (hx.1 j)).2])
    ⟨i,by rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hi with a|a <;> simp [a]⟩
  refine ⟨σ,u,t,ht,?_⟩
  ext j
  rw [coord,he]
  ring

end RitzPk.FitV9.Shell.Radial
end
