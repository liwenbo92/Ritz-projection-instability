import RitzPk.CornerV5Fill
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Finset
namespace RitzPk.CornerV5
variable {m : ℕ}

open Weights

def chart (m : ℕ) : (((Fin (m+1)) → ℝ) × ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin (m+2))) where
  toFun p := WithLp.toLp 2 (Fin.cons (p.1 0/2+p.2)
    (Fin.cons (p.1 0/2-p.2) (fun j : Fin m => p.1 j.succ)))
  map_add' p q := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
      simp [Fin.cons_zero,Fin.cons_succ] <;> ring
  map_smul' c p := by
    ext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i <;>
      simp [Fin.cons_zero,Fin.cons_succ] <;> ring

theorem chart_inj (m : ℕ) : Function.Injective (chart m) := by
  intro p q h
  have h₁ := congrArg (fun x : (EuclideanSpace ℝ (Fin (m+2))) => x 0) h
  have h₂ := congrArg (fun x : (EuclideanSpace ℝ (Fin (m+2))) => x (Fin.succ (0:(Fin (m+1))))) h
  simp [chart] at h₁ h₂
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · linarith
    have h₃ := congrArg (fun x : (EuclideanSpace ℝ (Fin (m+2))) => x j.succ.succ) h
    simpa [chart] using h₃
  linarith

def top (m : ℕ) := chart m ((fun _ => 1/((m:ℝ)+1)),0)
def bot (m : ℕ) := (1/16:ℝ) • top m
def mid (ε : ℝ) (i : (Fin (m+1))) : (EuclideanSpace ℝ (Fin (m+2))) :=
  chart m ((fun j => if i = j then 11/16 else 0),if i = 0 then ε else 0)
def point (ε : ℝ) (u : Weights m) := chart m (u.proj, ε*u.w 0)

theorem point_eq (ε : ℝ) (u : Weights m) :
    point ε u = u.a • top m + u.b • bot m + ∑ i, u.w i • mid ε i := by
  unfold point bot top mid
  simp only [← map_smul,← map_sum,← map_add]
  congr 1
  apply Prod.ext
  · funext i
    simp [proj,Prod.fst_sum,Finset.sum_apply,mul_ite]
    ring
  simp [Prod.snd_sum,mul_comm]

theorem point_inj {ε : ℝ} (hε : 0 < ε) {u v : Weights m}
    (hu : u.valid) (hv : v.valid) (he : point ε u = point ε v) : u = v := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (chart_inj _ he)
  exact same hu hv h₁ (mul_left_cancel₀ hε.ne' h₂)

end RitzPk.CornerV5
