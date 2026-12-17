import RitzPk.Completion.HighDim.Coordinates
import RitzPk.Seeds.CompressionPartition

noncomputable section
set_option autoImplicit false

namespace RitzPk.AffineExpressions
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem Expr.eval_continuous (e : Expr E) : Continuous e.eval := by
  induction e with
  | leaf a => exact a.lin.continuous.add continuous_const
  | add a b ha hb => exact ha.add hb
  | scale r a ha => exact continuous_const.mul ha
  | minimum a b ha hb => exact ha.min hb
  | maximum a b ha hb => exact ha.max hb

/-- Clip `f` to the interval centred at `g` with radius `b`. -/
def intervalClip (f g b : ℝ) : ℝ := max (g-b) (min f (g+b))

theorem intervalClip_zero (f g : ℝ) : intervalClip f g 0=g := by
  simp only [intervalClip,sub_zero,add_zero]
  exact max_eq_left (min_le_right _ _)

theorem intervalClip_self (f b : ℝ) (hb : 0 ≤ b) : intervalClip f f b=f := by
  rw [intervalClip,min_eq_left (by linarith),max_eq_right (by linarith)]

theorem intervalClip_eq_input {f g b : ℝ} (hlo : g-b ≤ f) (hhi : f ≤ g+b) :
    intervalClip f g b=f := by
  rw [intervalClip,min_eq_left hhi,max_eq_right hlo]

theorem intervalClip_wide {f g b : ℝ}
    (hf : f ∈ Icc (0 : ℝ) 1) (hg : g ∈ Icc (0 : ℝ) 1) (hb : 1 ≤ b) :
    intervalClip f g b=f :=
  intervalClip_eq_input (by linarith [hf.1,hg.2]) (by linarith [hf.2,hg.1])

theorem intervalClip_mem_unit {f g b : ℝ}
    (hf : f ∈ Icc (0 : ℝ) 1) (hg : g ∈ Icc (0 : ℝ) 1) (hb : 0 ≤ b) :
    intervalClip f g b ∈ Icc (0 : ℝ) 1 := by
  constructor
  · exact (le_min hf.1 (by linarith [hg.1])).trans (le_max_right _ _)
  · exact max_le (by linarith [hg.2]) ((min_le_left _ _).trans hf.2)

def Expr.intervalClip (f g b : Expr E) : Expr E :=
  .maximum (g.sub b) (.minimum f (.add g b))

@[simp] theorem Expr.intervalClip_eval (f g b : Expr E) (x : E) :
    (f.intervalClip g b).eval x=RitzPk.AffineExpressions.intervalClip (f.eval x) (g.eval x) (b.eval x) := by
  simp only [Expr.intervalClip,Expr.eval,Expr.sub_eval,RitzPk.AffineExpressions.intervalClip]

/-- The formula agrees at both original ridge break points. -/
theorem packet_ridge_eq_lattice (s : ℝ) :
    Completion.HighDim.PacketParameters.ridge s=max 0 (min 1 (1/2-s)) := by
  unfold Completion.HighDim.PacketParameters.ridge
  by_cases h₀ : s ≤ -1/2
  · rw [if_pos h₀,min_eq_left (by linarith),max_eq_right (by norm_num)]
  · rw [if_neg h₀]
    by_cases h₁ : s ≤ 1/2
    · rw [if_pos h₁,min_eq_right (by linarith),max_eq_right (by linarith)]
    · rw [if_neg h₁,min_eq_right (by linarith),max_eq_left (by linarith)]

theorem packet_ridge_mem_unit (s : ℝ) :
    Completion.HighDim.PacketParameters.ridge s ∈ Icc (0 : ℝ) 1 := by
  rw [packet_ridge_eq_lattice]
  exact ⟨le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

def Expr.packetRidge (s : Expr E) : Expr E :=
  .maximum (.const 0) (.minimum (.const 1) ((Expr.const (1/2)).sub s))

@[simp] theorem Expr.packetRidge_eval (s : Expr E) (x : E) :
    s.packetRidge.eval x=Completion.HighDim.PacketParameters.ridge (s.eval x) := by
  simp only [Expr.packetRidge,Expr.eval,Expr.const_eval,Expr.sub_eval,
    packet_ridge_eq_lattice]

end RitzPk.AffineExpressions
