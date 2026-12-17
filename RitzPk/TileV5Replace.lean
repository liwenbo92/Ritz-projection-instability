import RitzPk.TileV5Star
import Mathlib.Tactic
import RitzPk.ShellV5Family
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace RitzPk.CornerV5.Placing
open Finset RitzMain.Geometry.Collar
open scoped Classical Topology
variable {m : ℕ}
local notation "D" => Fin (m+2)
local notation "V" => EuclideanSpace ℝ D
local notation "J" => Option (Option (Fin (m+1)))

open RitzMain.Analysis.Sobolev RitzMain.Geometry MeasureTheory Filter
variable {ε : ℝ}

local notation "C" => _root_.Geometry.SimplicialComplex ℝ V
variable {r : ℝ} {K L : _root_.Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin (m+2)))}

open RitzMain.Analysis.ScaleSelection
open scoped Pointwise
variable {a b κ : ℝ}

open Completion.Inputs Completion.AffineInsertionScale
open scoped Distributions
variable {n : ℕ} {he : 0 < ε} {hu : ε ≤ 11/32}
variable {M : BoundaryFittedMesh (box (m+2))}
local notation "F" => simplicialFullPk (box (m+2)) 1 M.complex
local notation "valP" => rep (box_bounded (m+2)) M

theorem replace (hm : 0 < m) (hr : 0 < r) (hl : r ≤ 1)
    (hh : Hosts (unit (stack m he hu n)) M.complex r)
    (v : F) (a : ℕ → ℝ) (ha : a 0 = valP v (path m r 0)) :
    ∃ w : F, valP w (path m r 0) = a 0 ∧
      H01_dirichlet _ w.val w.val - H01_dirichlet _ v.val v.val =
        r^m * ((shellForm m he hu).chain ((1/16:ℝ)^m) (capEnergy m) n a -
          (shellForm m he hu).chain ((1/16:ℝ)^m) (capEnergy m) n
            (fun i => valP v (path m r i))) := by
  let X := path m r
  let S := X '' Set.Ioc 0 n
  let U := r • (cavity m : Set V)
  have hU : U ⊆ box (m+2) := by
    rintro _ ⟨z,hz,rfl⟩
    exact box_scale hr hl _ (cavity_box m hz)
  have hme : MeasurableSet U := ((cavity m).isOpen.smul₀ hr.ne').measurableSet
  have hS : S ⊆ box (m+2) := by
    rintro _ ⟨i,_,rfl⟩
    exact path_inside m hr hl i
  have hi : Function.Injective X := path_inj m hr
  have hzero : X 0 ∉ S := by
    rintro ⟨i,hi',h⟩
    exact hi'.1.ne' (hi h)
  obtain ⟨w,hw,hg⟩ := replace_nodes (box_bounded _) M v S hS
    (fun x => a (Function.invFun X x))
  have hval (i : ℕ) (hi' : i ≤ n) : valP w (X i) = a i := by
    obtain ⟨t,ht⟩ := path_cell hm hh hr hl i hi'
    rw [hw t _ ht]
    by_cases h : i = 0
    · subst i; rw [if_neg hzero,ha]
    rw [if_pos (show X i ∈ S from ⟨i,⟨Nat.pos_of_ne_zero h,hi'⟩,rfl⟩),Function.leftInverse_invFun hi i]
  have hlocal (t : simplicialTopCells M.complex) (ht : ¬ Disjoint (t.val : Set V) S) :
      interior (simplicialTopCellHull M.complex t) ⊆ U := by
    obtain ⟨x,hx,i,hi',rfl⟩ := Set.not_disjoint_iff.mp ht
    exact tail_star hh hr t hi'.1 hx
  have hE (f : F) : region f.val U = r^m * (shellForm m he hu).chain
      ((1/16:ℝ)^m) (capEnergy m) n (fun i => valP f (X i)) :=
    weak_stack hm he hu n M (box_bounded _) hr (inner_included _ hh) hU
      (fun _ hx i => (hx i).1) f
  refine ⟨w,hval 0 (Nat.zero_le _),?_⟩
  rw [region_change M hme hU hlocal v w (fun t ht => (hg t ht).2),
    hE w,hE v,chain_congr _ _ _ n _ a hval,mul_sub]

end RitzPk.CornerV5.Placing
