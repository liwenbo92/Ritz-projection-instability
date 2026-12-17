import RitzPk.PresentationInverse
import RitzPk.Completion.HighDim.ResolvedCarrierMesh
import RitzPk.LabelExtensionGraph

/-!
# Affine expressions in auxiliary and physical coordinates

The inverse labels and the flattening of the boundary have finite affine
representatives on simultaneous sign cells. Their composition, too, has
a finite expression in the actual physical coordinates.
-/

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev Set Metric Filter
open scoped Topology NNReal Classical

variable {N d : ℕ}

open AffineExpressions Completion.HighDim.SourceRelative

abbrev Family (d N : ℕ) := Fin N → Expr (E d)
abbrev Tests (d : ℕ) := Finset (Form (E d) × Form (E d))

def val (e : Family d N) (x : E d) : E N := WithLp.toLp 2 (fun i => (e i).eval x)

theorem val_apply (e : Family d N) (x : E d) (i : Fin N) : val e x i = (e i).eval x := rfl

def pack (a : Fin N → Form (E d)) : E d →ᵃ[ℝ] E N where
  toFun x := WithLp.toLp 2 (fun i => (a i).eval x)
  linear := {
    toFun := fun x => WithLp.toLp 2 (fun i => (a i).lin x)
    map_add' := by
      intro x y
      ext i
      exact map_add (a i).lin x y
    map_smul' := by
      intro r x
      ext i
      exact map_smul (a i).lin r x }
  map_vadd' := by
    intro y x
    ext i
    change (a i).lin (x+y) + (a i).c = (a i).lin x + ((a i).lin y + (a i).c)
    rw [map_add,add_assoc]

def familyTests (e : Family d N) : Tests d := Finset.univ.biUnion (fun i => (e i).tests)

theorem affine_val (e : Family d N) {S : Set (E d)}
    (h : ∀ q ∈ familyTests e, UniformComparison S q) :
    ∃ A : E d →ᵃ[ℝ] E N, EqOn (val e) A S := by
  choose a _ ha using fun i => exists_piece_on (e i) S
    (fun q hq => h q (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hq⟩))
  refine ⟨pack a,?_⟩
  intro x hx
  ext i
  exact ha i x hx

def literal (r : ℝ) : Expr (E d) := .leaf ⟨0,r⟩

theorem literal_eval (r : ℝ) (x : E d) : (literal r).eval x = r := zero_add _

def coord (i : Fin d) : Expr (E d) := .leaf ⟨PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d => ℝ) i,0⟩

theorem coord_eval (i : Fin d) (x : E d) : (coord i).eval x = x i := add_zero _

theorem expr_sum {ι : Type*} (S : Finset ι) (e : ι → Expr (E d)) :
    ∃ a : Expr (E d), ∀ x, a.eval x = ∑ i ∈ S, (e i).eval x := by
  induction S using Finset.induction_on with
  | empty => exact ⟨literal 0,fun x => by rw [literal_eval,Finset.sum_empty]⟩
  | @insert i S hi ih =>
    obtain ⟨a,ha⟩ := ih
    exact ⟨.add (e i) a,fun x => by simp only [Expr.eval,ha,Finset.sum_insert hi]⟩

theorem expr_comp (e : Family d N) (b : Expr (E N)) :
    ∃ a : Expr (E d), ∀ x, a.eval x = b.eval (val e x) := by
  induction b with
  | leaf a =>
    obtain ⟨u,hu⟩ := expr_sum Finset.univ (fun i => Expr.scale (a.lin (vertex i)) (e i))
    refine ⟨.add u (literal a.c),fun x => ?_⟩
    simp only [Expr.eval,hu,literal_eval,Form.eval]
    congr 1
    conv_rhs => rw [← label_sum (val e x),map_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [map_smul,smul_eq_mul,val_apply,mul_comm]
  | add a b ia ib =>
    obtain ⟨u,hu⟩ := ia
    obtain ⟨v,hv⟩ := ib
    exact ⟨.add u v,fun x => by simp only [Expr.eval,hu,hv]⟩
  | scale r a ia =>
    obtain ⟨u,hu⟩ := ia
    exact ⟨.scale r u,fun x => by simp only [Expr.eval,hu]⟩
  | minimum a b ia ib =>
    obtain ⟨u,hu⟩ := ia
    obtain ⟨v,hv⟩ := ib
    exact ⟨.minimum u v,fun x => by simp only [Expr.eval,hu,hv]⟩
  | maximum a b ia ib =>
    obtain ⟨u,hu⟩ := ia
    obtain ⟨v,hv⟩ := ib
    exact ⟨.maximum u v,fun x => by simp only [Expr.eval,hu,hv]⟩

theorem family_comp {m : ℕ} (e : Family d N) (p : Family N m) :
    ∃ b : Family d m, val b = val p ∘ val e := by
  choose a ha using fun i => expr_comp e (p i)
  refine ⟨a,?_⟩
  funext x
  ext i
  exact ha i x

end RitzPk.Presentation
