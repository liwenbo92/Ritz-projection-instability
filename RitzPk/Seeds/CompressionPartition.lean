import RitzPk.Geometry.FiniteAffineExpressions
import RitzPk.Seeds.BoxBumps

/-! Actual affine expressions for the source thickness and normal
compression. Compare all branches before choosing h. The selected
polytopal arrangement works for every h simultaneously, and may refine
additional supplied supporting hyperplanes. The later common trace
triangulation, small stars, and shear are separate producers. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.AffineExpressions
open Set
open scoped BigOperators Classical
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Expr.const (a : ℝ) : Expr E := .leaf ⟨0,a⟩
def Expr.linear (a : E→L[ℝ] ℝ) : Expr E := .leaf ⟨a,0⟩
def Expr.sub (a b : Expr E) : Expr E := .add a (Expr.scale (-1) b)
def Expr.abs (a : Expr E) : Expr E := .maximum a (Expr.scale (-1) a)
def Expr.clamp (b s : Expr E) : Expr E := .maximum (Expr.scale (-1) b) (.minimum s b)
def Expr.tent (b s : Expr E) : Expr E := (Expr.scale 2 (b.clamp s)).sub ((Expr.scale 2 b).clamp s)

@[simp] theorem Expr.const_eval (a : ℝ) (x : E) : (Expr.const a).eval x=a := by simp [Expr.const,Expr.eval,Form.eval]
@[simp] theorem Expr.linear_eval (a : E→L[ℝ] ℝ) (x : E) : (Expr.linear a).eval x=a x := by simp [Expr.linear,Expr.eval,Form.eval]
@[simp] theorem Expr.sub_eval (a b : Expr E) (x : E) : (a.sub b).eval x=a.eval x-b.eval x := by simp [Expr.sub,Expr.eval]; ring
@[simp] theorem Expr.abs_eval (a : Expr E) (x : E) : a.abs.eval x=|a.eval x| := by
  by_cases h : 0≤a.eval x
  · simp [Expr.abs,Expr.eval,abs_of_nonneg h,max_eq_left (by linarith : -a.eval x≤a.eval x)]
  · have h' : a.eval x≤0:=le_of_not_ge h
    simp [Expr.abs,Expr.eval,abs_of_nonpos h',max_eq_right (by linarith : a.eval x≤ -a.eval x)]
@[simp] theorem Expr.clamp_eval (b s : Expr E) (x : E) :
    (b.clamp s).eval x=ScaleCompression.clamp (b.eval x) (s.eval x) := by
  simp [Expr.clamp,Expr.eval,ScaleCompression.clamp]
@[simp] theorem Expr.tent_eval (b s : Expr E) (x : E) :
    (b.tent s).eval x=ScaleCompression.tent (b.eval x) (s.eval x) := by
  simp [Expr.tent,ScaleCompression.tent,Expr.eval]

def Expr.maxZero : (n : ℕ) → (Fin n→Expr E) → Expr E
  | 0,_=>.const 0
  | n+1,f=>.maximum (Expr.maxZero n (fun i=>f i.castSucc)) (f (Fin.last n))

theorem Expr.maxZero_eval (n : ℕ) (f : Fin n→Expr E) (x : E) :
    (Expr.maxZero n f).eval x=PacketPacking.maxZero n (fun j=>(f j).eval x) := by
  induction n with
  | zero => simp [Expr.maxZero,PacketPacking.maxZero]
  | succ n ih => simp [Expr.maxZero,PacketPacking.maxZero,Expr.eval,ih]

def Expr.sum {ι : Type*} (I : Finset ι) (f : ι→Expr E) : Expr E :=
  I.toList.foldr (fun i a=>.add (f i) a) (Expr.const 0)

theorem Expr.sum_eval {ι : Type*} (I : Finset ι) (f : ι→Expr E) (x : E) :
    (Expr.sum I f).eval x=∑ i∈I,(f i).eval x := by
  have h (L : List ι) : (L.foldr (fun i a=>Expr.add (f i) a) (Expr.const 0)).eval x=
      (L.map (fun i=>(f i).eval x)).sum := by
    induction L with
    | nil => simp
    | cons a L ih => simp [Expr.eval,ih]
  rw [Expr.sum,h]
  simp

end RitzPk.AffineExpressions

namespace RitzPk.PacketPacking
open Set AffineExpressions
open scoped BigOperators Classical

/-- Product coordinates here are used for affine geometry, not as a
replacement physical energy norm. -/
abbrev Z (p : ℕ) := Fin (p+1)→ℝ
abbrev Ambient (p : ℕ) := Z p × ℝ

def zCoord (p : ℕ) (j : Fin (p+1)) : Expr (Ambient p) :=
  .linear ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (Z p) ℝ))
def sCoord (p : ℕ) : Expr (Ambient p) := .linear (ContinuousLinearMap.snd ℝ (Z p) ℝ)

@[simp] theorem zCoord_eval (p : ℕ) (j : Fin (p+1)) (x : Ambient p) : (zCoord p j).eval x=x.1 j := by simp [zCoord]
@[simp] theorem sCoord_eval (p : ℕ) (x : Ambient p) : (sCoord p).eval x=x.2 := by simp [sCoord]

def boxExcessExpr (p M : ℕ) (i : Fin (childCount p M)) : Expr (Ambient p) :=
  Expr.maxZero (p+1) (fun j=>((zCoord p j).sub (Expr.const (if j=0 then center p M i else 0))).abs.sub
    (Expr.const (projectedWidth p M j)))

theorem boxExcessExpr_eval (p M : ℕ) (i : Fin (childCount p M)) (x : Ambient p) :
    (boxExcessExpr p M i).eval x=boxExcess p M i x.1 := by
  simp [boxExcessExpr,Expr.maxZero_eval,boxExcess]
  rfl

def bumpExpr (p M : ℕ) (i : Fin (childCount p M)) : Expr (Ambient p) :=
  .maximum (Expr.const 0) ((Expr.const 1).sub (Expr.scale ((2*scale M)⁻¹) (boxExcessExpr p M i)))

theorem bumpExpr_eval (p M : ℕ) (i : Fin (childCount p M)) (x : Ambient p) :
    (bumpExpr p M i).eval x=bump p M i x.1 := by
  simp [bumpExpr,Expr.eval,boxExcessExpr_eval,bump,div_eq_mul_inv,mul_comm]

def packedThicknessExpr (p M : ℕ) (a₀ : ℝ) : Expr (Ambient p) :=
  .scale a₀ ((Expr.const 1).sub (Expr.scale (1-scale M) (Expr.sum Finset.univ (bumpExpr p M))))

theorem packedThicknessExpr_eval (p M : ℕ) (a₀ : ℝ) (x : Ambient p) :
    (packedThicknessExpr p M a₀).eval x=packedThickness p M a₀ x.1 := by
  simp [packedThicknessExpr,Expr.eval,Expr.sum_eval,bumpExpr_eval,packedThickness,thickness]

/-- A rectangular outer taper with the literal max-norm excess. -/
def rootExcess (p : ℕ) (A : Z p) (z : Z p) := maxZero (p+1) (fun j=>|z j|-A j)
def rootBox (p : ℕ) (A : Z p) (r : ℝ) : Set (Z p) := {z | ∀ j,|z j|≤A j+r}

theorem rootExcess_le_iff (p : ℕ) (A : Z p) (z : Z p) (r : ℝ) (hr : 0≤r) :
    rootExcess p A z≤r ↔ z∈rootBox p A r := by
  constructor
  · intro h j
    exact sub_le_iff_le_add'.mp ((le_maxZero _ _ j).trans h)
  · intro h
    exact maxZero_le _ _ _ hr (fun j=>sub_le_iff_le_add'.mpr (h j))

def ambientRadius (p M : ℕ) (A : Z p) (a₀ r₀ : ℝ) (z : Z p) :=
  a₀*max 0 (1-rootExcess p A z/r₀)-a₀*(1-scale M)*∑ i,bump p M i z

def rootExcessExpr (p : ℕ) (A : Z p) : Expr (Ambient p) :=
  Expr.maxZero (p+1) (fun j=>(zCoord p j).abs.sub (Expr.const (A j)))

theorem rootExcessExpr_eval (p : ℕ) (A : Z p) (x : Ambient p) :
    (rootExcessExpr p A).eval x=rootExcess p A x.1 := by
  simp [rootExcessExpr,Expr.maxZero_eval,rootExcess]

def ambientRadiusExpr (p M : ℕ) (A : Z p) (a₀ r₀ : ℝ) : Expr (Ambient p) :=
  (Expr.scale a₀ (.maximum (Expr.const 0) ((Expr.const 1).sub (Expr.scale r₀⁻¹ (rootExcessExpr p A))))).sub
    (Expr.scale (a₀*(1-scale M)) (Expr.sum Finset.univ (bumpExpr p M)))

theorem ambientRadiusExpr_eval (p M : ℕ) (A : Z p) (a₀ r₀ : ℝ) (x : Ambient p) :
    (ambientRadiusExpr p M A a₀ r₀).eval x=ambientRadius p M A a₀ r₀ x.1 := by
  simp [ambientRadiusExpr,Expr.eval,rootExcessExpr_eval,Expr.sum_eval,bumpExpr_eval,
    ambientRadius,div_eq_mul_inv,mul_comm]

/-- Source ambient partition, for every compression parameter. The
actual map has affine first coordinate (the original projection) and
one affine second coordinate on each fixed closed cell. -/
theorem ambientCompression_partition (p M : ℕ) (A : Z p) (a₀ r₀ : ℝ)
    (extra : Finset (Form (Ambient p) × Form (Ambient p))) {P : Set (Ambient p)}
    (hP : ∃ V : Finset (Ambient p),convexHull ℝ (V:Set (Ambient p))=P) :
    ∃ C : Set (Set (Ambient p)),C.Finite ∧ ⋃₀ C=P ∧
      (∀ F∈C,F.Nonempty ∧ Convex ℝ F ∧ IsCompact F ∧
        ∃ V : Finset (Ambient p),convexHull ℝ (V:Set (Ambient p))=F) ∧
      (∀ F∈C,∀ G∈C,IsExposed ℝ F (F∩G) ∧ IsExposed ℝ G (F∩G)) ∧
      (∀ F∈C,∀ h : ℝ, ∃ a : Form (Ambient p),∀ x∈F,
        ScaleCompression.phi (ambientRadius p M A a₀ r₀ x.1) h x.2=a.eval x) ∧
      (∀ F∈C,∀ q∈extra,UniformComparison F q) := by
  let e:Expr (Ambient p):=(ambientRadiusExpr p M A a₀ r₀).tent (sCoord p)
  obtain ⟨C,hC,hcov,hcells,hinter,hpieces,hextra⟩:=simultaneous_partition (fun _ : Unit=>e) extra hP
  refine ⟨C,hC,hcov,hcells,hinter,?_,hextra⟩
  intro F hF h
  obtain ⟨a,_,ha⟩:=hpieces F hF ()
  let l : Form (Ambient p):=⟨ContinuousLinearMap.snd ℝ (Z p) ℝ,0⟩
  refine ⟨l.plus (a.scale (-(1-h))),?_⟩
  intro x hx
  have he:=ha x hx
  dsimp [e] at he
  rw [Expr.tent_eval,ambientRadiusExpr_eval,sCoord_eval] at he
  rw [ScaleCompression.phi,he,Form.plus_eval,Form.scale_eval]
  simp [l,Form.eval]; ring

end RitzPk.PacketPacking
