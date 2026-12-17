import RitzPk.Interface.PatchEnergyAction
import RitzPk.Response.RelativeConvergence

/-! Full trace and common-constant gauge. The gauge is an explicit
splitting of the full matched field; it does not remove independent child
constants, polynomial bubbles or other trace modes. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set
variable {d : ℕ} {ι : Type*} [Fintype ι]
variable (degree : ι → ℕ) (cells : ι → Set (E d))

def constantMatched : ℝ →ₗ[ℝ] matchedLocalPk degree cells where
  toFun c := ⟨fun i => ⟨fun _ => c,const_mem d (degree i) c⟩,by intro i j x hi hj; rfl⟩
  map_add' c a := by ext i x; rfl
  map_smul' r c := by ext i x; rfl

def matchedEvaluation (i : ι) (x : E d) : matchedLocalPk degree cells →ₗ[ℝ] ℝ where
  toFun p := (p.val i).val x
  map_add' p q := rfl
  map_smul' r p := rfl

@[simp] theorem matchedEvaluation_constant (i : ι) (x : E d) (c : ℝ) :
    matchedEvaluation degree cells i x (constantMatched degree cells c) = c := rfl

/-- The kernel of one evaluation is a representative of the quotient by
one common constant. The constant is restored explicitly by the inverse. -/
def fieldGauge (i : ι) (x : E d) : Submodule ℝ (matchedLocalPk degree cells) := LinearMap.ker (matchedEvaluation degree cells i x)
instance fieldGaugeAdd (i : ι) (x : E d) : AddCommGroup (fieldGauge degree cells i x) :=
  @Submodule.addCommGroup ℝ (matchedLocalPk degree cells) _ _ _ (fieldGauge degree cells i x)

def gaugeSplit (i : ι) (x : E d) : matchedLocalPk degree cells →ₗ[ℝ] fieldGauge degree cells i x where
  toFun p := ⟨p-constantMatched degree cells (matchedEvaluation degree cells i x p),by
    change matchedEvaluation degree cells i x _ = 0
    exact (map_sub (matchedEvaluation degree cells i x) p
      (constantMatched degree cells (matchedEvaluation degree cells i x p))).trans (sub_self _)⟩
  map_add' p q := by
    apply Subtype.ext
    rw [Submodule.coe_add]
    simp only [map_add]
    abel
  map_smul' r p := by
    apply Subtype.ext
    rw [Submodule.coe_smul]
    simp only [map_smul, RingHom.id_apply]
    exact (smul_sub r p (constantMatched degree cells (matchedEvaluation degree cells i x p))).symm

theorem gauge_reconstruct (i : ι) (x : E d) (p : matchedLocalPk degree cells) :
    (gaugeSplit degree cells i x p : matchedLocalPk degree cells) +
      constantMatched degree cells (matchedEvaluation degree cells i x p) = p := by
  change p-constantMatched degree cells (matchedEvaluation degree cells i x p)+_ = p
  abel

theorem gaugeSplit_constant (i : ι) (x : E d) (c : ℝ) :
    gaugeSplit degree cells i x (constantMatched degree cells c) = 0 := by
  apply Subtype.ext
  change constantMatched degree cells c - constantMatched degree cells c = 0
  exact sub_self (constantMatched degree cells c)

private theorem gauge_sub_swap {A : Type*} [AddCommGroup A] {a b c d : A}
    (h : a - b = c - d) : a - c = b - d := by
  rw [sub_eq_sub_iff_add_eq_add, add_comm b c]
  exact sub_eq_sub_iff_add_eq_add.mp h

theorem gaugeSplit_eq_iff_constant_difference (i : ι) (x : E d) (p q : matchedLocalPk degree cells) :
    gaugeSplit degree cells i x p = gaugeSplit degree cells i x q ↔
      ∃ c : ℝ, p-q = constantMatched degree cells c := by
  constructor
  · intro h
    refine ⟨matchedEvaluation degree cells i x p-matchedEvaluation degree cells i x q,?_⟩
    rw [map_sub (constantMatched degree cells)]
    have he := congrArg (fun u : fieldGauge degree cells i x => u.val) h
    change p - constantMatched degree cells (matchedEvaluation degree cells i x p) =
      q - constantMatched degree cells (matchedEvaluation degree cells i x q) at he
    exact gauge_sub_swap (A := ↥(matchedLocalPk degree cells)) he
  · rintro ⟨c,hc⟩
    have h := congrArg (gaugeSplit degree cells i x) hc
    exact sub_eq_zero.mp ((map_sub (gaugeSplit degree cells i x) p q).symm.trans
      (h.trans (gaugeSplit_constant degree cells i x c)))

def gaugeEnergy (hc : ∀ i, IsCompact (cells i)) (i : ι) (x : E d) : RealAction (fieldGauge degree cells i x) :=
  pullAction (matchedEnergyAction (degree := degree) hc) (fieldGauge degree cells i x).subtype

theorem gaugeEnergy_positive [Nonempty ι] (hc : ∀ i, IsCompact (cells i))
    (hne : ∀ i, (interior (cells i)).Nonempty)
    (hconn : ∀ i j : ι, Relation.ReflTransGen (fun i j => ∃ x, x ∈ cells i ∧ x ∈ cells j) i j)
    (i : ι) (x : E d) : actionPositive (gaugeEnergy degree cells hc i x) := by
  intro p hp
  change 0 < matchedEnergy (p : matchedLocalPk degree cells) (p : matchedLocalPk degree cells)
  apply lt_of_le_of_ne (matchedEnergy_self_nonneg _)
  intro hz
  obtain ⟨c,hcst⟩ := (matchedEnergy_kernel_constants hc hne hconn (p : matchedLocalPk degree cells)).mp hz.symm
  have hval : (p.val.val i).val x = 0 := p.property
  have hc0 : c = 0 := (hcst i x).symm.trans hval
  apply hp
  apply Subtype.ext
  ext j y
  exact (hcst j y).trans hc0

/-- Complete boundary trace by restriction of every matched field; no
boundary coordinate is chosen or excluded. A separate simultaneous
extension theorem must identify this range with all compatible boundary
polynomials on the prescribed faces. -/
def fullTrace (B : Set (E d)) (cellAt : B → ι) : matchedLocalPk degree cells →ₗ[ℝ] (B → ℝ) where
  toFun p x := (p.val (cellAt x)).val x.val
  map_add' p q := rfl
  map_smul' r p := rfl

def fullTraceRange (B : Set (E d)) (cellAt : B → ι) : Submodule ℝ (B → ℝ) :=
  (fullTrace degree cells B cellAt).range

theorem fullTrace_independent (B : Set (E d)) (f g : B → ι)
    (hf : ∀ x : B, x.val ∈ cells (f x)) (hg : ∀ x : B, x.val ∈ cells (g x)) :
    fullTrace degree cells B f = fullTrace degree cells B g := by
  ext p x
  exact p.property (f x) (g x) x.val (hf x) (hg x)
end RitzPk
