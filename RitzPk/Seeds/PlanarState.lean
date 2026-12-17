import RitzPk.Response.QuadraticMinimization
import RitzPk.Polynomial.BoundaryCoefficients

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set MeasureTheory
open scoped BigOperators Topology

def linePoint (t : ℝ) : E 1 := WithLp.toLp 2 (fun _ : Fin 1 => t)

def lineValue {k : ℕ} (p : totalDegreeSpace 1 k) (t : ℝ) : ℝ := p.val (linePoint t)

def lineEval (k : ℕ) (t : ℝ) : totalDegreeSpace 1 k →ₗ[ℝ] ℝ where
  toFun p := lineValue p t
  map_add' p q := rfl
  map_smul' r p := rfl

def lineAnchor (k : ℕ) (t : ℝ) := (lineEval k t).ker
abbrev PlanarState (k : ℕ) (α : ℝ) :=
  lineAnchor k α × lineAnchor k 1 × lineAnchor k 0 × endpointZeroBlock k (linePoint 0) (linePoint 1)

/-- The top coefficient of the complete degree ≤k polynomial in one
variable, via the unique actual polynomial coefficient equivalence. -/
def lineTopCoefficient (k : ℕ) (p : totalDegreeSpace 1 k) : ℝ :=
  (polynomialEvalEquiv 1 k).symm p (exponentOfNat (fun _ : Fin 1 => k) (by simp))

def stripCoefficient (k : ℕ) : ℝ := (k+1:ℝ)/((k:ℝ)*(2*(k:ℝ)+1)*(Nat.choose (2*k) k : ℝ)^2)

def stripPair (k : ℕ) (p q : totalDegreeSpace 1 k) : ℝ :=
  (∫ t in (0:ℝ)..1, lineValue p t * lineValue q t) +
    stripCoefficient k * lineTopCoefficient k p * lineTopCoefficient k q

/-- P31's constants, before choosing any collapsing physical widths. -/
def planarA (α : ℝ) : ℝ := 10/(9*α)
def planarB (α : ℝ) : ℝ := 10/(9*(2/3-α))
def planarC (α : ℝ) : ℝ := planarA α+planarB α

theorem planar_coefficients (α : ℝ) (hα : 0 < α) (hα' : α < 2/3) :
    0 < planarA α ∧ 0 < planarB α ∧ 0 < planarC α ∧
    planarB α/planarC α = 3*α/2 ∧ planarA α*planarB α/planarC α = 5/3 := by
  have ha : 0 < planarA α := div_pos (by norm_num) (by linarith)
  have hb : 0 < planarB α := div_pos (by norm_num) (by linarith)
  have hc : 0 < planarC α := add_pos ha hb
  have hden : 2 - α * 3 ≠ 0 := by linarith
  refine ⟨ha,hb,hc,?_,?_⟩
  · apply (div_eq_iff hc.ne').2
    unfold planarC planarA planarB
    field_simp [ne_of_gt hα,ne_of_gt (sub_pos.mpr hα'),hden] <;> try field_simp [hden]
    ring_nf
    linear_combination inv_mul_cancel₀ hden
  · apply (div_eq_iff hc.ne').2
    unfold planarC planarA planarB
    field_simp [ne_of_gt hα,ne_of_gt (sub_pos.mpr hα'),hden] <;> try field_simp [hden]
    ring

/-- Abstract exact square identity used after the attained physical
Bellman limit has been constructed. `P` and the control feedback are not
claimed to be produced by this algebraic lemma. -/
theorem value_square_stationary {X U : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup U] [Module ℝ U]
    (P : RealAction X) (R : RealAction U) (A : Module.End ℝ X) (B : U →ₗ[ℝ] X)
    (K : X →ₗ[ℝ] U) (q : X → U → ℝ) (hR : actionPSD R)
    (hsquare : ∀ x u, q x u+2*P x (A x+B u)=R (u-K x) (u-K x)) (x : X) :
    q x (K x)+2*P x (A x+B (K x)) = 0 ∧
    ∀ u, 0 ≤ q x u+2*P x (A x+B u) := by
  constructor
  · rw [hsquare,sub_self]; simp
  · intro u; rw [hsquare]; exact hR _

/-- Finite positive geometry must follow from the *same* selected
subsequence and the full negative trace defect, not from an abstract
matrix with no physical origin. This scalar consequence is reusable. -/
theorem eventual_negative_trace_defect (s : ℕ → ℝ) (b δ : ℝ) (hb : 0 < b) (hδ : 0 < δ)
    (h : Filter.Tendsto s Filter.atTop (𝓝 (-δ*b/3))) : ∀ᶠ j in Filter.atTop, s j < 0 := by
  exact h.eventually (gt_mem_nhds (by nlinarith [mul_pos hδ hb] : -δ*b/3 < 0))

-- Remaining producer for d=2: 18-triangle embedding; matched cap and
-- collar; full trace dimension 4k-1; exact strip/Legendre calibration;
-- complete diagonal recovery, coercive controls and penalty elimination;
-- actual cap subsequence and stable reconstruction; receiver and mixed
-- column; O(η) bias at η selection, then ζ, then ε; actual trace/root
-- factorization and positive finite member. See the gate ledger.
end RitzPk
