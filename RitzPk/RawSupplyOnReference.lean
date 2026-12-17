import RitzPk.RawSupplyRestore
import RitzPk.RawSupplyEndpoints

/-!
# Raw supply with polynomial charts specified only on reference cells

The original stage and its actual physical operator are retained even
when the stored extensions of the forward maps have no regularity.
-/

noncomputable section
set_option autoImplicit false

namespace RitzPk.RawSupply
open RitzMain.Analysis.Sobolev RitzMain.Geometry RitzMain.Analysis.ScaleSelection
open Completion Completion.Public Completion.Inputs Set Filter Metric MeasureTheory
open scoped Topology Distributions ENNReal

variable {d : ℕ} {O : TopologicalSpace.Opens (E d)}

/-- Unlike `Data`, only the restrictions of the stored maps have to
be polynomials, and the derivative bounds are imposed on the interiors. -/
structure OnReference (O : TopologicalSpace.Opens (E d)) where
  ambient : TopologicalSpace.Opens (E d)
  bounded : Bornology.IsBounded (ambient : Set (E d))
  domain : ℕ → TopologicalSpace.Opens (E d)
  mesh : ∀ m, MappedMesh (domain m)
  inside : ∀ᶠ m in atTop, domain m ≤ ambient
  exhaustive : ∀ K : Set (E d), IsCompact K → K ⊆ (O : Set (E d)) →
    ∀ᶠ m in atTop, K ⊆ (domain m : Set (E d))
  reference : AffineBasis (Fin (d+1)) ℝ (E d)
  q : ℕ
  q_pos : 1 ≤ q
  κ : ℝ
  κ_pos : 0 < κ
  C : ℕ → ℝ
  polynomial : ∀ᶠ m in atTop, ReferenceLevel (mesh m) reference κ q C
  ell : ℝ
  ell_pos : 0 < ell
  (lower upper : ℝ)
  lower_pos : 0 < lower
  upper_pos : 0 < upper
  sizes : ∀ᶠ m in atTop,
    lower * ell * dyadic m ≤ (mesh m).maxDiameter ∧
      (mesh m).maxDiameter ≤ upper * ell * dyadic m
  subpower : ∀ p : ℝ, 1 < p → ∃ a : ℝ, 0 < a ∧ ∀ᶠ m in atTop,
    a * ((mesh m).maxDiameter)^p ≤ (mesh m).minDiameter

namespace OnReference
variable (S : OnReference O)

def rep (m : ℕ) : ForwardRep (S.mesh m) := ForwardRep.choosePoly (S.mesh m) S.q

def data : Data O where
  ambient := S.ambient
  bounded := S.bounded
  domain := S.domain
  mesh m := (S.rep m).mesh
  inside := S.inside
  exhaustive := S.exhaustive
  reference := S.reference
  q := S.q
  q_pos := S.q_pos
  κ := S.κ
  κ_pos := S.κ_pos
  C := S.C
  polynomial := S.polynomial.mono fun _ h => h.realize
  ell := S.ell
  ell_pos := S.ell_pos
  lower := S.lower
  upper := S.upper
  lower_pos := S.lower_pos
  upper_pos := S.upper_pos
  sizes := S.sizes
  subpower := S.subpower

theorem originalInside : O ≤ S.ambient := S.data.originalInside

theorem chart (m : ℕ) (i : Fin (S.mesh m).n) :
    EqOn ((S.data.mesh m).T i).forward ((S.mesh m).T i).forward
      ((S.mesh m).T i).refCell := (S.rep m).agrees i

theorem stage (m k : ℕ) : (S.data.mesh m).pkStage k = (S.mesh m).pkStage k := rfl

theorem ritz (m k : ℕ) (hd : 2 ≤ d) :
    ((S.data.mesh m).pkStage k).ritz hd = ((S.mesh m).pkStage k).ritz hd := rfl

theorem original_approximation (hd : 0 < d) (k : ℕ) (hk : 1 ≤ k)
    (u : H01 O) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∃ hm : S.domain m ≤ S.ambient,
      ∃ v : extendedTrial (S.domain m) S.ambient hm ((S.mesh m).pkStage k).V,
        ‖H01_inclusion S.originalInside u - (v : H01 S.ambient)‖ < ε :=
  S.data.original_approximation hd k hk u ε hε

/-- The physical replacement of the original mesh, with every exterior
record restored. Operator equality holds for every solution degree. -/
def original (m : ℕ) (R : OneHostReplacement (S.data.mesh m)) :
    OneHostReplacement (S.mesh m) := (S.rep m).originalReplacement R

theorem original_stage (m : ℕ) (R : OneHostReplacement (S.data.mesh m)) (k : ℕ) :
    (S.original m R).mesh.pkStage k = R.mesh.pkStage k := rfl

theorem original_forward (m : ℕ) (R : OneHostReplacement (S.data.mesh m)) (i : Fin R.mesh.n) :
    EqOn ((S.original m R).mesh.T i).forward (R.mesh.T i).forward (R.mesh.T i).refCell :=
  ((S.rep m).restore R).agrees i

theorem original_jet (m : ℕ) (R : OneHostReplacement (S.data.mesh m))
    (j : ℕ) (i : Fin R.mesh.n) {x : E d} (hx : x ∈ interior (R.mesh.T i).refCell) :
    iteratedFDeriv ℝ j ((S.original m R).mesh.T i).forward x =
      iteratedFDeriv ℝ j (R.mesh.T i).forward x :=
  (((S.original_forward m R i).eventuallyEq_of_mem
    (mem_interior_iff_mem_nhds.mp hx)).iteratedFDeriv ℝ j).eq_of_nhds

/-- With arbitrary exterior values, the physical higher-derivative
estimate is asserted on each open interior. The corresponding closed
estimate holds for the polynomial representatives in `RawSupply.M04`. -/
theorem M04 (hd : 2 ≤ d) (hne : (O : Set (E d)).Nonempty) (k : ℕ) (hk : 1 ≤ k) :
    ∃ C : StructuralConstants d S.ambient, C.support ⊆ (O : Set (E d)) ∧
      ∃ factor : ℝ, 1 ≤ factor ∧ ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ F : StrongFamily S.ambient k hd .nonnegative C S.ell Λ ν,
        ∃ offset slope : ℕ, (S.data.plan (by omega)).shift ≤ offset ∧ 1 ≤ slope ∧
        ∃ R : ∀ J, OneHostReplacement (S.mesh (linearLevel offset slope J)),
          (∀ J, F.stage J = .mapped (S.domain (linearLevel offset slope J)) (R J).mesh) ∧
          (∀ J, (R J).mesh.PolynomialGeometryOn S.q) ∧
          (∀ j : ℕ, 2 ≤ j → j ≤ S.q → ∀ J i x,
            x ∈ interior ((R J).mesh.T i).refCell →
              ‖iteratedFDeriv ℝ j ((R J).mesh.T i).forward x‖ ≤
                factor * S.C j * (diam ((R J).mesh.T i).cell)^j) ∧
          (∀ u : H01 O, Tendsto (fun J => ‖H01_gradient S.ambient
            (H01_inclusion S.originalInside u -
              (F.stage J).ambientOperator S.ambient (F.inner J) hd
                (H01_inclusion S.originalInside u))‖) atTop (𝓝 0)) := by
  obtain ⟨C,hC,a,ha,h⟩ := RawSupply.M04 hd hne S.data k hk
  refine ⟨C,hC,a,ha,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,b,l,hb,hl,R,hF,hP,hj,hg⟩ := h Λ ν hΛ hν
  let R' (J : ℕ) := S.original (linearLevel b l J) (R J)
  obtain ⟨st,hi,w,ws,hs,hpos,hu,hshape,hmin,hgrade,hmax,L,hL,hlog,hw,hen,hpow⟩ := F
  have hs' : st = fun J => .mapped (S.domain (linearLevel b l J)) (R J).mesh := funext hF
  clear hF
  subst st
  let F' : StrongFamily S.ambient k hd .nonnegative C S.ell Λ ν :=
    ⟨fun J => .mapped (S.domain (linearLevel b l J)) (R' J).mesh,
      hi,w,ws,hs,hpos,hu,hshape,hmin,hgrade,hmax,L,hL,hlog,hw,hen,hpow⟩
  refine ⟨F',b,l,hb,hl,R',fun _ => rfl,?_,?_,hg⟩
  · intro J i t
    obtain ⟨p,hp,he⟩ := hP J i t
    refine ⟨p,hp,?_⟩
    intro x hx
    exact (congrArg (fun y : E d => y t) (S.original_forward _ (R J) i hx)).trans (he hx)
  · intro j hj2 hjq J i x hx
    rw [S.original_jet _ (R J) j i hx]
    exact hj j hj2 hjq J i x (interior_subset hx)

/-- The supplied catalogue may use only on-cell polynomials. -/
theorem I06 (hd : 3 ≤ d) (hne : (O : Set (E d)).Nonempty)
    (collection : ℕ → OnReference O) (ε : ℝ) (hε : 0 < ε) :
    PrescribedP27CommonInput (fun a => (collection a).data.entry (by omega)) (by omega) ε :=
  RawSupply.I06 hd hne (fun a => (collection a).data) ε hε

/-- The same I06 trial stages are also full stages of replacements
retaining the literal original exterior records. -/
theorem I06_original_levels {hd : 2 ≤ d} {ε : ℝ} {U : CommonInput O ε}
    {G : P27CompletionConstants} {k : ℕ} {C : StructuralConstants d S.ambient}
    {Λ ν : ℝ} {F : StrongFamily S.ambient k hd .nonnegative C S.ell Λ ν}
    (X : PrescribedEntryExtras (S.data.entry (by omega)) U G k hd C Λ ν F) :
    ∃ R : ∀ J, OneHostReplacement
        (S.mesh (linearLevel ((S.data.plan (by omega)).shift + X.offset) X.slope J)),
      (∀ J, (F.stage J).trial = (R J).mesh.pkStage k) ∧
      (∀ J, (R J).mesh.PolynomialGeometryOn S.q) ∧
      (∀ J, (R J).mesh.MetricBounds G.normalized) ∧
      (∀ j : ℕ, 2 ≤ j → j ≤ S.q → ∀ J i x, x ∈ interior ((R J).mesh.T i).refCell →
        ‖iteratedFDeriv ℝ j ((R J).mesh.T i).forward x‖ ≤
          G.derivativeFactor * S.C j * diam ((R J).mesh.T i).cell ^ j) := by
  obtain ⟨R,hF,hq,hm,_,hj⟩ := RawSupply.I06_original_levels (S := S.data) X
  refine ⟨fun J => S.original _ (R J),?_,?_,fun J => (S.rep _).replacement_metric (R J) (hm J),?_⟩
  · intro J
    rw [hF]
    rfl
  · intro J i t
    obtain ⟨p,hp,he⟩ := hq J i t
    refine ⟨p,hp,?_⟩
    intro x hx
    exact (congrArg (fun y : E d => y t) (S.original_forward _ (R J) i hx)).trans (he hx)
  · intro j hj2 hjq J i x hx
    rw [S.original_jet _ (R J) j i hx]
    exact hj j hj2 hjq J i x (interior_subset hx)

end OnReference
end RitzPk.RawSupply
