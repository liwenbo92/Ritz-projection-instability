import V09Audit.SimplexExtGeom
import RitzPk.FitV8Modulus
import RitzPk.FitV8Trace

noncomputable section
set_option autoImplicit false
namespace RitzPk.Presentation
open RitzMain.Analysis.Sobolev RitzMain.Geometry Completion Completion.Public Set
open scoped Classical NNReal
variable {d N q : ℕ} {Ω : TopologicalSpace.Opens (E d)}

/-- A jet in barycentric coordinates. The auxiliary transverse directions
are killed by the affine coordinate projection. Only values on the face
enter the within derivative. -/
def intrinsicJet (σ : Finset (Fin N)) (j : Fin N) (β : E N → E d) (q : ℕ) :=
  iteratedFDerivWithin ℝ q (β ∘ collapse σ j) (collapse σ j ⁻¹' face σ)

theorem intrinsicJet_eq {σ : Finset (Fin N)} {j : Fin N} (hj : j ∈ σ)
    {β g : E N → E d} (hg : ContDiff ℝ q g) (he : EqOn g β (face σ))
    {x : E N} (hx : x ∈ face σ) :
    intrinsicJet σ j β q x = iteratedFDeriv ℝ q (g ∘ collapse σ j) x := by
  have hu := uniqueDiffOn_convex (collapse_convex σ j) (collapse_interior σ hj)
  have hx' : x ∈ collapse σ j ⁻¹' face σ := by
    rw [mem_preimage,collapse_fixed σ j hx]
    exact hx
  have he' : EqOn (β ∘ collapse σ j) (g ∘ collapse σ j) (collapse σ j ⁻¹' face σ) :=
    fun _ hy => (he hy).symm
  exact (iteratedFDerivWithin_congr he' hx' q).trans
    (iteratedFDerivWithin_eq_iteratedFDeriv hu
      (hg.comp (collapse_regular σ j q)).contDiffAt hx')

structure IntrinsicData (Ω : TopologicalSpace.Opens (E d)) (q N : ℕ) where
  bounded : Bornology.IsBounded (Ω : Set (E d))
  nonempty : (Ω : Set (E d)).Nonempty
  oneSided : HasOneSidedLipschitzBoundary (Ω : Set (E d))
  facets : Finset (Finset (Fin N))
  size : ∀ σ ∈ facets, σ.card = d
  β : E N → E d
  injective : InjOn β (carrier facets)
  image : β '' carrier facets = frontier (Ω : Set (E d))
  regular : ∀ σ ∈ facets, ContDiffOn ℝ q β (face σ)
  lower : ∀ σ ∈ facets, ∃ L : ℝ≥0, ∀ x ∈ face σ, ∀ y ∈ face σ,
    dist x y ≤ L * dist (β x) (β y)

namespace IntrinsicData
variable (B : IntrinsicData Ω q N) (hd : 0 < d)
def anchor (σ : Finset (Fin N)) (h : σ ∈ B.facets) (hd : 0 < d) : ↥σ :=
  Classical.choice (Finset.Nonempty.coe_sort (Finset.card_pos.mp ((B.size σ h).symm ▸ hd)))

def Jet (hd : 0 < d) (σ : Finset (Fin N)) (h : σ ∈ B.facets) :=
  intrinsicJet σ (B.anchor σ h hd).val B.β q

def Holder (hd : 0 < d) (α : ℝ) : Prop :=
  ∀ σ, ∀ h : σ ∈ B.facets, ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ face σ, ∀ y ∈ face σ,
    ‖B.Jet hd σ h x - B.Jet hd σ h y‖ ≤ C * dist x y ^ α

def modulus (hd : 0 < d) (t : ℝ) : ℝ := |t| + sSup (insert 0
  {v | ∃ σ, ∃ h : σ ∈ B.facets, ∃ x ∈ face σ, ∃ y ∈ face σ, dist x y ≤ |t| ∧
    v = ‖B.Jet hd σ h x - B.Jet hd σ h y‖})

theorem assemble (hd : 0 < d)
    (ext : ∀ σ ∈ B.facets, ∃ g : E N → E d, ContDiff ℝ q g ∧ EqOn g B.β (face σ)) :
    ∃ D : Data Ω q N, D.facets = B.facets ∧ D.β = B.β ∧
      (∀ α, D.Holder α ↔ B.Holder hd α) ∧ D.modulus = B.modulus hd := by
  choose g hg he using ext
  let D : Data Ω q N :=
    ⟨B.bounded,B.nonempty,B.oneSided,B.facets,B.size,B.β,B.injective,B.image,
      fun σ h => ⟨g σ h ∘ collapse σ (B.anchor σ h hd).val,univ,isOpen_univ,
        subset_univ _,((hg σ h).comp (collapse_regular σ _ q)).contDiffOn,
        fun x hx => by rw [Function.comp_apply,collapse_fixed _ _ hx,he σ h hx],
        B.lower σ h⟩⟩
  have jet (σ) (h : σ ∈ B.facets) (x) (hx : x ∈ face σ) :
      iteratedFDeriv ℝ q (D.patch σ h).map x = B.Jet hd σ h x :=
    (intrinsicJet_eq (B.anchor σ h hd).property (hg σ h) (he σ h) hx).symm
  refine ⟨D,rfl,rfl,?_,?_⟩
  · intro α
    constructor <;> intro H σ h <;> obtain ⟨C,hC,hb⟩ := H σ h <;>
      refine ⟨C,hC,fun x hx y hy => ?_⟩
    · rw [← jet σ h x hx,← jet σ h y hy]
      exact hb x hx y hy
    · rw [jet σ h x hx,jet σ h y hy]
      exact hb x hx y hy
  · funext t
    unfold Data.modulus Data.oscSet modulus
    congr 3
    ext v
    constructor <;> rintro ⟨σ,h,x,hx,y,hy,hxy,rfl⟩ <;> refine ⟨σ,h,x,hx,y,hy,hxy,?_⟩
    · rw [jet σ h x hx,jet σ h y hy]
    · rw [jet σ h x hx,jet σ h y hy]
end IntrinsicData
end RitzPk.Presentation
end
