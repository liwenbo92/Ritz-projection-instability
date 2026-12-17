import RitzPk.Geometry.CanonicalFieldLinearity
import RitzPk.Response.ActionComparison
import RitzPk.Certificates.CanonicalGeometry

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Set

namespace ResponseFrame
variable {H X ι : Type*} [AddCommGroup H] [Module ℝ H] [FiniteDimensional ℝ H]
  [AddCommGroup X] [Module ℝ X] [Fintype ι]
variable (F : ResponseFrame H X ι)

theorem treeDifference_energy_expansion (C : RealAction X) (hs : actionSymmetric C)
    {n : ℕ} (u v : TreeField H X ι n) :
    F.treeEnergy C (treeDifference u v) =
      F.treePair C u u-F.treePair C u v-F.treePair C v u+F.treePair C v v := by
  rw [← F.treePair_self,F.treePair_difference_right,
    F.treePair_symm C hs (treeDifference u v) u,
    F.treePair_symm C hs (treeDifference u v) v,
    F.treePair_difference_right,F.treePair_difference_right]
  ring
end ResponseFrame

variable {d : ℕ}
namespace PhysicalFrameGeometry
variable (G : PhysicalFrameGeometry d) (g : G.TraceGeometry) (k : ℕ) (hk : 0 < k)
variable (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
  (fun i j => ∃ x, x ∈ G.capCells i ∧ x ∈ G.capCells j) i j)
variable (S : (G.meshResponseFrame g k hk).FixedResponse)
variable (hconv : Convex ℝ (closure (G.outer : Set (E d))))
  (hactual : (G.outer : Set (E d)) = interior (closure (G.outer : Set (E d))))

def ordinaryH01Linear (n : ℕ) : G.Trace g k →ₗ[ℝ] H01 G.outer :=
  (G.completedFullPk n k).subtype.comp
    (G.ordinaryDualLinear g k hk hconn hconv hactual n)

def stationaryH01Linear (n : ℕ) : G.Trace g k →ₗ[ℝ] H01 G.outer :=
  (G.completedFullPk n k).subtype.comp
    (G.stationaryDualLinear g k hk hconn S hconv hactual n)

@[simp] theorem ordinaryH01Linear_apply (n : ℕ) (x : G.Trace g k) :
    G.ordinaryH01Linear g k hk hconn hconv hactual n x =
      G.canonicalDualH01 hconv hactual g k hk hconn n x 0 := by
  exact congrArg (fun z : G.completedFullPk n k => (z : H01 G.outer))
    (G.ordinaryDualLinear_apply g k hk hconn hconv hactual n x)

theorem physical_stationary_difference_energy (hd : 2 ≤ d) (n : ℕ) (x : G.Trace g k) :
    ‖H01_gradient G.outer
      (G.stationaryH01Linear g k hk hconn S hconv hactual n x -
       G.ordinaryH01Linear g k hk hconn hconv hactual n x)‖^2 =
      (G.meshResponseFrame g k hk).treeEnergy (G.ordinaryCapResponse g k hk hconn)
        (ResponseFrame.treeDifference
          ((G.meshResponseFrame g k hk).stationaryTree S n x)
          ((G.meshResponseFrame g k hk).treeMinimizer (G.ordinaryCapResponse g k hk hconn)
            (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn) n x)) := by
  let F := G.meshResponseFrame g k hk
  let C := G.ordinaryCapResponse g k hk hconn
  let hC := G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn
  have hs : actionSymmetric C :=
    G.capResponse_symm g k hk G.capCells_compact G.capCells_interior_nonempty hconn
  have he := G.fullTreeDualH01_difference_energy g k hk hconv hactual hd n 0
    (G.stationaryLegalTree g k hk hconn S n x) (G.ordinaryLegalTree g k hk hconn n x)
    (by rw [G.stationaryLegalTree_root,G.ordinaryLegalTree_root])
  change ‖H01_gradient G.outer
    ((G.stationaryDualLinear g k hk hconn S hconv hactual n x : H01 G.outer) -
     (G.ordinaryDualLinear g k hk hconn hconv hactual n x : H01 G.outer))‖^2 = _
  rw [G.stationaryDualLinear_apply,G.ordinaryDualLinear_fullTree]
  rw [F.treeDifference_energy_expansion C hs]
  convert he using 1 <;>
    simp only [stationaryLegalTree,ordinaryLegalTree,stationaryCapTree,ordinaryCapTree,
      ResponseFrame.fullTreeMinimizer,ResponseFrame.fullTreePair_lift] <;> rfl

/-- Conservative product-cap comparison on actual physical fields. -/
theorem physical_stationary_difference_bound (hd : 2 ≤ d)
    (θ c : ℝ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hc : 1 ≤ c)
    (hfloor : ∀ x, (1-θ)*S.S x x ≤ (G.meshResponseFrame g k hk).lower x x)
    (hdom : ∀ x, G.ordinaryCapResponse g k hk hconn x x ≤ c*S.S x x)
    (n : ℕ) (x : G.Trace g k) :
    ‖H01_gradient G.outer
      (G.stationaryH01Linear g k hk hconn S hconv hactual n x -
       G.ordinaryH01Linear g k hk hconn hconv hactual n x)‖^2 ≤ c*θ^n*S.S x x := by
  rw [G.physical_stationary_difference_energy g k hk hconn S hconv hactual hd]
  exact (G.meshResponseFrame g k hk).stationaryTree_difference_bound S θ c hθ hθ1 hc hfloor
    (G.ordinaryCapResponse g k hk hconn)
    (G.capResponse_psd g k hk G.capCells_compact G.capCells_interior_nonempty hconn)
    (G.capResponse_symm g k hk G.capCells_compact G.capCells_interior_nonempty hconn)
    hdom n x

/-- Both comparison constants are produced after the finite physical
geometry and degree have been fixed, and before depth or source level. -/
theorem physical_stationary_comparison_constants (hd : 2 ≤ d) :
    ∃ θ c : ℝ, 0 < θ ∧ θ < 1 ∧ 1 ≤ c ∧
      (∀ x, (1-θ)*S.S x x ≤ (G.meshResponseFrame g k hk).lower x x) ∧
      (∀ x, G.ordinaryCapResponse g k hk hconn x x ≤ c*S.S x x) ∧
      ∀ n x, ‖H01_gradient G.outer
        (G.stationaryH01Linear g k hk hconn S hconv hactual n x -
         G.ordinaryH01Linear g k hk hconn hconv hactual n x)‖^2 ≤ c*θ^n*S.S x x := by
  obtain ⟨θ,hθ,hθ1,hfloor⟩ := (G.meshResponseFrame g k hk).fixedFloor_exists S
  obtain ⟨c,hc,hdom⟩ := (G.meshResponseFrame g k hk).fixed_capDomination_exists S
    (G.ordinaryCapResponse g k hk hconn)
  exact ⟨θ,c,hθ,hθ1,hc,hfloor,hdom,
    G.physical_stationary_difference_bound g k hk hconn S hconv hactual hd
      θ c hθ.le hθ1.le hc hfloor hdom⟩

end PhysicalFrameGeometry
end RitzPk
