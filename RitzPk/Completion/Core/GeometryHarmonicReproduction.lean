import RitzPk.Completion.Core.OrdinaryHarmonicReproduction

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion
open RitzMain.Analysis.Sobolev Set Filter
open scoped Topology BigOperators

/-- A physical affine function has zero actual Euclidean Laplacian. -/
theorem affineMap_polynomialLaplacian_zero {d : ℕ} (f : E d →ᵃ[ℝ] ℝ) :
    polynomialLaplacian (f : E d → ℝ)=0 := by
  let L : E d →L[ℝ] ℝ := f.linear.toContinuousLinearMap
  have he : (f : E d → ℝ)=fun x => f 0+L x := by
    funext x
    change f x=f 0+f.linear x
    simpa only [Pi.add_apply,add_comm] using congrFun f.decomp x
  have hdir (v : E d) : directional v (f : E d → ℝ)=fun _ => L v := by
    funext x
    change fderiv ℝ (f : E d → ℝ) x v=L v
    rw [he]
    rw [(L.hasFDerivAt.const_add (f 0)).fderiv]
  unfold polynomialLaplacian basisLaplacian
  simp only [hdir,directional_const,Finset.sum_const_zero]

namespace PhysicalFrameGeometry
variable {d k : ℕ} (G : RitzPk.PhysicalFrameGeometry d) (g : G.TraceGeometry)
  (hk : 0<k)
  (hconn : ∀ i j : G.CapCell, Relation.ReflTransGen
    (fun i j => ∃ x, x∈G.capCells i ∧ x∈G.capCells j) i j)

include hconn in
/-- Every global harmonic polynomial is the complete stationary frame
minimizer on its actual whole root trace. The one common anchor is the
original trace anchor; no independent child constants are discarded. -/
theorem stationaryFrameLift_harmonic (hd : 2≤d)
    (P : totalDegreeSpace d k) (hP : polynomialLaplacian P.val=0) :
    (G.meshResponseFrame g k hk).lift
      (G.meshResponseFrame g k hk).stationaryResponse.S
      (G.meshResponseFrame g k hk).stationaryResponse.psd
      (polynomialRoot G g P)=polynomialGauge G g P := by
  let F := G.meshResponseFrame g k hk
  let A := F.stationaryResponse
  let x := polynomialRoot G g P
  let p := polynomialGauge G g P
  let C := G.ordinaryCapResponse g k hk hconn
  let hC := G.capResponse_psd g k hk
    G.capCells_compact G.capCells_interior_nonempty hconn
  have hCs : actionSymmetric C := G.capResponse_symm g k hk
    G.capCells_compact G.capCells_interior_nonempty hconn
  obtain ⟨θ,hθ,hθ1,hfloor⟩ := F.fixedFloor_exists A
  obtain ⟨c,hc,hdom⟩ := F.fixed_capDomination_exists A C
  obtain ⟨K,hK,hlift⟩ := OrdinaryLiftRate.lift_sqrt_error_exists F A θ c hθ.le hθ1.le
    hc hfloor C hC hCs hdom
  have hp (n : ℕ) : F.lift (F.responseIter C hC n).val
      (F.responseIter C hC n).property x=p :=
    ordinaryFrameLift_harmonic G g hk hconn hd (n+1) P hP
  have hbound (n : ℕ) : Real.sqrt (F.bare (p-F.lift A.S A.psd x)
      (p-F.lift A.S A.psd x))≤K*θ^n*Real.sqrt (A.S x x) := by
    simpa only [hp n] using hlift n x
  have hdecay : Tendsto (fun n : ℕ => K*θ^n*Real.sqrt (A.S x x)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (tendsto_const_nhds.mul
        (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ1)).mul_const
        (Real.sqrt (A.S x x))
  have hle : Real.sqrt (F.bare (p-F.lift A.S A.psd x)
      (p-F.lift A.S A.psd x))≤0 :=
    le_of_tendsto_of_tendsto tendsto_const_nhds hdecay
      (Filter.Eventually.of_forall hbound)
  have hsqrt := le_antisymm hle (Real.sqrt_nonneg _)
  have hz : F.bare (p-F.lift A.S A.psd x) (p-F.lift A.S A.psd x)=0 := by
    have h := Real.sq_sqrt
      (actionPositive_psd _ F.barePos (p-F.lift A.S A.psd x))
    rw [hsqrt] at h
    simpa using h.symm
  have he : p-F.lift A.S A.psd x=0 := by
    by_contra hn
    have hpos := F.barePos (p-F.lift A.S A.psd x) hn
    rw [hz] at hpos
    exact (lt_irrefl 0) hpos
  exact (sub_eq_zero.mp he).symm

end PhysicalFrameGeometry
end RitzPk.Completion
