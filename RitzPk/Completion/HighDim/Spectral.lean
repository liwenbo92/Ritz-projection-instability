import RitzPk.Completion.HighDim.Compression
import RitzPk.Completion.Core.Seed
import RitzPk.Completion.HighDim.Routing

/-!
# Selection of one genuinely expanding physical frame

This is the assembled higher-dimensional proof. The fixed normal kernel
produces a separator and a strictly positive spectral interval. That
interval is intersected with the geometric interval, and the actual
physical stationary transfer at the selected h is frozen. No small-row
estimate is interpreted as a spectral-distance theorem.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators

/-- Transport of an actual real/imaginary expanding pair across a full
linear equivalence. This is also useful for comparing physical trace
coordinates; matching dimensions alone would not suffice. -/
def transportExpandingPair {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (e : X ≃ₗ[ℝ] Y)
    (M : Module.End ℝ X) (L : Module.End ℝ Y)
    (commutes : ∀ x, L (e x) = e (M x)) (q : ExpandingPair M) :
    ExpandingPair L where
  x := e q.x
  y := e q.y
  a := q.a
  b := q.b
  nonzero := by
    rcases q.nonzero with hx | hy
    · left
      intro hz
      apply hx
      exact e.injective (by simpa using hz)
    · right
      intro hz
      apply hy
      exact e.injective (by simpa using hz)
  first := by rw [commutes, q.first, map_sub, map_smul, map_smul]
  second := by rw [commutes, q.second, map_add, map_smul, map_smul]
  expands := q.expands

variable {d k : ℕ} {p : PacketParameters d k}

namespace CompressedGeometry
variable {Q : MaterialGeometry d k p} {h : ℝ} (C : CompressedGeometry Q h)

theorem derivativeGate :
    (∑ i, (C.G.child i).ratio^(d-2)*|(1:ℝ)| *(C.G.child i).ratio) ≤ 1 := by
  have hr (i : Fin C.G.count) : (C.G.child i).ratio = p.ratio := by
    obtain ⟨j, rfl⟩ := C.childIndex.surjective i
    rw [C.childRatio, Q.childRatio]
  have hw : (∑ i, (C.G.child i).ratio^(d-2)) = 3 := C.physical_weight_sum
  simp only [abs_one, mul_one]
  simp_rw [hr]
  have hw' : (∑ _i : Fin C.G.count, p.ratio^(d-2)) = 3 := by simpa only [hr] using hw
  rw [← Finset.sum_mul, hw']
  have hM : (8:ℝ) < (p.M : ℝ) := by exact_mod_cast p.eight_lt
  change 3/(p.M : ℝ) ≤ 1
  exact (div_le_one (by linarith : 0 < (p.M : ℝ))).mpr (by linarith)

/-- Only the actual expansion proof is supplied here. All geometry, full
trace data and derivative gate are taken from the same selected member. -/
def freeze (hexpand : Nonempty (ExpandingPair C.M)) : C.G.FrozenSeed C.g k where
  compactCells := C.compactCells
  traceGate := C.gate
  β := fun _ => 1
  normalized := by
    refine ⟨⟨0, C.G.countPos⟩, ?_⟩
    norm_num
  bounded := by intro i; norm_num
  derivativeGate := C.derivativeGate
  finiteGauge := C.finiteGauge
  finiteTrace := C.finiteTrace
  expanding := by
    obtain ⟨q⟩ := hexpand
    have hq := transportExpandingPair C.trace C.M C.physicalTransfer C.M_conjugacy q
    refine ⟨?_⟩
    simp only [mul_one]
    exact hq

/-- The actual high-dimensional enclosing simplex is preserved by the
compressed collar, and its cap adjacency is retained. -/
def enclosed (hexpand : Nonempty (ExpandingPair C.M)) : EnclosedSeed d k where
  geometry := C.G
  traceGeometry := C.g
  frozen := C.freeze hexpand
  capConnected := C.capConnected
  outerVertices := Q.outerVertices
  outerIndependent := Q.outerIndependent
  outerHull := by rw [C.outer_eq]; exact Q.outerHull
  outerActual := by rw [C.outer_eq]; exact Q.outerActual

end CompressedGeometry

/-- All spectral conditions follow on the same physical family from the
normal kernel, whole-boundary trial and actual stationary estimates.
The inherited determinant argument retains its dimension-factorial loss.
The Cf=0 case is included by normalCompressionBudget's positive majorant. -/
theorem select_expanding_member (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (R : FullPortReadout Q) (P : KernelPortIdentity Q N R)
    (T : FullBoundaryTrial Q N R P) (B : CompressionBlueprint Q) :
    ∃ h : ℝ, ∃ C : CompressedGeometry Q h,
      0 < h ∧ Nonempty (ExpandingPair C.M) := by
  letI : Nontrivial Q.X := ⟨⟨P.signal, 0, signal_ne_zero Q N R P⟩⟩
  have hdim : 0 < Module.finrank ℝ Q.X := Module.finrank_pos
  let n : ℕ := Module.finrank ℝ Q.X-1
  have hn : Module.finrank ℝ Q.X = n+1 := by dsimp [n]; omega
  obtain ⟨Cf, δs, hCf, hδs, spectral⟩ :=
    normal_gap_spectral_interval N.N N.symmetric N.psd Q.contrast P.signal
      (normalKernel_excluded Q N R P) n hn
      (3/2 : ℝ) (Real.sqrt 3) (4*T.C₀)
      (by norm_num) (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) T.positive.le)
  obtain ⟨δg, hδg, hδgOne, geometric⟩ := compressedGeometry_interval Q B
  let h : ℝ := min δs δg/2
  have hh : 0 < h := div_pos (lt_min hδs hδg) (by norm_num)
  have hsmall : h < min δs δg := by dsimp [h]; linarith [lt_min hδs hδg]
  have hhs : h < δs := hsmall.trans_le (min_le_left _ _)
  have hhg : h < δg := hsmall.trans_le (min_le_right _ _)
  obtain ⟨C⟩ := geometric h hh hhg
  refine ⟨h, C, hh, ?_⟩
  apply spectral h C.S C.S_symmetric C.S_positive C.U C.M hh hhs
  · exact C.cheap_root T hh
  · exact C.stationary_residual
  · exact C.stationary_normal_le (N := N) hh
  · intro x
    simpa only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)] using C.aggregate_energy x

/-- The full all-degree higher-dimensional seed, including the enclosing simplex,
is obtained by intersecting the geometric and spectral parameter intervals. -/
theorem enclosedSeedExists (d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k) :
    Nonempty (EnclosedSeed d k) := by
  obtain ⟨p⟩ := packetParameters_exists d k hd hk
  obtain ⟨Q, ⟨B⟩⟩ := preparedMaterial_exists d k p
  obtain ⟨N⟩ := normalMaterial_exists Q
  obtain ⟨R⟩ := fullPortReadout_exists Q
  obtain ⟨P⟩ := kernelPortIdentity_exists Q N R
  obtain ⟨T⟩ := fullBoundaryTrial_exists Q N R P
  obtain ⟨h, C, hh, hexpand⟩ := select_expanding_member Q N R P T B
  exact ⟨C.enclosed hexpand⟩

theorem physicalSeedExists (d k : ℕ) (hd : 3 ≤ d) (hk : 1 ≤ k) :
    PhysicalSeedExists d k := by
  obtain ⟨S⟩ := enclosedSeedExists d k hd hk
  exact S.physicalSeedExists

end RitzPk.Completion.HighDim
