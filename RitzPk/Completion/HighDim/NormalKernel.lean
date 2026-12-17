import RitzPk.Completion.HighDim.NetworkReadout

/-!
# Complete-port normal-kernel exclusion

The port readout is defined only on traces which are polynomials on both
whole ports. No extension to arbitrary piecewise traces is postulated.
The three network polynomials remain independent; the middle one is
eliminated by the existing exact packet identity.
-/
noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.HighDim
open RitzMain.Analysis.Sobolev Set
open scoped BigOperators

variable {d k : ℕ} {p : PacketParameters d k}

/-- Unique polynomial continuation from the positive-dimensional port
interiors produces the difference, not a coefficient or point-sampling
surrogate. -/
theorem fullPortReadout_exists (Q : MaterialGeometry d k p) :
    Nonempty (FullPortReadout Q) := ⟨fullPortReadout Q⟩

/-- Fixed geometric/trace data for the material normal kernel. The scalar
identity below is the exact port contrast of the actual full trace map;
it is not an assumed separator or an assumed expanding transfer. -/
structure KernelPortIdentity (Q : MaterialGeometry d k p) (N : NormalMaterial Q)
    (R : FullPortReadout Q) where
  signal : Q.X
  signalFormula : ∀ y : Q.G.Boundary,
    signal.val y = PacketParameters.ridge (y.val ⟨0, by have := p.dimension; omega⟩) -
      PacketParameters.ridge (Q.g.anchor.val ⟨0, by have := p.dimension; omega⟩)
  signal_mem : signal ∈ R.space
  signal_port : ∀ z : E (d-1), (R.read ⟨signal, signal_mem⟩).val z = 1
  boxCompact : IsCompact p.closedBox
  boxNonempty : p.closedBox.Nonempty
  pullback : Fin Q.G.count → E (d-1) →ᵃ[ℝ] E (d-1)
  pullbackPhysical : ∀ i x,
    p.tangentialProjection ((Q.G.child i).apply x) = pullback i (p.tangentialProjection x)
  invariantBox : ∀ i z, z ∈ p.closedBox → pullback i z ∈ p.closedBox
  -- A separate polynomial on each of the three thin regions.
  polynomial : LinearMap.ker N.N → Fin 3 → totalDegreeSpace (d-1) k
  polynomialOnCell : ∀ u : LinearMap.ker N.N, ∀ a, ∀ i ∈ Q.network a,
    ∀ x ∈ Q.G.cells i,
      (u.val.val.val i).val x = (polynomial u a).val (p.tangentialProjection x)
  contrast_mem : ∀ u : LinearMap.ker N.N, Q.contrast u.val ∈ R.space
  portIdentity : ∀ u : LinearMap.ker N.N, ∀ z ∈ p.closedBox,
    (R.read ⟨Q.contrast u.val, contrast_mem u⟩).val z =
      (∑ i, (Q.weight i/2) *
        (polynomial u 2-polynomial u 0).val (pullback i z)) -
      (3/2 : ℝ)*(polynomial u 2-polynomial u 0).val z

/-- N=0 gives normal independence cell by cell. Full tangential facet
projection and the connected interiors identify one polynomial on each
network. Whole-port incidence and the exact packet identity then give
portIdentity. The actual ridge signal has port difference one. -/
theorem kernelPortIdentity_exists (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (R : FullPortReadout Q) :
    Nonempty (KernelPortIdentity Q N R) := by
  exact ⟨{
    signal := materialSignal Q
    signalFormula := materialSignal_formula Q
    signal_mem := materialSignal_mem Q R
    signal_port := materialSignal_read_one Q R
    boxCompact := p.closedBox_compact
    boxNonempty := p.closedBox_nonempty
    pullback := physicalTangentialPullback Q
    pullbackPhysical := physicalTangentialPullback_represents Q
    invariantBox := physicalTangentialPullback_invariant Q
    polynomial := fun u => networkPolynomial Q u.val
    polynomialOnCell := fun u a i hi x _ => networkPolynomial_represents Q N u a i hi x
    contrast_mem := contrast_mem_readout Q N R
    portIdentity := fun u z _ => kernel_whole_port_identity Q N R u z }⟩

/-- A compact-box maximum proves the material exclusion. This argument
has no harmonic detector, no stationary response and no spectral input. -/
theorem normalKernel_excluded (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (R : FullPortReadout Q) (P : KernelPortIdentity Q N R) :
    P.signal ∉ (LinearMap.ker N.N).map Q.contrast := by
  rintro ⟨u, hu, hue⟩
  let u₀ : LinearMap.ker N.N := ⟨u, hu⟩
  let q : totalDegreeSpace (d-1) k := P.polynomial u₀ 2-P.polynomial u₀ 0
  have hcont : Continuous q.val := (totalDegree_contDiff q.property).continuous
  obtain ⟨z, hz, hmax⟩ := P.boxCompact.exists_isMaxOn P.boxNonempty hcont.continuousOn
  apply positivePullback_not_constant_one q.val p.closedBox
    (fun i => P.pullback i) (fun i => Q.weight i/2)
    (fun i => div_nonneg (Q.weight_nonneg i) (by norm_num))
    P.invariantBox z hz (fun y hy => hmax hy)
  intro y hy
  have hread : (⟨Q.contrast u, P.contrast_mem u₀⟩ : R.space) =
      ⟨P.signal, P.signal_mem⟩ := Subtype.ext hue
  have hid := P.portIdentity u₀ y hy
  rw [hread, P.signal_port] at hid
  rw [Q.averaging_weight_sum]
  exact hid.symm

theorem signal_ne_zero (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (R : FullPortReadout Q) (P : KernelPortIdentity Q N R) :
    P.signal ≠ 0 := by
  intro hz
  apply normalKernel_excluded Q N R P
  rw [hz]
  exact Submodule.zero_mem _

/-- The separator and its material constant are actual consequences of
normal-kernel exclusion; they are not fields required of the geometry. -/
theorem material_separator_exists (Q : MaterialGeometry d k p)
    (N : NormalMaterial Q) (R : FullPortReadout Q) (P : KernelPortIdentity Q N R) :
    ∃ f : Module.Dual ℝ Q.X, ∃ Cf : ℝ,
      f P.signal = 1 ∧ 0 ≤ Cf ∧
      ∀ u : Q.H, (f (Q.contrast u))^2 ≤ Cf*N.N u u :=
  normal_separator_exists N.N N.symmetric N.psd Q.contrast P.signal
    (normalKernel_excluded Q N R P)

end RitzPk.Completion.HighDim
