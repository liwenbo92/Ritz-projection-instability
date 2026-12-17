import RitzPk.PreparedV9Power
noncomputable section
set_option autoImplicit false
namespace RitzPk.PreparedV09
open RitzMain.Analysis.Sobolev Set Filter Completion Completion.Public Metric
open scoped Topology Distributions NNReal
variable {d m : ℕ} {Ω : TopologicalSpace.Opens (E d)}

theorem prepared (hd : 2 ≤ d) (hm : 1 ≤ m)
    (P : CellwisePresentation Ω m) (hne : (Ω : Set (E d)).Nonempty)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ B : FixedPreparation P.initial m,
      LipschitzWith 2 (B.homeomorphism : E d → E d) ∧
      LipschitzWith 2 (B.homeomorphism.symm : E d → E d) ∧
      (∀ x ∈ (Ω : Set (E d)), dist (B.homeomorphism x) x < ε) ∧
      (∀ x ∈ (Ω : Set (E d)), ∀ y ∈ (Ω : Set (E d)),
        dist (B.homeomorphism x-x) (B.homeomorphism y-y) ≤ ε*dist x y) ∧
      ∀ k : ℕ, 1 ≤ k → ∃ (G : RegularGeometryConstants) (C : StructuralConstants d Ω) (H : ℝ → ℝ),
      (∀ β, 0 < H β) ∧
      ∀ ell : ℝ, 0 < ell → ∃ A Z : ℕ → ℝ, (∀ r, 0 < A r ∧ 0 < Z r) ∧
      ∀ Λ ν : ℝ, 0 < Λ → 1 < ν →
      ∃ (F : StrongFamily Ω k hd .nonnegative C ell Λ ν)
        (X : PreparedRegularFullExtras P.initial m B k hd C ell Λ ν F G)
        (W : ℕ → TestFunction Ω ℝ ⊤),
        (∀ j, LipschitzWith 2 (X.laterFromPrepared j).forward ∧
          LipschitzWith 2 (X.laterFromPrepared j).inverse) ∧
        (∀ j, LipschitzWith (2*2) (X.initial j).forward ∧
          LipschitzWith (2*2) (X.initial j).inverse) ∧
        (∀ i j (h : i ≤ j), LipschitzWith (2*2) (X.interstage i j h).forward ∧
          LipschitzWith (2*2) (X.interstage i j h).inverse) ∧
        ChartPowers X.mesh m ell A Z ∧ MappedSequence F X.mesh W ∧
        ∃ D : RegularTransportExtras B.prepared.toFixedRealization m k hd C ell Λ ν F,
          D.mesh = X.mesh ∧
          (∀ j, (D.initial j).forward = (X.laterFromPrepared j).forward ∧
            (D.initial j).inverse = (X.laterFromPrepared j).inverse) ∧
          (∀ i j (h : i ≤ j),
            (D.interstage i j h).forward = (X.interstage i j h).forward ∧
            (D.interstage i j h).inverse = (X.interstage i j h).inverse) ∧
          InitialModulusRates D (oldDerivativeModulus B.prepared.toFixedRealization) G.transport ∧
          (2 ≤ m → InitialPowerRates D 1 G.transport) ∧
          ∀ β, VolumeExponent B.prepared.toFixedRealization β →
            InitialPowerRates D β (H β) ∧ InterstagePowerRates X.toRegularTransportExtras β (H β) := by
  obtain ⟨B,h₀,h₁,h₂,h₃,h⟩ := strongInstabilityPrepared hd hm P hne ε hε
  refine ⟨B,h₀,h₁,h₂,h₃,?_⟩
  intro k hk
  obtain ⟨G,C,hk'⟩ := h k hk
  obtain ⟨H,hH,hβ⟩ := budget B.prepared.toFixedRealization G
  refine ⟨G,C,H,hH,?_⟩
  intro ell he
  obtain ⟨A,Z,haz,h'⟩ := hk' ell he
  refine ⟨A,Z,haz,?_⟩
  intro Λ ν hΛ hν
  obtain ⟨F,X,W,hl,hi,hu,hc,hw,D,hmsh,heq,hco,hr,hp⟩ := h' Λ ν hΛ hν
  refine ⟨F,X,W,hl,hi,hu,hc,hw,D,hmsh,heq,hco,hr,hp,?_⟩
  intro β hb
  have hs (M : MappedMesh Ω) := hβ β hb M
    (Geometry.FixedChart.diameters_pos (by omega : 0 < d) M).2
  have ht := X.interstageRates
  exact ⟨⟨fun j x hx => (hr.value j x hx).trans (hs _).1,
    fun j x hx y hy => (hr.lip j x hx y hy).trans
      (mul_le_mul_of_nonneg_right (hs _).2 dist_nonneg),
    fun j x hx => (hr.inverseValue j x hx).trans (hs _).1,
    fun j x hx y hy => (hr.inverseLip j x hx y hy).trans
      (mul_le_mul_of_nonneg_right (hs _).2 dist_nonneg)⟩,
    ⟨fun i j hij x hx => (ht.value i j hij x hx).trans (hs _).1,
      fun i j hij x hx y hy => (ht.lipschitz i j hij x hx y hy).trans
        (mul_le_mul_of_nonneg_right (hs _).2 dist_nonneg),
      fun i j hij x hx => (ht.inverseValue i j hij x hx).trans (hs _).1,
      fun i j hij x hx y hy => (ht.inverseLipschitz i j hij x hx y hy).trans
        (mul_le_mul_of_nonneg_right (hs _).2 dist_nonneg)⟩⟩
end RitzPk.PreparedV09
