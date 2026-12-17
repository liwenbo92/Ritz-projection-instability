import RitzPk.FlowV9Prism
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace RitzPk.FitV9.Tube
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric Filter
open Completion.Geometry.P18 Completion.Public
open scoped Classical Topology NNReal ContDiff
variable {d : ℕ} {Ω : TopologicalSpace.Opens (E d)} {A : RoughGauge Ω}

open GaugeLevel
variable {X : Base Ω} {K : ℝ≥0} (Z : Height X K)

open Completion Completion.Geometry
variable (B : GaugeLevel A)

open Presentation Completion.HighDim.SourceRelative
variable [NeZero d] {q N : ℕ} {D : Data Ω q N}

variable {Y : (projected X D).Flattening}
namespace Weld
variable (J : Weld X D Y)

def prismExtension (X : Base Ω) (f : E d → E d) (w : E d × ℝ) :=
  let a := decode X.B (f w.1)
  X.A.ray a.1 (vertical X.W a.2 w.2) + X.W.ζ (-w.2) • (w.1 - cut X.B a.1)

theorem extension_eq {x : E d} (hx : x ∈ frontier (Y.D : Set (E d)))
    {f : E d → E d} (hf : f x = D.β (val Y.L x)) {t : ℝ} (ht : |t| ≤ X.B.T) :
    J.prismMap (actual X) (x,t) = prismExtension X f (x,t) := by
  have h := base_label hx
  have a : f x ∈ frontier (Ω : Set (E d)) := by
    rw [hf,← h.2.2,← actual_image X,← Homeomorph.image_frontier]
    exact mem_image_of_mem _ ((X.B.proxy_edge _).mpr h.2.1)
  have b : (decode X.B (f x)).1 = base Y x := by rw [hf,← h.1]
  have c : (decode X.B (f x)).2 = X.b (base Y x) := by rw [(on_boundary X a).2.2.1,b]
  have e : cut X.B (base Y x) = Y.F x := Homeomorph.apply_symm_apply _ _
  change J.full (actual X) (X.A.ray (base Y x) t) = _
  rw [J.prism _ h.2.1 ht]
  simp only [prismExtension,c,b,e,Homeomorph.symm_apply_apply]
  rfl

omit [NeZero d] in
theorem q_le (q : ℕ) : (q : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr (le_top : (q : ℕ∞) ≤ ⊤)

theorem extension_regular (X : Base Ω) {x : E d} {f : E d → E d}
    (hf : ContDiffAt ℝ q f x) (hb : f x ∈ frontier (Ω : Set (E d))) (t : ℝ) :
    ContDiffAt ℝ q (prismExtension X f) (x,t) := by
  let a := fun w : E d × ℝ => decode X.B (f w.1)
  have hs : ContDiffAt ℝ q (fun w : E d × ℝ => w.2) (x,t) := contDiff_snd.contDiffAt
  have ha : ContDiffAt ℝ q a (x,t) :=
    (((on_boundary X hb).1.of_le (q_le q)).comp x hf).comp (x,t) contDiff_fst.contDiffAt
  have hc : ContDiffAt ℝ q (fun w => vertical X.W (a w).2 w.2) (x,t) :=
    hs.add (((X.W.smooth.of_le (q_le q)).contDiffAt.comp _ hs).mul ha.snd)
  have hk : ContDiffAt ℝ q (fun w => cut X.B (a w).1) (x,t) := by
    simp only [cut_apply]
    exact (X.A.ray_smooth.of_le (q_le q)).contDiffAt.comp _ (ha.fst.prodMk contDiffAt_const)
  exact ((X.A.ray_smooth.of_le (q_le q)).contDiffAt.comp _ (ha.fst.prodMk hc)).add
    (((X.W.inner.of_le (q_le q)).contDiffAt.comp _ hs.neg).smul (contDiff_fst.contDiffAt.sub hk))

theorem closed_faces (R : ResolvedDomain Y.D Y.tests) (s : Finset (E d))
    (hs : s ∈ R.mesh.complex.faces)
    (h : convexHull ℝ (s : Set (E d)) ⊆ frontier (Y.D : Set (E d))) :
    ∃ σ ∈ D.facets, ∃ a : E d →ᵃ[ℝ] E N,
      MapsTo a (convexHull ℝ (s : Set (E d))) (face σ) ∧
      EqOn (val Y.L) a (convexHull ℝ (s : Set (E d))) ∧
      ∃ g : E d × ℝ → E d, ∀ x ∈ convexHull ℝ (s : Set (E d)), ∀ t : ℝ, |t| ≤ X.B.T →
        ContDiffAt ℝ q g (x,t) ∧ J.prismMap (actual X) (x,t) = g (x,t) := by
  obtain ⟨σ,hσ,a,ha,hm⟩ := Y.facet_label R s hs h
  let P := D.patch σ hσ
  refine ⟨σ,hσ,a,hm,ha,prismExtension X (P.map ∘ a),?_⟩
  intro x hx t ht
  have eq : (P.map ∘ a) x = D.β (val Y.L x) := by
    rw [Function.comp_apply,P.agrees (hm hx),ha hx]
  refine ⟨extension_regular X ?_ ?_ t,J.extension_eq (h hx) eq ht⟩
  · exact (P.regular.contDiffAt (P.isOpen.mem_nhds (P.contains (hm hx)))).comp x
      (aff_smooth a).contDiffAt
  rw [eq,ha hx]
  exact edge D (face_subset hσ (hm hx))

end Weld
end RitzPk.FitV9.Tube
end
