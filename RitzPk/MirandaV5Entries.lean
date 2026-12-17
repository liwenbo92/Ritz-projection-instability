import RitzPk.MirandaV5Sequence
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace RitzPk.PlanarV5.Regular
open RitzMain.Analysis.Sobolev Set Filter MeasureTheory Metric InnerProductSpace
open scoped Classical Topology Distributions ContDiff ENNReal
local notation "V" => E 2
local notation "B" => EuclideanSpace.basisFun (Fin 2) ℝ
local notation "D" => RitzPk.directional
local notation "lap" => RitzPk.polynomialLaplacian
variable {Ω : TopologicalSpace.Opens V} {f g : V → ℝ} {x : V}

namespace Polygon
variable {ι : Type} (P : Polygon Ω ι) {h : ℝ}
local notation "K" => closure (Ω : Set V)

variable {F : V → V}
local notation "e₀" => B (0 : Fin 2)
local notation "e₁" => B (1 : Fin 2)
local notation "μ" => volume.restrict (Ω : Set V)

abbrev MatrixL2 (Ω : TopologicalSpace.Opens V) :=
  Fin 2 → Fin 2 → Lp ℝ 2 (volume.restrict (Ω : Set V))

def Entries (f : V → ℝ) (H : MatrixL2 Ω) := ∀ i j, H i j =ᵐ[μ] D (B i) (D (B j) f)

include P in
theorem entries (hf : ContDiff ℝ ∞ f) : ∃ H : MatrixL2 Ω, Entries f H := by
  have he (i j : Fin 2) : MemLp (D (B i) (D (B j) f)) 2 μ := by
    have hc := (smoothD (smoothD hf (B j)) (B i)).continuous
    rw [memLp_two_iff_integrable_sq hc.aestronglyMeasurable]
    exact ((hc.pow 2).continuousOn.integrableOn_compact P.compact).mono_set subset_closure
  exact ⟨fun i j => (he i j).toLp _,fun i j => (he i j).coeFn_toLp⟩

theorem scalar_norm {v : Lp ℝ 2 μ} (hv : v =ᵐ[μ] f) :
    ‖v‖^2 = ∫ x in (Ω : Set V), f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hv] with x hx
  rw [hx,Real.inner_apply,pow_two]

variable [Fintype ι]

theorem hbound (hs : P.Sides) (hf : ContDiff ℝ ∞ f) (ht : ZeroTrace Ω f)
    {v : Lp ℝ 2 μ} (hv : v =ᵐ[μ] lap f) {H : MatrixL2 Ω} (hH : Entries f H) :
    (∑ i, ∑ j, ‖H i j‖^2) ≤ ‖v‖^2 := by
  rw [scalar_norm hv]
  refine le_trans (le_of_eq ?_) (P.miranda hs hf ht)
  have hi (i j : Fin 2) : IntegrableOn (fun x => (D (B i) (D (B j) f) x)^2) (Ω : Set V) :=
    (((smoothD (smoothD hf (B j)) (B i)).continuous.pow 2).continuousOn.integrableOn_compact
      P.compact).mono_set subset_closure
  unfold hsquare
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun j _ => scalar_norm (hH i j)

theorem hdist (hs : P.Sides) (s r : SmoothData Ω) {H J : MatrixL2 Ω}
    (hH : Entries s.f H) (hJ : Entries r.f J) (i j : Fin 2) :
    dist (H i j) (J i j) ≤ dist s.rhs r.rhs := by
  have hd : Entries (s.f-r.f) (H-J) := by
    intro a b
    rw [directional_sub _ (diff s.smooth) (diff r.smooth),
      directional_sub _ (diff (smoothD s.smooth _)) (diff (smoothD r.smooth _))]
    exact (Lp.coeFn_sub _ _).trans ((hH a b).sub (hJ a b))
  have hv : s.rhs-r.rhs =ᵐ[μ] lap (s.f-r.f) := by
    rw [lap_sub s.smooth r.smooth]
    exact (Lp.coeFn_sub _ _).trans (s.rhs_eq.sub r.rhs_eq)
  have h := P.hbound hs (f:=s.f-r.f) (s.smooth.sub r.smooth)
    (fun y hy ho => by simp [s.trace y hy ho,r.trace y hy ho]) hv hd
  have h1 : ‖(H-J) i j‖^2 ≤ ∑ b, ‖(H-J) i b‖^2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg ‖(H-J) i b‖) (Finset.mem_univ j)
  have h2 : (∑ b, ‖(H-J) i b‖^2) ≤ ∑ a, ∑ b, ‖(H-J) a b‖^2 :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖(H-J) a b‖) (Finset.mem_univ i)
  rw [dist_eq_norm,dist_eq_norm]
  exact le_of_sq_le_sq (h1.trans (h2.trans h)) (norm_nonneg _)

end Polygon

end RitzPk.PlanarV5.Regular
