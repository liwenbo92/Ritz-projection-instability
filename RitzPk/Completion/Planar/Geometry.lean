import RitzPk.Completion.Planar.GeometryData
import RitzPk.Completion.Planar.RecoveredGeometry

noncomputable section
set_option autoImplicit false
namespace RitzPk.Completion.Planar
open RitzMain.Analysis.Sobolev Set

/-- The active P-GEO window has cofinal quantifiers matching the recovered
embedding. The only strengthening of its bounds is by taking minima with
fixed positive constants; no finite sample or determinant sign replaces
the actual global embedding used by `recoveredPhysicalModel`. -/
theorem geometryWindow_exists :
    ∃ A : ℝ, 0 < A ∧ ∀ alpha, 0 < alpha → alpha < A → GeometryCenter alpha := by
  obtain ⟨A, hA, hchoose⟩ := RitzPk.PlanarGeometry.planar_full_geometry_parameters
  refine ⟨min A (1/3), lt_min hA (by norm_num), ?_⟩
  intro alpha ha haA
  have haA' : alpha < A := haA.trans_le (min_le_left _ _)
  have hasmall : alpha < 1/3 := haA.trans_le (min_le_right _ _)
  obtain ⟨U, hU, huChoose⟩ := hchoose alpha ha haA'
  refine ⟨ha, hasmall, min U (1/8), lt_min hU (by norm_num), min_le_right _ _, ?_⟩
  intro u hu huU
  have huU' : u < U := huU.trans_le (min_le_left _ _)
  have husmall : u < 1/8 := huU.trans_le (min_le_right _ _)
  obtain ⟨H, hH, hetaChoose⟩ := huChoose u hu huU'
  refine ⟨min H (1/100), lt_min hH (by norm_num), ?_⟩
  intro eta heta hetaH
  have hetaH' : eta < H := hetaH.trans_le (min_le_left _ _)
  have hetasmall : eta < 1/100 := hetaH.trans_le (min_le_right _ _)
  obtain ⟨Z, hZ, hzetaChoose⟩ := hetaChoose eta heta hetaH'
  refine ⟨Z, hZ, ?_⟩
  intro zeta hzeta hzetaZ
  obtain ⟨B, hB, hepsilonChoose⟩ := hzetaChoose zeta hzeta hzetaZ
  refine ⟨B, hB, ?_⟩
  intro epsilon hepsilon hepsilonB
  obtain ⟨hsg, ha', hu', heta', hzeta', hepsilon', hcover⟩ :=
    hepsilonChoose epsilon hepsilon hepsilonB
  have hmargin : 0 < 2/3-alpha-(2/3)*(1-alpha)*eta := by
    nlinarith [mul_nonneg ha.le heta.le]
  let hp : Positive alpha ⟨u, eta, zeta, epsilon⟩ :=
    ⟨ha, ha', hu, husmall, heta, hetasmall, hzeta, hzeta',
      hepsilon, by linarith, hmargin⟩
  exact ⟨recoveredPhysicalModel alpha ⟨u, eta, zeta, epsilon⟩ hp hsg hcover⟩

end RitzPk.Completion.Planar
