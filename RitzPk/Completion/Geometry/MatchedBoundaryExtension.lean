import RitzPk.Completion.Geometry.MatchedBoundaryTransport
import RitzPk.Completion.Geometry.PieceNormalBoundaryExtension

noncomputable section
set_option autoImplicit false

namespace RitzPk.Completion.Geometry.Matched
open RitzMain.Analysis.Sobolev RitzMain.Geometry Set Metric
open scoped Topology NNReal

variable {d : ℕ}

/-- Structural constants precede the map and its residual budget. The
given map need only satisfy the set-restricted residual inequality. -/
theorem exists_translated_extension (hd : 2 ≤ d)
    (s : Set (E d)) (hs : Bornology.IsBounded s) (a : E d) (ha : a ∈ s) :
    ∃ C D ε : ℝ, 1 ≤ C ∧ 0 < D ∧ 0 < ε ∧
      ∀ (Y : E d → E d) (b : ℝ), 0 ≤ b → b < ε →
        (∀ x ∈ s, ∀ y ∈ s,
          dist (Y x-x) (Y y-y) ≤ b*dist x y) →
        ∃ Z : E d ≃ₜ E d,
          (∀ x ∈ s, Z x=Y x) ∧
          (∀ x, dist (Z x) ((Y a-a)+x) ≤ D*b) ∧
          (∀ x y, dist (Z x-x) (Z y-y) ≤ C*b*dist x y) ∧
          (∀ x y, dist (Z.symm x) (Z.symm y) ≤ 2*dist x y) := by
  classical
  letI : NeZero d := ⟨by omega⟩
  obtain ⟨C₀,hC₀,hext⟩ := exists_bounded_lipschitz_extension_constant (E := E d)
  obtain ⟨R,hR,hRbound⟩ := hs.exists_pos_norm_le
  let C : ℝ := max 1 (C₀ : ℝ)
  let D : ℝ := 2*C*R
  let ε : ℝ := 1/(2*C)
  have hC : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hC₀le : (C₀ : ℝ) ≤ C := le_max_right _ _
  have hD : 0 < D := mul_pos (mul_pos (by norm_num) hCpos) hR
  have hε : 0 < ε := by dsimp only [ε]; positivity
  refine ⟨C,D,ε,hC,hD,hε,?_⟩
  intro Y b hb hbε hres
  have hCb : C*b < 1/2 := by
    have h := (lt_div_iff₀ (by positivity : 0 < 2*C)).mp hbε
    nlinarith
  let t : E d := Y a-a
  let g : E d → E d := fun x => (Y x-x)-t
  have hg : LipschitzOnWith ⟨b,hb⟩ g s := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    simpa only [g,dist_sub_right,NNReal.coe_mk] using! hres x hx y hy
  have hnorm : ∀ x ∈ s, ‖g x‖ ≤ (⟨2*R*b,by positivity⟩ : ℝ≥0) := by
    intro x hx
    have hdist : dist x a ≤ 2*R := by
      calc
        dist x a = ‖x-a‖ := dist_eq_norm _ _
        _ ≤ ‖x‖+‖a‖ := norm_sub_le _ _
        _ ≤ R+R := add_le_add (hRbound x hx) (hRbound a ha)
        _ = 2*R := by ring
    calc
      ‖g x‖ = dist (Y x-x) (Y a-a) := by rw [dist_eq_norm]
      _ ≤ b*dist x a := hres x hx a ha
      _ ≤ b*(2*R) := mul_le_mul_of_nonneg_left hdist hb
      _ = (⟨2*R*b,by positivity⟩ : ℝ≥0) := by
        simp only [NNReal.coe_mk]
        ring
  obtain ⟨e,heq,he,henorm⟩ := hext s g ⟨b,hb⟩ ⟨2*R*b,by positivity⟩ hg hnorm
  have hehalf : LipschitzWith (1/2 : ℝ≥0) e := by
    apply he.weaken
    have h := (mul_le_mul_of_nonneg_right hC₀le hb).trans hCb.le
    exact_mod_cast h
  obtain ⟨H,hH,_hHlip,_hHinv⟩ :=
    RitzMain.Geometry.Collar.exists_halfLipschitz_ambientHomeomorph hehalf
  let Z : E d ≃ₜ E d := H.trans (Homeomorph.addLeft t)
  have hZ (x : E d) : Z x=t+(x+e x) := by
    change t+H x=t+(x+e x)
    rw [hH]
  have hZres (x : E d) : Z x-x=t+e x := by
    rw [hZ]
    abel
  have hresZ : ∀ x y, dist (Z x-x) (Z y-y) ≤ C*b*dist x y := by
    intro x y
    rw [hZres,hZres,dist_add_left]
    have h := he.dist_le_mul x y
    have hcoef : (C₀ : ℝ)*b ≤ C*b :=
      mul_le_mul_of_nonneg_right hC₀le hb
    calc
      dist (e x) (e y) ≤ ((C₀ : ℝ)*b)*dist x y := by
        simpa only [NNReal.coe_mul,NNReal.coe_mk] using! h
      _ ≤ C*b*dist x y := mul_le_mul_of_nonneg_right hcoef dist_nonneg
  refine ⟨Z,?_,?_,hresZ,?_⟩
  · intro x hx
    rw [hZ,heq hx]
    dsimp only [g,t]
    abel
  · intro x
    have heval : ‖e x‖ ≤ (C₀ : ℝ)*(2*R*b) := by
      simpa only [NNReal.coe_mul,NNReal.coe_mk] using! henorm x
    have hcoef := mul_le_mul_of_nonneg_right hC₀le
      (show 0 ≤ 2*R*b by positivity)
    calc
      dist (Z x) ((Y a-a)+x) = ‖e x‖ := by
        rw [hZ,dist_eq_norm]
        congr 1
        dsimp only [t]
        abel
      _ ≤ C*(2*R*b) := heval.trans hcoef
      _ = D*b := by dsimp only [D]; ring
  · intro x y
    have hresAll : ∀ u ∈ (Set.univ : Set (E d)), ∀ v ∈ (Set.univ : Set (E d)),
        dist (Z u-u) (Z v-v) ≤ (C*b)*dist u v :=
      fun u _ v _ => hresZ u v
    have hlower := residual_lower_dist hresAll
      (Set.mem_univ (Z.symm x)) (Set.mem_univ (Z.symm y))
    rw [Z.apply_symm_apply,Z.apply_symm_apply] at hlower
    have hhalf : (1/2 : ℝ)*dist (Z.symm x) (Z.symm y) ≤
        (1-C*b)*dist (Z.symm x) (Z.symm y) :=
      mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    linarith

/-- Agreement with the given boundary map identifies the actual target
frontier. This lemma deliberately makes no inference about occupied sides. -/
theorem extension_boundary_image {Ω U : TopologicalSpace.Opens (E d)}
    (Y Z : E d ≃ₜ E d)
    (himage : Y '' (Ω : Set (E d))=(U : Set (E d)))
    (heq : ∀ x ∈ frontier (Ω : Set (E d)), Z x=Y x) :
    Z '' frontier (Ω : Set (E d))=frontier (U : Set (E d)) := by
  calc
    Z '' frontier (Ω : Set (E d)) = Y '' frontier (Ω : Set (E d)) := by
      apply Set.Subset.antisymm
      · rintro y ⟨x,hx,rfl⟩
        exact ⟨x,hx,(heq x hx).symm⟩
      · rintro y ⟨x,hx,rfl⟩
        exact ⟨x,hx,heq x hx⟩
    _ = frontier (U : Set (E d)) := boundary_image Y himage

end RitzPk.Completion.Geometry.Matched
