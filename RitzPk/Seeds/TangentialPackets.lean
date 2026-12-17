import RitzPk.Seeds.PacketEnumeration
import RitzPk.Polynomial.LineIdentity

noncomputable section
set_option autoImplicit false
namespace RitzPk
open RitzMain.Analysis.Sobolev Polynomial
open scoped BigOperators Classical

private theorem affine_line_power_degree (a b : ℝ) (j : ℕ) :
    ((C a+C b*X)^j : Polynomial ℝ).natDegree ≤ j := by
  have hbase : (C a+C b*X : Polynomial ℝ).natDegree ≤ 1 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · simp
    · exact Polynomial.natDegree_mul_le.trans (by simp)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    exact Polynomial.natDegree_mul_le.trans (by omega)

/-- The actual line restriction has total degree at most k, including
all tangential variables and every coefficient of the original field. -/
theorem linePolynomial_natDegree_le {m k : ℕ} (c : Coefficients m k) (a b : E m) :
    (linePolynomial c a b).natDegree ≤ k := by
  unfold linePolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro α hα
  have hprod : ∀ s : Finset (Fin m),
      (∏ i ∈ s, (C (a i)+C (b i)*X)^exponent α i : Polynomial ℝ).natDegree ≤
        ∑ i ∈ s, exponent α i := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi,Finset.sum_insert hi]
      have hp := affine_line_power_degree (a i) (b i) (exponent α i)
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp ih)
  have hp := hprod Finset.univ
  have ha := exponent_sum_le α
  apply Polynomial.natDegree_mul_le.trans
  simpa only [Polynomial.natDegree_C,zero_add] using hp.trans ha

/-- Tangential placement of one packet. The affine map B can in
particular be the actual scaled signed orthogonal permutation t O. -/
def tangentialPacketMap {m : ℕ} (base step : E m) (B : E m →ᵃ[ℝ] E m)
    (n : ℕ) (w : PacketWord n) : E m →ᵃ[ℝ] E m where
  toFun z := base+B z+(packetNode n w : ℝ) • step
  linear := B.linear
  map_vadd' z v := by
    change base+B (v+z)+(packetNode n w : ℝ) • step =
      B.linear v+(base+B z+(packetNode n w : ℝ) • step)
    rw [show B (v + z) = B.linear v + B z from B.map_vadd z v]
    change base+(B.linear v+B z)+(packetNode n w : ℝ) • step = _
    abel

def tangentialPacketPullback {m : ℕ} (k : ℕ) (base step : E m)
    (B : E m →ᵃ[ℝ] E m) (n : ℕ) (w : PacketWord n) :
    Module.End ℝ (totalDegreeSpace m k) where
  toFun p := ⟨fun z => p.val (tangentialPacketMap base step B n w z),
    totalDegree_comp_affine p.property _⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def tangentialStagePullback {m : ℕ} (k : ℕ) (base step : E m)
    (B : E m →ᵃ[ℝ] E m) (b : Bool) : Module.End ℝ (totalDegreeSpace m k) :=
  ∑ w : PacketWord (k+1),
    if packetParity (k+1) w = b then tangentialPacketPullback k base step B (k+1) w else 0

theorem tangentialStagePullback_apply {m : ℕ} (k : ℕ) (base step : E m)
    (B : E m →ᵃ[ℝ] E m) (b : Bool) (p : totalDegreeSpace m k) (z : E m) :
    (tangentialStagePullback k base step B b p).val z =
      packetStageSum (k+1) b (fun j => p.val (base+B z+(j:ℝ) • step)) := by
  unfold tangentialStagePullback packetStageSum
  simp only [LinearMap.sum_apply,Submodule.coe_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro w hw
  split_ifs <;> rfl

/-- Equality is of the whole pullback operators on P_k(R^m), rather
than equality on selected low-degree coordinates or on one test field. -/
theorem tangentialStagePullback_eq {m : ℕ} (k : ℕ) (base step : E m)
    (B : E m →ᵃ[ℝ] E m) :
    tangentialStagePullback k base step B false =
      tangentialStagePullback k base step B true := by
  ext p z
  rw [tangentialStagePullback_apply,tangentialStagePullback_apply]
  obtain ⟨c,hc⟩ := (mem_totalDegreeSpace_iff _).mp p.property
  have h := packet_polynomial_balance k (linePolynomial c (base+B z) step)
    (linePolynomial_natDegree_le c (base+B z) step) 0
  simp only [zero_add,linePolynomial_eval] at h
  simpa only [hc] using h

/-- The exact packet cancellation survives the finite collection of
distinct packet centers. No relation between their polynomials is used. -/
def tangentialNetworkStage {m : ℕ} {ι : Type*} [Fintype ι]
    (k : ℕ) (base : ι → E m) (step : E m) (B : E m →ᵃ[ℝ] E m)
    (b : Bool) : Module.End ℝ (totalDegreeSpace m k) :=
  ∑ i, tangentialStagePullback k (base i) step B b

theorem tangentialNetworkStage_eq {m : ℕ} {ι : Type*} [Fintype ι]
    (k : ℕ) (base : ι → E m) (step : E m) (B : E m →ᵃ[ℝ] E m) :
    tangentialNetworkStage k base step B false =
      tangentialNetworkStage k base step B true := by
  unfold tangentialNetworkStage
  apply Finset.sum_congr rfl
  intro i hi
  exact tangentialStagePullback_eq k (base i) step B

/-- The middle tangential polynomial is independent of both exterior
ones. It cancels because the two actual stage operators are equal. -/
theorem tangential_three_network_contrast {m : ℕ} {ι : Type*} [Fintype ι]
    (k : ℕ) (base : ι → E m) (step : E m) (B : E m →ᵃ[ℝ] E m)
    (p₀ p₁ p₂ : totalDegreeSpace m k) :
    tangentialNetworkStage k base step B false (p₀-p₁)+
      tangentialNetworkStage k base step B true (p₁-p₂) =
        tangentialNetworkStage k base step B false (p₀-p₂) := by
  rw [← tangentialNetworkStage_eq k base step B]
  rw [← map_add]
  congr 1
  abel

theorem tangential_weighted_port_defect {m : ℕ} {ι : Type*} [Fintype ι]
    (k : ℕ) (base : ι → E m) (step : E m) (B : E m →ᵃ[ℝ] E m)
    (r W : ℝ) (p₀ p₁ p₂ : totalDegreeSpace m k) :
    r • (tangentialNetworkStage k base step B false (p₀-p₁)+
      tangentialNetworkStage k base step B true (p₁-p₂))-W • (p₀-p₂) =
        (r • tangentialNetworkStage k base step B false-W • (LinearMap.id : Module.End ℝ (totalDegreeSpace m k))) (p₀-p₂) := by
  rw [tangential_three_network_contrast]
  rfl

end RitzPk
