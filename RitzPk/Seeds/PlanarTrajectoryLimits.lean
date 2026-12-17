import RitzPk.Seeds.PlanarTemporalStorage

/-! Continuity and the actual limiting storage for the explicit path.
The theorem concerns limits of finite-time integrals; identification
with a physical Bellman limit and its full short/forced sectors is a
separate producer. -/
noncomputable section
set_option autoImplicit false
namespace RitzPk.Strip
open Polynomial Filter
open scoped BigOperators Topology

theorem qPath_cont_coeff (k : ℕ) (hk : 0<k) (μ : ℝ) (hμ : μ<1) (p0 : Polynomial ℝ) (j : ℕ) :
    Continuous (fun s => (qFactorPath k μ p0 s).coeff j) := by
  rw [continuous_iff_continuousAt]
  intro s; exact (qFactorPath_deriv k hk μ hμ p0 j s).continuousAt

theorem qVel_cont_coeff (k : ℕ) (hk : 0<k) (μ : ℝ) (hμ : μ<1) (p0 : Polynomial ℝ) (j : ℕ) :
    Continuous (fun s => (qFactorVel k μ p0 s).coeff j) := by
  simp_rw [qFactorVel_coeff,endpointPath,decMode]
  exact ((continuous_const.mul (continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_id)))).mul continuous_const).sub
    (continuous_const.mul (qPath_cont_coeff k hk μ hμ p0 j))

theorem storage_cont_coeff (n m : ℕ) (p y : ℝ → Polynomial ℝ)
    (hp : ∀ s,(p s).natDegree<n) (hy : ∀ s,(y s).natDegree < m)
    (hcp : ∀ i,Continuous (fun s => (p s).coeff i)) (hcy : ∀ j,Continuous (fun s => (y s).coeff j)) :
    Continuous (fun s => storage (p s) (y s)) := by
  have he : (fun s => storage (p s) (y s))=fun s => ∑ i ∈ Finset.range n,∑ j ∈ Finset.range m,
      (p s).coeff i*(y s).coeff j*storageKernel i j := by
    funext s; exact storage_finite n m (p s) (y s) (hp s) (hy s)
  rw [he]
  exact continuous_finset_sum _ (fun i hi => continuous_finset_sum _ (fun j hj =>
    ((hcp i).mul (hcy j)).mul continuous_const))

theorem calibrated_rate_continuous (k : ℕ) (hk : 0<k) (A B μ : ℝ) (hμ : μ<1) (p0 : Polynomial ℝ) :
    Continuous (fun s => unforcedValueRate k A B μ (qFactorPath k μ p0 s) (qFactorVel k μ p0 s)) := by
  let p:=qFactorPath k μ p0
  let v:=qFactorVel k μ p0
  have hp:=qFactorPath_degree k hk μ p0
  have hv:=qFactorVel_degree k hk μ p0
  have hpc:=qPath_cont_coeff k hk μ hμ p0
  have hvc:=qVel_cont_coeff k hk μ hμ p0
  have h1:=storage_cont_coeff k k v p hv hp hvc hpc
  have h2:=storage_cont_coeff k k p v hp hv hpc hvc
  have hp0:Continuous (fun s => (p s).eval 0):=by simpa only [coeff_zero_eq_eval_zero] using hpc 0
  have hv0:Continuous (fun s => (v s).eval 0):=by simpa only [coeff_zero_eq_eval_zero] using hvc 0
  exact (continuous_const.mul (h1.add h2)).add ((continuous_const.mul hp0).mul hv0)

/-- All coefficients of p, including the highest permitted coefficient,
converge to zero at positive exponential rate. -/
theorem qPath_coeff_tendsto_zero (k : ℕ) (μ : ℝ) (hμ : 0<μ) (p0 : Polynomial ℝ) (j : ℕ) :
    Tendsto (fun s => (qFactorPath k μ p0 s).coeff j) atTop (𝓝 0) := by
  simp only [qFactorPath,finitePoly_coeff]
  by_cases hj:j<k
  · simp only [if_pos hj,qFactorCoeff_modes]
    have hpos : 0<(j+1:ℝ):=by positivity
    have h1: Tendsto (fun s => factorSlow k μ p0 j*decMode μ s) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (decMode_tendsto_zero μ hμ)
    have h2: Tendsto (fun s => factorFast k μ p0 j*decMode (j+1:ℝ) s) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul (decMode_tendsto_zero (j+1:ℝ) hpos)
    simpa using h1.add h2
  · simp only [if_neg hj]; exact tendsto_const_nhds

/-- Generic finite sum limit; the actual polynomial spaces do not grow
with time. -/
theorem finiteSum_tendsto {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ) (a : ι → ℝ)
    (h : ∀ i∈S,Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun t => ∑ i ∈ S,f i t) atTop (𝓝 (∑ i ∈ S,a i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0:ℝ)) atTop (𝓝 0))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem storage_tendsto_zero (n m : ℕ) (p y : ℝ → Polynomial ℝ)
    (hp : ∀ s,(p s).natDegree<n) (hy : ∀ s,(y s).natDegree < m)
    (hcp : ∀ i,Tendsto (fun s => (p s).coeff i) atTop (𝓝 0))
    (hcy : ∀ j,Tendsto (fun s => (y s).coeff j) atTop (𝓝 0)) :
    Tendsto (fun s => storage (p s) (y s)) atTop (𝓝 0) := by
  have he : (fun s => storage (p s) (y s))=fun s => ∑ i ∈ Finset.range n,∑ j ∈ Finset.range m,
      (p s).coeff i*(y s).coeff j*storageKernel i j := by
    funext s; exact storage_finite n m (p s) (y s) (hp s) (hy s)
  rw [he]
  have h (i j : ℕ) : Tendsto (fun s => (p s).coeff i*(y s).coeff j*storageKernel i j) atTop (𝓝 0) := by
    simpa using ((hcp i).mul (hcy j)).mul (show Tendsto (fun _ : ℝ => storageKernel i j) atTop (𝓝 (storageKernel i j)) from tendsto_const_nhds)
  have h1 (i : ℕ) : Tendsto (fun s => ∑ j ∈ Finset.range m,(p s).coeff i*(y s).coeff j*storageKernel i j) atTop (𝓝 0) := by
    simpa using finiteSum_tendsto (Finset.range m) _ (fun _ => (0:ℝ)) (fun j hj => h i j)
  simpa using finiteSum_tendsto (Finset.range n) _ (fun _ => (0:ℝ)) (fun i hi => h1 i)

theorem calibrated_value_tendsto_zero (k : ℕ) (hk : 0<k) (A B μ : ℝ) (hμ : 0<μ) (p0 : Polynomial ℝ) :
    Tendsto (fun s => unforcedValue k A B μ (qFactorPath k μ p0 s)) atTop (𝓝 0) := by
  let p:=qFactorPath k μ p0
  have hp:=qFactorPath_degree k hk μ p0
  have h:=qPath_coeff_tendsto_zero k μ hμ p0
  have h1:=storage_tendsto_zero k k p p hp hp h h
  have h0:Tendsto (fun s => (p s).eval 0) atTop (𝓝 0):=by simpa only [coeff_zero_eq_eval_zero] using h 0
  unfold unforcedValue
  simpa using (tendsto_const_nhds.mul h1).add (tendsto_const_nhds.mul (h0.pow 2))

theorem calibrated_long_value_limit (k : ℕ) (hk : 0<k) (A B μ : ℝ)
    (hA : 0<A) (hB : 0<B) (hμeq : B*μ^2=A*B/(A+B)) (hμ0 : 0<μ) (hμ1 : μ<1)
    (p0 : Polynomial ℝ) (hp0 : p0.natDegree<k) :
    Tendsto (fun T => ∫ s in (0:ℝ)..T,longCost k A B (qFactorPath k μ p0 s) (qFactorVel k μ p0 s)
      (unforcedControl k (B/(A+B)) μ p0 s)) atTop (𝓝 (unforcedValue k A B μ p0)) := by
  have he : (fun T => ∫ s in (0:ℝ)..T,longCost k A B (qFactorPath k μ p0 s) (qFactorVel k μ p0 s)
      (unforcedControl k (B/(A+B)) μ p0 s)) = fun T =>
        unforcedValue k A B μ p0-unforcedValue k A B μ (qFactorPath k μ p0 T) := by
    funext T; exact calibrated_finite_time_value k hk A B μ T hA hB hμeq hμ1 p0 hp0
      (calibrated_rate_continuous k hk A B μ hμ1 p0)
  rw [he]
  simpa using tendsto_const_nhds.sub (calibrated_value_tendsto_zero k hk A B μ hμ0 p0)

/-- Verification against all legal decaying unforced trajectories for
which the accumulated cost has a finite limit. The value formula is
not applied to the forced sector. -/
theorem unforced_infinite_time_lower (k : ℕ) (hk : 0<k) (A B μ L : ℝ)
    (hA : 0<A) (hB : 0<B) (hμeq : B*μ^2=A*B/(A+B))
    (p v g : ℝ → Polynomial ℝ) (hp : ∀ s,(p s).natDegree<k) (hv : ∀ s,(v s).natDegree<k)
    (hg : ∀ s,(g s).natDegree≤k) (hg0 : ∀ s,(g s).eval 0=0)
    (hd : ∀ s j,HasDerivAt (fun r => (p r).coeff j) ((v s).coeff j) s)
    (hcost : Continuous (fun s => longCost k A B (p s) (v s) (g s)))
    (hrate : Continuous (fun s => unforcedValueRate k A B μ (p s) (v s)))
    (hdec : ∀ i,Tendsto (fun s => (p s).coeff i) atTop (𝓝 0))
    (hlim : Tendsto (fun T => ∫ s in (0:ℝ)..T,longCost k A B (p s) (v s) (g s)) atTop (𝓝 L)) :
    unforcedValue k A B μ (p 0)≤L := by
  have hstore:=storage_tendsto_zero k k p p hp hp hdec hdec
  have h0 : Tendsto (fun s => (p s).eval 0) atTop (𝓝 0) := by
    simpa only [coeff_zero_eq_eval_zero] using hdec 0
  have hV : Tendsto (fun s => unforcedValue k A B μ (p s)) atTop (𝓝 0) := by
    unfold unforcedValue
    simpa using (tendsto_const_nhds.mul hstore).add (tendsto_const_nhds.mul (h0.pow 2))
  have hleft : Tendsto (fun T => unforcedValue k A B μ (p 0)-unforcedValue k A B μ (p T)) atTop
      (𝓝 (unforcedValue k A B μ (p 0))) := by simpa using tendsto_const_nhds.sub hV
  apply le_of_tendsto_of_tendsto hleft hlim
  filter_upwards [eventually_ge_atTop (0:ℝ)] with T hT
  exact unforced_finite_time_lower k hk A B μ T hT hA hB hμeq p v g hp hv hg hg0 hd hcost hrate

end RitzPk.Strip
