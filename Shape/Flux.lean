module
public import Shape.Slices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Shape

/-! The two one-sided differences share a diagonal. Their sum telescopes
on that diagonal before the limit is taken. This avoids differentiating F
along a diagonal or discarding a singular measure in an equality case. -/

lemma increment_bound {g : ℝ → ℝ} (hg : Monotone g) (hr : ∀ t, g t ∈ Icc (0 : ℝ) 1)
    {h a b : ℝ} (hh : 0 < h) (hab : a ≤ b) :
    (∫⁻ t in Ioc a b, ENNReal.ofReal ((g (t + h) - g t) / h)) ≤ 1 := by
  have hg' : Monotone (fun t => g (t + h)) := fun _ _ e => hg (add_le_add_left e _)
  have hi (x y : ℝ) : IntervalIntegrable g volume x y := hg.intervalIntegrable
  have hj : IntervalIntegrable (fun t => g (t + h)) volume a b := hg'.intervalIntegrable
  have hn (t : ℝ) : 0 ≤ (g (t + h) - g t) / h :=
    div_nonneg (sub_nonneg.mpr (hg (le_add_of_nonneg_right hh.le))) hh.le
  have hk := ((hj.sub (hi a b)).div_const h).def'
  rw [uIoc_of_le hab] at hk
  rw [← ofReal_integral_eq_lintegral_ofReal hk (ae_of_all _ hn),
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_div,
    intervalIntegral.integral_sub hj (hi a b), intervalIntegral.integral_comp_add_right,
    ENNReal.ofReal_le_one]
  rw [div_le_iff₀ hh]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals (hi a (a+h)) (hi (a+h) (b+h))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals (hi a b) (hi b (b+h))
  have h₃ := intervalIntegral.integral_nonneg (μ := volume) (le_add_of_nonneg_right hh.le : a ≤ a + h)
    (fun t _ => (hr t).1)
  have h₄ := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hh.le)
    (hi b (b+h)) intervalIntegrable_const (fun t _ => (hr t).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at h₄
  linarith

def diagonalStep (F : ℝ × ℝ → ℝ) (d h t : ℝ) : ℝ :=
  (F (t + h, t + d) - F (t, t + d - h)) / h

lemma step_limit {F : ℝ × ℝ → ℝ} {d t : ℝ}
    (hu : DifferentiableAt ℝ (fun x => F (x, t+d)) t)
    (hv : DifferentiableAt ℝ (fun y => F (t, y)) (t+d)) :
    Tendsto (fun h => diagonalStep F d h t) (𝓝[≠] 0)
      (𝓝 (partialU F (t,t+d) + partialV F (t,t+d))) := by
  have hneg : Tendsto (fun h : ℝ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨by simpa using (show Tendsto id (𝓝[≠] (0 : ℝ)) (𝓝 0) from
      nhdsWithin_le_nhds).neg,
      eventually_of_mem self_mem_nhdsWithin fun _ hx => neg_ne_zero.mpr hx⟩
  have u := hasDerivAt_iff_tendsto_slope_zero.mp hu.hasDerivAt
  have v := (hasDerivAt_iff_tendsto_slope_zero.mp hv.hasDerivAt).comp hneg
  apply (u.add v).congr'
  filter_upwards with h
  simp only [diagonalStep, Function.comp_apply, smul_eq_mul, sub_eq_add_neg]
  ring

lemma diagonal_bound {F : ℝ × ℝ → ℝ} (hf : Monotone F)
    (hr : ∀ z, F z ∈ Icc (0 : ℝ) 1) (d : ℝ)
    (hd : ∀ᵐ t : ℝ, DifferentiableAt ℝ (fun x => F (x,t+d)) t ∧
        DifferentiableAt ℝ (fun y => F (t,y)) (t+d)) :
    (∫⁻ t : ℝ, ENNReal.ofReal (partialU F (t,t+d) + partialV F (t,t+d))) ≤ 1 := by
  let h (n : ℕ) := 1 / (n + 1 : ℝ)
  have hp (n : ℕ) : 0 < h n := by unfold h; positivity
  have hlim : Tendsto h atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun n => (hp n).ne'⟩
  let J (n : ℕ) := Ioc (-(n : ℝ)) n
  let A (n : ℕ) := (J n).indicator (fun t => ENNReal.ofReal (diagonalStep F d (h n) t))
  have m (n : ℕ) : Measurable (A n) := by
    have hu : Monotone (fun t : ℝ => F (t + h n, t + d)) :=
      fun _ _ e => hf ⟨add_le_add_left e _, add_le_add_left e _⟩
    have hv : Monotone (fun t : ℝ => F (t, t + d - h n)) :=
      fun _ _ e => hf ⟨e, sub_le_sub_right (add_le_add_left e _) _⟩
    exact (((hu.measurable.sub hv.measurable).div measurable_const).ennreal_ofReal).indicator
      measurableSet_Ioc
  have bound (n : ℕ) : (∫⁻ t, A n t) ≤ 1 := by
    let g (t : ℝ) := F (t, t + d - h n)
    have hg : Monotone g := fun _ _ e => hf ⟨e, sub_le_sub_right (add_le_add_left e _) _⟩
    have e (t : ℝ) : diagonalStep F d (h n) t = (g (t + h n) - g t) / h n := by
      unfold diagonalStep g
      rw [show t + h n + d - h n = t + d by ring]
    unfold A J
    simp_rw [e]
    rw [lintegral_indicator measurableSet_Ioc]
    exact increment_bound hg (fun _ => hr _) (hp n) (by linarith [Nat.cast_nonneg (α := ℝ) n])
  refine le_trans ?_ ((lintegral_liminf_le (μ := volume) (u := atTop) m).trans
    (liminf_le_of_frequently_le (Eventually.of_forall bound).frequently))
  apply lintegral_mono_ae
  filter_upwards [hd] with t ht
  have lim := ENNReal.tendsto_ofReal ((step_limit ht.1 ht.2).comp hlim)
  apply le_of_eq
  symm
  apply Tendsto.liminf_eq
  apply lim.congr'
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |t|)] with n hn
  exact (indicator_of_mem (show t ∈ J n from
    ⟨(abs_lt.mp hn).1, (abs_lt.mp hn).2.le⟩)
    (fun s => ENNReal.ofReal (diagonalStep F d (h n) s))).symm

def ideal (z : ℝ × ℝ) : ℝ := rho ((z.1 + z.2) / root) / root

lemma ideal_pos (z : ℝ × ℝ) : 0 < ideal z := div_pos (rho_pos _) root_pos

lemma ideal_cont : Continuous ideal := by
  exact (rho_cont.comp ((continuous_fst.add continuous_snd).div_const root)).div_const root

def flux (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := (partialU F z + partialV F z) / ideal z

lemma flux_meas {F : ℝ × ℝ → ℝ} (hf : Monotone F) : AEMeasurable (flux F) plane :=
  ((horizontal hf).2.add (vertical hf).2).div ideal_cont.measurable.aemeasurable

lemma flux_nn {F : ℝ × ℝ → ℝ} (hf : Monotone F) (z : ℝ × ℝ) : 0 ≤ flux F z :=
  div_nonneg (add_nonneg
    (show Monotone (fun x => F (x,z.2)) from fun _ _ e => hf ⟨e, le_rfl⟩).deriv_nonneg
    (show Monotone (fun y => F (z.1,y)) from fun _ _ e => hf ⟨le_rfl, e⟩).deriv_nonneg)
    (ideal_pos _).le

lemma rho_eq (x : ℝ) : rho x = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x^2) / 2) := by
  simp [rho, gaussianPDFReal_def]

lemma rho_rotate (t d : ℝ) :
    rho t * rho (t+d) = rho ((t + (t+d)) / root) * rho (d / root) := by
  simp only [rho_eq, div_pow, root_sq]
  rw [mul_mul_mul_comm, mul_mul_mul_comm _ (Real.exp _) _ (Real.exp _),
    ← Real.exp_add, ← Real.exp_add]
  ring_nf

lemma weighted_flux (F : ℝ × ℝ → ℝ) (d t : ℝ) :
    weight (t,t+d) * ENNReal.ofReal (flux F (t,t+d)) =
      ENNReal.ofReal (root * rho (d / root)) *
      ENNReal.ofReal (partialU F (t,t+d) + partialV F (t,t+d)) := by
  unfold weight flux ideal
  simp only [← ENNReal.ofReal_mul (rho_pos _).le, rho_rotate]
  rw [← ENNReal.ofReal_mul (mul_pos (rho_pos _) (rho_pos _)).le,
    ← ENNReal.ofReal_mul (mul_pos root_pos (rho_pos _)).le]
  congr 1
  have hr := root_pos
  have hp := rho_pos ((t + (t+d)) / root)
  field_simp

lemma total_weight :
    (∫⁻ d : ℝ, ENNReal.ofReal (root * rho (d / root))) = ENNReal.ofReal 2 := by
  have hr := root_pos
  have he : (fun d : ℝ => d / root) '' univ = univ := by
    rw [image_univ, range_eq_univ]
    exact fun y => ⟨y * root, mul_div_cancel_right₀ _ hr.ne'⟩
  have h := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ
    (fun d _ => ((hasDerivAt_id' d).div_const root).hasDerivWithinAt)
    (fun _ _ _ _ e => div_le_div_of_nonneg_right e hr.le)
    (fun x => ENNReal.ofReal (rho x))
  rw [he, Measure.restrict_univ, lintegral_gaussianPDFReal_eq_one 0 one_ne_zero] at h
  have e (d : ℝ) : ENNReal.ofReal (root * rho (d / root)) =
      ENNReal.ofReal 2 * (ENNReal.ofReal (1 / root) * ENNReal.ofReal (rho (d / root))) := by
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 1 / root), ← ENNReal.ofReal_mul (by norm_num)]
    congr 1
    field_simp
    nlinarith [congrArg (fun x : ℝ => x * rho (d / root)) root_sq]
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← h, mul_one]

lemma flux_bound {F : ℝ × ℝ → ℝ} (hf : Monotone F)
    (hr : ∀ z, F z ∈ Icc (0 : ℝ) 1) :
    (∫⁻ z, ENNReal.ofReal (flux F z) ∂law) ≤ ENNReal.ofReal 2 := by
  let S := fun z : ℝ × ℝ => (z.2, z.2 + z.1)
  have hs : MeasurePreserving S plane plane := measurePreserving_prod_add_swap _ _
  have he : MeasurableEmbedding S := by
    apply Continuous.measurableEmbedding (by unfold S; fun_prop)
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp [S] at h
    exact Prod.ext (by dsimp; linarith [h.1, h.2]) h.1
  let W := fun z => weight z * ENNReal.ofReal (flux F z)
  have hm : AEMeasurable W plane := weight_meas.aemeasurable.mul (flux_meas hf).ennreal_ofReal
  have hw : ∀ᵐ z ∂plane, weight z < ∞ :=
    ae_of_all _ fun _ => ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  rw [law_eq, lintegral_withDensity_eq_lintegral_mul_non_measurable _ weight_meas hw]
  change (∫⁻ z, W z ∂plane) ≤ _
  rw [← hs.lintegral_comp_emb he, plane, lintegral_prod (fun z => W (S z)) (hm.comp_quasiMeasurePreserving
    hs.quasiMeasurePreserving), ← total_weight]
  apply lintegral_mono_ae
  filter_upwards [Measure.ae_ae_of_ae_prod (hs.quasiMeasurePreserving.ae
    ((horizontal hf).1.and (vertical hf).1))] with d hd
  change (∫⁻ t, weight (t,t+d) * ENNReal.ofReal (flux F (t,t+d))) ≤ _
  simp_rw [weighted_flux]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact (mul_le_mul_right (diagonal_bound hf hr d hd) _).trans (mul_one _).le

end Shape
