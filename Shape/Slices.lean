module
public import Shape.Gaussian

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Shape

/-! A coordinatewise monotone function need not be Borel on the plane.
Use a countable test on each vertical line, measurable in both coordinates.
At points passing the test, monotonicity extends the estimates to all real
arguments, including the centre itself. -/

lemma rational_mesh :
    ∃ r : ℕ → ℝ → ℚ, (∀ n, Measurable (r n)) ∧ (∀ n x, x < (r n x : ℝ)) ∧
      ∀ x, Tendsto (fun n => (r n x : ℝ)) atTop (𝓝 x) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let P (n : ℕ) (x : ℝ) (i : ℕ) := x < (e i : ℝ) ∧ (e i : ℝ) < x + 1 / (n + 1 : ℝ)
  have ex (n : ℕ) (x : ℝ) : ∃ i, P n x i := by
    obtain ⟨q, hq⟩ := exists_rat_btwn (show x < x + 1 / (n + 1 : ℝ) by
      exact lt_add_of_pos_right _ (by positivity))
    obtain ⟨i, rfl⟩ := he q
    exact ⟨i, hq⟩
  let r (n : ℕ) (x : ℝ) := e (Nat.find (ex n x))
  have hr (n : ℕ) (x : ℝ) : x < (r n x : ℝ) ∧ (r n x : ℝ) < x + 1 / (n + 1 : ℝ) :=
    Nat.find_spec (ex n x)
  refine ⟨r, fun n => Measurable.of_discrete (f := e) |>.comp
    (measurable_find (ex n) fun i => ?_), fun n x => (hr n x).1, fun x => ?_⟩
  · exact (measurableSet_lt measurable_id measurable_const).inter
      (measurableSet_lt measurable_const (measurable_id.add measurable_const))
  · have h : Tendsto (fun n : ℕ => x + 1 / (n + 1 : ℝ)) atTop (𝓝 x) := by
      simpa using (tendsto_const_nhds (x := x)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => (hr n x).1.le) (fun n => (hr n x).2.le)

def Test (g : ℝ → ℝ) (x a b : ℝ) : Prop :=
  ∀ c : ℚ, 0 < (c : ℝ) → ∃ d : ℚ, 0 < (d : ℝ) ∧ ∀ q : ℚ,
    |(q : ℝ) - x| < (d : ℝ) →
      |g q - a - ((q : ℝ) - x) * b| ≤ (c : ℝ) * |(q : ℝ) - x|

lemma deriv_test {g : ℝ → ℝ} {x b : ℝ} (h : HasDerivAt g b x) : Test g x (g x) b := by
  intro c hc
  obtain ⟨e, he, he'⟩ := Metric.eventually_nhds_iff.mp (h.isLittleO.def hc)
  obtain ⟨d, hd, hd'⟩ := exists_rat_btwn he
  refine ⟨d, hd, fun q hq => ?_⟩
  simpa only [Real.norm_eq_abs, smul_eq_mul] using
    he' (show dist (q : ℝ) x < e by rw [Real.dist_eq]; exact hq.trans hd')

lemma test_deriv {g : ℝ → ℝ} {x a b : ℝ} (hg : Monotone g)
    (ht : Test g x a b) : HasDerivAt g b x := by
  obtain ⟨r, _, hr, hr'⟩ := rational_mesh
  have est (c : ℝ) (hc : 0 < c) : ∀ᶠ y in 𝓝 x, |g y - a - (y - x) * b| ≤ c * |y - x| := by
    obtain ⟨u, hu, hu'⟩ := exists_rat_btwn hc
    obtain ⟨d, hd, H⟩ := ht u hu
    apply Metric.eventually_nhds_iff.mpr
    refine ⟨d, hd, fun y hy => ?_⟩
    rw [Real.dist_eq] at hy
    have low : Tendsto (fun n => ((-r n (-y) : ℚ) : ℝ)) atTop (𝓝 y) := by
      simpa using (hr' (-y)).neg
    have high := hr' y
    apply le_trans _ (mul_le_mul_of_nonneg_right hu'.le (abs_nonneg (y - x)))
    rw [abs_le]
    constructor
    · have h := (low.sub_const x).abs
      apply le_of_tendsto_of_tendsto (h.const_mul (u : ℝ)).neg
        ((tendsto_const_nhds (x := g y - a)).sub ((low.sub_const x).mul_const b))
      filter_upwards [h.eventually (gt_mem_nhds hy)] with n hn
      have hq := (abs_le.mp (H (-r n (-y)) hn)).1
      exact hq.trans (sub_le_sub_right (sub_le_sub_right
        (hg (by simpa using neg_le_neg (hr n (-y)).le)) _) _)
    · have h := (high.sub_const x).abs
      apply le_of_tendsto_of_tendsto
        ((tendsto_const_nhds (x := g y - a)).sub ((high.sub_const x).mul_const b))
        (h.const_mul (u : ℝ))
      filter_upwards [h.eventually (gt_mem_nhds hy)] with n hn
      exact (sub_le_sub_right (sub_le_sub_right (hg (hr n y).le) _) _).trans
        (abs_le.mp (H (r n y) hn)).2
  have e : g x = a := by
    have h := (est 1 one_pos).self_of_nhds
    simpa [sub_eq_zero] using h
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  simpa only [Real.norm_eq_abs, smul_eq_mul, e] using est c hc

lemma test_meas {F a b : ℝ × ℝ → ℝ} (hf : Monotone F)
    (ha : Measurable a) (hb : Measurable b) :
    MeasurableSet {z : ℝ × ℝ | Test (fun y => F (z.1, y)) z.2 (a z) (b z)} := by
  unfold Test
  rw [ofPred_forall]
  refine MeasurableSet.iInter fun c => MeasurableSet.imp (MeasurableSet.const _) ?_
  rw [ofPred_exists]
  have hand {P Q : ℝ × ℝ → Prop} (hp : MeasurableSet {z | P z}) (hq : MeasurableSet {z | Q z}) :
      MeasurableSet {z | P z ∧ Q z} := hp.inter hq
  refine MeasurableSet.iUnion fun d => hand (MeasurableSet.const _) ?_
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro q
  have hm : Monotone (fun x : ℝ => F (x, (q : ℝ))) := fun _ _ h => hf ⟨h, le_rfl⟩
  have hq : Measurable (fun z : ℝ × ℝ => F (z.1, (q : ℝ))) := hm.measurable.comp measurable_fst
  simp only [← Real.norm_eq_abs]
  apply MeasurableSet.imp
  · apply measurableSet_lt <;> fun_prop
  · apply measurableSet_le
    · exact ((hq.sub ha).sub ((measurable_const.sub measurable_snd).mul hb)).norm
    · fun_prop

lemma vertical {F : ℝ × ℝ → ℝ} (hf : Monotone F) :
    (∀ᵐ z ∂plane, DifferentiableAt ℝ (fun y => F (z.1, y)) z.2) ∧
      AEMeasurable (partialV F) plane := by
  obtain ⟨r, hr, hlt, hlim⟩ := rational_mesh
  let v (n : ℕ) (z : ℝ × ℝ) := F (z.1, (r n z.2 : ℝ))
  have vm (n : ℕ) : Measurable (v n) := by
    have H : Measurable (fun w : ℝ × ℚ => F (w.1, w.2)) := by
      apply measurable_from_prod_countable_left
      intro q
      exact (show Monotone (fun x : ℝ => F (x, (q : ℝ))) from
        fun _ _ h => hf ⟨h, le_rfl⟩).measurable
    exact H.comp (measurable_fst.prodMk ((hr n).comp measurable_snd))
  let a (z : ℝ × ℝ) := liminf (fun n => v n z) atTop
  have ha : Measurable a := Measurable.liminf vm
  let b (z : ℝ × ℝ) := liminf (fun n => (v n z - a z) / ((r n z.2 : ℝ) - z.2)) atTop
  have hb : Measurable b := by
    refine Measurable.liminf fun n => ( (vm n).sub ha).div (Measurable.sub ?_ measurable_snd)
    exact (Measurable.of_discrete (f := ((↑) : ℚ → ℝ))).comp ((hr n).comp measurable_snd)
  have mono (x : ℝ) : Monotone (fun y => F (x, y)) := fun _ _ h => hf ⟨le_rfl, h⟩
  have ht : ∀ᵐ z ∂plane, Test (fun y => F (z.1, y)) z.2 (a z) (b z) := by
    apply (Measure.ae_prod_iff_ae_ae (test_meas hf ha hb)).mpr
    apply ae_of_all
    intro x
    filter_upwards [(mono x).ae_differentiableAt] with y hy
    have e : a (x,y) = F (x,y) := (hy.continuousAt.tendsto.comp (hlim y)).liminf_eq
    have e' : b (x,y) = deriv (fun t => F (x,t)) y := by
      have ht' : Tendsto (fun n => (r n y : ℝ)) atTop (𝓝[≠] y) :=
        tendsto_nhdsWithin_iff.mpr ⟨hlim y, Eventually.of_forall fun n => (hlt n y).ne'⟩
      have H := ((hasDerivAt_iff_tendsto_slope.mp hy.hasDerivAt).comp ht').liminf_eq
      simpa only [b, v, e, Function.comp_def, slope_def_field] using H
    rw [e, e']
    exact deriv_test hy.hasDerivAt
  have H := ht.mono fun z hz => test_deriv (mono z.1) hz
  exact ⟨H.mono fun _ h => h.differentiableAt, hb.aemeasurable.congr
    (H.mono fun _ h => h.deriv.symm)⟩

lemma horizontal {F : ℝ × ℝ → ℝ} (hf : Monotone F) :
    (∀ᵐ z ∂plane, DifferentiableAt ℝ (fun x => F (x, z.2)) z.1) ∧
      AEMeasurable (partialU F) plane := by
  have h := vertical (show Monotone (F ∘ Prod.swap) from fun _ _ h => hf ⟨h.2, h.1⟩)
  have hs : QuasiMeasurePreserving Prod.swap plane plane :=
    Measure.measurePreserving_swap.quasiMeasurePreserving
  exact ⟨hs.ae h.1, h.2.comp_quasiMeasurePreserving hs⟩

end Shape
