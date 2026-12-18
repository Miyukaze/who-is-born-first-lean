module
public import Shape.Coordinates

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Shape

/-! The interval bound for the derivative of a monotone function implies
that its difference from the smooth profile is monotone. The range bound
then eliminates all possible excess increments, even at jump points. -/

lemma line_rigidity {g : ℝ → ℝ} (hg : Monotone g) (hr : ∀ t, g t ∈ Icc (0 : ℝ) 1)
    (x : ℝ) (hd : ∀ᵐ t : ℝ, deriv g t = ideal (x,t)) (y : ℝ) :
    g y = profile (x,y) := by
  let p := fun t => profile (x,t)
  have excess : Monotone (fun t => g t - p t) := by
    intro a b hab
    have H := (hg.monotoneOn (uIcc a b)).intervalIntegral_deriv_mem_uIcc
    rw [uIcc_of_le (sub_nonneg.mpr (hg hab))] at H
    have hi : IntervalIntegrable (fun t => ideal (x,t)) volume a b :=
      (ideal_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have E : (∫ t in a..b, deriv g t) = p b - p a := by
      calc
        _ = ∫ t in a..b, ideal (x,t) :=
          intervalIntegral.integral_congr_ae (hd.mono fun _ h _ => h)
        _ = _ := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun t _ => profile_v (x,t)) hi
    have h := H.2
    rw [E] at h
    linarith
  have lo : Tendsto p atBot (𝓝 0) := (tendsto_cdf_atBot normal).comp
    ((tendsto_atBot_add_const_left atBot x tendsto_id).atBot_div_const root_pos)
  have hi : Tendsto p atTop (𝓝 1) := (tendsto_cdf_atTop normal).comp
    ((tendsto_atTop_add_const_left atTop x tendsto_id).atTop_div_const root_pos)
  have lower : 0 - 0 ≤ g y - p y := by
    apply le_of_tendsto ((tendsto_const_nhds (x := (0 : ℝ))).sub lo)
    filter_upwards [eventually_le_atBot y] with t ht
    exact (sub_le_sub_right (hr t).1 _).trans (excess ht)
  have upper : g y - p y ≤ 1 - 1 := by
    apply ge_of_tendsto ((tendsto_const_nhds (x := (1 : ℝ))).sub hi)
    filter_upwards [eventually_ge_atTop y] with t ht
    exact (excess ht).trans (sub_le_sub_right (hr t).2 _)
  change g y = p y
  linarith

lemma dense_rigidity {g p : ℝ → ℝ} {s : Set ℝ} (hg : Monotone g)
    (hp : Continuous p) (hs : Dense s) (h : EqOn g p s) : g = p := by
  funext x
  rcases lt_trichotomy (g x) (p x) with lt | eq | gt
  · obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp
      (hp.continuousAt.eventually (lt_mem_nhds lt))
    obtain ⟨a, ha, hax⟩ := hs.exists_between (show x - δ < x by linarith)
    have hdist : dist a x < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hax.1,hax.2]
    exact False.elim ((not_lt_of_ge ((h ha).symm.le.trans (hg hax.2.le))) (H hdist))
  · exact eq
  · obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.mp
      (hp.continuousAt.eventually (gt_mem_nhds gt))
    obtain ⟨a, ha, hax⟩ := hs.exists_between (show x < x + δ by linarith)
    have hdist : dist a x < δ := by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hax.1,hax.2]
    exact False.elim ((not_lt_of_ge ((hg hax.1.le).trans (h ha).le)) (H hdist))

lemma rigidity {F : ℝ × ℝ → ℝ} (hf : Monotone F) (hr : ∀ z, F z ∈ Icc (0 : ℝ) 1)
    (hd : ∀ᵐ z ∂law, partialV F z = ideal z) : F = profile := by
  have h := Measure.ae_ae_of_ae_prod (law_ae.mp hd)
  funext z
  have he : (fun x => F (x,z.2)) = (fun x => profile (x,z.2)) := by
    apply dense_rigidity (g := fun x => F (x,z.2)) (p := fun x => profile (x,z.2))
      (fun _ _ e => hf ⟨e, le_rfl⟩)
      (continuous_iff_continuousAt.mpr fun x => (profile_u (x,z.2)).continuousAt)
      (Measure.dense_of_ae h)
    intro x hx
    exact line_rigidity (g := fun y => F (x,y)) (fun _ _ e => hf ⟨le_rfl, e⟩)
      (fun _ => hr _) x hx z.2
  exact congrFun he z.1

end Shape
