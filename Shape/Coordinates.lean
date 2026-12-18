module
public import Shape.Flux

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Shape

def pull (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ := f ∘ chart

lemma pull_mono {f : ℝ × ℝ → ℝ} (hf : Admissible f) : Monotone (pull f) := by
  intro z w h
  exact (hf.2.1 _ (phi_mem z.2) (phi_mem _) (phi_mem _) (phi_strict.monotone h.1)).trans
    (hf.2.2 _ (phi_mem w.1) (phi_mem _) (phi_mem _) (phi_strict.monotone h.2))

lemma pull_range {f : ℝ × ℝ → ℝ} (hf : Admissible f) (z : ℝ × ℝ) :
    pull f z ∈ Icc (0 : ℝ) 1 := hf.1 _ (phi_mem _) _ (phi_mem _)

lemma ae_chart {p : ℝ × ℝ → Prop} :
    (∀ᵐ z ∂square, p z) ↔ ∀ᵐ z ∂plane, p (chart z) := by
  rw [← chart_map, chart_embed.ae_map_iff, law_ae]

lemma law_ac : law ≪ plane := by rw [law_eq]; exact withDensity_absolutelyContinuous _ _

lemma unpull_deriv {g : ℝ → ℝ} {a x : ℝ} (h : HasDerivAt (g ∘ Phi) a x) :
    HasDerivAt g (a / rho x) (Phi x) := by
  have H : HasDerivAt (g ∘ Phi) a (probit (Phi x)) := by rwa [probit_phi]
  rw [div_eq_mul_inv]
  apply (H.comp _ (probit_deriv x)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (phi_mem x)] with y hy
  simp only [Function.comp_apply, phi_probit hy]

lemma chart_derivs {f : ℝ × ℝ → ℝ} (hf : Admissible f) :
    ∀ᵐ z ∂plane,
      HasDerivAt (fun u => f (u, Phi z.2)) (partialU (pull f) z / rho z.1) (Phi z.1) ∧
      HasDerivAt (fun v => f (Phi z.1, v)) (partialV (pull f) z / rho z.2) (Phi z.2) ∧
      0 ≤ partialU (pull f) z ∧ 0 ≤ partialV (pull f) z := by
  have m := pull_mono hf
  filter_upwards [(horizontal m).1, (vertical m).1] with z h k
  exact ⟨unpull_deriv h.hasDerivAt, unpull_deriv k.hasDerivAt,
    (show Monotone (fun x => pull f (x,z.2)) from fun _ _ e => m ⟨e, le_rfl⟩).deriv_nonneg,
    (show Monotone (fun y => pull f (z.1,y)) from fun _ _ e => m ⟨le_rfl, e⟩).deriv_nonneg⟩

lemma square_derivs {f : ℝ × ℝ → ℝ} (hf : Admissible f) :
    ∀ᵐ z ∂square, DifferentiableAt ℝ (fun u => f (u, z.2)) z.1 ∧
      DifferentiableAt ℝ (fun v => f (z.1, v)) z.2 ∧
      0 ≤ partialU f z ∧ 0 ≤ partialV f z := by
  apply ae_chart.mpr
  filter_upwards [chart_derivs hf] with z h
  exact ⟨h.1.differentiableAt, h.2.1.differentiableAt,
    (div_nonneg h.2.2.1 (rho_pos _).le).trans h.1.deriv.ge,
    (div_nonneg h.2.2.2 (rho_pos _).le).trans h.2.1.deriv.ge⟩

lemma chart_values {f : ℝ × ℝ → ℝ} (hf : Admissible f) :
    ∀ᵐ z ∂law, partialU f (chart z) = partialU (pull f) z / rho z.1 ∧
      partialV f (chart z) = partialV (pull f) z / rho z.2 ∧
      0 ≤ partialU (pull f) z ∧ 0 ≤ partialV (pull f) z :=
  law_ae.mpr ((chart_derivs hf).mono fun _ h => ⟨h.1.deriv, h.2.1.deriv, h.2.2⟩)

lemma partials_meas {f : ℝ × ℝ → ℝ} (hf : Admissible f) :
    AEMeasurable (partialU f) square ∧ AEMeasurable (partialV f) square := by
  rw [← chart_map, chart_embed.aemeasurable_map_iff, chart_embed.aemeasurable_map_iff]
  have m := pull_mono hf
  have hu : AEMeasurable (fun z => partialU (pull f) z / rho z.1) law :=
    ((horizontal m).2.div (rho_cont.measurable.comp measurable_fst).aemeasurable).mono_ac law_ac
  have hv : AEMeasurable (fun z => partialV (pull f) z / rho z.2) law :=
    ((vertical m).2.div (rho_cont.measurable.comp measurable_snd).aemeasurable).mono_ac law_ac
  exact ⟨hu.congr ((chart_values hf).mono fun _ h => h.1.symm),
    hv.congr ((chart_values hf).mono fun _ h => h.2.1.symm)⟩

lemma log_meas {f : ℝ × ℝ → ℝ} (hf : Admissible f) : AEMeasurable (logProduct f) square :=
  ((partials_meas hf).1.mul (partials_meas hf).2).log

lemma cost_meas {f : ℝ × ℝ → ℝ} (hf : Admissible f) : AEMeasurable (logCost f) square := by
  let c (x : ℝ) : ℝ≥0∞ := if 0 < x then ENNReal.ofReal (-Real.log x) else ⊤
  have hc : Measurable c := by
    exact Measurable.ite measurableSet_Ioi (measurable_id.log.neg.ennreal_ofReal) measurable_const
  exact hc.comp_aemeasurable ((partials_meas hf).1.mul (partials_meas hf).2)

def profile (z : ℝ × ℝ) := Phi ((z.1 + z.2) / root)

lemma pull_star : pull star = profile := by
  ext z
  simp [pull, chart, star, profile, root]

lemma star_admissible : Admissible star := by
  refine ⟨fun _ _ _ _ => Ioo_subset_Icc_self (phi_mem _), ?_, ?_⟩
  · intro v _ x hx y hy h
    exact phi_strict.monotone (div_le_div_of_nonneg_right
      (add_le_add_left (probit_strict.monotoneOn hx hy h) _) root_pos.le)
  · intro u _ x hx y hy h
    exact phi_strict.monotone (div_le_div_of_nonneg_right
      (add_le_add_right (probit_strict.monotoneOn hx hy h) _) root_pos.le)

lemma profile_u (z : ℝ × ℝ) :
    HasDerivAt (fun t => profile (t,z.2)) (ideal z) z.1 := by
  have h := (phi_deriv ((z.1 + z.2) / root)).comp z.1
    (((hasDerivAt_id' z.1).add_const z.2).div_const root)
  simpa only [Function.comp_def, profile, ideal, mul_one_div] using h

lemma profile_v (z : ℝ × ℝ) :
    HasDerivAt (fun t => profile (z.1,t)) (ideal z) z.2 := by
  have h := (phi_deriv ((z.1 + z.2) / root)).comp z.2
    (((hasDerivAt_id' z.2).const_add z.1).div_const root)
  simpa only [Function.comp_def, profile, ideal, mul_one_div] using h

lemma pull_eq_iff (f : ℝ × ℝ → ℝ) :
    pull f = profile ↔ EqOn f star (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
  rw [← pull_star]
  constructor
  · intro e z hz
    have H := congrFun e (probit z.1, probit z.2)
    simpa only [pull, Function.comp_apply, chart, Prod.map_apply, phi_probit hz.1,
      phi_probit hz.2] using H
  · intro h
    funext z
    exact h (show chart z ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 from ⟨phi_mem _, phi_mem _⟩)

end Shape
