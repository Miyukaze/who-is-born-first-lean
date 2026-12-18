module
public import Shape.Basic

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Shape

abbrev normal : Measure ℝ := gaussianReal 0 1
abbrev plane : Measure (ℝ × ℝ) := volume.prod volume
abbrev law : Measure (ℝ × ℝ) := normal.prod normal
abbrev chart := Prod.map Phi Phi
abbrev rho := gaussianPDFReal 0 1
abbrev root := Real.sqrt 2

lemma root_pos : 0 < root := by unfold root; positivity
lemma root_sq : root ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma rho_pos (x : ℝ) : 0 < rho x := gaussianPDFReal_pos _ _ _ one_ne_zero
lemma rho_cont : Continuous rho := by
  unfold rho gaussianPDFReal
  fun_prop

lemma phi_deriv (x : ℝ) : HasDerivAt Phi (rho x) x := by
  have hi : Integrable rho := integrable_gaussianPDFReal _ _
  have he (y : ℝ) : Phi y = (∫ t in (0 : ℝ)..y, rho t) + ∫ t in Iic (0 : ℝ), rho t := by
    rw [Phi, cdf_eq_real, Measure.real, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg (fun t => (rho_pos t).le)),
      ← intervalIntegral.integral_Iic_sub_Iic hi.integrableOn hi.integrableOn, sub_add_cancel]
  rw [funext he]
  exact (intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    rho_cont.stronglyMeasurable.stronglyMeasurableAtFilter rho_cont.continuousAt).add_const _

lemma phi_cont : Continuous Phi := continuous_iff_continuousAt.mpr fun x =>
  (phi_deriv x).continuousAt

lemma phi_strict : StrictMono Phi :=
  strictMono_of_deriv_pos fun x => (phi_deriv x).deriv.symm ▸ rho_pos x

lemma phi_mem (x : ℝ) : Phi x ∈ Ioo (0 : ℝ) 1 :=
  ⟨(cdf_nonneg normal (x - 1)).trans_lt (phi_strict (by linarith : x - 1 < x)),
    (phi_strict (by linarith : x < x + 1)).trans_le (cdf_le_one normal _)⟩

lemma phi_range : range Phi = Ioo (0 : ℝ) 1 := by
  refine Subset.antisymm (range_subset_iff.mpr phi_mem) ?_
  intro u hu
  obtain ⟨a, ha⟩ := ((tendsto_cdf_atBot normal).eventually (gt_mem_nhds hu.1)).exists
  obtain ⟨b, hb⟩ := ((tendsto_cdf_atTop normal).eventually (lt_mem_nhds hu.2)).exists
  exact intermediate_value_univ a b phi_cont ⟨le_of_lt ha, le_of_lt hb⟩

@[simp] lemma probit_phi (x : ℝ) : probit (Phi x) = x :=
  Function.leftInverse_invFun phi_strict.injective x

lemma phi_probit {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : Phi (probit u) = u :=
  Function.invFun_eq (show u ∈ range Phi by rwa [phi_range])

lemma probit_strict : StrictMonoOn probit (Ioo (0 : ℝ) 1) := by
  intro u hu v hv h
  exact phi_strict.lt_iff_lt.mp (by rwa [phi_probit hu, phi_probit hv])

lemma probit_deriv (x : ℝ) : HasDerivAt probit (rho x)⁻¹ (Phi x) := by
  have h : ContinuousAt probit (Phi x) := by
    apply probit_strict.continuousAt_of_image_mem_nhds (isOpen_Ioo.mem_nhds (phi_mem _))
    apply Filter.mem_of_superset univ_mem
    exact fun y _ => ⟨Phi y, phi_mem y, probit_phi y⟩
  have hd : HasDerivAt Phi (rho x) (probit (Phi x)) := by simpa using phi_deriv x
  exact HasDerivAt.of_local_left_inverse h hd (rho_pos _).ne'
    (eventually_of_mem (isOpen_Ioo.mem_nhds (phi_mem x)) fun _ hu => phi_probit hu)

lemma chart_embed : MeasurableEmbedding chart :=
  (phi_cont.measurableEmbedding phi_strict.injective).prodMap
    (phi_cont.measurableEmbedding phi_strict.injective)

lemma phi_map : normal.map Phi = volume.restrict (Ioo (0 : ℝ) 1) := by
  apply Measure.ext_of_lintegral
  intro g hg
  rw [lintegral_map hg phi_cont.measurable, ← phi_range, ← image_univ,
    lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn MeasurableSet.univ
      (fun x _ => (phi_deriv x).hasDerivWithinAt) (phi_strict.monotone.monotoneOn _),
    Measure.restrict_univ, normal, gaussianReal_of_var_ne_zero 0 one_ne_zero]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 1)
    (hg.comp phi_cont.measurable)

lemma chart_map : law.map chart = square := by
  rw [law, chart, ← Measure.map_prod_map _ _ phi_cont.measurable phi_cont.measurable,
    phi_map, square]

def weight (z : ℝ × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (rho z.1) * ENNReal.ofReal (rho z.2)

lemma weight_meas : Measurable weight := by
  unfold weight
  exact (rho_cont.measurable.comp measurable_fst).ennreal_ofReal.mul
    (rho_cont.measurable.comp measurable_snd).ennreal_ofReal

lemma law_eq : law = plane.withDensity weight := by
  unfold law normal
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  rfl

lemma law_ae {p : ℝ × ℝ → Prop} : (∀ᵐ z ∂law, p z) ↔ ∀ᵐ z ∂plane, p z := by
  rw [law_eq, ae_withDensity_iff weight_meas]
  have h (z : ℝ × ℝ) : weight z ≠ 0 :=
    mul_ne_zero (ENNReal.ofReal_pos.mpr (rho_pos _)).ne'
      (ENNReal.ofReal_pos.mpr (rho_pos _)).ne'
  exact ⟨fun hp => hp.mono fun z hz => hz (h z), fun hp => hp.mono fun _ hz _ => hz⟩

end Shape
