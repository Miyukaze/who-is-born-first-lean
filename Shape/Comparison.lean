module
public import Shape.Coordinates

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Shape

/-! In normal coordinates the log product of the optimal partials reduces
to a constant minus the product of the two coordinates. -/

def reference (z : ℝ × ℝ) : ℝ := -Real.log 2 - z.1 * z.2

lemma log_rho (x : ℝ) :
    Real.log (rho x) = Real.log (Real.sqrt (2 * Real.pi))⁻¹ + -(x^2) / 2 := by
  rw [rho_eq, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]

lemma log_ideal (z : ℝ × ℝ) :
    Real.log (ideal z / rho z.1 * (ideal z / rho z.2)) = reference z := by
  have hp := ideal_pos z
  have hr := root_pos
  have hroot : Real.log 2 = 2 * Real.log root := by
    have H := Real.log_pow root 2
    rw [root_sq, Nat.cast_ofNat] at H
    exact H
  rw [Real.log_mul (div_pos hp (rho_pos _)).ne' (div_pos hp (rho_pos _)).ne',
    Real.log_div hp.ne' (rho_pos _).ne', Real.log_div hp.ne' (rho_pos _).ne',
    ideal, Real.log_div (rho_pos _).ne' hr.ne', reference, hroot]
  simp only [log_rho, div_pow, root_sq]
  ring

lemma cross_int : Integrable (fun z => z.1 * z.2) law := by
  have h : Integrable id normal :=
    (memLp_id_gaussianReal' 1 ENNReal.one_ne_top).integrable le_rfl
  exact h.mul_prod h

lemma reference_int : Integrable reference law := (integrable_const _).sub cross_int

lemma reference_value : (∫ z, reference z ∂law) = -Real.log 2 := by
  unfold reference
  rw [integral_sub (integrable_const _) cross_int, integral_const, law,
    integral_prod_mul (fun x : ℝ => x) (fun y : ℝ => y)]
  simp [normal, integral_id_gaussianReal]

lemma flux_int {F : ℝ × ℝ → ℝ} (hf : Monotone F) (hr : ∀ z, F z ∈ Icc (0 : ℝ) 1) :
    Integrable (flux F) law := by
  refine ⟨((flux_meas hf).mono_ac law_ac).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ (flux_nn hf))]
  exact (flux_bound hf hr).trans_lt ENNReal.ofReal_lt_top

lemma flux_le {F : ℝ × ℝ → ℝ} (hf : Monotone F) (hr : ∀ z, F z ∈ Icc (0 : ℝ) 1) :
    (∫ z, flux F z ∂law) ≤ 2 := by
  rw [← ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 2),
    ofReal_integral_eq_lintegral_ofReal (flux_int hf hr) (ae_of_all _ (flux_nn hf))]
  exact flux_bound hf hr

def majorant (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ) := reference z + flux F z - 2

lemma majorant_int {f : ℝ × ℝ → ℝ} (hf : Admissible f) : Integrable (majorant (pull f)) law :=
  (reference_int.add (flux_int (pull_mono hf) (pull_range hf))).sub (integrable_const _)

lemma majorant_le {f : ℝ × ℝ → ℝ} (hf : Admissible f) :
    (∫ z, majorant (pull f) z ∂law) ≤ -Real.log 2 := by
  have hi := flux_int (pull_mono hf) (pull_range hf)
  unfold majorant
  have H : Integrable (fun z => reference z + flux (pull f) z) law := reference_int.add hi
  rw [integral_sub H (integrable_const _),
    integral_add reference_int hi, integral_const, reference_value, probReal_univ, one_smul]
  linarith [flux_le (pull_mono hf) (pull_range hf)]

lemma tangent (F : ℝ × ℝ → ℝ) (z : ℝ × ℝ)
    (hu : 0 < partialU F z) (hv : 0 < partialV F z) :
    let l := Real.log (partialU F z / rho z.1 * (partialV F z / rho z.2))
    l ≤ majorant F z ∧ (l = majorant F z → partialV F z = ideal z) := by
  have hp := ideal_pos z
  have h₁ := rho_pos z.1
  have h₂ := rho_pos z.2
  have eq : Real.log (partialU F z / rho z.1 * (partialV F z / rho z.2)) =
      reference z + Real.log (partialU F z / ideal z) + Real.log (partialV F z / ideal z) := by
    rw [← log_ideal, Real.log_mul (div_pos hu h₁).ne' (div_pos hv h₂).ne',
      Real.log_mul (div_pos hp h₁).ne' (div_pos hp h₂).ne',
      Real.log_div hu.ne' h₁.ne', Real.log_div hv.ne' h₂.ne',
      Real.log_div hp.ne' h₁.ne', Real.log_div hp.ne' h₂.ne',
      Real.log_div hu.ne' hp.ne', Real.log_div hv.ne' hp.ne']
    ring
  have h := Real.log_le_sub_one_of_pos (div_pos hu hp)
  dsimp only [majorant, flux]
  rw [eq, add_div]
  constructor
  · linarith [Real.log_le_sub_one_of_pos (div_pos hv hp)]
  · intro e
    by_contra hn
    have ne : partialV F z / ideal z ≠ 1 := mt (div_eq_one_iff_eq hp.ne').mp hn
    linarith [Real.log_lt_sub_one_of_pos (div_pos hv hp) ne]

lemma comparison {f : ℝ × ℝ → ℝ} (hf : Admissible f) :
    ∀ᵐ z ∂law,
      (partialU f (chart z) * partialV f (chart z) = 0 ∧ logProduct f (chart z) = 0) ∨
      (logProduct f (chart z) ≤ majorant (pull f) z ∧
        (logProduct f (chart z) = majorant (pull f) z → partialV (pull f) z = ideal z)) := by
  filter_upwards [chart_values hf] with z h
  unfold logProduct
  rw [h.1, h.2.1]
  rcases h.2.2.1.eq_or_lt with hu | hu
  · left; simp [← hu]
  rcases h.2.2.2.eq_or_lt with hv | hv
  · left; simp [← hv]
  exact Or.inr (tangent _ _ hu hv)

end Shape
