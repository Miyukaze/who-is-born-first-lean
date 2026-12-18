module
public import Shape.Energy

public section

open MeasureTheory Set
open scoped ENNReal

namespace Shape

/-- Theorem 8.2, including attainment and pointwise uniqueness. -/
theorem exact_shape :
    Admissible star ∧
    ∀ f : ℝ × ℝ → ℝ, Admissible f →
      (∀ᵐ z ∂square, DifferentiableAt ℝ (fun u => f (u, z.2)) z.1 ∧
        DifferentiableAt ℝ (fun v => f (z.1, v)) z.2 ∧
        0 ≤ partialU f z ∧ 0 ≤ partialV f z) ∧
      AEMeasurable (partialU f) square ∧ AEMeasurable (partialV f) square ∧
      AEMeasurable (logProduct f) square ∧ AEMeasurable (logCost f) square ∧
      Integrable (fun z => max (logProduct f z) 0) square ∧
      (¬ Integrable (logProduct f) square →
        (∫⁻ z, ENNReal.ofReal (-logProduct f z) ∂square) = ⊤) ∧
      energy f = ((∫ z, max (logProduct f z) 0 ∂square : ℝ) : EReal) -
        ((∫⁻ z, logCost f z ∂square) : EReal) ∧
      energy f ≤ ((-Real.log 2 : ℝ) : EReal) ∧
      (energy f = ((-Real.log 2 : ℝ) : EReal) ↔
        EqOn f star (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1)) := by
  refine ⟨star_admissible, fun f hf =>
    ⟨square_derivs hf, (partials_meas hf).1, (partials_meas hf).2, log_meas hf,
      cost_meas hf, positive_int hf, negative_infinite hf, energy_integral hf, energy_le hf, ?_⟩⟩
  rw [← pull_eq_iff]
  exact ⟨energy_rigid hf, energy_attained hf⟩

end Shape
