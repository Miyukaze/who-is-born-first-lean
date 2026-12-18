module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Exact shape on the open square

Theorem 8.2 of B. Vignali, *Who is born first? Limit shapes for uniform
linear extensions of sprinkled causal sets*, Sections 8.1–8.3.

Mathlib sets the derivative to zero where differentiability fails. The
theorem proves that this affects only a null set. The partials are
nonnegative almost everywhere. Since Real.log 0 = 0, the positive part of
logProduct is exactly the positive part for the convention log 0 = -∞.
If the product vanishes on a set of positive measure, the true negative
part has infinite integral and energy is bottom. Otherwise the real log
agrees almost everywhere with the true log. Its positive part is integrable
and we explicitly prove divergence of its negative part in the remaining
nonintegrable case. The identity with the integral of the positive part
minus the extended integral of logCost verifies both branches of energy.
Taking f = star proves attainment. EqOn includes every interior point.
-/
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Shape

/-- Uniform probability on the open unit square, in product form. -/
def square : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))

/-- The extension outside the open square is arbitrary. -/
def Admissible (f : ℝ × ℝ → ℝ) : Prop :=
  (∀ u ∈ Ioo (0 : ℝ) 1, ∀ v ∈ Ioo (0 : ℝ) 1, f (u, v) ∈ Icc (0 : ℝ) 1) ∧
  (∀ v ∈ Ioo (0 : ℝ) 1, MonotoneOn (fun u => f (u, v)) (Ioo (0 : ℝ) 1)) ∧
  (∀ u ∈ Ioo (0 : ℝ) 1, MonotoneOn (fun v => f (u, v)) (Ioo (0 : ℝ) 1))

/-- Distribution function of the normal law with mean zero and variance one. -/
def Phi (x : ℝ) : ℝ := cdf (gaussianReal 0 1) x

/-- Inverse of Phi on (0,1). Its other values are immaterial. -/
def probit : ℝ → ℝ := Function.invFun Phi

/-- The proposed maximizer, evaluated only on the open square. -/
def star (z : ℝ × ℝ) : ℝ := Phi ((probit z.1 + probit z.2) / Real.sqrt 2)

/-- Derivative along a horizontal line, with the second coordinate fixed. -/
def partialU (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := deriv (fun u => f (u, z.2)) z.1

/-- Derivative along a vertical line, with the first coordinate fixed. -/
def partialV (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := deriv (fun v => f (z.1, v)) z.2

/-- Real-valued auxiliary logarithm. Its value at a zero product is zero. -/
def logProduct (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.log (partialU f z * partialV f z)

/-- Negative part of the extended log. A zero product has infinite cost.
The nonpositive branch also covers any exceptional negative products. -/
def logCost (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ≥0∞ :=
  if 0 < partialU f z * partialV f z then ENNReal.ofReal (-logProduct f z) else ⊤

/-- The finite branch uses the Bochner integral only when it represents the
true logarithmic integral. In particular a flat region is charged minus infinity. -/
def energy (f : ℝ × ℝ → ℝ) : EReal := by
  classical
  exact if (∀ᵐ z ∂square, 0 < partialU f z * partialV f z) ∧ Integrable (logProduct f) square
    then ((∫ z, logProduct f z ∂square : ℝ) : EReal) else ⊥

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
  sorry

end Shape
