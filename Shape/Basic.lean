module
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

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

end Shape
