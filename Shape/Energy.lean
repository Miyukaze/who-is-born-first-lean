module
public import Shape.Comparison
public import Shape.Rigidity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Shape

lemma positive_int {f : ℝ × ℝ → ℝ} (hf : Admissible f) :
    Integrable (fun z => max (logProduct f z) 0) square := by
  have hm := (log_meas hf).max (aemeasurable_const (b := (0 : ℝ)))
  rw [← chart_map, chart_embed.aemeasurable_map_iff] at hm
  rw [← chart_map, chart_embed.integrable_map_iff]
  apply (majorant_int hf).pos_part.mono_nonneg hm.aestronglyMeasurable
    (ae_of_all _ fun _ => le_max_right _ _)
  filter_upwards [comparison hf] with z h
  change max (logProduct f (chart z)) 0 ≤ max (majorant (pull f) z) 0
  rcases h with h | h
  · rw [h.2, max_self]
    exact le_max_right _ _
  · exact max_le_max h.1 le_rfl

lemma split_log (x : ℝ) : max x 0 - max (-x) 0 = x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]
    ring
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]

lemma negative_infinite {f : ℝ × ℝ → ℝ} (hf : Admissible f)
    (hi : ¬ Integrable (logProduct f) square) :
    (∫⁻ z, ENNReal.ofReal (-logProduct f z) ∂square) = ⊤ := by
  by_contra hn
  have hm : AEMeasurable (fun z => max (-logProduct f z) 0) square :=
    (log_meas hf).neg.max aemeasurable_const
  have hneg : Integrable (fun z => max (-logProduct f z) 0) square := by
    apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
      (ae_of_all _ fun _ => le_max_right _ _)).mp
    simpa using hn
  exact hi (((positive_int hf).sub hneg).congr (ae_of_all _ fun z => split_log (logProduct f z)))

lemma cost_integral {f : ℝ × ℝ → ℝ}
    (hp : ∀ᵐ z ∂square, 0 < partialU f z * partialV f z) :
    (∫⁻ z, logCost f z ∂square) = ∫⁻ z, ENNReal.ofReal (-logProduct f z) ∂square := by
  apply lintegral_congr_ae
  filter_upwards [hp] with z hz
  rw [logCost, ite_eq_left hz]

lemma infinite_cost {f : ℝ × ℝ → ℝ} (hf : Admissible f)
    (h : ¬ ((∀ᵐ z ∂square, 0 < partialU f z * partialV f z) ∧ Integrable (logProduct f) square)) :
    (∫⁻ z, logCost f z ∂square) = ⊤ := by
  by_contra hn
  have hp : ∀ᵐ z ∂square, 0 < partialU f z * partialV f z := by
    filter_upwards [ae_lt_top' (cost_meas hf) hn] with z hz
    by_contra he
    rw [logCost, ite_eq_right he] at hz
    exact (lt_irrefl _ hz)
  exact hn ((cost_integral hp).trans (negative_infinite hf fun hi => h ⟨hp, hi⟩))

/-- The guarded real integral is the signed extended integral in the article. -/
lemma energy_integral {f : ℝ × ℝ → ℝ} (hf : Admissible f) :
    energy f = ((∫ z, max (logProduct f z) 0 ∂square : ℝ) : EReal) -
      ((∫⁻ z, logCost f z ∂square) : EReal) := by
  unfold energy
  split
  · next h =>
    let N (z : ℝ × ℝ) := max (-logProduct f z) 0
    have hn : 0 ≤ᵐ[square] N := ae_of_all _ fun _ => le_max_right _ _
    have hi : Integrable N square := h.2.neg_part
    have ne : (∫⁻ z, logCost f z ∂square) = ENNReal.ofReal (∫ z, N z ∂square) := by
      rw [cost_integral h.1, ofReal_integral_eq_lintegral_ofReal hi hn]
      simp [N]
    rw [ne, EReal.coe_ennreal_ofReal, max_eq_left (integral_nonneg_of_ae hn),
      ← EReal.coe_sub, EReal.coe_eq_coe_iff, ← integral_sub (positive_int hf) hi]
    apply integral_congr_ae
    apply ae_of_all
    intro z
    exact (split_log (logProduct f z)).symm
  · next h => rw [infinite_cost hf h, EReal.coe_ennreal_top, EReal.sub_top]

lemma finite_comparison {f : ℝ × ℝ → ℝ} (hf : Admissible f)
    (hp : ∀ᵐ z ∂square, 0 < partialU f z * partialV f z)
    (hi : Integrable (logProduct f) square) :
    (∫ z, logProduct f z ∂square) ≤ -Real.log 2 ∧
      ((∫ z, logProduct f z ∂square) = -Real.log 2 → pull f = profile) := by
  rw [← chart_map, chart_embed.ae_map_iff] at hp
  rw [← chart_map, chart_embed.integrable_map_iff] at hi
  rw [← chart_map, chart_embed.integral_map]
  let L := logProduct f ∘ chart
  let M := majorant (pull f)
  have he : ∀ᵐ z ∂law, L z ≤ M z ∧ (L z = M z → partialV (pull f) z = ideal z) := by
    filter_upwards [hp, comparison hf] with z hz h
    exact h.resolve_left fun heq => hz.ne' heq.1
  have hle : L ≤ᵐ[law] M := he.mono fun _ h => h.1
  have hj : Integrable M law := majorant_int hf
  have h₁ := integral_mono_ae hi hj hle
  have h₂ : (∫ z, M z ∂law) ≤ -Real.log 2 := majorant_le hf
  refine ⟨h₁.trans h₂, ?_⟩
  intro eq
  have hd : 0 ≤ᵐ[law] M - L := hle.mono fun _ h => sub_nonneg.mpr h
  have hzero : (∫ z, (M - L) z ∂law) = 0 := by
    simp only [Pi.sub_apply]
    rw [integral_sub hj hi, sub_eq_zero]
    exact le_antisymm (h₂.trans eq.ge) h₁
  have ha := (integral_eq_zero_iff_of_nonneg_ae hd (hj.sub hi)).mp hzero
  apply rigidity (pull_mono hf) (pull_range hf)
  filter_upwards [ha, he] with z hz h
  exact h.2 (sub_eq_zero.mp hz).symm

lemma energy_le {f : ℝ × ℝ → ℝ} (hf : Admissible f) :
    energy f ≤ ((-Real.log 2 : ℝ) : EReal) := by
  unfold energy
  split
  · next h => exact EReal.coe_le_coe_iff.mpr (finite_comparison hf h.1 h.2).1
  · exact bot_le

lemma energy_rigid {f : ℝ × ℝ → ℝ} (hf : Admissible f)
    (he : energy f = ((-Real.log 2 : ℝ) : EReal)) : pull f = profile := by
  unfold energy at he
  split at he
  · next h => exact (finite_comparison hf h.1 h.2).2 (EReal.coe_eq_coe_iff.mp he)
  · exact (EReal.bot_ne_coe _ he).elim

lemma energy_attained {f : ℝ × ℝ → ℝ} (hf : Admissible f) (h : pull f = profile) :
    energy f = ((-Real.log 2 : ℝ) : EReal) := by
  have hvals : ∀ᵐ z ∂law, partialU f (chart z) = ideal z / rho z.1 ∧
      partialV f (chart z) = ideal z / rho z.2 := by
    filter_upwards [chart_values hf] with z hz
    rw [hz.1, hz.2.1, h, partialU, partialV, (profile_u z).deriv, (profile_v z).deriv]
    exact ⟨rfl, rfl⟩
  have hp : ∀ᵐ z ∂square, 0 < partialU f z * partialV f z := by
    rw [← chart_map, chart_embed.ae_map_iff]
    filter_upwards [hvals] with z hz
    rw [hz.1, hz.2]
    exact mul_pos (div_pos (ideal_pos _) (rho_pos _)) (div_pos (ideal_pos _) (rho_pos _))
  have he : (logProduct f ∘ chart) =ᵐ[law] reference := by
    filter_upwards [hvals] with z hz
    rw [Function.comp_apply, logProduct, hz.1, hz.2, log_ideal]
  have hi : Integrable (logProduct f) square := by
    rw [← chart_map, chart_embed.integrable_map_iff]
    exact reference_int.congr he.symm
  rw [energy, ite_eq_left ⟨hp, hi⟩, ← chart_map, chart_embed.integral_map]
  exact congrArg (fun x : ℝ => (x : EReal)) ((integral_congr_ae he).trans reference_value)

end Shape
