import WealthPreference.Paths
import WealthPreference.Existence

/-!
# Lemma `lem:Lphi` (i) and eq. (ln_ope)

For a nonnegative `φ` with `E_z φ < ∞`, let `φ_t = φ(q_t)` along the shock path. Then
* `lintegral_prod_eq` (eq. (ln_ope) with `h = 1`): `E_z ∏_{t ≤ n} φ_t = (L_φⁿ 1)(z)`;
* `lem_Lphi_i` (**Lemma `lem:Lphi` (i)**): if `r(L_φ) < σ < 1`, there is `N` with
  `max_z E_z ∏_{t ≤ n} φ_t < σⁿ` for all `n ≥ N`.

(The paper's `φ` is a function of `(Z_{t-1}, Z_t, ε_t)`; in our formulation it is a function of
the shock `q_t = (Z_t, β_t, R_t, Y_t)`, which covers `β`, `βR`, `βR^θ`, `βY`.)
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Matrix

set_option linter.unusedSectionVars false

namespace WealthPreference

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z] {M : Model Z}

open Model

/-- **eq. (ln_ope)** (with `h = 1`): `E_z ∏_{t ≤ n} φ_t = (L_φⁿ 1)(z)`, as a Lebesgue integral. -/
theorem lintegral_prod_eq {φ : Shock Z → ℝ} (hφm : Measurable φ)
    (hφ0 : ∀ z, ∀ᵐ q ∂(M.Q z), 0 ≤ φ q) (hφi : ∀ z, Integrable φ (M.Q z)) :
    ∀ (n : ℕ) (z : Z), ∫⁻ p, ENNReal.ofReal (∏ i, φ (p i)) ∂(M.path n z) =
      ENNReal.ofReal (((M.L φ) ^ n *ᵥ fun _ => 1) z) := by
  intro n
  induction n with
  | zero => intro z; simp
  | succ n ih =>
    intro z
    have hmeas : ∀ k, Measurable fun p : Fin k → Shock Z => ∏ i, φ (p i) := fun k =>
      Finset.measurable_prod _ fun i _ => hφm.comp (measurable_pi_apply i)
    rw [lintegral_path_succ (M := M) n z
      (F := fun p => ENNReal.ofReal (∏ i, φ (p i))) (ENNReal.measurable_ofReal.comp (hmeas (n + 1)))]
    simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    -- Nonnegative integrand `φ(q) a(Ẑ)` with `a = L_φⁿ 1 ≥ 0`.
    set a : Z → ℝ := (M.L φ) ^ n *ᵥ fun _ => 1
    have ha0 : ∀ z, 0 ≤ a z := mulVec_nonneg (pow_nonneg_of_nonneg (L_nonneg hφ0) n)
      (fun _ => zero_le_one)
    have heq : ∀ᵐ q ∂(M.Q z), ∫⁻ p, ENNReal.ofReal (φ q * ∏ i, φ (p i)) ∂(M.path n (sz q)) =
        ENNReal.ofReal (φ q * a (sz q)) := by
      filter_upwards [hφ0 z] with q hq
      simp_rw [ENNReal.ofReal_mul hq]
      rw [lintegral_const_mul (f := fun p : Fin n → Shock Z => ENNReal.ofReal (∏ i, φ (p i))) _
        (ENNReal.measurable_ofReal.comp (hmeas n)), ih (sz q)]
    rw [lintegral_congr_ae heq, ← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_mul_apply_eq_mulVec z (hφi z), pow_succ', ← Matrix.mulVec_mulVec]
    · exact (Integrable.mono' ((hφi z).norm.mul_const (∑ i, |a i|))
        ((hφi z).aestronglyMeasurable.mul
          ((measurable_of_countable a).comp measurable_fst).aestronglyMeasurable)
        (Eventually.of_forall fun q => by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => |a i|)
            (fun _ _ => abs_nonneg _) (Finset.mem_univ _)) (abs_nonneg _)))
    · filter_upwards [hφ0 z] with q hq using mul_nonneg hq (ha0 _)

/-- **Lemma `lem:Lphi` (i).** If `r(L_φ) < σ < 1`, then `max_z E_z ∏_{t ≤ n} φ_t < σⁿ` for all
large `n`. -/
theorem lem_Lphi_i {φ : Shock Z → ℝ} (hφm : Measurable φ)
    (hφ0 : ∀ z, ∀ᵐ q ∂(M.Q z), 0 ≤ φ q) (hφi : ∀ z, Integrable φ (M.Q z)) {σ : ℝ}
    (hσ : specRad (M.L φ) < ENNReal.ofReal σ) (_hσ1 : σ < 1) :
    ∃ N, ∀ n ≥ N, ∀ z, (∫⁻ p, ENNReal.ofReal (∏ i, φ (p i)) ∂(M.path n z)).toReal < σ ^ n := by
  -- Pick `σ' ∈ (r(L_φ), σ)`.
  obtain ⟨τ, hτ0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hσ
  have hτσ : τ < σ := by
    by_contra h
    exact absurd h2 (not_lt.2 (ENNReal.ofReal_le_ofReal (not_lt.1 h)))
  set σ' := (max τ 0 + σ) / 2
  have hσ0 : 0 < σ := lt_of_le_of_lt hτ0 hτσ
  have hσ'0 : 0 < σ' := by simp only [σ']; have := le_max_right τ 0; linarith
  have hσ'σ : σ' < σ := by simp only [σ']; have := max_lt hτσ hσ0; linarith
  have hσ' : specRad (M.L φ) < ENNReal.ofReal σ' :=
    h1.trans_le (ENNReal.ofReal_le_ofReal (by simp only [σ']; have := le_max_left τ 0; linarith))
  obtain ⟨C, hC0, hC⟩ := exists_rowSum_pow_le (M.L φ) hσ'0 hσ'
  -- `C (σ'/σ)ⁿ → 0`, so eventually `C σ'ⁿ < σⁿ`.
  have hlim : Tendsto (fun n : ℕ => C * (σ' / σ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      ((div_lt_one hσ0).2 hσ'σ)).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨N, fun n hn z => ?_⟩
  rw [lintegral_prod_eq hφm hφ0 hφi n z, ENNReal.toReal_ofReal (mulVec_nonneg
    (pow_nonneg_of_nonneg (L_nonneg hφ0) n) (fun _ => zero_le_one) z)]
  have hb := mulVec_pow_le (L_nonneg hφ0) hC (a := fun _ => 1) (fun _ => zero_le_one)
    (fun _ => le_rfl) n z
  have hσn : 0 < σ ^ n := pow_pos hσ0 n
  have := hN n hn
  rw [div_pow, mul_div_assoc', div_lt_one hσn] at this
  linarith

end WealthPreference
