import WealthPreference.Power
import WealthPreference.PerronFrobenius

/-!
# Example `exmp:const_beta_R`: constant discount factor and return

If `β̂ = β` and `R̂ = R` almost surely, then `K(θ) = β R^θ P` with `P` the (row-stochastic)
transition matrix of `Ẑ`, so `r(K(0)) = β`, `r(K(1)) = β R` and `r(K(1-γ)) = β R^{1-γ}`.

The general statement is `specRad_L_const`: if `φ = c ≥ 0` almost surely, then
`r(L_φ) = c`. The upper bound `r(A) ≤ max row sum` for `A ≥ 0` is `specRad_le_of_rowSum_le`.
-/

open MeasureTheory Filter Matrix Finset
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace WealthPreference

section RowSum

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For `A ≥ 0` with row sums at most `r`, every complex eigenvalue has modulus at most `r`. -/
lemma norm_le_of_rowSum_le {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {r : ℝ}
    (hr : ∀ i, ∑ j, A i j ≤ r) {μ : ℂ} (hμ : μ ∈ spectrum ℂ (A.map Complex.ofReal)) :
    ‖μ‖ ≤ r := by
  obtain ⟨v, hv0, hv⟩ := (mem_spectrum_iff_exists_mulVec _ μ).1 hμ
  have : Nonempty n := by
    by_contra h
    exact hv0 (funext fun i => (not_nonempty_iff.1 h).elim i)
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => ‖v i‖) univ_nonempty
  have hvi : 0 < ‖v i‖ := by
    by_contra h
    push Not at h
    exact hv0 (funext fun k => norm_le_zero_iff.1 ((hi k (mem_univ k)).trans h))
  have h1 : ‖μ‖ * ‖v i‖ ≤ r * ‖v i‖ := by
    have := congrFun hv i
    simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [← norm_mul, ← this]
    calc ‖∑ k, (A i k : ℂ) * v k‖ ≤ ∑ k, ‖(A i k : ℂ) * v k‖ := norm_sum_le _ _
      _ = ∑ k, A i k * ‖v k‖ := by
          refine sum_congr rfl fun k _ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA i k)]
      _ ≤ ∑ k, A i k * ‖v i‖ :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hi k (mem_univ k)) (hA i k)
      _ = (∑ k, A i k) * ‖v i‖ := by rw [sum_mul]
      _ ≤ r * ‖v i‖ := mul_le_mul_of_nonneg_right (hr i) hvi.le
  exact le_of_mul_le_mul_right h1 hvi

/-- `r(A) ≤ r` when `A ≥ 0` has row sums at most `r`. -/
theorem specRad_le_of_rowSum_le {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {r : ℝ}
    (hr : ∀ i, ∑ j, A i j ≤ r) : specRad A ≤ ENNReal.ofReal r := by
  unfold specRad spectralRadius
  refine iSup₂_le fun μ hμ => ?_
  rw [quasispectrum_eq_spectrum_union_zero] at hμ
  rcases hμ with hμ | hμ
  swap
  · rw [Set.mem_singleton_iff.1 hμ]; simp
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm]
  exact ENNReal.ofReal_le_ofReal (norm_le_of_rowSum_le hA hr hμ)

/-- If `A 1 = r 1` with `r ≥ 0`, then `r(A) ≥ r`. -/
lemma le_specRad_of_mulVec_one [Nonempty n] {A : Matrix n n ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : A *ᵥ (fun _ => 1) = r • fun _ => 1) : ENNReal.ofReal r ≤ specRad A := by
  have hmem : (r : ℂ) ∈ spectrum ℂ (A.map (algebraMap ℝ ℂ)) := by
    rw [mem_spectrum_iff_exists_mulVec]
    refine ⟨fun _ => 1, fun h0 => ?_, funext fun i => ?_⟩
    · obtain ⟨i⟩ := ‹Nonempty n›
      exact one_ne_zero (congrFun h0 i)
    · have := congrFun h i
      simp only [mulVec, dotProduct, map_apply, Pi.smul_apply, smul_eq_mul, mul_one] at this ⊢
      rw [← this]; push_cast; rfl
  unfold specRad spectralRadius
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun k _ => (‖k‖₊ : ℝ≥0∞)) (r : ℂ)
    (spectrum_subset_quasispectrum ℂ _ hmem))
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Complex.norm_real, Real.norm_of_nonneg hr]

end RowSum

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z] {M : Model Z}

open Model

lemma measurableSet_sz (z' : Z) : MeasurableSet {q : Z × ℝ × ℝ × ℝ | sz q = z'} :=
  measurable_fst (measurableSet_singleton z')

/-- If `φ = c` almost surely, `L_φ(z, ẑ) = c P(z, ẑ)` with `P(z, ẑ) = P_z(Ẑ = ẑ)`. -/
lemma L_const {φ : Z × ℝ × ℝ × ℝ → ℝ} {c : ℝ} (hφ : ∀ z, ∀ᵐ q ∂(M.Q z), φ q = c) (z z' : Z) :
    M.L φ z z' = (M.Q z).real {q | sz q = z'} * c := by
  unfold L
  rw [← smul_eq_mul, ← integral_indicator_const c (measurableSet_sz z')]
  refine integral_congr_ae ?_
  filter_upwards [hφ z] with q hq
  by_cases h : sz q = z'
  · simp [Set.indicator_of_mem (show q ∈ {q' : Z × ℝ × ℝ × ℝ | sz q' = z'} from h), hq]
  · simp [Set.indicator_of_notMem (show q ∉ {q' : Z × ℝ × ℝ × ℝ | sz q' = z'} from h)]

lemma sum_real_sz (z : Z) : ∑ z', (M.Q z).real {q : Z × ℝ × ℝ × ℝ | sz q = z'} = 1 := by
  have h := sum_measure_preimage_singleton (μ := M.Q z) (f := fun q : Z × ℝ × ℝ × ℝ => sz q)
    univ (fun y _ => measurableSet_sz y)
  simp only [coe_univ, Set.preimage_univ, measure_univ] at h
  simp only [measureReal_def]
  rw [← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _)]
  have e : ∀ z', (fun q : Z × ℝ × ℝ × ℝ => sz q) ⁻¹' {z'} = {q | sz q = z'} := fun _ => rfl
  simp only [e] at h
  rw [h, ENNReal.toReal_one]

/-- **Example `exmp:const_beta_R`**, general form: if `φ = c ≥ 0` almost surely, then
`r(L_φ) = c`. -/
theorem specRad_L_const [Nonempty Z] {φ : Z × ℝ × ℝ × ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hφ : ∀ z, ∀ᵐ q ∂(M.Q z), φ q = c) : specRad (M.L φ) = ENNReal.ofReal c := by
  have hrow : ∀ z, ∑ z', M.L φ z z' = c := fun z => by
    simp only [L_const hφ, ← sum_mul, sum_real_sz, one_mul]
  have hnn : ∀ z z', 0 ≤ M.L φ z z' := fun z z' => by
    rw [L_const hφ]; exact mul_nonneg measureReal_nonneg hc
  refine le_antisymm (specRad_le_of_rowSum_le hnn fun z => (hrow z).le) ?_
  refine le_specRad_of_mulVec_one hc (funext fun z => ?_)
  simp only [mulVec, dotProduct, mul_one, Pi.smul_apply, smul_eq_mul]
  exact hrow z

/-- **Example `exmp:const_beta_R`.** If `β̂ = β ≥ 0` and `R̂ = R > 0` almost surely, then
`r(K(0)) = β`, `r(K(1)) = β R` and `r(K(1-γ)) = β R^{1-γ}`. -/
theorem exmp_const_beta_R [Nonempty Z] {β R : ℝ} (hβ : 0 ≤ β) (hR : 0 < R)
    (hβR : ∀ z, ∀ᵐ q ∂(M.Q z), sβ q = β ∧ sR q = R) (γ : ℝ) :
    specRad M.K0 = ENNReal.ofReal β ∧ specRad M.K1 = ENNReal.ofReal (β * R) ∧
      specRad (M.Kneg γ) = ENNReal.ofReal (β * R ^ (1 - γ)) := by
  refine ⟨specRad_L_const hβ fun z => (hβR z).mono fun q hq => hq.1,
    specRad_L_const (mul_nonneg hβ hR.le) fun z => (hβR z).mono fun q hq => by rw [hq.1, hq.2],
    specRad_L_const (mul_nonneg hβ (Real.rpow_nonneg hR.le _)) fun z =>
      (hβR z).mono fun q hq => ?_⟩
  rw [hq.1, hq.2, mul_assoc, sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one]

end WealthPreference
