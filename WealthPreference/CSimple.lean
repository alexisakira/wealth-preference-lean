import Mathlib

/-!
# The two-period economy (Section 2, Proposition `prop:c_simple`)

An agent with wealth `w > 0` chooses `c₀ ∈ (0, w)` and `c₁ ∈ (0, R(w - c₀)]` to maximize
`u(c₀) + v(w) + β (u(c₁) + v(R(w - c₀)))` with `u = p(·; γ)`, `v = ψ p(·; δ)` (eq. (CRRA)) and
`β, R, γ, δ, ψ > 0`. The Euler equation is eq. (foc_simple):

`c^{-γ} = β R ([R(w - c)]^{-γ} + ψ [R(w - c)]^{-δ})`.

* `prop_c_simple_opt`: eq. (foc_simple) has a unique solution `c(w) ∈ (0, w)`, and
  `(c(w), R(w - c(w)))` is the unique maximizer.
* `prop_c_simple_i` (`δ < γ`): `c(w)/w → 0` and `c(w)/w^{δ/γ} → (ψ β R^{1-δ})^{-1/γ}`.
* `prop_c_simple_ii` (`δ = γ`): `c(w) = c̄₁ w` with `c̄₁ = 1/(1 + (β R^{1-γ}(1 + ψ))^{1/γ})`, the
  unique `c̄₁ ∈ (0,1)` such that `c(w) = c̄₁ w` solves eq. (foc_simple).
* `prop_c_simple_iii` (`δ > γ`): `c(w)/w → c̄₂ = 1/(1 + (β R^{1-γ})^{1/γ}) > c̄₁`.
-/

open Filter Topology Set

set_option linter.unusedSectionVars false

namespace WealthPreference

/-- Power utility `p(c; γ)`, eq. (CRRA). -/
noncomputable def crra (γ c : ℝ) : ℝ := if γ = 1 then Real.log c else c ^ (1 - γ) / (1 - γ)

lemma hasDerivAt_crra (γ : ℝ) {c : ℝ} (hc : 0 < c) : HasDerivAt (crra γ) (c ^ (-γ)) c := by
  unfold crra
  by_cases hγ : γ = 1
  · simp only [hγ, ite_true]
    rw [Real.rpow_neg_one]; exact Real.hasDerivAt_log hc.ne'
  · simp only [hγ, ite_false]
    have h1 : (1 - γ) ≠ 0 := sub_ne_zero.2 (Ne.symm hγ)
    have := (Real.hasDerivAt_rpow_const (p := 1 - γ) (Or.inl hc.ne')).div_const (1 - γ)
    convert this using 1
    rw [show 1 - γ - 1 = -γ by ring]; field_simp

lemma crra_strictMonoOn (γ : ℝ) : StrictMonoOn (crra γ) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun x hx => (hasDerivAt_crra γ hx).continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_crra γ hx).deriv]; exact Real.rpow_pos_of_pos hx _

variable {β R γ δ ψ : ℝ}

/-- Excess of the right side over the left side of eq. (foc_simple). -/
noncomputable def focGap (β R γ δ ψ w c : ℝ) : ℝ :=
  β * R * ((R * (w - c)) ^ (-γ) + ψ * (R * (w - c)) ^ (-δ)) - c ^ (-γ)

/-- The two-period objective. -/
noncomputable def J2 (β R γ δ ψ w c₀ c₁ : ℝ) : ℝ :=
  crra γ c₀ + ψ * crra δ w + β * (crra γ c₁ + ψ * crra δ (R * (w - c₀)))

section Root

variable (hβ : 0 < β) (hR : 0 < R) (hγ : 0 < γ) (hδ : 0 < δ) (hψ : 0 < ψ) {w : ℝ} (hw : 0 < w)
include hβ hR hγ hδ hψ hw

lemma focGap_strictMonoOn : StrictMonoOn (focGap β R γ δ ψ w) (Ioo 0 w) := by
  intro c hc c' hc' hcc'
  have h1 : 0 < R * (w - c') := mul_pos hR (by linarith [hc'.2])
  have h2 : R * (w - c') < R * (w - c) := by nlinarith
  have a1 := Real.rpow_lt_rpow_of_neg h1 h2 (by linarith : -γ < 0)
  have a2 := Real.rpow_le_rpow_of_nonpos h1 h2.le (by linarith : -δ ≤ 0)
  have a3 := Real.rpow_lt_rpow_of_neg hc.1 hcc' (by linarith : -γ < 0)
  unfold focGap
  have := mul_le_mul_of_nonneg_left a2 hψ.le
  have hβR := mul_pos hβ hR
  nlinarith

lemma continuousOn_focGap : ContinuousOn (focGap β R γ δ ψ w) (Ioo 0 w) := by
  unfold focGap
  have hpos : ∀ c ∈ Ioo 0 w, R * (w - c) ≠ 0 := fun c hc => (mul_pos hR (by linarith [hc.2])).ne'
  have hl : ContinuousOn (fun c : ℝ => R * (w - c)) (Ioo 0 w) := by fun_prop
  exact (continuousOn_const.mul ((hl.rpow_const fun c hc => Or.inl (hpos c hc)).add
    (continuousOn_const.mul (hl.rpow_const fun c hc => Or.inl (hpos c hc))))).sub
    (continuousOn_id.rpow_const fun c hc => Or.inl hc.1.ne')

lemma exists_focGap_zero : ∃ c ∈ Ioo 0 w, focGap β R γ δ ψ w c = 0 := by
  set X := β * R * ((R * (w / 2)) ^ (-γ) + ψ * (R * (w / 2)) ^ (-δ))
  have hw2 : 0 < R * (w / 2) := by positivity
  -- A point near `0` where the gap is negative.
  obtain ⟨lo, hlo1, hlo2⟩ := (((tendsto_rpow_neg_nhdsGT_zero (by linarith : -γ < 0)).eventually
    (eventually_gt_atTop X)).and (Ioo_mem_nhdsGT (by linarith : (0 : ℝ) < w / 2))).exists
  -- A point near `w` where the gap is positive.
  have hlim : Tendsto (fun c => R * (w - c)) (𝓝[<] w) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun c => R * (w - c)) (𝓝 w) (𝓝 (R * (w - w))) := by
        exact ((continuous_const.sub continuous_id).const_mul R |>.tendsto w)
      rw [sub_self, mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with c (hc : c < w)
      exact mul_pos hR (by linarith)
  obtain ⟨hi, hhi1, hhi2⟩ := ((((tendsto_rpow_neg_nhdsGT_zero (by linarith : -γ < 0)).comp hlim).eventually
    (eventually_gt_atTop ((w / 2) ^ (-γ) / (β * R)))).and
    (Ioo_mem_nhdsLT (by linarith : w / 2 < w))).exists
  simp only [Function.comp] at hhi1
  have hβR := mul_pos hβ hR
  have hlo : focGap β R γ δ ψ w lo < 0 := by
    unfold focGap
    have h1 : R * (w / 2) ≤ R * (w - lo) := by nlinarith [hlo2.2]
    have a1 := Real.rpow_le_rpow_of_nonpos hw2 h1 (by linarith : -γ ≤ 0)
    have a2 := Real.rpow_le_rpow_of_nonpos hw2 h1 (by linarith : -δ ≤ 0)
    have := mul_le_mul_of_nonneg_left a2 hψ.le
    have : β * R * ((R * (w - lo)) ^ (-γ) + ψ * (R * (w - lo)) ^ (-δ)) ≤ X := by
      simp only [X]; exact mul_le_mul_of_nonneg_left (by linarith) hβR.le
    linarith
  have hhi : 0 < focGap β R γ δ ψ w hi := by
    unfold focGap
    have h0 : 0 < R * (w - hi) := mul_pos hR (by linarith [hhi2.2])
    have a1 := Real.rpow_le_rpow_of_nonpos (by linarith : 0 < w / 2) hhi2.1.le (by linarith : -γ ≤ 0)
    have a2 := mul_nonneg hψ.le (Real.rpow_nonneg h0.le (-δ))
    rw [div_lt_iff₀ hβR] at hhi1
    nlinarith
  have hcont : ContinuousOn (focGap β R γ δ ψ w) (Icc lo hi) :=
    (continuousOn_focGap hβ hR hγ hδ hψ hw).mono fun c hc =>
      ⟨lt_of_lt_of_le hlo2.1 hc.1, lt_of_le_of_lt hc.2 hhi2.2⟩
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc (by linarith [hlo2.2, hhi2.1]) hcont
    ⟨hlo.le, hhi.le⟩
  exact ⟨c, ⟨lt_of_lt_of_le hlo2.1 hc.1, lt_of_le_of_lt hc.2 hhi2.2⟩, hc0⟩

lemma hasDerivAt_j {x : ℝ} (hx : x ∈ Ioo 0 w) :
    HasDerivAt (fun c => crra γ c + β * (crra γ (R * (w - c)) + ψ * crra δ (R * (w - c))))
      (-focGap β R γ δ ψ w x) x := by
  have hpos : 0 < R * (w - x) := mul_pos hR (by linarith [hx.2])
  have hl : HasDerivAt (fun c => R * (w - c)) (R * -1) x :=
    ((hasDerivAt_id' x).const_sub w).const_mul R
  have hu := (hasDerivAt_crra γ hpos).comp x hl
  have hv := (hasDerivAt_crra δ hpos).comp x hl
  have := (hasDerivAt_crra γ hx.1).add ((hu.add (hv.const_mul ψ)).const_mul β)
  convert this using 1
  · ext c; simp [Function.comp]
  · unfold focGap; ring

/-- **Proposition `prop:c_simple`**, first part. For `w > 0`, eq. (foc_simple) has a unique
solution `c ∈ (0, w)`, and `(c, R(w - c))` is the unique maximizer of the two-period problem. -/
theorem prop_c_simple_opt :
    (∃! c, c ∈ Ioo 0 w ∧ focGap β R γ δ ψ w c = 0) ∧
    ∀ c, c ∈ Ioo 0 w → focGap β R γ δ ψ w c = 0 → ∀ c₀ c₁, c₀ ∈ Ioo 0 w → 0 < c₁ →
      c₁ ≤ R * (w - c₀) → (c₀, c₁) ≠ (c, R * (w - c)) →
      J2 β R γ δ ψ w c₀ c₁ < J2 β R γ δ ψ w c (R * (w - c)) := by
  have hmono := focGap_strictMonoOn hβ hR hγ hδ hψ hw
  refine ⟨?_, ?_⟩
  · obtain ⟨c, hc, hc0⟩ := exists_focGap_zero hβ hR hγ hδ hψ hw
    exact ⟨c, ⟨hc, hc0⟩, fun c' hc' => hmono.injOn hc'.1 hc (hc'.2.trans hc0.symm)⟩
  intro c hc hc0 c₀ c₁ hc₀ hc₁ hc₁le hne
  set j := fun c => crra γ c + β * (crra γ (R * (w - c)) + ψ * crra δ (R * (w - c)))
  have hj := fun x hx => hasDerivAt_j hβ hR hγ hδ hψ hw (x := x) hx
  have hjinc : StrictMonoOn j (Ioc 0 c) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 c)
      (fun x hx => (hj x ⟨hx.1, hx.2.trans_lt hc.2⟩).continuousAt.continuousWithinAt)
      fun x hx => ?_
    rw [interior_Ioc] at hx
    rw [(hj x ⟨hx.1, hx.2.trans hc.2⟩).deriv]
    have := hmono ⟨hx.1, hx.2.trans hc.2⟩ hc hx.2
    linarith
  have hjdec : StrictAntiOn j (Ico c w) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico c w)
      (fun x hx => (hj x ⟨hc.1.trans_le hx.1, hx.2⟩).continuousAt.continuousWithinAt)
      fun x hx => ?_
    rw [interior_Ico] at hx
    rw [(hj x ⟨hc.1.trans hx.1, hx.2⟩).deriv]
    have := hmono hc ⟨hc.1.trans hx.1, hx.2⟩ hx.1
    linarith
  have hR0 : 0 < R * (w - c₀) := mul_pos hR (by linarith [hc₀.2])
  have hcr : crra γ c₁ ≤ crra γ (R * (w - c₀)) :=
    (crra_strictMonoOn γ).le_iff_le hc₁ hR0 |>.2 hc₁le
  have hJ : ∀ c₀ c₁, J2 β R γ δ ψ w c₀ c₁ = j c₀ + ψ * crra δ w +
      β * (crra γ c₁ - crra γ (R * (w - c₀))) := fun c₀ c₁ => by simp only [J2, j]; ring
  rw [hJ, hJ, sub_self, mul_zero, add_zero]
  by_cases h : c₀ = c
  · have hlt : c₁ < R * (w - c₀) := lt_of_le_of_ne hc₁le fun h' => hne (by rw [h', h])
    have := (crra_strictMonoOn γ) hc₁ hR0 hlt
    rw [h] at this ⊢
    nlinarith
  · have hjlt : j c₀ < j c := by
      rcases lt_or_gt_of_ne h with h' | h'
      · exact hjinc ⟨hc₀.1, h'.le⟩ ⟨hc.1, le_rfl⟩ h'
      · exact hjdec ⟨le_rfl, hc.2⟩ ⟨h'.le, hc₀.2⟩ h'
    nlinarith

/-- The scaled Euler equation: with `m = c/w`, for any exponent `e`,
`w^e c^{-γ} = β R^{1-γ} w^{e-γ} (1-m)^{-γ} + ψ β R^{1-δ} w^{e-δ} (1-m)^{-δ}`. -/
lemma foc_scaled {c : ℝ} (hc : c ∈ Ioo 0 w) (h0 : focGap β R γ δ ψ w c = 0) (e : ℝ) :
    w ^ e * c ^ (-γ) = β * R ^ (1 - γ) * (w ^ (e - γ) * (1 - c / w) ^ (-γ)) +
      ψ * β * R ^ (1 - δ) * (w ^ (e - δ) * (1 - c / w) ^ (-δ)) := by
  have hs : 0 < 1 - c / w := by rw [sub_pos, div_lt_one hw]; exact hc.2
  have hwc : w - c = w * (1 - c / w) := by field_simp
  have heq : c ^ (-γ) = β * R * ((R * (w - c)) ^ (-γ) + ψ * (R * (w - c)) ^ (-δ)) := by
    unfold focGap at h0; linarith
  have hp : ∀ x : ℝ, (R * (w - c)) ^ (-x) = R ^ (-x) * (w ^ (-x) * (1 - c / w) ^ (-x)) :=
    fun x => by rw [hwc, Real.mul_rpow hR.le (by positivity), Real.mul_rpow hw.le hs.le]
  have hR1 : ∀ x : ℝ, R ^ (1 - x) = R * R ^ (-x) := fun x => by
    rw [sub_eq_add_neg, Real.rpow_add hR, Real.rpow_one]
  have hw1 : ∀ x : ℝ, w ^ (e - x) = w ^ e * w ^ (-x) := fun x => by
    rw [sub_eq_add_neg, Real.rpow_add hw]
  rw [heq, hp, hp, hR1, hR1, hw1, hw1]
  ring

end Root

/-- `m^{-γ} = A (1-m)^{-γ}` with `m ∈ (0,1)` iff `m = 1/(1 + A^{1/γ})`. -/
lemma rpow_eq_iff_closed_form (hγ : 0 < γ) {A m : ℝ} (hA : 0 < A) (hm : m ∈ Ioo 0 1) :
    m ^ (-γ) = A * (1 - m) ^ (-γ) ↔ m = 1 / (1 + A ^ γ⁻¹) := by
  have h1m : 0 < 1 - m := by linarith [hm.2]
  set t := A ^ (-γ⁻¹)
  have ht : 0 < t := Real.rpow_pos_of_pos hA _
  have hAt : A ^ γ⁻¹ = t⁻¹ := by simp only [t, Real.rpow_neg hA.le, inv_inv]
  have htA : t ^ (-γ) = A := by
    simp only [t]; rw [← Real.rpow_mul hA.le, neg_mul_neg, inv_mul_cancel₀ hγ.ne', Real.rpow_one]
  rw [hAt]
  have hform : 1 / (1 + t⁻¹) = t / (1 + t) := by field_simp; ring
  rw [hform]
  constructor
  · intro h
    have h2 : m = t * (1 - m) := by
      have := congrArg (fun x => x ^ (-γ⁻¹)) h
      rwa [← Real.rpow_mul hm.1.le, neg_mul_neg, mul_inv_cancel₀ hγ.ne', Real.rpow_one,
        Real.mul_rpow hA.le (Real.rpow_nonneg h1m.le _), ← Real.rpow_mul h1m.le, neg_mul_neg,
        mul_inv_cancel₀ hγ.ne', Real.rpow_one] at this
    field_simp
    linarith
  · intro h
    have h2 : m = t * (1 - m) := by rw [h]; field_simp; ring
    rw [h2, Real.mul_rpow ht.le h1m.le, htA, ← h2]

lemma closed_form_mem (hγ : 0 < γ) {A : ℝ} (hA : 0 < A) : 1 / (1 + A ^ γ⁻¹) ∈ Ioo 0 1 := by
  have := Real.rpow_pos_of_pos hA γ⁻¹
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]; linarith

section Asym

variable (hβ : 0 < β) (hR : 0 < R) (hγ : 0 < γ) (hδ : 0 < δ) (hψ : 0 < ψ) {c : ℝ → ℝ}
  (hc : ∀ w, 0 < w → c w ∈ Ioo 0 w) (hfoc : ∀ w, 0 < w → focGap β R γ δ ψ w (c w) = 0)
include hβ hR hγ hδ hψ hc hfoc

lemma one_sub_div_pos {w : ℝ} (hw : 0 < w) : 0 < 1 - c w / w := by
  rw [sub_pos, div_lt_one hw]; exact (hc w hw).2

/-- `m^{-γ} = w^γ c^{-γ}` with `m = c/w`. -/
lemma div_rpow_eq {w : ℝ} (hw : 0 < w) : (c w / w) ^ (-γ) = w ^ γ * c w ^ (-γ) := by
  rw [Real.div_rpow (hc w hw).1.le hw.le, Real.rpow_neg hw.le, div_inv_eq_mul, mul_comm]

/-- **Proposition `prop:c_simple` (i).** If `δ < γ`, then `c(w)/w → 0` and
`c(w)/w^{δ/γ} → (ψ β R^{1-δ})^{-1/γ}`. -/
theorem prop_c_simple_i (hδγ : δ < γ) :
    Tendsto (fun w => c w / w) atTop (𝓝 0) ∧
      Tendsto (fun w => c w / w ^ (δ / γ)) atTop (𝓝 ((ψ * β * R ^ (1 - δ)) ^ (-γ⁻¹))) := by
  set a := β * R ^ (1 - γ)
  set b := ψ * β * R ^ (1 - δ)
  have hb : 0 < b := by positivity
  -- `g(w) = w^δ c^{-γ} = a w^{δ-γ}(1-m)^{-γ} + b (1-m)^{-δ} ≥ b`.
  have hg : ∀ w, 0 < w → w ^ δ * c w ^ (-γ) =
      a * (w ^ (δ - γ) * (1 - c w / w) ^ (-γ)) + b * (1 - c w / w) ^ (-δ) := fun w hw => by
    rw [foc_scaled hβ hR hγ hδ hψ hw (hc w hw) (hfoc w hw) δ, sub_self, Real.rpow_zero, one_mul]
  have hgb : ∀ w, 0 < w → b ≤ w ^ δ * c w ^ (-γ) := fun w hw => by
    have hs := one_sub_div_pos hβ hR hγ hδ hψ hc hfoc hw
    have h1 : 1 ≤ (1 - c w / w) ^ (-δ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hs (by linarith [div_pos (hc w hw).1 hw])
        (by linarith)
    have h2 : 0 ≤ a * (w ^ (δ - γ) * (1 - c w / w) ^ (-γ)) := by positivity
    rw [hg w hw]; nlinarith
  -- `c(w) ≤ b^{-1/γ} w^{δ/γ}`.
  have hub : ∀ w, 0 < w → c w ≤ b ^ (-γ⁻¹) * w ^ (δ / γ) := fun w hw => by
    have hcw := (hc w hw).1
    have hX : 0 < b * w ^ (-δ) := mul_pos hb (Real.rpow_pos_of_pos hw _)
    have hup : b * w ^ (-δ) ≤ c w ^ (-γ) := by
      have := mul_le_mul_of_nonneg_right (hgb w hw) (Real.rpow_nonneg hw.le (-δ))
      have e : w ^ δ * c w ^ (-γ) * w ^ (-δ) = c w ^ (-γ) := by
        rw [mul_comm (w ^ δ), mul_assoc, ← Real.rpow_add hw, add_neg_cancel, Real.rpow_zero,
          mul_one]
      rwa [e] at this
    have h1 : c w = (c w ^ (-γ)) ^ (-γ⁻¹) := by
      rw [← Real.rpow_mul hcw.le, neg_mul_neg, mul_inv_cancel₀ hγ.ne', Real.rpow_one]
    have h2 := Real.rpow_le_rpow_of_nonpos hX hup (by simp [hγ.le] : -γ⁻¹ ≤ 0)
    have h3 : (b * w ^ (-δ)) ^ (-γ⁻¹) = b ^ (-γ⁻¹) * w ^ (δ / γ) := by
      rw [Real.mul_rpow hb.le (Real.rpow_nonneg hw.le _), ← Real.rpow_mul hw.le, neg_mul_neg,
        div_eq_mul_inv]
    rw [h1]; linarith
  have hm : Tendsto (fun w => c w / w) atTop (𝓝 0) := by
    have hlim : Tendsto (fun w : ℝ => b ^ (-γ⁻¹) * w ^ (-(1 - δ / γ))) atTop (𝓝 (b ^ (-γ⁻¹) * 0)) :=
      (tendsto_rpow_neg_atTop (by rw [sub_pos, div_lt_one hγ]; exact hδγ)).const_mul _
    rw [mul_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with w hw
      exact (div_pos (hc w hw).1 hw).le
    · filter_upwards [eventually_gt_atTop 0] with w hw
      rw [div_le_iff₀ hw, mul_assoc, ← Real.rpow_add_one hw.ne', neg_sub, sub_add_cancel]
      exact hub w hw
  refine ⟨hm, ?_⟩
  -- `g(w) → b`.
  have hs : Tendsto (fun w => 1 - c w / w) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hm
  have hglim : Tendsto (fun w => w ^ δ * c w ^ (-γ)) atTop (𝓝 b) := by
    have h1 : Tendsto (fun w : ℝ => w ^ (δ - γ)) atTop (𝓝 0) := by
      simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.2 hδγ)
    have h2 := hs.rpow_const (p := -γ) (Or.inl one_ne_zero)
    have h3 := hs.rpow_const (p := -δ) (Or.inl one_ne_zero)
    rw [Real.one_rpow] at h2 h3
    have := ((h1.mul h2).const_mul a).add (h3.const_mul b)
    rw [zero_mul, mul_zero, zero_add, mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with w hw
    exact (hg w hw).symm
  refine (hglim.rpow_const (Or.inl hb.ne')).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with w hw
  have hcw := (hc w hw).1
  rw [Real.mul_rpow (Real.rpow_nonneg hw.le _) (Real.rpow_nonneg hcw.le _), ← Real.rpow_mul hw.le,
    ← Real.rpow_mul hcw.le, neg_mul_neg, mul_inv_cancel₀ hγ.ne', Real.rpow_one]
  show w ^ (δ * -γ⁻¹) * c w = c w / w ^ (δ / γ)
  rw [mul_neg, Real.rpow_neg hw.le, div_eq_mul_inv δ γ, mul_comm (w ^ (δ * γ⁻¹))⁻¹,
    ← div_eq_mul_inv]

/-- **Proposition `prop:c_simple` (ii).** If `δ = γ`, then `c(w) = c̄₁ w` for all `w > 0`, where
`c̄₁ = 1/(1 + (β R^{1-γ}(1 + ψ))^{1/γ}) ∈ (0,1)`; moreover `c̄₁` is the only `m ∈ (0,1)` such
that `m w` solves eq. (foc_simple) for some `w > 0`. -/
theorem prop_c_simple_ii (hδγ : δ = γ) :
    let c₁ := 1 / (1 + (β * R ^ (1 - γ) * (1 + ψ)) ^ γ⁻¹)
    c₁ ∈ Ioo 0 1 ∧ (∀ w, 0 < w → c w = c₁ * w) ∧
      ∀ m ∈ Ioo (0 : ℝ) 1, ∀ w, 0 < w → focGap β R γ δ ψ w (m * w) = 0 → m = c₁ := by
  intro c₁
  have hA : 0 < β * R ^ (1 - γ) * (1 + ψ) := by positivity
  -- Any solution `c ∈ (0,w)` has `c/w = c₁`.
  have key : ∀ w, 0 < w → ∀ x ∈ Ioo 0 w, focGap β R γ δ ψ w x = 0 → x / w = c₁ := by
    intro w hw x hx h0
    have hm : x / w ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hx.1 hw, by rw [div_lt_one hw]; exact hx.2⟩
    refine (rpow_eq_iff_closed_form hγ hA hm).1 ?_
    have := foc_scaled hβ hR hγ hδ hψ hw hx h0 γ
    rw [sub_self, Real.rpow_zero, one_mul, hδγ, sub_self, Real.rpow_zero, one_mul] at this
    rw [Real.div_rpow hx.1.le hw.le, Real.rpow_neg hw.le, div_inv_eq_mul, mul_comm, this]
    ring
  refine ⟨closed_form_mem hγ hA, fun w hw => ?_, fun m hm w hw h0 => ?_⟩
  · have := key w hw (c w) (hc w hw) (hfoc w hw)
    rw [← this]; field_simp
  · have hmw : m * w ∈ Ioo 0 w := ⟨mul_pos hm.1 hw, by nlinarith [hm.2]⟩
    have := key w hw (m * w) hmw h0
    rwa [mul_div_cancel_right₀ _ hw.ne'] at this

/-- **Proposition `prop:c_simple` (iii).** If `δ > γ`, then `c(w)/w → c̄₂ = 1/(1 + (β R^{1-γ})^{1/γ})`,
and `c̄₂ > c̄₁ = 1/(1 + (β R^{1-γ}(1 + ψ))^{1/γ})`. -/
theorem prop_c_simple_iii (hγδ : γ < δ) :
    Tendsto (fun w => c w / w) atTop (𝓝 (1 / (1 + (β * R ^ (1 - γ)) ^ γ⁻¹))) ∧
      1 / (1 + (β * R ^ (1 - γ) * (1 + ψ)) ^ γ⁻¹) < 1 / (1 + (β * R ^ (1 - γ)) ^ γ⁻¹) := by
  set a := β * R ^ (1 - γ)
  set b := ψ * β * R ^ (1 - δ)
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  set c₂ := 1 / (1 + a ^ γ⁻¹)
  have hc₂ : c₂ ∈ Ioo (0 : ℝ) 1 := closed_form_mem hγ ha
  set h : ℝ → ℝ := fun x => x ^ (-γ) - a * (1 - x) ^ (-γ)
  have hanti : StrictAntiOn h (Ioo 0 1) := by
    intro x hx y hy hxy
    have h1 := Real.rpow_lt_rpow_of_neg hx.1 hxy (by linarith : -γ < 0)
    have h2 := Real.rpow_lt_rpow_of_neg (by linarith [hy.2] : 0 < 1 - y) (by linarith : 1 - y < 1 - x)
      (by linarith : -γ < 0)
    simp only [h]; nlinarith
  have hc₂0 : h c₂ = 0 := by
    simp only [h]; rw [(rpow_eq_iff_closed_form hγ ha hc₂).2 rfl, sub_self]
  -- `h(m) = b w^{γ-δ}(1-m)^{-δ}`.
  have hhm : ∀ w, 0 < w → h (c w / w) = b * (w ^ (γ - δ) * (1 - c w / w) ^ (-δ)) := fun w hw => by
    have := foc_scaled hβ hR hγ hδ hψ hw (hc w hw) (hfoc w hw) γ
    rw [sub_self, Real.rpow_zero, one_mul] at this
    simp only [h]
    rw [div_rpow_eq hβ hR hγ hδ hψ hc hfoc hw, this]; ring
  have hmem : ∀ w, 0 < w → c w / w ∈ Ioo (0 : ℝ) 1 := fun w hw =>
    ⟨div_pos (hc w hw).1 hw, by rw [div_lt_one hw]; exact (hc w hw).2⟩
  have hle : ∀ w, 0 < w → c w / w ≤ c₂ := fun w hw => by
    by_contra hgt
    push Not at hgt
    have := hanti hc₂ (hmem w hw) hgt
    rw [hhm w hw, hc₂0] at this
    have hs := one_sub_div_pos hβ hR hγ hδ hψ hc hfoc hw
    have : 0 ≤ b * (w ^ (γ - δ) * (1 - c w / w) ^ (-δ)) := by positivity
    linarith
  -- `h(m(w)) ≤ b w^{γ-δ}(1-c₂)^{-δ} → 0`.
  have hbound : ∀ w, 0 < w → h (c w / w) ≤ b * (w ^ (γ - δ) * (1 - c₂) ^ (-δ)) := fun w hw => by
    rw [hhm w hw]
    have hs : 0 < 1 - c₂ := by linarith [hc₂.2]
    have := Real.rpow_le_rpow_of_nonpos hs (by linarith [hle w hw] : 1 - c₂ ≤ 1 - c w / w)
      (by linarith : -δ ≤ 0)
    have := mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hw.le (γ - δ))
    nlinarith
  have hlim0 : Tendsto (fun w : ℝ => b * (w ^ (γ - δ) * (1 - c₂) ^ (-δ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun w : ℝ => w ^ (γ - δ)) atTop (𝓝 0) := by
      simpa [neg_sub] using tendsto_rpow_neg_atTop (sub_pos.2 hγδ)
    simpa using (h1.mul_const ((1 - c₂) ^ (-δ))).const_mul b
  refine ⟨tendsto_order.2 ⟨fun x hx => ?_, fun x hx => ?_⟩, ?_⟩
  · by_cases hx0 : x ≤ 0
    · filter_upwards [eventually_gt_atTop 0] with w hw
      exact lt_of_le_of_lt hx0 (hmem w hw).1
    push Not at hx0
    have hxm : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx.trans hc₂.2⟩
    have hhx : 0 < h x := by have := hanti hxm hc₂ hx; rwa [hc₂0] at this
    filter_upwards [hlim0.eventually (gt_mem_nhds hhx), eventually_gt_atTop 0] with w h1 hw
    by_contra hle'
    push Not at hle'
    have : h x ≤ h (c w / w) := by
      rcases eq_or_lt_of_le hle' with heq | hlt
      · rw [heq]
      · exact (hanti (hmem w hw) hxm hlt).le
    linarith [hbound w hw]
  · filter_upwards [eventually_gt_atTop 0] with w hw
    exact lt_of_le_of_lt (hle w hw) hx
  · have hA : 0 < a * (1 + ψ) := by positivity
    have h1 : a ^ γ⁻¹ < (a * (1 + ψ)) ^ γ⁻¹ :=
      Real.rpow_lt_rpow ha.le (by nlinarith) (inv_pos.2 hγ)
    have h2 := Real.rpow_pos_of_pos ha γ⁻¹
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)

end Asym

end WealthPreference
