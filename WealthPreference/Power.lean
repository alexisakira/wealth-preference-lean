import WealthPreference.FIter
import WealthPreference.Transversality

/-!
# Power utility and asymptotic tools (Section 4)

* `PowerUtil M γ δ ψ` (Assumption `asmp:power_u`): `u'(c) = c^{-γ}` and `v'(w) = ψ w^{-δ}` on
  `(0, ∞)`. We allow `ψ ≥ 0`, as in Theorem `thm:MPC1`; results that need `ψ > 0` assume it.
* `Model.Kneg a = K(1 - a)`, the matrix `E_z β̂R̂^{1-a} 1{Ẑ = ẑ}` of eq. (Kmat), with the
  convention `R̂^{1-a} = R̂ · R̂^{-a}` and `0 · ∞ = 0` of Footnote `fn:K` (Lean's `0 ^ (-a) = 0`
  for `a ≠ 0`). We assume its entries are finite (`IntK`), which the paper presupposes whenever
  it uses `r(K(1 - a))`.
* `MPCle c z a` and `MPCge c z a`: `limsup_{w→∞} c(w,z)/w ≤ a` and `liminf_{w→∞} c(w,z)/w ≥ a`,
  stated with `ε`.
* Fatou's lemma and its reverse along `w → ∞` (`eventually_lt_lintegral`,
  `eventually_lintegral_lt`), and pointwise limit tools.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Matrix

set_option linter.unusedSectionVars false

namespace WealthPreference

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z]

/-- **Assumption `asmp:power_u`.** `u(c) = p(c; γ)` and `v(w) = ψ p(w; δ)`, stated for the
marginal utilities on `(0, ∞)`. -/
structure PowerUtil (M : Model Z) (γ δ ψ : ℝ) : Prop where
  γ_pos : 0 < γ
  δ_pos : 0 < δ
  ψ_nonneg : 0 ≤ ψ
  up_eq : ∀ c, 0 < c → M.up c = c ^ (-γ)
  vp_eq : ∀ w, 0 < w → M.vp w = ψ * w ^ (-δ)

namespace Model

/-- `K(1 - a) = L_{β R^{1-a}}`, eq. (Kmat), with `R^{1-a} = R · R^{-a}`. -/
noncomputable def Kneg (M : Model Z) (a : ℝ) : Matrix Z Z ℝ :=
  M.L fun q => sβ q * sR q * sR q ^ (-a)

end Model

/-- The entries of `K(1 - a)` are finite. -/
def IntK (M : Model Z) (a : ℝ) : Prop :=
  ∀ z, Integrable (fun q : Z × ℝ × ℝ × ℝ => sβ q * sR q * sR q ^ (-a)) (M.Q z)

/-- `limsup_{w→∞} c(w,z)/w ≤ a`. -/
def MPCle (c : ℝ → Z → ℝ) (z : Z) (a : ℝ) : Prop := ∀ ε > 0, ∀ᶠ w in atTop, c w z ≤ (a + ε) * w

/-- `liminf_{w→∞} c(w,z)/w ≥ a`. -/
def MPCge (c : ℝ → Z → ℝ) (z : Z) (a : ℝ) : Prop := ∀ ε > 0, ∀ᶠ w in atTop, (a - ε) * w ≤ c w z

lemma tendsto_of_MPCle_MPCge {c : ℝ → Z → ℝ} {z : Z} {a : ℝ} (h1 : MPCle c z a)
    (h2 : MPCge c z a) : Tendsto (fun w => c w z / w) atTop (𝓝 a) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h1 (ε / 2) (by linarith), h2 (ε / 2) (by linarith), eventually_gt_atTop 0]
    with w hw1 hw2 hw
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hw]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hw]; nlinarith

lemma MPCle_of_tendsto {c : ℝ → Z → ℝ} {z : Z} {a : ℝ}
    (h : Tendsto (fun w => c w z / w) atTop (𝓝 a)) : MPCle c z a := fun ε hε => by
  filter_upwards [h.eventually (gt_mem_nhds (show a < a + ε by linarith)), eventually_gt_atTop 0]
    with w hw hw0
  rw [div_lt_iff₀ hw0] at hw; exact hw.le

lemma MPCge_of_tendsto {c : ℝ → Z → ℝ} {z : Z} {a : ℝ}
    (h : Tendsto (fun w => c w z / w) atTop (𝓝 a)) : MPCge c z a := fun ε hε => by
  filter_upwards [h.eventually (lt_mem_nhds (show a - ε < a by linarith)), eventually_gt_atTop 0]
    with w hw hw0
  rw [lt_div_iff₀ hw0] at hw; exact hw.le

/-! ### Fatou's lemma along `w → ∞` -/

section Fatou

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- **Fatou.** If `liminf_{w→∞} F_w ≥ G` pointwise a.e., then `∫ F_w > θ` eventually for every
`θ < ∫ G`. -/
lemma eventually_lt_lintegral {F : ℝ → α → ℝ≥0∞} (hF : ∀ w, Measurable (F w))
    {G : α → ℝ≥0∞} (hG : ∀ᵐ a ∂μ, ∀ θ < G a, ∀ᶠ w in atTop, θ < F w a)
    {θ : ℝ≥0∞} (hθ : θ < ∫⁻ a, G a ∂μ) : ∀ᶠ w in atTop, θ < ∫⁻ a, F w a ∂μ := by
  refine eventually_lt_of_lt_liminf (hθ.trans_le ?_)
  refine le_trans (lintegral_mono_ae ?_) (lintegral_liminf_le hF)
  filter_upwards [hG] with a ha
  refine le_of_forall_lt_imp_le_of_dense fun c hc => ?_
  exact le_liminf_of_le (by isBoundedDefault) ((ha c hc).mono fun w hw => hw.le)

/-- **Reverse Fatou.** If `limsup_{w→∞} F_w ≤ G` pointwise a.e. and `F_w ≤ D` for large `w`
with `∫ D < ∞`, then `∫ F_w < θ` eventually for every `θ > ∫ G`. -/
lemma eventually_lintegral_lt {F : ℝ → α → ℝ≥0∞} (hF : ∀ w, Measurable (F w))
    {D : α → ℝ≥0∞} (hD : ∫⁻ a, D a ∂μ ≠ ∞) (hdom : ∀ᶠ w in atTop, ∀ᵐ a ∂μ, F w a ≤ D a)
    {G : α → ℝ≥0∞} (hG : ∀ᵐ a ∂μ, ∀ θ > G a, ∀ᶠ w in atTop, F w a < θ)
    {θ : ℝ≥0∞} (hθ : ∫⁻ a, G a ∂μ < θ) : ∀ᶠ w in atTop, ∫⁻ a, F w a ∂μ < θ := by
  by_contra h
  rw [not_eventually] at h
  have h' : ∃ᶠ w in atTop, θ ≤ ∫⁻ a, F w a ∂μ ∧ ∀ᵐ a ∂μ, F w a ≤ D a :=
    (h.and_eventually hdom).mono fun w hw => ⟨not_lt.1 hw.1, hw.2⟩
  choose w hw using fun n : ℕ => frequently_atTop.1 h' (n : ℝ)
  have hwt : Tendsto w atTop atTop :=
    tendsto_atTop_mono (fun n => (hw n).1) tendsto_natCast_atTop_atTop
  have h1 : θ ≤ limsup (fun n => ∫⁻ a, F (w n) a ∂μ) atTop :=
    le_limsup_of_frequently_le' (Frequently.of_forall fun n => (hw n).2.1)
  have h2 := limsup_lintegral_le D (fun n => hF (w n)) (fun n => (hw n).2.2) hD
  have h3 : ∫⁻ a, limsup (fun n => F (w n) a) atTop ∂μ ≤ ∫⁻ a, G a ∂μ := by
    refine lintegral_mono_ae ?_
    filter_upwards [hG] with a ha
    refine le_of_forall_gt_imp_ge_of_dense fun c hc => ?_
    exact limsup_le_of_le (by isBoundedDefault)
      (((ha c hc).filter_mono hwt).mono fun n hn => hn.le)
  exact absurd (h1.trans (h2.trans h3)) (not_le.2 hθ)

end Fatou

/-! ### Pointwise limits from families of bounds -/

/-- If `f ≥ h_ε` eventually, `h_ε(w) → H(ε)` as `w → ∞` and `H(ε) → G` as `ε ↓ 0`, then
`liminf f ≥ G`. -/
lemma lt_eventually_of_family {f : ℝ → ℝ} {G : ℝ} (H : ℝ → ℝ) (h : ℝ → ℝ → ℝ)
    (hH : Tendsto H (𝓝[>] 0) (𝓝 G)) (hh : ∀ᶠ ε in 𝓝[>] 0, Tendsto (h ε) atTop (𝓝 (H ε)))
    (hle : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ w in atTop, h ε w ≤ f w) : ∀ θ < G, ∀ᶠ w in atTop, θ < f w := by
  intro θ hθ
  obtain ⟨ε, hε1, hh', hle'⟩ := ((hH.eventually (lt_mem_nhds hθ)).and (hh.and hle)).exists
  filter_upwards [hh'.eventually (lt_mem_nhds hε1), hle'] with w h1 h2
  exact h1.trans_le h2

/-- If `f ≤ h_ε` eventually, `h_ε(w) → H(ε)` as `w → ∞` and `H(ε) → G` as `ε ↓ 0`, then
`limsup f ≤ G`. -/
lemma eventually_lt_of_family {f : ℝ → ℝ} {G : ℝ} (H : ℝ → ℝ) (h : ℝ → ℝ → ℝ)
    (hH : Tendsto H (𝓝[>] 0) (𝓝 G)) (hh : ∀ᶠ ε in 𝓝[>] 0, Tendsto (h ε) atTop (𝓝 (H ε)))
    (hle : ∀ᶠ ε in 𝓝[>] 0, ∀ᶠ w in atTop, f w ≤ h ε w) : ∀ θ > G, ∀ᶠ w in atTop, f w < θ := by
  intro θ hθ
  obtain ⟨ε, hε1, hh', hle'⟩ := ((hH.eventually (gt_mem_nhds hθ)).and (hh.and hle)).exists
  filter_upwards [hh'.eventually (gt_mem_nhds hε1), hle'] with w h1 h2
  exact h2.trans_lt h1

/-- Transfer of a real `liminf` bound to `ofReal`. -/
lemma ofReal_lt_eventually {f : ℝ → ℝ} {G : ℝ} (h : ∀ θ < G, ∀ᶠ w in atTop, θ < f w) :
    ∀ θ < ENNReal.ofReal G, ∀ᶠ w in atTop, θ < ENNReal.ofReal (f w) := by
  intro θ hθ
  have hθt : θ ≠ ∞ := ne_top_of_lt hθ
  have hG : θ.toReal < G := by
    rw [← ENNReal.ofReal_toReal hθt] at hθ
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 hθ).1
  filter_upwards [h _ hG] with w hw
  rw [← ENNReal.ofReal_toReal hθt]
  exact (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hw, lt_of_le_of_lt ENNReal.toReal_nonneg hw⟩)

/-- Transfer of a real `limsup` bound to `ofReal`. -/
lemma eventually_ofReal_lt {f : ℝ → ℝ} {G : ℝ} (h : ∀ θ > G, ∀ᶠ w in atTop, f w < θ) :
    ∀ θ > ENNReal.ofReal G, ∀ᶠ w in atTop, ENNReal.ofReal (f w) < θ := by
  intro θ hθ
  by_cases hθt : θ = ∞
  · exact Eventually.of_forall fun w => hθt ▸ ENNReal.ofReal_lt_top
  rw [← ENNReal.ofReal_toReal hθt] at hθ ⊢
  obtain ⟨hG, hθ0⟩ := ENNReal.ofReal_lt_ofReal_iff'.1 hθ
  filter_upwards [h _ hG] with w hw
  exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hw, hθ0⟩

/-! ### Algebra of the bound `(Fx)^{-1/γ} = 1/(1 + t^{1/γ})` -/

section Algebra

variable {γ : ℝ} (hγ : 0 < γ)
include hγ

lemma phi_rpow_neg_inv {t : ℝ} (ht : 0 ≤ t) : phi γ t ^ (-γ⁻¹) = (1 + t ^ γ⁻¹)⁻¹ := by
  unfold phi
  rw [← Real.rpow_mul (one_add_rpow_pos hγ ht).le, mul_neg, mul_inv_cancel₀ hγ.ne',
    Real.rpow_neg_one]

/-- If `a > 1/(1 + t^{1/γ})` and `s = 1 - a > 0`, then `a^{-γ} < t s^{-γ}`. -/
lemma rpow_neg_lt_of_gt {t a : ℝ} (ht : 0 ≤ t) (ha : (1 + t ^ γ⁻¹)⁻¹ < a) (ha1 : a < 1) :
    a ^ (-γ) < t * (1 - a) ^ (-γ) := by
  have hpos := one_add_rpow_pos hγ ht
  have ha0 : 0 < a := lt_trans (inv_pos.2 hpos) ha
  have h1 : 1 < a * (1 + t ^ γ⁻¹) := by
    have := mul_lt_mul_of_pos_right ha hpos; rwa [inv_mul_cancel₀ hpos.ne'] at this
  have h2 : 1 - a < a * t ^ γ⁻¹ := by nlinarith
  have h3 : (1 - a) ^ γ < a ^ γ * t := by
    have := Real.rpow_lt_rpow (by linarith) h2 hγ
    rwa [Real.mul_rpow ha0.le (Real.rpow_nonneg ht _), Real.rpow_inv_rpow ht hγ.ne'] at this
  have hs : 0 < (1 - a) ^ γ := Real.rpow_pos_of_pos (by linarith) _
  have hag : 0 < a ^ γ := Real.rpow_pos_of_pos ha0 _
  rw [Real.rpow_neg ha0.le, Real.rpow_neg (by linarith), ← sub_pos]
  have : t * ((1 - a) ^ γ)⁻¹ - (a ^ γ)⁻¹ = (a ^ γ * t - (1 - a) ^ γ) / ((1 - a) ^ γ * a ^ γ) := by
    field_simp
  rw [this]
  exact div_pos (by linarith) (mul_pos hs hag)

/-- If `0 < a < 1/(1 + t^{1/γ})` and `s = 1 - a`, then `t s^{-γ} < a^{-γ}`. -/
lemma lt_rpow_neg_of_lt {t a : ℝ} (ht : 0 ≤ t) (ha0 : 0 < a) (ha : a < (1 + t ^ γ⁻¹)⁻¹) :
    t * (1 - a) ^ (-γ) < a ^ (-γ) := by
  have hpos := one_add_rpow_pos hγ ht
  have h1 : a * (1 + t ^ γ⁻¹) < 1 := by
    have := mul_lt_mul_of_pos_right ha hpos; rwa [inv_mul_cancel₀ hpos.ne'] at this
  have htp := Real.rpow_nonneg ht γ⁻¹
  have hs1 : 0 < 1 - a := by nlinarith
  have h2 : a * t ^ γ⁻¹ < 1 - a := by nlinarith
  have h3 : a ^ γ * t < (1 - a) ^ γ := by
    have := Real.rpow_lt_rpow (by positivity) h2 hγ
    rwa [Real.mul_rpow ha0.le htp, Real.rpow_inv_rpow ht hγ.ne'] at this
  have hs : 0 < (1 - a) ^ γ := Real.rpow_pos_of_pos hs1 _
  have hag : 0 < a ^ γ := Real.rpow_pos_of_pos ha0 _
  rw [Real.rpow_neg ha0.le, Real.rpow_neg hs1.le, ← sub_pos]
  have : (a ^ γ)⁻¹ - t * ((1 - a) ^ γ)⁻¹ = ((1 - a) ^ γ - a ^ γ * t) / ((1 - a) ^ γ * a ^ γ) := by
    field_simp
  rw [this]
  exact div_pos (by linarith) (mul_pos hs hag)

end Algebra

end WealthPreference
