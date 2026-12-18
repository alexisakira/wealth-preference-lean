import WealthPreference.Existence

/-!
# Elementary properties of consumption and saving (Section 3.4, Appendix B.3–B.5)

* `prop_monotonew` (**Proposition `prop:monotonew`**, with **Lemma `lem:cC0`**): `c*` and
  `s*(w, z) = w - c*(w, z)` are increasing in `w`. In fact `w ↦ w - Tc(w, z)` is increasing for
  every `c ∈ 𝒞` (`T_saving_mono`): the proof of `lem:cC0` never uses `c ∈ 𝒞₀`, so `T` maps all of
  `𝒞` into `𝒞₀`, and the closedness of `𝒞₀` is not needed.
* `prop_monotone_Yv` (**Proposition `prop:monotone_Yv`**): with a coupling of the two income
  processes, `m ≤ Y₁ ≤ Y₂` a.s. and `v₁' ≥ v₂'` on `[m, ∞) ∩ (0, ∞)`, we get `c₁* ≤ c₂*`.
* `prop_binding` (**Proposition `prop:binding`**): `c*(w, z) = w` iff `w ≤ w̄(z)`, where `w̄(z)`
  is given by eq. (w_bar). We state it without `(u')⁻¹` and `u'(∞)`: with
  `A(z) = E_z β̂R̂(u'∘c* + v')(Ŷ, Ẑ)`, the constraint binds iff `A(z) ≤ u'(w)`
  (`binding_iff`); and either it binds for all `w > 0` (`w̄(z) = ∞`), or there is `w̄(z) > 0` with
  `u'(w̄(z)) = A(z)` and it binds iff `w ≤ w̄(z)`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Matrix

set_option linter.unusedSectionVars false

namespace WealthPreference

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z]

open Model

section Monotone

variable {M : Model Z} {c : ℝ → Z → ℝ}

/-- **Lemma `lem:cC0`** (second part, for all `c ∈ 𝒞`): `w ↦ w - Tc(w, z)` is increasing. -/
theorem T_saving_mono (hA : Asm2i M) (hc : InC M c) (z : Z) :
    Monotone fun w => w - M.T c w z := by
  intro w₁ w₂ h
  simp only
  rcases le_or_gt w₁ 0 with h1 | h1
  · rw [T_of_nonpos c z h1, sub_self]
    rcases le_or_gt w₂ 0 with h2 | h2
    · rw [T_of_nonpos c z h2, sub_self]
    · linarith [(T_spec hA hc z h2).1.2]
  have h2 : 0 < w₂ := lt_of_lt_of_le h1 h
  by_contra hlt
  replace hlt := not_le.1 hlt
  have hs1 := T_spec hA hc z h1
  have hs2 := T_spec hA hc z h2
  have hξ1 : M.T c w₁ z < w₁ := by linarith [hs2.1.2]
  have hξ : M.T c w₁ z < M.T c w₂ z := by linarith
  have he1 := T_euler_interior hA hc z h1 hξ1
  have hg : M.g c z (w₁ - M.T c w₁ z) ≤ M.g c z (w₂ - M.T c w₂ z) :=
    g_anti hA hc (by linarith [hs2.1.2]) hlt.le z
  have he2 := g_le_up_T hA hc z h2
  have : M.up (M.T c w₁ z) ≤ M.up (M.T c w₂ z) := by linarith
  have := le_of_up_le hs1.1.1 hs2.1.1 this
  linarith

/-- **Proposition `prop:monotonew`.** The fixed point `c*` and the saving function
`s* = w - c*` are increasing in `w`. -/
theorem prop_monotonew (hA : Asm2i M) (hc : InC M c) (hfix : M.T c = c) (z : Z) :
    Monotone (fun w => c w z) ∧ Monotone (fun w => w - c w z) := by
  refine ⟨hc.mono z, ?_⟩
  have := T_saving_mono hA hc z
  rwa [hfix] at this

end Monotone

section Binding

variable {M : Model Z} {c : ℝ → Z → ℝ}

/-- **Proposition `prop:binding`**, first form. For the fixed point `c*`, with
`A(z) = E_z β̂R̂(u'∘c* + v')(Ŷ, Ẑ) = g_{c*}(0, z)`, the borrowing constraint binds,
`c*(w, z) = w`, iff `A(z) ≤ u'(w)`. -/
theorem binding_iff (hA : Asm2i M) (hc : InC M c) (hfix : M.T c = c) (z : Z) {w : ℝ}
    (hw : 0 < w) : c w z = w ↔ M.g c z 0 ≤ M.up w := by
  have he := T_euler hA hc z hw
  rw [hfix] at he
  constructor
  · intro h
    rw [h, sub_self] at he
    rw [← h]; nth_rewrite 1 [h]
    rw [he]; exact le_max_left _ _
  · intro hle
    by_contra hne
    have hlt : c w z < w := lt_of_le_of_ne (hc.le w z) hne
    have he2 := T_euler_interior hA hc z hw (by rw [hfix]; exact hlt)
    rw [hfix] at he2
    have h1 : M.g c z (w - c w z) ≤ M.g c z 0 := g_anti hA hc le_rfl (by linarith) z
    have h2 : M.up w < M.up (c w z) := up_lt_up (hc.pos w z hw) hlt
    linarith

/-- **Proposition `prop:binding`.** Either the constraint binds for every `w > 0`
(`w̄(z) = ∞`), or there is a threshold `w̄(z) > 0` with `u'(w̄(z)) = A(z)` such that
`c*(w, z) = w` iff `w ≤ w̄(z)`. -/
theorem prop_binding (hA : Asm2i M) (hc : InC M c) (hfix : M.T c = c) (z : Z) :
    (∀ w, 0 < w → c w z = w) ∨
    ∃ wbar, 0 < wbar ∧ M.up wbar = M.g c z 0 ∧ ∀ w, 0 < w → (c w z = w ↔ w ≤ wbar) := by
  by_cases hall : ∀ w, 0 < w → M.g c z 0 ≤ M.up w
  · exact Or.inl fun w hw => (binding_iff hA hc hfix z hw).2 (hall w hw)
  simp only [not_forall, not_le] at hall
  obtain ⟨w₀, hw₀, hlt⟩ := hall
  obtain ⟨wbar, hwbar, heq⟩ := exists_up_eq (M := M) hw₀ hlt.le
  refine Or.inr ⟨wbar, hwbar.1, heq, fun w hw => ?_⟩
  rw [binding_iff hA hc hfix z hw, ← heq]
  exact ⟨fun h => le_of_up_le hwbar.1 hw h, fun h => up_le_up hw h⟩

end Binding

section Comparison

/-- Projections from the coupled shock `(ẑ, β̂, R̂, Ŷ₁, Ŷ₂)`. -/
def proj₁ (x : Z × ℝ × ℝ × ℝ × ℝ) : Z × ℝ × ℝ × ℝ := (x.1, x.2.1, x.2.2.1, x.2.2.2.1)
/-- Second projection. -/
def proj₂ (x : Z × ℝ × ℝ × ℝ × ℝ) : Z × ℝ × ℝ × ℝ := (x.1, x.2.1, x.2.2.1, x.2.2.2.2)

lemma measurable_proj₁ : Measurable (proj₁ (Z := Z)) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

lemma measurable_proj₂ : Measurable (proj₂ (Z := Z)) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd)))))

variable {M₁ M₂ : Model Z}

lemma InC.of_up_eq (hup : M₁.up = M₂.up) {c : ℝ → Z → ℝ} (hc : InC M₁ c) : InC M₂ c :=
  ⟨hc.mono, hc.pos, hc.le, hc.cont, by rw [← hup]; exact hc.bdd⟩

/-- `T₁c ≤ T₂c` (proof of Proposition `prop:monotone_Yv`). -/
theorem T_le_T (hA₁ : Asm2i M₁) (hA₂ : Asm2i M₂) (hup : M₁.up = M₂.up)
    (ν : Z → Measure (Z × ℝ × ℝ × ℝ × ℝ))
    (h₁ : ∀ z, M₁.Q z = (ν z).map proj₁) (h₂ : ∀ z, M₂.Q z = (ν z).map proj₂) {m : ℝ}
    (hY : ∀ z, ∀ᵐ x ∂(ν z), m ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ x.2.2.2.2)
    (hv : ∀ x, 0 < x → m ≤ x → M₂.vp x ≤ M₁.vp x)
    {c : ℝ → Z → ℝ} (hc : InC M₁ c) : ∀ w z, M₁.T c w z ≤ M₂.T c w z := by
  have hc₂ : InC M₂ c := hc.of_up_eq hup
  intro w z
  rcases le_or_gt w 0 with hw | hw
  · rw [T_of_nonpos c z hw, T_of_nonpos c z hw]
  by_contra hlt
  replace hlt := not_le.1 hlt
  set ξ₁ := M₁.T c w z
  set ξ₂ := M₂.T c w z
  have hs1 := T_spec hA₁ hc z hw
  have hs2 := T_spec hA₂ hc₂ z hw
  have hup2 : M₂.up ξ₁ < M₂.up ξ₂ := up_lt_up hs2.1.1 hlt
  have he2 := T_euler_interior hA₂ hc₂ z hw (lt_of_lt_of_le hlt hs1.1.2)
  have he1 := T_euler hA₁ hc z hw
  -- `g₂(w - ξ₂) ≤ g₁(w - ξ₁)`, computed under the coupling.
  have hS1 : 0 ≤ w - ξ₁ := by linarith [hs1.1.2]
  have hS2 : 0 ≤ w - ξ₂ := by linarith [hs2.1.2]
  have hg : M₂.g c z (w - ξ₂) ≤ M₁.g c z (w - ξ₁) := by
    have i1 := integrand_integrable hA₁ hc hS1 z
    have i2 := integrand_integrable hA₂ hc₂ hS2 z
    rw [h₁ z] at i1
    rw [h₂ z] at i2
    simp only [g]
    rw [h₁ z, h₂ z, integral_map measurable_proj₂.aemeasurable i2.aestronglyMeasurable,
      integral_map measurable_proj₁.aemeasurable i1.aestronglyMeasurable]
    have j1 := i1.comp_measurable measurable_proj₁
    have j2 := i2.comp_measurable measurable_proj₂
    refine integral_mono_ae j2 j1 ?_
    have hgood₁ : ∀ᵐ x ∂(ν z), 0 ≤ sβ (proj₁ x) ∧ 0 ≤ sR (proj₁ x) := by
      have hb := M₁.β_nonneg z; have hr := M₁.R_nonneg z
      rw [h₁ z] at hb hr
      have hb' := ae_of_ae_map measurable_proj₁.aemeasurable hb
      have hr' := ae_of_ae_map measurable_proj₁.aemeasurable hr
      filter_upwards [hb', hr'] with x h1 h2 using ⟨h1, h2⟩
    have hpos₁ : ∀ᵐ x ∂(ν z), 0 < sY (proj₁ x) := by
      have hy := M₁.Y_pos z
      rw [h₁ z] at hy
      exact ae_of_ae_map measurable_proj₁.aemeasurable hy
    filter_upwards [hgood₁, hpos₁, hY z] with x hx hy hYx
    simp only [integrand, proj₁, proj₂, sβ, sR, sY, sz, nextW] at hx hy hYx ⊢
    set a := x.2.2.1 * (w - ξ₁) + x.2.2.2.1
    set b := x.2.2.1 * (w - ξ₂) + x.2.2.2.2
    have hab : a ≤ b := by
      have := mul_le_mul_of_nonneg_left (show w - ξ₁ ≤ w - ξ₂ by linarith) hx.2
      simp only [a, b]; linarith [hYx.2]
    have ha0 : 0 < a := by
      have := mul_nonneg hx.2 hS1; simp only [a]; linarith
    have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
    have hu1 : M₂.up (c b x.1) ≤ M₁.up (c a x.1) := by
      rw [← hup]; exact up_le_up (hc.pos a x.1 ha0) (hc.mono x.1 hab)
    have hv1 : M₂.vp b ≤ M₁.vp b := hv b hb0 (by
      have := mul_nonneg hx.2 hS2; simp only [b]; linarith [hYx.1, hYx.2])
    have hv2 : M₁.vp b ≤ M₁.vp a := vp_le_vp ha0 hab
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hx.1 hx.2)
  have he1' : M₂.up ξ₁ = max (M₁.g c z (w - ξ₁)) (M₂.up w) := by rw [← hup]; exact he1
  have := le_max_left (M₁.g c z (w - ξ₁)) (M₂.up w)
  linarith

/-- **Proposition `prop:monotone_Yv`.** Two specifications that differ only in income and in the
marginal utility of wealth, with incomes coupled by `ν` so that `m ≤ Y₁ ≤ Y₂` a.s., and
`v₁' ≥ v₂'` on `[m, ∞) ∩ (0, ∞)`. Then the fixed points satisfy `c₁* ≤ c₂*`. -/
theorem prop_monotone_Yv (hA₁ : Asm2i M₁) (hA₂ : Asm2i M₂) (hup : M₁.up = M₂.up)
    (ν : Z → Measure (Z × ℝ × ℝ × ℝ × ℝ))
    (h₁ : ∀ z, M₁.Q z = (ν z).map proj₁) (h₂ : ∀ z, M₂.Q z = (ν z).map proj₂) {m : ℝ}
    (hY : ∀ z, ∀ᵐ x ∂(ν z), m ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ x.2.2.2.2)
    (hv : ∀ x, 0 < x → m ≤ x → M₂.vp x ≤ M₁.vp x)
    {c₁ c₂ : ℝ → Z → ℝ} (hc₁ : InC M₁ c₁) (hfix₁ : M₁.T c₁ = c₁)
    (hc₂ : InC M₂ c₂) (hfix₂ : M₂.T c₂ = c₂) : ∀ w z, 0 < w → c₁ w z ≤ c₂ w z := by
  -- Iterate from `c₁` itself: `T₁ⁿ c₁ = c₁ ≤ T₂ⁿ c₁ → c₂`.
  have hc₁' : InC M₂ c₁ := hc₁.of_up_eq hup
  have hiter : ∀ n, ∀ w z, c₁ w z ≤ (M₂.T^[n] c₁) w z := by
    intro n
    induction n with
    | zero => intro w z; exact le_rfl
    | succ n ih =>
      intro w z
      rw [Function.iterate_succ_apply']
      calc c₁ w z = M₁.T c₁ w z := by rw [hfix₁]
        _ ≤ M₂.T c₁ w z := T_le_T hA₁ hA₂ hup ν h₁ h₂ hY hv hc₁ w z
        _ ≤ M₂.T (M₂.T^[n] c₁) w z := T_monotone hA₂ hc₁' (T_iterate_mem hA₂ hc₁' n)
            (fun w z _ => ih w z) w z
  intro w z hw
  have hconv := thm_existence_ii hA₂ hc₂ hfix₂ hc₁'
  -- `u'(T₂ⁿc₁) ≤ u'(c₁)` and `u'(T₂ⁿc₁) → u'(c₂)`.
  have hle : ∀ n, M₂.up ((M₂.T^[n] c₁) w z) ≤ M₂.up (c₁ w z) := fun n =>
    up_le_up (hc₁.pos w z hw) (hiter n w z)
  have hlim : Tendsto (fun n => M₂.up ((M₂.T^[n] c₁) w z)) atTop (𝓝 (M₂.up (c₂ w z))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hconv (ε / 2) (by linarith)
    exact ⟨N, fun n hn => by
      rw [Real.dist_eq]; exact lt_of_le_of_lt (hN n hn w z hw) (by linarith)⟩
  have : M₂.up (c₂ w z) ≤ M₂.up (c₁ w z) := le_of_tendsto' hlim hle
  exact le_of_up_le (hc₂.pos w z hw) (hc₁.pos w z hw) this

end Comparison

end WealthPreference
