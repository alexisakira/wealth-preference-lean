import WealthPreference.Operator
import WealthPreference.Paths

/-!
# Proposition `prop:optimal`: Euler equation + transversality ⇒ optimality

**Policies and paths.** A feasible policy `c` (Borel measurable, `0 < c(w, z) ≤ w`) and an initial
state `(w, z)` generate the wealth path `w_{t+1} = R_{t+1}(w_t - c(w_t, Z_t)) + Y_{t+1}`
(eq. (os_motion)); along a shock path this is `polStep c`.

* `V c T w z = E_{w,z} Σ_{t ≤ T} (∏_{i ≤ t} β_i)(u(c_t) + v(w_t))`, eq. (Vc).
* `tvcTerm c T w z = E_{w,z} (∏_{i ≤ T} β_i) u'(c_T)(w_T - c_T)`, the term in eq. (tvc).
* `Overtakes c₁ c₂`: `limsup_T (V_{c₂,T} - V_{c₁,T}) ≤ 0` at every `(w, z)`, stated as
  "for every `ε > 0`, eventually `V_{c₂,T} - V_{c₁,T} ≤ ε`".
* `EulerEq c`: eq. (foc), `u'(c) = max {E_z β̂R̂(u'∘c + v')(ŵ, Ẑ), u'(w)}`, with the expectation
  finite.
* `Transversality c`: eq. (tvc), with each term finite.

**Proposition `prop:optimal`** (`prop_optimal`). If `u, v` have derivatives `u', v'` as in
Assumption `asmp:U` and `c₁` is feasible and satisfies the Euler equation and the
transversality condition, then `c₁` overtakes every feasible `c₂`, among policies whose payoffs
`V_{c,T}(w, z)` are finite. The paper's overtaking criterion compares `V_{c₂,T}` and `V_{c₁,T}`, so
it presupposes that they are finite; we make this explicit. The paper cites Toda (EME, Prop. 15.2
and Thm. 15.3); we prove it directly.

The proof is by induction on the horizon `T`, uniformly in the two initial wealths `w₁, w₂`:
`E[Σ_{t ≤ T} B_t (r₂ - r₁)] ≤ (u'(c₁) + v'(w₁))(w₂ - w₁) + E[B_T u'(c₁,T) s₁,T]`,
using concavity (`u(y) - u(x) ≤ u'(x)(y - x)`), the Euler equation at the first step, and the
Markov property (`integral_path_succ`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace WealthPreference

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z] {M : Model Z}

open Model

/-- A **feasible policy**: Borel measurable with `0 < c(w, z) ≤ w` for `w > 0`. -/
structure Feasible (c : ℝ → Z → ℝ) : Prop where
  meas : Measurable fun x : ℝ × Z => c x.1 x.2
  pos : ∀ w z, 0 < w → 0 < c w z
  le : ∀ w z, 0 < w → c w z ≤ w

/-- One step of the wealth path under policy `c`: `(w, z) ↦ (R̂(w - c(w, z)) + Ŷ, Ẑ)`. -/
def polStep (c : ℝ → Z → ℝ) (x : ℝ × Z) (q : Shock Z) : ℝ × Z :=
  (nextW q (x.1 - c x.1 x.2), sz q)

namespace Model

/-- `V_{c,T}(w, z)`, eq. (Vc). -/
noncomputable def V (M : Model Z) (u v : ℝ → ℝ) (c : ℝ → Z → ℝ) (T : ℕ) (w : ℝ) (z : Z) : ℝ :=
  ∫ p, dsum (polStep c) (fun x => u (c x.1 x.2) + v x.1) T (w, z) p ∂(M.path T z)

/-- Integrand of the transversality term. -/
noncomputable def tvcFun (M : Model Z) (c : ℝ → Z → ℝ) (x : ℝ × Z) : ℝ :=
  M.up (c x.1 x.2) * (x.1 - c x.1 x.2)

/-- `E_{w,z} (∏_{i ≤ T} β_i) u'(c_T)(w_T - c_T)`, the term in eq. (tvc). -/
noncomputable def tvcTerm (M : Model Z) (c : ℝ → Z → ℝ) (T : ℕ) (w : ℝ) (z : Z) : ℝ :=
  ∫ p, dterm (polStep c) (tvcFun M c) T (w, z) p ∂(M.path T z)

/-- `c₁` **overtakes** `c₂`: `limsup_T (V_{c₂,T} - V_{c₁,T}) ≤ 0` at every `(w, z)`. -/
def Overtakes (M : Model Z) (u v : ℝ → ℝ) (c₁ c₂ : ℝ → Z → ℝ) : Prop :=
  ∀ w z, 0 < w → ∀ ε > 0, ∀ᶠ T in atTop, M.V u v c₂ T w z - M.V u v c₁ T w z ≤ ε

/-- **Euler equation** (eq. (foc)), with the conditional expectation finite. -/
def EulerEq (M : Model Z) (c : ℝ → Z → ℝ) : Prop :=
  ∀ w z, 0 < w → Integrable (M.integrand c (w - c w z)) (M.Q z) ∧
    M.up (c w z) = max (M.g c z (w - c w z)) (M.up w)

/-- **Transversality condition** (eq. (tvc)), with each term finite. -/
def Transversality (M : Model Z) (c : ℝ → Z → ℝ) : Prop :=
  ∀ w z, 0 < w → (∀ T, Integrable (dterm (polStep c) (tvcFun M c) T (w, z)) (M.path T z)) ∧
    Tendsto (fun T => M.tvcTerm c T w z) atTop (𝓝 0)

end Model

/-- Tangent-line inequality for a function with antitone derivative on `(0, ∞)`. -/
lemma sub_le_deriv_mul {f f' : ℝ → ℝ} (hd : ∀ x, 0 < x → HasDerivAt f (f' x) x)
    (ha : AntitoneOn f' (Ioi 0)) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    f y - f x ≤ f' x * (y - x) := by
  have hcont : ∀ a b, 0 < a → ContinuousOn f (Icc a b) := fun a b ha0 t ht =>
    (hd t (lt_of_lt_of_le ha0 ht.1)).continuousAt.continuousWithinAt
  rcases lt_trichotomy x y with hxy | rfl | hxy
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f f' hxy (hcont x y hx)
      fun t ht => hd t (lt_trans hx ht.1)
    have hle : f' ξ ≤ f' x := ha hx (lt_trans hx hξ.1) hξ.1.le
    rw [eq_div_iff (by linarith)] at hξeq
    nlinarith
  · simp
  · obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope f f' hxy (hcont y x hy)
      fun t ht => hd t (lt_trans hy ht.1)
    have hle : f' x ≤ f' ξ := ha (lt_trans hy hξ.1) hx hξ.2.le
    rw [eq_div_iff (by linarith)] at hξeq
    nlinarith

section Pair

variable (c₁ c₂ : ℝ → Z → ℝ)

/-- Joint step for two policies driven by the same shocks: `(w₁, w₂, z) ↦ (ŵ₁, ŵ₂, Ẑ)`. -/
def pairStep (x : ℝ × ℝ × Z) (q : Shock Z) : ℝ × ℝ × Z :=
  (nextW q (x.1 - c₁ x.1 x.2.2), nextW q (x.2.1 - c₂ x.2.1 x.2.2), sz q)

variable {c₁ c₂}

lemma dsum_pair (f₁ f₂ : ℝ × Z → ℝ) : ∀ (T : ℕ) (w₁ w₂ : ℝ) (z : Z) (p : Fin T → Shock Z),
    dsum (pairStep c₁ c₂) (fun x => f₂ (x.2.1, x.2.2) - f₁ (x.1, x.2.2)) T (w₁, w₂, z) p =
      dsum (polStep c₂) f₂ T (w₂, z) p - dsum (polStep c₁) f₁ T (w₁, z) p
  | 0, _, _, _, _ => rfl
  | T + 1, w₁, w₂, z, p => by
    simp only [dsum]
    rw [show pairStep c₁ c₂ (w₁, w₂, z) (p 0) = ((polStep c₁ (w₁, z) (p 0)).1,
      (polStep c₂ (w₂, z) (p 0)).1, sz (p 0)) from rfl, dsum_pair f₁ f₂ T]
    simp only [polStep]
    ring

end Pair

variable {u v : ℝ → ℝ} {c₁ c₂ : ℝ → Z → ℝ}

/-- The induction step behind `prop_optimal`. For all `w₁, w₂ > 0`,
`E[Σ_{t ≤ T} B_t (r₂ - r₁)] ≤ (u'(c₁) + v'(w₁))(w₂ - w₁) + E[B_T u'(c₁,T) s₁,T]`. -/
theorem payoff_diff_le (hu : ∀ x, 0 < x → HasDerivAt u (M.up x) x)
    (hv : ∀ x, 0 < x → HasDerivAt v (M.vp x) x)
    (hc₁ : Feasible c₁) (hc₂ : Feasible c₂) (heuler : EulerEq M c₁) :
    ∀ (T : ℕ) (w₁ w₂ : ℝ) (z : Z), 0 < w₁ → 0 < w₂ →
      Integrable (dsum (pairStep c₁ c₂) (fun x => (u (c₂ x.2.1 x.2.2) + v x.2.1) -
        (u (c₁ x.1 x.2.2) + v x.1)) T (w₁, w₂, z)) (M.path T z) →
      Integrable (dterm (polStep c₁) (tvcFun M c₁) T (w₁, z)) (M.path T z) →
      ∫ p, dsum (pairStep c₁ c₂) (fun x => (u (c₂ x.2.1 x.2.2) + v x.2.1) -
        (u (c₁ x.1 x.2.2) + v x.1)) T (w₁, w₂, z) p ∂(M.path T z) ≤
      (M.up (c₁ w₁ z) + M.vp w₁) * (w₂ - w₁) + M.tvcTerm c₁ T w₁ z := by
  set r : ℝ × ℝ × Z → ℝ := fun x => (u (c₂ x.2.1 x.2.2) + v x.2.1) - (u (c₁ x.1 x.2.2) + v x.1)
  -- One-period bound from concavity: `r ≤ (u'(c₁) + v'(w₁))(w₂ - w₁) - u'(c₁)(s₂ - s₁)`.
  have hconc : ∀ w₁ w₂ z, 0 < w₁ → 0 < w₂ → r (w₁, w₂, z) ≤
      (M.up (c₁ w₁ z) + M.vp w₁) * (w₂ - w₁) -
        M.up (c₁ w₁ z) * ((w₂ - c₂ w₂ z) - (w₁ - c₁ w₁ z)) := by
    intro w₁ w₂ z h1 h2
    have hu' := sub_le_deriv_mul hu M.up_anti.antitoneOn (hc₁.pos w₁ z h1) (hc₂.pos w₂ z h2)
    have hv' := sub_le_deriv_mul hv M.vp_anti h1 h2
    simp only [r]
    nlinarith
  intro T
  induction T with
  | zero =>
    intro w₁ w₂ z h1 h2 _ _
    simp only [dsum_zero, integral_const, tvcTerm, dterm_zero, tvcFun]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    have := hconc w₁ w₂ z h1 h2
    have hs₂ : 0 ≤ w₂ - c₂ w₂ z := by linarith [hc₂.le w₂ z h2]
    have hup := M.up_pos _ (hc₁.pos w₁ z h1)
    nlinarith
  | succ T ih =>
    intro w₁ w₂ z h1 h2 hD hG
    set s₁ := w₁ - c₁ w₁ z
    set s₂ := w₂ - c₂ w₂ z
    have hs₁ : 0 ≤ s₁ := by simp only [s₁]; linarith [hc₁.le w₁ z h1]
    have hs₂ : 0 ≤ s₂ := by simp only [s₂]; linarith [hc₂.le w₂ z h2]
    set D := fun (y : ℝ × ℝ × Z) (p : Fin T → Shock Z) => dsum (pairStep c₁ c₂) r T y p
    set G := fun (y : ℝ × Z) (p : Fin T → Shock Z) => dterm (polStep c₁) (tvcFun M c₁) T y p
    set x : ℝ × ℝ × Z := (w₁, w₂, z)
    have hDcons : ∀ q p, dsum (pairStep c₁ c₂) r (T + 1) x (Fin.cons q p) =
        r x + sβ q * D (pairStep c₁ c₂ x q) p := fun q p => dsum_cons _ _ _ _ _
    have hGcons : ∀ q p, dterm (polStep c₁) (tvcFun M c₁) (T + 1) (w₁, z) (Fin.cons q p) =
        sβ q * G (polStep c₁ (w₁, z) q) p := fun q p => dterm_cons _ _ _ _ _
    obtain ⟨hDae, hDint⟩ := integrable_path_succ T z hD
    obtain ⟨hGae, hGint⟩ := integrable_path_succ T z hG
    simp only [hDcons] at hDae hDint
    simp only [hGcons] at hGae hGint
    obtain ⟨hEint, hEeq⟩ := heuler w₁ z h1
    -- Pointwise (in the first shock) bound.
    have hpt : ∀ᵐ q ∂(M.Q z),
        ∫ p, (r x + sβ q * D (pairStep c₁ c₂ x q) p) ∂(M.path T (sz q)) ≤
          r x + (s₂ - s₁) * M.integrand c₁ s₁ q +
            ∫ p, sβ q * G (polStep c₁ (w₁, z) q) p ∂(M.path T (sz q)) := by
      filter_upwards [hDae, hGae, M.β_nonneg z, M.R_nonneg z, M.Y_pos z] with q hDq hGq hβ hR hY
      have hβD : Integrable (fun p => sβ q * D (pairStep c₁ c₂ x q) p) (M.path T (sz q)) := by
        refine (hDq.sub (integrable_const (r x))).congr (ae_of_all _ fun p => ?_)
        simp only [Pi.sub_apply]; ring
      rw [integral_add (integrable_const _) hβD, integral_const, probReal_univ, one_smul,
        integral_const_mul, integral_const_mul]
      have hw₁' : 0 < nextW q s₁ := by have := mul_nonneg hR hs₁; simp only [nextW]; linarith
      have hw₂' : 0 < nextW q s₂ := by have := mul_nonneg hR hs₂; simp only [nextW]; linarith
      have hkey : sβ q * ∫ p, D (pairStep c₁ c₂ x q) p ∂(M.path T (sz q)) ≤
          sβ q * ((M.up (c₁ (nextW q s₁) (sz q)) + M.vp (nextW q s₁)) *
            (nextW q s₂ - nextW q s₁) + M.tvcTerm c₁ T (nextW q s₁) (sz q)) := by
        rcases eq_or_lt_of_le hβ with h0 | hpos
        · rw [← h0]; simp
        · refine mul_le_mul_of_nonneg_left ?_ hβ
          have hDi : Integrable (D (pairStep c₁ c₂ x q)) (M.path T (sz q)) := by
            have := hβD.const_mul (sβ q)⁻¹
            refine this.congr (Eventually.of_forall fun p => ?_)
            simp only; field_simp
          have hGi : Integrable (G (polStep c₁ (w₁, z) q)) (M.path T (sz q)) := by
            have := hGq.const_mul (sβ q)⁻¹
            refine this.congr (Eventually.of_forall fun p => ?_)
            simp only; field_simp
          exact ih (nextW q s₁) (nextW q s₂) (sz q) hw₁' hw₂' hDi hGi
      have heq : sβ q * ((M.up (c₁ (nextW q s₁) (sz q)) + M.vp (nextW q s₁)) *
            (nextW q s₂ - nextW q s₁)) = (s₂ - s₁) * M.integrand c₁ s₁ q := by
        simp only [integrand, nextW]; ring
      have : sβ q * M.tvcTerm c₁ T (nextW q s₁) (sz q) =
          sβ q * ∫ p, G (polStep c₁ (w₁, z) q) p ∂(M.path T (sz q)) := rfl
      nlinarith
    -- Integrate over the first shock.
    have hRint : Integrable (fun q => r x + (s₂ - s₁) * M.integrand c₁ s₁ q +
        ∫ p, sβ q * G (polStep c₁ (w₁, z) q) p ∂(M.path T (sz q))) (M.Q z) :=
      ((integrable_const _).add (hEint.const_mul _)).add hGint
    have hmain := integral_mono_ae hDint hRint hpt
    have hI : ∫ q, (r x + (s₂ - s₁) * M.integrand c₁ s₁ q +
        ∫ p, sβ q * G (polStep c₁ (w₁, z) q) p ∂(M.path T (sz q))) ∂(M.Q z) =
        r x + (s₂ - s₁) * M.g c₁ z s₁ +
          ∫ q, ∫ p, sβ q * G (polStep c₁ (w₁, z) q) p ∂(M.path T (sz q)) ∂(M.Q z) := by
      rw [integral_add (f := fun q => r x + (s₂ - s₁) * M.integrand c₁ s₁ q)
        ((integrable_const _).add (hEint.const_mul _)) hGint,
        integral_add (f := fun _ => r x) (integrable_const _) (hEint.const_mul _),
        integral_const, probReal_univ, one_smul, integral_const_mul]
      rfl
    rw [hI] at hmain
    have hV : ∫ p, dsum (pairStep c₁ c₂) r (T + 1) x p ∂(M.path (T + 1) z) =
        ∫ q, ∫ p, (r x + sβ q * D (pairStep c₁ c₂ x q) p) ∂(M.path T (sz q)) ∂(M.Q z) := by
      rw [integral_path_succ T z hD]; simp only [hDcons]
    have hτ : M.tvcTerm c₁ (T + 1) w₁ z =
        ∫ q, ∫ p, sβ q * G (polStep c₁ (w₁, z) q) p ∂(M.path T (sz q)) ∂(M.Q z) := by
      simp only [tvcTerm]; rw [integral_path_succ T z hG]; simp only [hGcons]
    -- Euler equation: `(s₂ - s₁)(g(s₁) - u'(c₁)) ≤ 0`.
    have hgle : M.g c₁ z s₁ ≤ M.up (c₁ w₁ z) := by rw [hEeq]; exact le_max_left _ _
    have hEul : (s₂ - s₁) * M.g c₁ z s₁ ≤ (s₂ - s₁) * M.up (c₁ w₁ z) := by
      rcases eq_or_lt_of_le hs₁ with h0 | hpos
      · exact mul_le_mul_of_nonneg_left hgle (by rw [← h0]; linarith)
      · have hlt : c₁ w₁ z < w₁ := by simp only [s₁] at hpos; linarith
        have hup : M.up w₁ < M.up (c₁ w₁ z) := up_lt_up (hc₁.pos w₁ z h1) hlt
        have : M.g c₁ z s₁ = M.up (c₁ w₁ z) := by
          rw [hEeq] at hup ⊢
          exact (max_eq_left (le_of_lt ((lt_max_iff.1 hup).resolve_right (lt_irrefl _)))).symm
        rw [this]
    have hc := hconc w₁ w₂ z h1 h2
    rw [hV, hτ]
    simp only [x] at hmain hc ⊢
    nlinarith

/-- **Proposition `prop:optimal`.** If `u, v` have derivatives `u', v'` (Assumption `asmp:U`)
and the feasible policy `c₁` satisfies the Euler equation (foc) and the transversality condition
(tvc), then `c₁` overtakes every feasible policy `c₂`, provided `V_{c₁,T}` and `V_{c₂,T}` are
finite. -/
theorem prop_optimal (hu : ∀ x, 0 < x → HasDerivAt u (M.up x) x)
    (hv : ∀ x, 0 < x → HasDerivAt v (M.vp x) x)
    (hc₁ : Feasible c₁) (heuler : EulerEq M c₁) (htvc : Transversality M c₁)
    (hc₂ : Feasible c₂)
    (hfin₁ : ∀ T w z, 0 < w →
      Integrable (dsum (polStep c₁) (fun x => u (c₁ x.1 x.2) + v x.1) T (w, z)) (M.path T z))
    (hfin₂ : ∀ T w z, 0 < w →
      Integrable (dsum (polStep c₂) (fun x => u (c₂ x.1 x.2) + v x.1) T (w, z)) (M.path T z)) :
    Overtakes M u v c₁ c₂ := by
  intro w z hw ε hε
  obtain ⟨hτint, hτlim⟩ := htvc w z hw
  filter_upwards [hτlim.eventually (ge_mem_nhds hε)] with T hT
  have hsplit := dsum_pair (c₁ := c₁) (c₂ := c₂) (fun x => u (c₁ x.1 x.2) + v x.1)
    (fun x => u (c₂ x.1 x.2) + v x.1) T w w z
  have hDint : Integrable (dsum (pairStep c₁ c₂) (fun x => (u (c₂ x.2.1 x.2.2) + v x.2.1) -
      (u (c₁ x.1 x.2.2) + v x.1)) T (w, w, z)) (M.path T z) := by
    refine ((hfin₂ T w z hw).sub (hfin₁ T w z hw)).congr (Eventually.of_forall fun p => ?_)
    exact (hsplit p).symm
  have h := payoff_diff_le hu hv hc₁ hc₂ heuler T w w z hw hw hDint (hτint T)
  have hVeq : M.V u v c₂ T w z - M.V u v c₁ T w z =
      ∫ p, dsum (pairStep c₁ c₂) (fun x => (u (c₂ x.2.1 x.2.2) + v x.2.1) -
        (u (c₁ x.1 x.2.2) + v x.1)) T (w, w, z) p ∂(M.path T z) := by
    simp only [V]
    rw [← integral_sub (hfin₂ T w z hw) (hfin₁ T w z hw)]
    exact integral_congr_ae (Eventually.of_forall fun p => (hsplit p).symm)
  rw [hVeq]
  simp only [sub_self, mul_zero, zero_add] at h
  linarith

end WealthPreference
