import WealthPreference.Existence
import WealthPreference.Optimality

/-!
# Theorem `thm:existence` (iii): transversality and optimality of `c*`

Under Assumptions `asmp:U` and `asmp:Euler` (i), (ii), the fixed point `c*` of `T` satisfies the
transversality condition (tvc), hence (Proposition `prop:optimal`) it is optimal.

Following the paper:
* `exists_eta`: there is `η > 0` with `s*(w, z) = 0` for `w ≤ η` (eq. (s=0)), and
  `0 ≤ u'(c*(w, z)) s*(w, z) ≤ C w` (eq. (u's_ub)).
* `lintegral_wealth_le`: `E_{w,z}[B_t w_t] ≤ w a_t(z) + b_t(z)` with `a_t = K(1)ᵗ 1` and
  `b_t = Σ_{j<t} K(0)^{t-1-j} L_{βY} K(1)ʲ 1`. This replaces the maximal-wealth path and the sum
  (sum_EBY): it is the same computation, done one step at a time.
* `tendsto_wealth_bound`: `w a_t + b_t → 0` (Gelfand's formula for `K(0)` and `K(1)`).
* `thm_existence_iii`: transversality, and `c*` overtakes every feasible policy with finite
  payoffs.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Matrix

set_option linter.unusedSectionVars false

namespace WealthPreference

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z] {M : Model Z}

open Model

/-! ### Almost every path has `β, R ≥ 0` and `Y > 0` -/

/-- A shock with `β̂ ≥ 0`, `R̂ ≥ 0`, `Ŷ > 0`. -/
def Good (q : Shock Z) : Prop := 0 ≤ sβ q ∧ 0 ≤ sR q ∧ 0 < sY q

lemma measurableSet_good : MeasurableSet {q : Shock Z | Good q} := by
  have h1 : MeasurableSet {q : Shock Z | 0 ≤ sβ q} :=
    measurableSet_le measurable_const (measurable_fst.comp measurable_snd)
  have h2 : MeasurableSet {q : Shock Z | 0 ≤ sR q} :=
    measurableSet_le measurable_const (measurable_fst.comp (measurable_snd.comp measurable_snd))
  have h3 : MeasurableSet {q : Shock Z | 0 < sY q} :=
    measurableSet_lt measurable_const (measurable_snd.comp (measurable_snd.comp measurable_snd))
  exact h1.inter (h2.inter h3)

lemma measurableSet_allGood (T : ℕ) :
    MeasurableSet {p : Fin T → Shock Z | ∀ i, Good (p i)} := by
  have : {p : Fin T → Shock Z | ∀ i, Good (p i)} = ⋂ i, (fun p => p i) ⁻¹' {q | Good q} := by
    ext p; simp
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_good.preimage (measurable_pi_apply i)

lemma ae_good (z : Z) : ∀ᵐ q ∂(M.Q z), Good q := by
  filter_upwards [M.β_nonneg z, M.R_nonneg z, M.Y_pos z] with q h1 h2 h3 using ⟨h1, h2, h3⟩

lemma ae_path_good : ∀ (T : ℕ) (z : Z), ∀ᵐ p ∂(M.path T z), ∀ i, Good (p i)
  | 0, _ => Eventually.of_forall fun _ i => i.elim0
  | T + 1, z => by
    have hmap : M.path (T + 1) z = ((M.Qk ⊗ₖ Kernel.comap (M.path T)
        (fun x : Z × Shock Z => sz x.2) measurable_sz_snd) z).map
        (fun x => (Fin.cons x.1 x.2 : Fin (T + 1) → Shock Z)) := by
      simp only [path]; rw [Kernel.map_apply _ (measurable_cons_pair T)]
    rw [hmap, ae_map_iff (measurable_cons_pair T).aemeasurable (measurableSet_allGood (T + 1))]
    refine (Kernel.ae_compProd_iff
      ((measurableSet_allGood (T + 1)).preimage (measurable_cons_pair T))).2 ?_
    filter_upwards [ae_good (M := M) z] with q hq
    filter_upwards [ae_path_good T (sz q)] with p hp
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hq
    · simpa using hp j

/-! ### Comparison along good paths -/

variable {c : ℝ → Z → ℝ}

lemma polStep_pos (hle : ∀ w z, 0 < w → c w z ≤ w) {x : ℝ × Z} (hx : 0 < x.1) {q : Shock Z}
    (hq : Good q) : 0 < (polStep c x q).1 := by
  have := mul_nonneg hq.2.1 (sub_nonneg.2 (hle x.1 x.2 hx))
  simp only [polStep, nextW]
  linarith [hq.2.2]

lemma dterm_le_of_good (hle : ∀ w z, 0 < w → c w z ≤ w) {f g : ℝ × Z → ℝ}
    (hfg : ∀ y : ℝ × Z, 0 < y.1 → f y ≤ g y) :
    ∀ (T : ℕ) (x : ℝ × Z) (p : Fin T → Shock Z), 0 < x.1 → (∀ i, Good (p i)) →
      dterm (polStep c) f T x p ≤ dterm (polStep c) g T x p
  | 0, x, _, hx, _ => hfg x hx
  | T + 1, x, p, hx, hp => by
    simp only [dterm]
    exact mul_le_mul_of_nonneg_left
      (dterm_le_of_good hle hfg T _ _ (polStep_pos hle hx (hp 0)) fun j => hp j.succ) (hp 0).1

lemma dterm_nonneg_of_good (hle : ∀ w z, 0 < w → c w z ≤ w) {f : ℝ × Z → ℝ}
    (hf : ∀ y : ℝ × Z, 0 < y.1 → 0 ≤ f y) :
    ∀ (T : ℕ) (x : ℝ × Z) (p : Fin T → Shock Z), 0 < x.1 → (∀ i, Good (p i)) →
      0 ≤ dterm (polStep c) f T x p
  | 0, x, _, hx, _ => hf x hx
  | T + 1, x, p, hx, hp => by
    simp only [dterm]
    exact mul_nonneg (hp 0).1
      (dterm_nonneg_of_good hle hf T _ _ (polStep_pos hle hx (hp 0)) fun j => hp j.succ)

lemma dterm_const_mul (f : ℝ × Z → ℝ) (C : ℝ) :
    ∀ (T : ℕ) (x : ℝ × Z) (p : Fin T → Shock Z),
      dterm (polStep c) (fun y => C * f y) T x p = C * dterm (polStep c) f T x p
  | 0, _, _ => rfl
  | T + 1, x, p => by simp only [dterm]; rw [dterm_const_mul f C T]; ring

lemma measurable_polStep (hc : Measurable fun x : ℝ × Z => c x.1 x.2) :
    Measurable fun y : (ℝ × Z) × Shock Z => polStep c y.1 y.2 := by
  refine Measurable.prodMk ?_ (measurable_fst.comp measurable_snd)
  have hR : Measurable fun y : (ℝ × Z) × Shock Z => sR y.2 :=
    measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  have hY : Measurable fun y : (ℝ × Z) × Shock Z => sY y.2 :=
    measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_snd))
  exact (hR.mul ((measurable_fst.comp measurable_fst).sub (hc.comp measurable_fst))).add hY

/-! ### Bounding `E[B_t w_t]` -/

namespace Model

variable (M) in
/-- `a_t = K(1)ᵗ 1`. -/
noncomputable def aV (t : ℕ) : Z → ℝ := (M.K1 ^ t) *ᵥ fun _ => 1

variable (M) in
/-- `L_{βY}`. -/
noncomputable abbrev LβY : Matrix Z Z ℝ := M.L fun q => sβ q * sY q

variable (M) in
/-- `b_t = Σ_{j<t} K(0)^{t-1-j} L_{βY} K(1)ʲ 1`. -/
noncomputable def bV (t : ℕ) : Z → ℝ :=
  ∑ j ∈ Finset.range t, (M.K0 ^ (t - 1 - j)) *ᵥ (M.LβY *ᵥ M.aV j)

end Model

lemma aV_succ (t : ℕ) : M.aV (t + 1) = M.K1 *ᵥ M.aV t := by
  simp only [aV, pow_succ', Matrix.mulVec_mulVec]

lemma bV_succ (t : ℕ) : M.bV (t + 1) = M.K0 *ᵥ M.bV t + M.LβY *ᵥ M.aV t := by
  rw [bV, Finset.sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mulVec,
    bV, Matrix.mulVec_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j < t := Finset.mem_range.1 hj
  conv_rhs => rw [Matrix.mulVec_mulVec, ← pow_succ']
  rw [show t - 1 - j + 1 = t - j by omega]

lemma LβY_nonneg (z z' : Z) : 0 ≤ M.LβY z z' := by
  refine L_nonneg (φ := fun q => sβ q * sY q) (fun z => ?_) z z'
  filter_upwards [M.β_nonneg z, M.Y_pos z] with q h1 h2
  exact mul_nonneg h1 h2.le

lemma aV_nonneg (t : ℕ) (z : Z) : 0 ≤ M.aV t z :=
  mulVec_nonneg (pow_nonneg_of_nonneg (fun i j => K1_nonneg i j) t) (fun _ => zero_le_one) z

lemma bV_nonneg (t : ℕ) (z : Z) : 0 ≤ M.bV t z := by
  simp only [bV, Finset.sum_apply]
  exact Finset.sum_nonneg fun j _ => mulVec_nonneg
    (pow_nonneg_of_nonneg (fun i j => K0_nonneg i j) _)
    (fun z => mulVec_nonneg (fun i j => LβY_nonneg i j) (fun z => aV_nonneg j z) z) z

/-- `q ↦ φ(q) a(Ẑ)` is integrable when `φ` is. -/
lemma integrable_mul_apply {φ : Shock Z → ℝ} {z : Z} (hφ : Integrable φ (M.Q z)) (a : Z → ℝ) :
    Integrable (fun q => φ q * a (sz q)) (M.Q z) := by
  refine Integrable.mono' (hφ.norm.mul_const (∑ i, |a i|)) ?_ ?_
  · exact hφ.aestronglyMeasurable.mul
      ((measurable_of_countable a).comp measurable_fst).aestronglyMeasurable
  · filter_upwards with q
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)

/-- **Expected discounted wealth.** `E_{w,z}[B_t w_t] ≤ w a_t(z) + b_t(z)`. -/
theorem lintegral_wealth_le (hA : Asm2i M) (hA2 : Asm2ii M) (hc : Feasible c) :
    ∀ (T : ℕ) (w : ℝ) (z : Z), 0 < w →
      ∫⁻ p, ENNReal.ofReal (dterm (polStep c) (fun x => x.1) T (w, z) p) ∂(M.path T z) ≤
        ENNReal.ofReal (w * M.aV T z + M.bV T z) := by
  have hmeas : ∀ T, Measurable fun y : (ℝ × Z) × (Fin T → Shock Z) =>
      dterm (polStep c) (fun x => x.1) T y.1 y.2 :=
    measurable_dterm (measurable_polStep hc.meas) measurable_fst
  intro T
  induction T with
  | zero =>
    intro w z _
    simp [aV, bV]
  | succ T ih =>
    intro w z hw
    set s := w - c w z
    have hs : 0 ≤ s := by simp only [s]; linarith [hc.le w z hw]
    have hsw : s ≤ w := by simp only [s]; linarith [hc.pos w z hw]
    have hmT : ∀ x, Measurable fun p : Fin T → Shock Z => dterm (polStep c) (fun x => x.1) T x p :=
      fun x => (hmeas T).comp (measurable_const.prodMk measurable_id)
    rw [lintegral_path_succ T z (by
      exact ENNReal.measurable_ofReal.comp ((hmeas (T + 1)).comp
        (measurable_const.prodMk measurable_id)))]
    simp only [dterm_cons]
    -- Integrable majorant.
    set φ : Shock Z → ℝ := fun q => w * (sβ q * sR q * M.aV T (sz q)) +
      sβ q * sY q * M.aV T (sz q) + sβ q * M.bV T (sz q)
    have hφint : Integrable φ (M.Q z) :=
      (((integrable_mul_apply (hA.int_βR z) (M.aV T)).const_mul w).add
        (integrable_mul_apply (hA2.int_βY z) (M.aV T))).add
        (integrable_mul_apply (hA2.int_β z) (M.bV T))
    have hφ : ∫ q, φ q ∂(M.Q z) = w * M.aV (T + 1) z + M.bV (T + 1) z := by
      have i1 := (integrable_mul_apply (hA.int_βR z) (M.aV T)).const_mul w
      have i2 := integrable_mul_apply (hA2.int_βY z) (M.aV T)
      have i3 := integrable_mul_apply (hA2.int_β z) (M.bV T)
      have e1 : ∫ q, φ q ∂(M.Q z) = ∫ q, w * (sβ q * sR q * M.aV T (sz q)) ∂(M.Q z) +
          ∫ q, sβ q * sY q * M.aV T (sz q) ∂(M.Q z) + ∫ q, sβ q * M.bV T (sz q) ∂(M.Q z) := by
        simp only [φ]
        rw [integral_add (f := fun q => w * (sβ q * sR q * M.aV T (sz q)) +
          sβ q * sY q * M.aV T (sz q)) (i1.add i2) i3, integral_add i1 i2]
      rw [e1, integral_const_mul, integral_mul_apply_eq_mulVec z (hA.int_βR z),
        integral_mul_apply_eq_mulVec z (hA2.int_βY z), integral_mul_apply_eq_mulVec z (hA2.int_β z),
        aV_succ, bV_succ]
      simp only [Pi.add_apply]
      ring
    have hφ0 : 0 ≤ᵐ[M.Q z] φ := by
      filter_upwards [ae_good (M := M) z] with q hq
      have h1 := aV_nonneg (M := M) T (sz q)
      have h2 := bV_nonneg (M := M) T (sz q)
      have h3 := mul_nonneg hq.1 hq.2.1
      have h4 := mul_nonneg hq.1 hq.2.2.le
      exact add_nonneg (add_nonneg (mul_nonneg hw.le (mul_nonneg h3 h1)) (mul_nonneg h4 h1))
        (mul_nonneg hq.1 h2)
    rw [← hφ, ofReal_integral_eq_lintegral_ofReal hφint hφ0]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_good (M := M) z] with q hq
    have hw1 : 0 < nextW q s := by
      have := mul_nonneg hq.2.1 hs; simp only [nextW]; linarith [hq.2.2]
    simp_rw [ENNReal.ofReal_mul hq.1]
    rw [lintegral_const_mul (f := fun p => ENNReal.ofReal
      (dterm (polStep c) (fun x => x.1) T (polStep c (w, z) q) p)) _
      (ENNReal.measurable_ofReal.comp (hmT _))]
    have hih := ih (nextW q s) (sz q) hw1
    calc ENNReal.ofReal (sβ q) * ∫⁻ p, ENNReal.ofReal
          (dterm (polStep c) (fun x => x.1) T (polStep c (w, z) q) p) ∂(M.path T (sz q))
        ≤ ENNReal.ofReal (sβ q) * ENNReal.ofReal (nextW q s * M.aV T (sz q) + M.bV T (sz q)) :=
          by gcongr; exact hih
      _ = ENNReal.ofReal (sβ q * (nextW q s * M.aV T (sz q) + M.bV T (sz q))) :=
          (ENNReal.ofReal_mul hq.1).symm
      _ ≤ ENNReal.ofReal (φ q) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 := aV_nonneg (M := M) T (sz q)
        have h2 : sR q * s ≤ sR q * w := mul_le_mul_of_nonneg_left hsw hq.2.1
        have h3 : sβ q * (sR q * s) * M.aV T (sz q) ≤ sβ q * (sR q * w) * M.aV T (sz q) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hq.1) h1
        simp only [φ, nextW]
        nlinarith

/-- `w a_t(z) + b_t(z) → 0`. -/
theorem tendsto_wealth_bound (hA : Asm2i M) (hA2 : Asm2ii M) (w : ℝ) (z : Z) :
    Tendsto (fun t => w * M.aV t z + M.bV t z) atTop (𝓝 0) := by
  obtain ⟨σ₀, hσ₀0, hσ₀1, hσ₀⟩ := exists_sigma hA2.spec
  obtain ⟨σ₁, hσ₁0, hσ₁1, hσ₁⟩ := exists_sigma hA.spec
  set σ := max σ₀ σ₁
  have hσ0 : 0 < σ := lt_max_of_lt_left hσ₀0
  have hσ1 : σ < 1 := max_lt hσ₀1 hσ₁1
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_rowSum_pow_le M.K0 hσ0
    (hσ₀.trans_le (ENNReal.ofReal_le_ofReal (le_max_left _ _)))
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_rowSum_pow_le M.K1 hσ0
    (hσ₁.trans_le (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
  set m := ∑ i, ∑ j, M.LβY i j
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => LβY_nonneg i j
  -- `a_t ≤ C₁ σᵗ`.
  have ha : ∀ t z, M.aV t z ≤ C₁ * σ ^ t := fun t z => by
    simpa [aV] using mulVec_pow_le (fun i j => K1_nonneg (M := M) i j) hC₁ (a := fun _ => 1)
      (fun _ => zero_le_one) (fun _ => le_rfl) t z
  -- `L_{βY} v ≤ m max v`.
  have hL : ∀ (v : Z → ℝ) (B : ℝ), (∀ i, 0 ≤ v i) → (∀ i, v i ≤ B) → ∀ z,
      (M.LβY *ᵥ v) z ≤ m * B := by
    intro v B hv hB z
    have hB0 : 0 ≤ B := (hv z).trans (hB z)
    calc (M.LβY *ᵥ v) z = ∑ j, M.LβY z j * v j := rfl
      _ ≤ ∑ j, M.LβY z j * B := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hB j) (LβY_nonneg z j)
      _ = (∑ j, M.LβY z j) * B := by rw [Finset.sum_mul]
      _ ≤ m * B := mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := fun i => ∑ j, M.LβY i j)
          (fun i _ => Finset.sum_nonneg fun j _ => LβY_nonneg i j) (Finset.mem_univ z)) hB0
  -- `b_t ≤ t C₀ C₁ m σ^{t-1}`.
  have hb : ∀ t z, M.bV t z ≤ t * (C₀ * (m * C₁) * σ ^ (t - 1)) := by
    intro t z
    simp only [bV, Finset.sum_apply]
    calc ∑ j ∈ Finset.range t, ((M.K0 ^ (t - 1 - j)) *ᵥ (M.LβY *ᵥ M.aV j)) z
        ≤ ∑ j ∈ Finset.range t, C₀ * (m * C₁) * σ ^ (t - 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj : j < t := Finset.mem_range.1 hj
          have h1 := mulVec_pow_le (fun i j => K0_nonneg (M := M) i j) hC₀
            (a := M.LβY *ᵥ M.aV j) (M := m * (C₁ * σ ^ j))
            (fun z => mulVec_nonneg (fun i j => LβY_nonneg i j) (fun z => aV_nonneg j z) z)
            (hL _ _ (fun z => aV_nonneg j z) (fun z => ha j z)) (t - 1 - j) z
          calc _ ≤ C₀ * σ ^ (t - 1 - j) * (m * (C₁ * σ ^ j)) := h1
            _ = C₀ * (m * C₁) * (σ ^ (t - 1 - j) * σ ^ j) := by ring
            _ = C₀ * (m * C₁) * σ ^ (t - 1) := by
              rw [← pow_add]; congr 2; omega
      _ = t * (C₀ * (m * C₁) * σ ^ (t - 1)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Limits.
  have hlim1 : Tendsto (fun t : ℕ => C₁ * σ ^ t) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hσ0.le hσ1).const_mul C₁
  have hlim2 : Tendsto (fun t : ℕ => (t : ℝ) * (C₀ * (m * C₁) * σ ^ (t - 1))) atTop (𝓝 0) := by
    have h := (tendsto_self_mul_const_pow_of_lt_one hσ0.le hσ1).const_mul (C₀ * (m * C₁) / σ)
    rw [mul_zero] at h
    refine h.congr' (eventually_atTop.2 ⟨1, fun t ht => ?_⟩)
    obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
  -- Squeeze, separately for `a` and `b`.
  have hA0 : Tendsto (fun t => M.aV t z) atTop (𝓝 0) :=
    squeeze_zero (fun t => aV_nonneg t z) (fun t => ha t z) hlim1
  have hB0 : Tendsto (fun t => M.bV t z) atTop (𝓝 0) :=
    squeeze_zero (fun t => bV_nonneg t z) (fun t => hb t z) hlim2
  simpa using (hA0.const_mul w).add hB0

/-! ### Transversality and optimality of `c*` -/

/-- **eq. (s=0) and eq. (u's_ub).** For the fixed point `c*`, there are `η > 0` and `C` with
`c*(w, z) = w` for `w ≤ η` and `0 ≤ u'(c*(w, z))(w - c*(w, z)) ≤ C w` for all `w > 0`. -/
theorem exists_eta (hA : Asm2i M) (hc : InC M c) (hfix : M.T c = c) :
    ∃ η > 0, ∃ C, (∀ w z, 0 < w → w ≤ η → c w z = w) ∧
      ∀ w z, 0 < w → 0 ≤ tvcFun M c (w, z) ∧ tvcFun M c (w, z) ≤ C * w := by
  obtain ⟨K, hK⟩ := hc.bdd
  set Abar := ∑ z, |∫ q, M.dom K q ∂(M.Q z)|
  obtain ⟨η, hηA, hη0⟩ : ∃ η, Abar < M.up η ∧ 0 < η := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), Abar + 1 ≤ M.up t :=
      M.up_zero.eventually (eventually_ge_atTop _)
    obtain ⟨η, h1, h2⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨η, by linarith, h2⟩
  have hgA : ∀ w z, 0 < w → M.g c z (w - c w z) ≤ Abar := by
    intro w z hw
    have := g_le hA hc hK (s := w - c w z) (by linarith [hc.le w z]) z
    exact this.trans ((le_abs_self _).trans (Finset.single_le_sum
      (f := fun z => |∫ q, M.dom K q ∂(M.Q z)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ z)))
  have hs0 : ∀ w z, 0 < w → w ≤ η → c w z = w := by
    intro w z hw hwη
    by_contra hne
    have hlt : c w z < w := lt_of_le_of_ne (hc.le w z) hne
    have he := T_euler_interior hA hc z hw (by rw [hfix]; exact hlt)
    rw [hfix] at he
    have h1 : M.up w < M.up (c w z) := up_lt_up (hc.pos w z hw) hlt
    have h2 : M.up η ≤ M.up w := up_le_up hw hwη
    linarith [hgA w z hw]
  refine ⟨η, hη0, M.up η + |K|, hs0, fun w z hw => ?_⟩
  have hcpos := hc.pos w z hw
  have hcle := hc.le w z
  have hup0 := M.up_pos _ hcpos
  simp only [tvcFun]
  refine ⟨mul_nonneg hup0.le (by linarith), ?_⟩
  rcases le_or_gt w η with hwη | hwη
  · rw [hs0 w z hw hwη, sub_self, mul_zero]
    have : 0 ≤ M.up η + |K| := by linarith [M.up_pos η hη0, abs_nonneg K]
    positivity
  · have h1 : M.up (c w z) ≤ M.up w + K := by linarith [(abs_le.1 (hK w z hw)).2]
    have h2 : M.up w ≤ M.up η := up_le_up hη0 hwη.le
    have h3 : M.up (c w z) ≤ M.up η + |K| := by linarith [le_abs_self K]
    have h4 : w - c w z ≤ w := by linarith
    have h5 : 0 ≤ w - c w z := by linarith
    calc M.up (c w z) * (w - c w z) ≤ (M.up η + |K|) * (w - c w z) :=
          mul_le_mul_of_nonneg_right h3 h5
      _ ≤ (M.up η + |K|) * w := mul_le_mul_of_nonneg_left h4 (by linarith)

/-- Candidate policies in `𝒞` are feasible. -/
lemma InC.feasible (hc : InC M c) : Feasible c :=
  ⟨measurable_from_prod_countable_left fun z => (hc.mono z).measurable,
    fun w z hw => hc.pos w z hw, fun w z _ => hc.le w z⟩

/-- The fixed point of `T` satisfies the Euler equation (foc). -/
lemma eulerEq_of_fixed (hA : Asm2i M) (hc : InC M c) (hfix : M.T c = c) : EulerEq M c := by
  intro w z hw
  refine ⟨integrand_integrable hA hc (by linarith [hc.le w z]) z, ?_⟩
  have := T_euler hA hc z hw
  rwa [hfix] at this

/-- **Theorem `thm:existence` (iii), transversality.** The fixed point `c*` satisfies the
transversality condition (tvc). -/
theorem transversality_of_fixed (hA : Asm2i M) (hA2 : Asm2ii M) (hc : InC M c)
    (hfix : M.T c = c) : Transversality M c := by
  obtain ⟨η, hη0, C, -, hC⟩ := exists_eta hA hc hfix
  have hfeas := hc.feasible
  have hle : ∀ w z, 0 < w → c w z ≤ w := hfeas.le
  have htvcmeas : Measurable (tvcFun M c) :=
    (M.up_meas.comp hfeas.meas).mul (measurable_fst.sub hfeas.meas)
  intro w z hw
  have hC0 : 0 ≤ C := by
    have h := hC 1 z one_pos
    nlinarith [h.1, h.2]
  have hmeasT : ∀ T, Measurable fun p : Fin T → Shock Z => dterm (polStep c) (tvcFun M c) T (w, z) p :=
    fun T => (measurable_dterm (measurable_polStep hfeas.meas) htvcmeas T).comp
      (measurable_const.prodMk measurable_id)
  have hnn : ∀ T, 0 ≤ᵐ[M.path T z] dterm (polStep c) (tvcFun M c) T (w, z) := fun T => by
    filter_upwards [ae_path_good T z] with p hp
    exact dterm_nonneg_of_good hle (fun y hy => (hC y.1 y.2 hy).1) T (w, z) p hw hp
  have hbound : ∀ T, ∫⁻ p, ENNReal.ofReal (dterm (polStep c) (tvcFun M c) T (w, z) p)
      ∂(M.path T z) ≤ ENNReal.ofReal (C * (w * M.aV T z + M.bV T z)) := by
    intro T
    calc ∫⁻ p, ENNReal.ofReal (dterm (polStep c) (tvcFun M c) T (w, z) p) ∂(M.path T z)
        ≤ ∫⁻ p, ENNReal.ofReal C * ENNReal.ofReal (dterm (polStep c) (fun x => x.1) T (w, z) p)
            ∂(M.path T z) := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_path_good T z] with p hp
          rw [← ENNReal.ofReal_mul hC0, ← dterm_const_mul]
          exact ENNReal.ofReal_le_ofReal (dterm_le_of_good hle
            (fun y hy => (hC y.1 y.2 hy).2) T (w, z) p hw hp)
      _ = ENNReal.ofReal C * ∫⁻ p, ENNReal.ofReal (dterm (polStep c) (fun x => x.1) T (w, z) p)
            ∂(M.path T z) := by
          rw [lintegral_const_mul (f := fun p => ENNReal.ofReal
            (dterm (polStep c) (fun x => x.1) T (w, z) p)) _ (ENNReal.measurable_ofReal.comp
            ((measurable_dterm (measurable_polStep hfeas.meas) measurable_fst T).comp
              (measurable_const.prodMk measurable_id)))]
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (w * M.aV T z + M.bV T z) :=
          by gcongr; exact lintegral_wealth_le hA hA2 hfeas T w z hw
      _ = ENNReal.ofReal (C * (w * M.aV T z + M.bV T z)) := (ENNReal.ofReal_mul hC0).symm
  have hint : ∀ T, Integrable (dterm (polStep c) (tvcFun M c) T (w, z)) (M.path T z) := fun T =>
    (lintegral_ofReal_ne_top_iff_integrable (hmeasT T).aestronglyMeasurable (hnn T)).1
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound T))
  refine ⟨hint, ?_⟩
  have hup : ∀ T, M.tvcTerm c T w z ≤ C * (w * M.aV T z + M.bV T z) := by
    intro T
    simp only [tvcTerm]
    rw [integral_eq_lintegral_of_nonneg_ae (hnn T) (hmeasT T).aestronglyMeasurable]
    have h0 : 0 ≤ C * (w * M.aV T z + M.bV T z) :=
      mul_nonneg hC0 (add_nonneg (mul_nonneg hw.le (aV_nonneg T z)) (bV_nonneg T z))
    exact ENNReal.toReal_le_of_le_ofReal h0 (hbound T)
  have hlo : ∀ T, 0 ≤ M.tvcTerm c T w z := fun T => integral_nonneg_of_ae (hnn T)
  have hlim : Tendsto (fun T => C * (w * M.aV T z + M.bV T z)) atTop (𝓝 0) := by
    simpa using (tendsto_wealth_bound hA hA2 w z).const_mul C
  exact squeeze_zero hlo hup hlim

/-- **Theorem `thm:existence` (iii).** Under Assumptions `asmp:U` and `asmp:Euler`, the fixed
point `c*` of `T` satisfies the Euler equation and the transversality condition, and it is
optimal: it overtakes every feasible policy `c` (among policies with finite payoffs
`V_{c,T}`). -/
theorem thm_existence_iii {u v : ℝ → ℝ} (hu : ∀ x, 0 < x → HasDerivAt u (M.up x) x)
    (hv : ∀ x, 0 < x → HasDerivAt v (M.vp x) x)
    (hA : Asm2i M) (hA2 : Asm2ii M) (hc : InC M c) (hfix : M.T c = c) :
    EulerEq M c ∧ Transversality M c ∧
    ∀ c₂, Feasible c₂ →
      (∀ T w z, 0 < w → Integrable (dsum (polStep c) (fun x => u (c x.1 x.2) + v x.1) T (w, z))
        (M.path T z)) →
      (∀ T w z, 0 < w → Integrable (dsum (polStep c₂) (fun x => u (c₂ x.1 x.2) + v x.1) T (w, z))
        (M.path T z)) →
      Overtakes M u v c c₂ := by
  have he := eulerEq_of_fixed hA hc hfix
  have ht := transversality_of_fixed hA hA2 hc hfix
  exact ⟨he, ht, fun c₂ hc₂ hfin₁ hfin₂ =>
    prop_optimal hu hv hc.feasible he ht hc₂ hfin₁ hfin₂⟩

end WealthPreference
