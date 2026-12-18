import WealthPreference.Power

/-!
# Propagation of asymptotic MPC bounds under time iteration (Lemma `lem:Tc_bd`)

Under power utility, let `F x = φ(K(1-γ) x + b)` (eq. (F)) with `b = K(1-γ) ψ 1` if `δ = γ`
and `b = 0` if `δ > γ`.

* `Tc_bd_zero` (`lem:Tc_bd` (i), `δ < γ`): if `ψ > 0` and `P_z(β̂R̂ > 0) > 0`, then
  `(Tc)(w,z)/w → 0` for every `c ∈ 𝒞`.
* `Tc_bd_ub` (`lem:Tc_bd` (i), `δ ≥ γ`): if `limsup c(w,ẑ)/w ≤ x(ẑ)^{-1/γ}` for all `ẑ`, then
  `limsup (Tc)(w,z)/w ≤ (Fx)(z)^{-1/γ}`.
* `Tc_bd_lb` (`lem:Tc_bd` (ii)): if `R̂ ∈ {0} ∪ [m, ∞)` a.s. and
  `liminf c(w,ẑ)/w ≥ x(ẑ)^{-1/γ}` for all `ẑ`, then `liminf (Tc)(w,z)/w ≥ (Fx)(z)^{-1/γ}`.
* `Tc_lim` (eq. (Tc_lim)): the two combined.

**Proof.** Instead of the paper's sequences `α_n, λ_n`, both bounds reduce to the Euler
equation at the single saving level `s w` with `s = 1 - a` fixed (`T_le_of_lt_g`,
`le_T_of_g_lt`), and to the behavior of `w^γ g_c(s w)` as `w → ∞`, handled by Fatou's lemma
and its reverse.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Matrix

set_option linter.unusedSectionVars false

namespace WealthPreference

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z] {M : Model Z} {γ δ ψ : ℝ} {c : ℝ → Z → ℝ}

open Model

namespace Model

/-- The vector `b` of eq. (F): `K(1-γ) ψ 1` if `δ = γ` and `0` if `δ > γ`. -/
noncomputable def bF (M : Model Z) (γ δ ψ : ℝ) : Z → ℝ :=
  if δ = γ then M.Kneg γ *ᵥ fun _ => ψ else 0

/-- The map `F` of eq. (F) for `δ ≥ γ`: `F x = φ(K(1-γ) x + b)`. -/
noncomputable def F (M : Model Z) (γ δ ψ : ℝ) : (Z → ℝ) → Z → ℝ :=
  Fmap γ (M.Kneg γ) (M.bF γ δ ψ)

end Model

/-! ### Elementary facts -/

lemma Kneg_nonneg (a : ℝ) (z z' : Z) : 0 ≤ M.Kneg a z z' := by
  refine L_nonneg (fun z => ?_) z z'
  filter_upwards [ae_good (M := M) z] with q hq
  exact mul_nonneg (mul_nonneg hq.1 hq.2.1) (Real.rpow_nonneg hq.2.1 _)

lemma bF_nonneg (hψ : 0 ≤ ψ) (z : Z) : 0 ≤ M.bF γ δ ψ z := by
  unfold bF
  split_ifs
  · exact mulVec_nonneg (Kneg_nonneg γ) (fun _ => hψ) z
  · exact le_rfl

lemma rpow_mul_rpow_neg {w : ℝ} (hw : 0 < w) (γ : ℝ) : w ^ γ * w ^ (-γ) = 1 := by
  rw [Real.rpow_neg hw.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hw _).ne']

/-- `w^γ (w x)^{-e} = w^{γ-e} x^{-e}`. -/
lemma rpow_scale {w x : ℝ} (hw : 0 < w) (hx : 0 ≤ x) (γ e : ℝ) :
    w ^ γ * (w * x) ^ (-e) = w ^ (γ - e) * x ^ (-e) := by
  rw [Real.mul_rpow hw.le hx, ← mul_assoc, ← Real.rpow_add hw, sub_eq_add_neg]

lemma nextW_scale (q : Z × ℝ × ℝ × ℝ) {w : ℝ} (hw : 0 < w) (s : ℝ) :
    nextW q (s * w) = w * (sR q * s + sY q / w) := by
  simp only [nextW]; field_simp

lemma nextW_pos {q : Z × ℝ × ℝ × ℝ} (hq : Good q) {S : ℝ} (hS : 0 ≤ S) : 0 < nextW q S := by
  have := mul_nonneg hq.2.1 hS; simp only [nextW]; linarith [hq.2.2]

/-- Under power utility, `integrand = β̂R̂ (c(ŵ, Ẑ)^{-γ} + ψ ŵ^{-δ})`. -/
lemma integrand_eq (hP : PowerUtil M γ δ ψ) (hc : InC M c) {q : Z × ℝ × ℝ × ℝ} (hq : Good q)
    {S : ℝ} (hS : 0 ≤ S) : M.integrand c S q =
      sβ q * sR q * (c (nextW q S) (sz q) ^ (-γ) + ψ * nextW q S ^ (-δ)) := by
  have hw := nextW_pos hq hS
  unfold integrand
  rw [hP.up_eq _ (hc.pos _ _ hw), hP.vp_eq _ hw]

lemma tendsto_shift {R s : ℝ} (hRs : 0 < R * s) (Y e : ℝ) :
    Tendsto (fun w : ℝ => (R * s + Y / w) ^ (-e)) atTop (𝓝 ((R * s) ^ (-e))) := by
  have h : Tendsto (fun w : ℝ => R * s + Y / w) atTop (𝓝 (R * s)) := by
    simpa using (tendsto_const_nhds (x := Y).div_atTop tendsto_id).const_add (R * s)
  exact h.rpow_const (Or.inl hRs.ne')

lemma tendsto_nextW {q : Z × ℝ × ℝ × ℝ} {s : ℝ} (hRs : 0 < sR q * s) :
    Tendsto (fun w => nextW q (s * w)) atTop atTop := by
  have : Tendsto (fun w : ℝ => sR q * s * w + sY q) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hRs)
  refine this.congr fun w => ?_
  simp only [nextW]; ring

/-- `ofReal (w^γ g_c(S)) = ∫⁻ ofReal (w^γ integrand)`. -/
lemma ofReal_g_eq (hA : Asm2i M) (hc : InC M c) {w : ℝ} (hw : 0 ≤ w) {S : ℝ} (hS : 0 ≤ S)
    (z : Z) : ENNReal.ofReal (w ^ γ * M.g c z S) =
      ∫⁻ q, ENNReal.ofReal (w ^ γ * M.integrand c S q) ∂(M.Q z) := by
  obtain ⟨K, hK⟩ := hc.bdd
  unfold g
  rw [← integral_const_mul]
  refine ofReal_integral_eq_lintegral_ofReal ((integrand_integrable hA hc hS z).const_mul _) ?_
  filter_upwards [integrand_bound hc hK hS z] with q hq
  exact mul_nonneg (Real.rpow_nonneg hw _) hq.1

lemma measurable_wg (hc : InC M c) (w s : ℝ) :
    Measurable fun q => ENNReal.ofReal (w ^ γ * M.integrand c (s * w) q) :=
  ENNReal.measurable_ofReal.comp (measurable_const.mul (integrand_measurable hc.mono _))

/-- `∫⁻ ofReal (s^{-γ} β̂R̂R̂^{-γ}(x(Ẑ) + ψₑ)) = ofReal (s^{-γ} (K(1-γ)(x + ψₑ1))(z))`. -/
lemma lintegral_G (hK : IntK M γ) {x : Z → ℝ} (hx : ∀ z, 0 ≤ x z) {e : ℝ} (he : 0 ≤ e) (s : ℝ)
    (hs : 0 ≤ s) (z : Z) :
    ∫⁻ q, ENNReal.ofReal (s ^ (-γ) * (sβ q * sR q * sR q ^ (-γ) * (x (sz q) + e))) ∂(M.Q z) =
      ENNReal.ofReal (s ^ (-γ) * (M.Kneg γ *ᵥ fun z' => x z' + e) z) := by
  rw [Model.Kneg, ← integral_mul_apply_eq_mulVec z (hK z), ← integral_const_mul]
  refine (ofReal_integral_eq_lintegral_ofReal
    ((integrable_mul_apply (hK z) (fun z' => x z' + e)).const_mul _) ?_).symm
  filter_upwards [ae_good (M := M) z] with q hq
  exact mul_nonneg (Real.rpow_nonneg hs _) (mul_nonneg (mul_nonneg (mul_nonneg hq.1 hq.2.1)
    (Real.rpow_nonneg hq.2.1 _)) (add_nonneg (hx _) he))

lemma Kneg_add_eq (x : Z → ℝ) (z : Z) :
    (M.Kneg γ *ᵥ fun z' => x z' + (if δ = γ then ψ else 0)) z =
      (M.Kneg γ *ᵥ x + M.bF γ δ ψ) z := by
  unfold bF
  split_ifs with h
  · have : (fun z' => x z' + ψ) = x + fun _ => ψ := rfl
    rw [this, Matrix.mulVec_add]
  · simp

/-- `G` rewritten: `β̂R̂(κ^{-γ} + ψₑ)(R̂s)^{-γ} = s^{-γ} β̂R̂R̂^{-γ}(x + ψₑ)` for `κ = x^{-1/γ}`. -/
lemma G_eq (hγ : 0 < γ) {β R s x e : ℝ} (hR : 0 ≤ R) (hs : 0 ≤ s) (hx : 0 ≤ x) :
    β * R * ((x ^ (-γ⁻¹)) ^ (-γ) + e) * (R * s) ^ (-γ) =
      s ^ (-γ) * (β * R * R ^ (-γ) * (x + e)) := by
  rw [← Real.rpow_mul hx, neg_mul_neg, inv_mul_cancel₀ hγ.ne', Real.rpow_one,
    Real.mul_rpow hR hs]
  ring

/-! ### The Euler equation at saving `(1 - a) w` -/

section Euler

variable (hA : Asm2i M) (hP : PowerUtil M γ δ ψ) (hc : InC M c)
include hA hP hc

/-- If `a^{-γ} < w^γ g_c((1-a)w)`, then `(Tc)(w,z) ≤ a w`. -/
lemma T_le_of_lt_g (z : Z) {w a : ℝ} (hw : 0 < w) (ha0 : 0 < a)
    (hg : a ^ (-γ) < w ^ γ * M.g c z ((1 - a) * w)) : M.T c w z ≤ a * w := by
  by_contra hlt
  simp only [not_le] at hlt
  have hξ := (T_spec hA hc z hw).1
  have haw : 0 < a * w := mul_pos ha0 hw
  have h1 : M.up (M.T c w z) < M.up (a * w) := up_lt_up haw hlt
  have h2 : M.g c z (w - M.T c w z) ≤ M.up (M.T c w z) := g_le_up_T hA hc z hw
  have h3 : M.g c z ((1 - a) * w) ≤ M.g c z (w - M.T c w z) :=
    g_anti hA hc (by linarith [hξ.2]) (by nlinarith) z
  have h4 : M.up (a * w) = a ^ (-γ) * w ^ (-γ) := by
    rw [hP.up_eq _ haw, Real.mul_rpow ha0.le hw.le]
  have h5 : a ^ (-γ) * w ^ (-γ) < M.g c z ((1 - a) * w) := by
    have hw' : 0 < w ^ (-γ) := Real.rpow_pos_of_pos hw _
    calc a ^ (-γ) * w ^ (-γ) < w ^ γ * M.g c z ((1 - a) * w) * w ^ (-γ) :=
          mul_lt_mul_of_pos_right hg hw'
      _ = M.g c z ((1 - a) * w) := by
          rw [mul_comm (w ^ γ), mul_assoc, rpow_mul_rpow_neg hw, mul_one]
  linarith

/-- If `w^γ g_c((1-a)w) < a^{-γ}` with `a < 1`, then `a w ≤ (Tc)(w,z)`. -/
lemma le_T_of_g_lt (z : Z) {w a : ℝ} (hw : 0 < w) (ha0 : 0 < a) (ha1 : a < 1)
    (hg : w ^ γ * M.g c z ((1 - a) * w) < a ^ (-γ)) : a * w ≤ M.T c w z := by
  by_contra hlt
  simp only [not_le] at hlt
  have hξ := (T_spec hA hc z hw).1
  have haw : 0 < a * w := mul_pos ha0 hw
  have hlt' : M.T c w z < w := by nlinarith
  have h1 : M.up (a * w) < M.up (M.T c w z) := up_lt_up hξ.1 hlt
  have h2 := T_euler_interior hA hc z hw hlt'
  have h3 : M.g c z (w - M.T c w z) ≤ M.g c z ((1 - a) * w) :=
    g_anti hA hc (by nlinarith) (by nlinarith) z
  have h4 : M.up (a * w) = a ^ (-γ) * w ^ (-γ) := by
    rw [hP.up_eq _ haw, Real.mul_rpow ha0.le hw.le]
  have h5 : M.g c z ((1 - a) * w) < a ^ (-γ) * w ^ (-γ) := by
    have hw' : 0 < w ^ (-γ) := Real.rpow_pos_of_pos hw _
    calc M.g c z ((1 - a) * w) = w ^ γ * M.g c z ((1 - a) * w) * w ^ (-γ) := by
          rw [mul_comm (w ^ γ), mul_assoc, rpow_mul_rpow_neg hw, mul_one]
      _ < a ^ (-γ) * w ^ (-γ) := mul_lt_mul_of_pos_right hg hw'
  linarith

end Euler

/-! ### Pointwise asymptotics of `w^γ · integrand` -/

section Pointwise

variable (hP : PowerUtil M γ δ ψ) (hc : InC M c)
include hP hc

/-- Pointwise `liminf` for `δ ≥ γ`: `liminf w^γ integrand(s w) ≥ β̂R̂(κ^{-γ} + ψₑ)(R̂s)^{-γ}`. -/
lemma pw_lower (hγδ : γ ≤ δ) {q : Z × ℝ × ℝ × ℝ} (hq : Good q) (hβR : 0 < sβ q * sR q)
    {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) (hcx : MPCle c (sz q) κ) :
    ∀ θ < sβ q * sR q * (κ ^ (-γ) + (if δ = γ then ψ else 0)) * (sR q * s) ^ (-γ),
      ∀ᶠ w in atTop, θ < w ^ γ * M.integrand c (s * w) q := by
  have hR : 0 < sR q := pos_of_mul_pos_right hβR hq.1
  have hRs : 0 < sR q * s := mul_pos hR hs
  set e := if δ = γ then ψ else 0
  have he : 0 ≤ e := by simp only [e]; split_ifs <;> simp [hP.ψ_nonneg]
  set βR := sβ q * sR q
  refine lt_eventually_of_family (fun ε => βR * ((κ + ε) ^ (-γ) + e) * (sR q * s) ^ (-γ))
    (fun ε w => βR * ((κ + ε) ^ (-γ) + e) * (sR q * s + sY q / w) ^ (-γ)) ?_ ?_ ?_
  · have hc0 : ContinuousAt (fun ε : ℝ => (κ + ε) ^ (-γ)) 0 :=
      (continuousAt_const.add continuousAt_id).rpow_const (Or.inl (by simpa using hκ.ne'))
    have hC : ContinuousAt (fun ε : ℝ => βR * ((κ + ε) ^ (-γ) + e) * (sR q * s) ^ (-γ)) 0 :=
      (continuousAt_const.mul (hc0.add continuousAt_const)).mul continuousAt_const
    have h := hC.tendsto
    simp only [add_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  · exact Eventually.of_forall fun ε => (tendsto_shift hRs (sY q) γ).const_mul _
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    filter_upwards [(tendsto_nextW hRs).eventually (hcx ε hε), eventually_gt_atTop 0] with w hw hw0
    have hŵ := nextW_pos hq (mul_nonneg hs.le hw0.le)
    have hX : 0 ≤ sR q * s + sY q / w := by have := hq.2.2; positivity
    rw [integrand_eq hP hc hq (mul_nonneg hs.le hw0.le)]
    have h1 : (κ + ε) ^ (-γ) * (sR q * s + sY q / w) ^ (-γ) ≤
        w ^ γ * c (nextW q (s * w)) (sz q) ^ (-γ) := by
      have := Real.rpow_le_rpow_of_nonpos (hc.pos _ _ hŵ) hw (by linarith [hP.γ_pos] : -γ ≤ 0)
      calc (κ + ε) ^ (-γ) * (sR q * s + sY q / w) ^ (-γ)
          = w ^ γ * ((κ + ε) * nextW q (s * w)) ^ (-γ) := by
            rw [nextW_scale q hw0, mul_left_comm, rpow_scale hw0 (by positivity), sub_self,
              Real.rpow_zero, one_mul, Real.mul_rpow (by linarith) hX]
        _ ≤ w ^ γ * c (nextW q (s * w)) (sz q) ^ (-γ) :=
            mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hw0.le _)
    have h2 : e * (sR q * s + sY q / w) ^ (-γ) ≤ w ^ γ * (ψ * nextW q (s * w) ^ (-δ)) := by
      rw [nextW_scale q hw0, mul_left_comm, rpow_scale hw0 hX]
      simp only [e]
      split_ifs with hδ
      · subst hδ; rw [sub_self, Real.rpow_zero, one_mul]
      · rw [zero_mul]
        exact mul_nonneg hP.ψ_nonneg (mul_nonneg (Real.rpow_nonneg hw0.le _)
          (Real.rpow_nonneg hX _))
    have hβR0 : 0 ≤ βR := hβR.le
    calc βR * ((κ + ε) ^ (-γ) + e) * (sR q * s + sY q / w) ^ (-γ)
        = βR * ((κ + ε) ^ (-γ) * (sR q * s + sY q / w) ^ (-γ) +
            e * (sR q * s + sY q / w) ^ (-γ)) := by ring
      _ ≤ βR * (w ^ γ * c (nextW q (s * w)) (sz q) ^ (-γ) +
            w ^ γ * (ψ * nextW q (s * w) ^ (-δ))) := by gcongr
      _ = w ^ γ * (sβ q * sR q * (c (nextW q (s * w)) (sz q) ^ (-γ) +
            ψ * nextW q (s * w) ^ (-δ))) := by simp only [βR]; ring

/-- Pointwise divergence for `δ < γ`: `w^γ integrand(s w) → ∞` when `β̂R̂ > 0`. -/
lemma pw_lower_inf (hδγ : δ < γ) (hψ : 0 < ψ) {q : Z × ℝ × ℝ × ℝ} (hq : Good q)
    (hβR : 0 < sβ q * sR q) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun w => w ^ γ * M.integrand c (s * w) q) atTop atTop := by
  have hR : 0 < sR q := pos_of_mul_pos_right hβR hq.1
  have hRs : 0 < sR q * s := mul_pos hR hs
  have h1 : Tendsto (fun w : ℝ => sβ q * sR q * ψ * (w ^ (γ - δ) * (sR q * s + sY q / w) ^ (-δ)))
      atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos hβR hψ) ((tendsto_rpow_atTop (by linarith)).atTop_mul_pos
      (Real.rpow_pos_of_pos hRs _) (tendsto_shift hRs (sY q) δ))
  refine tendsto_atTop_mono' atTop ?_ h1
  filter_upwards [eventually_gt_atTop 0] with w hw0
  have hŵ := nextW_pos hq (mul_nonneg hs.le hw0.le)
  have hX : 0 ≤ sR q * s + sY q / w := by have := hq.2.2; positivity
  rw [integrand_eq hP hc hq (mul_nonneg hs.le hw0.le)]
  have h2 : w ^ γ * nextW q (s * w) ^ (-δ) = w ^ (γ - δ) * (sR q * s + sY q / w) ^ (-δ) := by
    rw [nextW_scale q hw0, rpow_scale hw0 hX]
  have h3 : 0 ≤ w ^ γ * c (nextW q (s * w)) (sz q) ^ (-γ) :=
    mul_nonneg (Real.rpow_nonneg hw0.le _) (Real.rpow_nonneg (hc.pos _ _ hŵ).le _)
  calc sβ q * sR q * ψ * (w ^ (γ - δ) * (sR q * s + sY q / w) ^ (-δ))
      = sβ q * sR q * ψ * (w ^ γ * nextW q (s * w) ^ (-δ)) := by rw [h2]
    _ ≤ sβ q * sR q * (w ^ γ * c (nextW q (s * w)) (sz q) ^ (-γ)) +
        sβ q * sR q * ψ * (w ^ γ * nextW q (s * w) ^ (-δ)) := by
        have := mul_nonneg hβR.le h3; linarith
    _ = w ^ γ * (sβ q * sR q * (c (nextW q (s * w)) (sz q) ^ (-γ) + ψ * nextW q (s * w) ^ (-δ))) := by
        ring

/-- `ψ w^{γ-δ} X(w)^{-δ} → ψₑ (R̂s)^{-γ}` for `δ ≥ γ`. -/
lemma tendsto_wealth_term (hγδ : γ ≤ δ) {R s Y : ℝ} (hRs : 0 < R * s) :
    Tendsto (fun w : ℝ => ψ * (w ^ (γ - δ) * (R * s + Y / w) ^ (-δ))) atTop
      (𝓝 ((if δ = γ then ψ else 0) * (R * s) ^ (-γ))) := by
  split_ifs with hδ
  · subst hδ
    have := (tendsto_shift hRs Y δ).const_mul ψ
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with w hw
    rw [sub_self, Real.rpow_zero, one_mul]
  · have hlt : γ < δ := lt_of_le_of_ne hγδ (Ne.symm hδ)
    have h0 : Tendsto (fun w : ℝ => w ^ (γ - δ)) atTop (𝓝 0) := by
      have := tendsto_rpow_neg_atTop (show 0 < δ - γ by linarith)
      simpa [neg_sub] using this
    have := (h0.mul (tendsto_shift hRs Y δ)).const_mul ψ
    simpa using this

/-- Pointwise `limsup` for `δ ≥ γ`: `limsup w^γ integrand(s w) ≤ β̂R̂(κ^{-γ} + ψₑ)(R̂s)^{-γ}`. -/
lemma pw_upper (hγδ : γ ≤ δ) {q : Z × ℝ × ℝ × ℝ} (hq : Good q) (hβR : 0 < sβ q * sR q)
    {κ s : ℝ} (hκ : 0 < κ) (hs : 0 < s) (hcx : MPCge c (sz q) κ) :
    ∀ θ > sβ q * sR q * (κ ^ (-γ) + (if δ = γ then ψ else 0)) * (sR q * s) ^ (-γ),
      ∀ᶠ w in atTop, w ^ γ * M.integrand c (s * w) q < θ := by
  have hR : 0 < sR q := pos_of_mul_pos_right hβR hq.1
  have hRs : 0 < sR q * s := mul_pos hR hs
  set e := if δ = γ then ψ else 0
  set βR := sβ q * sR q
  refine eventually_lt_of_family (fun ε => βR * ((κ - ε) ^ (-γ) + e) * (sR q * s) ^ (-γ))
    (fun ε w => βR * ((κ - ε) ^ (-γ) * (sR q * s + sY q / w) ^ (-γ) +
      ψ * (w ^ (γ - δ) * (sR q * s + sY q / w) ^ (-δ)))) ?_ ?_ ?_
  · have hc0 : ContinuousAt (fun ε : ℝ => (κ - ε) ^ (-γ)) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by simpa using hκ.ne'))
    have hC : ContinuousAt (fun ε : ℝ => βR * ((κ - ε) ^ (-γ) + e) * (sR q * s) ^ (-γ)) 0 :=
      (continuousAt_const.mul (hc0.add continuousAt_const)).mul continuousAt_const
    have h := hC.tendsto
    simp only [sub_zero] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  · refine Eventually.of_forall fun ε => ?_
    have := (((tendsto_shift hRs (sY q) γ).const_mul ((κ - ε) ^ (-γ))).add
      (tendsto_wealth_term hP hc hγδ hRs (Y := sY q))).const_mul βR
    refine this.congr' (Eventually.of_forall fun w => rfl) |>.trans (le_of_eq ?_)
    congr 1; ring
  · filter_upwards [Ioo_mem_nhdsGT hκ] with ε hε
    have hκε : 0 < κ - ε := by linarith [hε.2]
    filter_upwards [(tendsto_nextW hRs).eventually (hcx ε hε.1), eventually_gt_atTop 0] with w hw hw0
    have hŵ := nextW_pos hq (mul_nonneg hs.le hw0.le)
    have hX : 0 ≤ sR q * s + sY q / w := by have := hq.2.2; positivity
    rw [integrand_eq hP hc hq (mul_nonneg hs.le hw0.le)]
    have h1 : w ^ γ * c (nextW q (s * w)) (sz q) ^ (-γ) ≤
        (κ - ε) ^ (-γ) * (sR q * s + sY q / w) ^ (-γ) := by
      have := Real.rpow_le_rpow_of_nonpos (mul_pos hκε hŵ) hw (by linarith [hP.γ_pos] : -γ ≤ 0)
      calc w ^ γ * c (nextW q (s * w)) (sz q) ^ (-γ)
          ≤ w ^ γ * ((κ - ε) * nextW q (s * w)) ^ (-γ) :=
            mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hw0.le _)
        _ = (κ - ε) ^ (-γ) * (sR q * s + sY q / w) ^ (-γ) := by
            rw [nextW_scale q hw0, mul_left_comm, rpow_scale hw0 (by positivity), sub_self,
              Real.rpow_zero, one_mul, Real.mul_rpow hκε.le hX]
    have h2 : w ^ γ * (ψ * nextW q (s * w) ^ (-δ)) =
        ψ * (w ^ (γ - δ) * (sR q * s + sY q / w) ^ (-δ)) := by
      rw [nextW_scale q hw0, mul_left_comm, rpow_scale hw0 hX]
    calc w ^ γ * (sβ q * sR q * (c (nextW q (s * w)) (sz q) ^ (-γ) + ψ * nextW q (s * w) ^ (-δ)))
        = βR * (w ^ γ * c (nextW q (s * w)) (sz q) ^ (-γ) +
            w ^ γ * (ψ * nextW q (s * w) ^ (-δ))) := by simp only [βR]; ring
      _ ≤ βR * ((κ - ε) ^ (-γ) * (sR q * s + sY q / w) ^ (-γ) +
            ψ * (w ^ (γ - δ) * (sR q * s + sY q / w) ^ (-δ))) := by
          rw [h2]; gcongr

/-- Uniform domination for `δ ≥ γ` when `R̂ ∈ {0} ∪ [m, ∞)` and `c(w,ẑ) ≳ κ(ẑ) w`. -/
lemma dom_bound (hγδ : γ ≤ δ) {m s : ℝ} (hm : 0 < m) (hs : 0 < s) {κ : Z → ℝ}
    (hκ : ∀ z, 0 < κ z) (hcx : ∀ z, MPCge c z (κ z))
    (hR : ∀ z, ∀ᵐ q ∂(M.Q z), sR q = 0 ∨ m ≤ sR q) (z : Z) :
    ∀ᶠ w in atTop, ∀ᵐ q ∂(M.Q z), w ^ γ * M.integrand c (s * w) q ≤
      sβ q * sR q * ((κ (sz q) / 2 * (m * s)) ^ (-γ) + ψ * (m * s) ^ (-δ)) := by
  have hall : ∀ᶠ v in atTop, ∀ z', κ z' / 2 * v ≤ c v z' := by
    rw [eventually_all]
    intro z'
    have := hcx z' (κ z' / 2) (by linarith [hκ z'])
    refine this.mono fun v hv => ?_
    have : κ z' - κ z' / 2 = κ z' / 2 := by ring
    rwa [this] at hv
  obtain ⟨V0, hV0⟩ := eventually_atTop.1 hall
  have hms : 0 < m * s := mul_pos hm hs
  filter_upwards [eventually_ge_atTop (max (max V0 0 / (m * s)) 1)] with w hw
  have hw1 : 1 ≤ w := le_trans (le_max_right _ _) hw
  have hw0 : 0 < w := by linarith
  have hwV : V0 ≤ m * s * w := by
    have h1 : max V0 0 / (m * s) ≤ w := le_trans (le_max_left _ _) hw
    rw [div_le_iff₀ hms] at h1
    linarith [le_max_left V0 0]
  filter_upwards [ae_good (M := M) z, hR z] with q hq hRq
  rcases hRq with hR0 | hRm
  · simp [integrand, hR0]
  have hS : 0 ≤ s * w := by positivity
  have hŵ := nextW_pos hq hS
  have hmsw : m * s * w ≤ nextW q (s * w) := by
    simp only [nextW]
    have : m * (s * w) ≤ sR q * (s * w) := mul_le_mul_of_nonneg_right hRm hS
    linarith [hq.2.2]
  rw [integrand_eq hP hc hq hS]
  have hκ2 : 0 < κ (sz q) / 2 := by linarith [hκ (sz q)]
  have hcl : κ (sz q) / 2 * (m * s * w) ≤ c (nextW q (s * w)) (sz q) :=
    le_trans (mul_le_mul_of_nonneg_left hmsw hκ2.le) (hV0 _ (hwV.trans hmsw) (sz q))
  have h1 : w ^ γ * c (nextW q (s * w)) (sz q) ^ (-γ) ≤ (κ (sz q) / 2 * (m * s)) ^ (-γ) := by
    have := Real.rpow_le_rpow_of_nonpos (by positivity) hcl (by linarith [hP.γ_pos] : -γ ≤ 0)
    calc w ^ γ * c (nextW q (s * w)) (sz q) ^ (-γ)
        ≤ w ^ γ * (κ (sz q) / 2 * (m * s * w)) ^ (-γ) :=
          mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hw0.le _)
      _ = (κ (sz q) / 2 * (m * s)) ^ (-γ) := by
          rw [show κ (sz q) / 2 * (m * s * w) = w * (κ (sz q) / 2 * (m * s)) by ring,
            rpow_scale hw0 (by positivity), sub_self, Real.rpow_zero, one_mul]
  have h2 : w ^ γ * nextW q (s * w) ^ (-δ) ≤ (m * s) ^ (-δ) := by
    have := Real.rpow_le_rpow_of_nonpos (by positivity) hmsw (by linarith [hP.δ_pos] : -δ ≤ 0)
    calc w ^ γ * nextW q (s * w) ^ (-δ) ≤ w ^ γ * (m * s * w) ^ (-δ) :=
          mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hw0.le _)
      _ = w ^ (γ - δ) * (m * s) ^ (-δ) := by
          rw [show m * s * w = w * (m * s) by ring, rpow_scale hw0 hms.le]
      _ ≤ 1 * (m * s) ^ (-δ) := mul_le_mul_of_nonneg_right
          (Real.rpow_le_one_of_one_le_of_nonpos hw1 (by linarith)) (Real.rpow_nonneg hms.le _)
      _ = (m * s) ^ (-δ) := one_mul _
  have hβR := mul_nonneg hq.1 hq.2.1
  calc w ^ γ * (sβ q * sR q * (c (nextW q (s * w)) (sz q) ^ (-γ) + ψ * nextW q (s * w) ^ (-δ)))
      = sβ q * sR q * (w ^ γ * c (nextW q (s * w)) (sz q) ^ (-γ) +
          ψ * (w ^ γ * nextW q (s * w) ^ (-δ))) := by ring
    _ ≤ sβ q * sR q * ((κ (sz q) / 2 * (m * s)) ^ (-γ) + ψ * (m * s) ^ (-δ)) := by
        have := mul_le_mul_of_nonneg_left h2 hP.ψ_nonneg
        gcongr

end Pointwise

/-! ### Lemma `lem:Tc_bd` -/

section TcBd

variable (hA : Asm2i M) (hP : PowerUtil M γ δ ψ) (hc : InC M c)
include hA hP hc

/-- **Lemma `lem:Tc_bd` (i), case `δ < γ`.** If `ψ > 0` and `P_z(β̂R̂ > 0) > 0`, then
`limsup (Tc)(w,z)/w ≤ 0`, i.e. `(Tc)(w,z)/w → 0`, for every `c ∈ 𝒞`. -/
theorem Tc_bd_zero (hδγ : δ < γ) (hψ : 0 < ψ) (z : Z)
    (hpos : M.Q z {q | 0 < sβ q * sR q} ≠ 0) : MPCle (M.T c) z 0 := by
  intro ε hε
  rw [zero_add]
  by_cases hε1 : 1 ≤ ε
  · filter_upwards [eventually_gt_atTop 0] with w hw
    have := (T_spec hA hc z hw).1.2; nlinarith
  simp only [not_le] at hε1
  set s := 1 - ε
  have hs : 0 < s := by simp only [s]; linarith
  have hmeas : MeasurableSet {q : Z × ℝ × ℝ × ℝ | 0 < sβ q * sR q} :=
    measurableSet_lt measurable_const
      ((measurable_fst.comp measurable_snd).mul (measurable_fst.comp (measurable_snd.comp
        measurable_snd)))
  have hlint : ∀ᶠ w in atTop, ENNReal.ofReal (ε ^ (-γ)) <
      ∫⁻ q, ENNReal.ofReal (w ^ γ * M.integrand c (s * w) q) ∂(M.Q z) := by
    refine eventually_lt_lintegral (fun w => measurable_wg hc w s)
      (G := {q | 0 < sβ q * sR q}.indicator fun _ => ∞) ?_ ?_
    · filter_upwards [ae_good (M := M) z] with q hq
      intro θ hθ
      by_cases hβR : 0 < sβ q * sR q
      · have := (ENNReal.tendsto_ofReal_atTop.comp (pw_lower_inf hP hc hδγ hψ hq hβR hs))
        exact this.eventually (lt_mem_nhds (by
          rw [Set.indicator_of_mem (show q ∈ {q | 0 < sβ q * sR q} from hβR)] at hθ; exact hθ))
      · rw [Set.indicator_of_notMem (show q ∉ {q | 0 < sβ q * sR q} from hβR)] at hθ
        exact absurd hθ (not_lt_zero)
    · rw [lintegral_indicator_const hmeas, ENNReal.top_mul hpos]
      exact ENNReal.ofReal_lt_top
  filter_upwards [hlint, eventually_gt_atTop 0] with w hw hw0
  refine T_le_of_lt_g hA hP hc z hw0 hε ?_
  rw [← ofReal_g_eq hA hc hw0.le (by positivity) z] at hw
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 hw).1

/-- **Lemma `lem:Tc_bd` (i), case `δ ≥ γ`.** If `limsup c(w,ẑ)/w ≤ x(ẑ)^{-1/γ}` for all `ẑ`,
then `limsup (Tc)(w,z)/w ≤ (Fx)(z)^{-1/γ}`. -/
theorem Tc_bd_ub (hγδ : γ ≤ δ) (hK : IntK M γ) {x : Z → ℝ} (hx : ∀ z, 0 < x z)
    (hcx : ∀ z, MPCle c z (x z ^ (-γ⁻¹))) (z : Z) :
    MPCle (M.T c) z (M.F γ δ ψ x z ^ (-γ⁻¹)) := by
  intro ε hε
  have hγ := hP.γ_pos
  set e := if δ = γ then ψ else 0
  have he : 0 ≤ e := by simp only [e]; split_ifs <;> simp [hP.ψ_nonneg]
  set t := (M.Kneg γ *ᵥ x + M.bF γ δ ψ) z
  have hKe : (M.Kneg γ *ᵥ fun z' => x z' + e) z = t := Kneg_add_eq x z
  have ht0 : 0 ≤ t := by
    rw [← hKe]; exact mulVec_nonneg (Kneg_nonneg γ) (fun z' => add_nonneg (hx z').le he) z
  have hF : M.F γ δ ψ x z ^ (-γ⁻¹) = (1 + t ^ γ⁻¹)⁻¹ := phi_rpow_neg_inv hγ ht0
  rw [hF]
  set a := (1 + t ^ γ⁻¹)⁻¹ + ε
  by_cases ha1 : 1 ≤ a
  · filter_upwards [eventually_gt_atTop 0] with w hw
    have := (T_spec hA hc z hw).1.2; nlinarith
  simp only [not_le] at ha1
  have ha0 : 0 < a := by
    have := inv_pos.2 (one_add_rpow_pos hγ ht0); simp only [a]; linarith
  set s := 1 - a
  have hs : 0 < s := by simp only [s]; linarith
  have hkey : a ^ (-γ) < t * s ^ (-γ) :=
    rpow_neg_lt_of_gt hγ ht0 (by simp only [a]; linarith) ha1
  have hlint : ∀ᶠ w in atTop, ENNReal.ofReal (a ^ (-γ)) <
      ∫⁻ q, ENNReal.ofReal (w ^ γ * M.integrand c (s * w) q) ∂(M.Q z) := by
    refine eventually_lt_lintegral (fun w => measurable_wg hc w s)
      (G := fun q => ENNReal.ofReal (s ^ (-γ) * (sβ q * sR q * sR q ^ (-γ) * (x (sz q) + e))))
      ?_ ?_
    · filter_upwards [ae_good (M := M) z] with q hq
      intro θ hθ
      by_cases hβR : 0 < sβ q * sR q
      · rw [← G_eq hγ hq.2.1 hs.le (hx _).le] at hθ
        exact ofReal_lt_eventually (pw_lower hP hc hγδ hq hβR
          (Real.rpow_pos_of_pos (hx _) _) hs (hcx _)) θ hθ
      · have h0 : sβ q * sR q = 0 := le_antisymm (not_lt.1 hβR) (mul_nonneg hq.1 hq.2.1)
        simp [h0] at hθ
    · rw [lintegral_G hK (fun z' => (hx z').le) he s hs.le z, hKe,
        ENNReal.ofReal_lt_ofReal_iff (by rw [mul_comm]; linarith [Real.rpow_pos_of_pos ha0 (-γ)])]
      linarith
  filter_upwards [hlint, eventually_gt_atTop 0] with w hw hw0
  refine T_le_of_lt_g hA hP hc z hw0 ha0 ?_
  rw [← ofReal_g_eq hA hc hw0.le (by positivity) z] at hw
  exact (ENNReal.ofReal_lt_ofReal_iff'.1 hw).1

/-- **Lemma `lem:Tc_bd` (ii).** If `δ ≥ γ`, `R̂ ∈ {0} ∪ [m, ∞)` a.s. and
`liminf c(w,ẑ)/w ≥ x(ẑ)^{-1/γ}` for all `ẑ`, then `liminf (Tc)(w,z)/w ≥ (Fx)(z)^{-1/γ}`. -/
theorem Tc_bd_lb (hγδ : γ ≤ δ) (hK : IntK M γ) {m : ℝ} (hm : 0 < m)
    (hR : ∀ z, ∀ᵐ q ∂(M.Q z), sR q = 0 ∨ m ≤ sR q) {x : Z → ℝ} (hx : ∀ z, 0 < x z)
    (hcx : ∀ z, MPCge c z (x z ^ (-γ⁻¹))) (z : Z) :
    MPCge (M.T c) z (M.F γ δ ψ x z ^ (-γ⁻¹)) := by
  intro ε hε
  have hγ := hP.γ_pos
  set e := if δ = γ then ψ else 0
  have he : 0 ≤ e := by simp only [e]; split_ifs <;> simp [hP.ψ_nonneg]
  set t := (M.Kneg γ *ᵥ x + M.bF γ δ ψ) z
  have hKe : (M.Kneg γ *ᵥ fun z' => x z' + e) z = t := Kneg_add_eq x z
  have ht0 : 0 ≤ t := by
    rw [← hKe]; exact mulVec_nonneg (Kneg_nonneg γ) (fun z' => add_nonneg (hx z').le he) z
  have hF : M.F γ δ ψ x z ^ (-γ⁻¹) = (1 + t ^ γ⁻¹)⁻¹ := phi_rpow_neg_inv hγ ht0
  rw [hF]
  set a := (1 + t ^ γ⁻¹)⁻¹ - ε
  by_cases ha0 : a ≤ 0
  · filter_upwards [eventually_gt_atTop 0] with w hw
    have := (T_spec hA hc z hw).1.1; nlinarith
  simp only [not_le] at ha0
  have hpos := one_add_rpow_pos hγ ht0
  have ha1 : a < 1 := by
    have : (1 + t ^ γ⁻¹)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.rpow_nonneg ht0 γ⁻¹])
    simp only [a]; linarith
  set s := 1 - a
  have hs : 0 < s := by simp only [s]; linarith
  have hkey : t * s ^ (-γ) < a ^ (-γ) := lt_rpow_neg_of_lt hγ ht0 ha0 (by simp only [a]; linarith)
  set κ : Z → ℝ := fun z' => x z' ^ (-γ⁻¹)
  have hκ : ∀ z', 0 < κ z' := fun z' => Real.rpow_pos_of_pos (hx z') _
  have hlint : ∀ᶠ w in atTop,
      ∫⁻ q, ENNReal.ofReal (w ^ γ * M.integrand c (s * w) q) ∂(M.Q z) <
        ENNReal.ofReal (a ^ (-γ)) := by
    refine eventually_lintegral_lt (fun w => measurable_wg hc w s)
      (D := fun q => ENNReal.ofReal (sβ q * sR q * ((κ (sz q) / 2 * (m * s)) ^ (-γ) +
        ψ * (m * s) ^ (-δ))))
      ?_ ?_
      (G := fun q => ENNReal.ofReal (s ^ (-γ) * (sβ q * sR q * sR q ^ (-γ) * (x (sz q) + e))))
      ?_ ?_
    · exact (integrable_mul_apply (hA.int_βR z)
        (fun z' => (κ z' / 2 * (m * s)) ^ (-γ) + ψ * (m * s) ^ (-δ))).lintegral_lt_top.ne
    · filter_upwards [dom_bound hP hc hγδ hm hs hκ hcx hR z] with w hw
      filter_upwards [hw] with q hq
      exact ENNReal.ofReal_le_ofReal hq
    · filter_upwards [ae_good (M := M) z] with q hq
      intro θ hθ
      by_cases hβR : 0 < sβ q * sR q
      · rw [← G_eq hγ hq.2.1 hs.le (hx _).le] at hθ
        exact eventually_ofReal_lt (pw_upper hP hc hγδ hq hβR (hκ _) hs (hcx _)) θ hθ
      · have h0 : sβ q * sR q = 0 := le_antisymm (not_lt.1 hβR) (mul_nonneg hq.1 hq.2.1)
        refine Eventually.of_forall fun w => ?_
        have : M.integrand c (s * w) q = 0 := by simp [integrand, h0]
        rw [this, mul_zero, ENNReal.ofReal_zero]
        exact lt_of_le_of_lt zero_le hθ
    · rw [lintegral_G hK (fun z' => (hx z').le) he s hs.le z, hKe,
        ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos ha0 _)]
      linarith
  filter_upwards [hlint, eventually_gt_atTop 0] with w hw hw0
  refine le_T_of_g_lt hA hP hc z hw0 ha0 ha1 ?_
  rw [← ofReal_g_eq hA hc hw0.le (by positivity) z] at hw
  exact (ENNReal.ofReal_lt_ofReal_iff (Real.rpow_pos_of_pos ha0 _)).1 hw

/-- **Eq. (Tc_lim).** Under the assumptions of `lem:Tc_bd` (ii), if
`c(w,ẑ)/w → x(ẑ)^{-1/γ}` for all `ẑ`, then `(Tc)(w,z)/w → (Fx)(z)^{-1/γ}`. -/
theorem Tc_lim (hγδ : γ ≤ δ) (hK : IntK M γ) {m : ℝ} (hm : 0 < m)
    (hR : ∀ z, ∀ᵐ q ∂(M.Q z), sR q = 0 ∨ m ≤ sR q) {x : Z → ℝ} (hx : ∀ z, 0 < x z)
    (hcx : ∀ z, Tendsto (fun w => c w z / w) atTop (𝓝 (x z ^ (-γ⁻¹)))) (z : Z) :
    Tendsto (fun w => M.T c w z / w) atTop (𝓝 (M.F γ δ ψ x z ^ (-γ⁻¹))) :=
  tendsto_of_MPCle_MPCge (Tc_bd_ub hA hP hc hγδ hK hx (fun z => MPCle_of_tendsto (hcx z)) z)
    (Tc_bd_lb hA hP hc hγδ hK hm hR hx (fun z => MPCge_of_tendsto (hcx z)) z)

end TcBd

end WealthPreference
