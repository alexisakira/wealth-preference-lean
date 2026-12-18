import WealthPreference.MPC

/-!
# Convergence of scaled marginal utility (Lemma `lem:upc_ub`) and Theorem `thm:MPC0`

For `δ < γ`, `f(w,z) = w^δ u'(c*(w,z))` is bounded on `[m, ∞) × Z` (`upc_bounded`) and
converges to `v*(z) = ([I - K(1-δ)]⁻¹ K(1-δ) ψ1)(z) > 0` (`lem_upc_ub`). Hence
`c*(w,z)/w^{δ/γ} → v*(z)^{-1/γ}` (`thm_MPC0_ii`).

**Differences from the paper.**
* Boundedness: the paper builds a supersolution `g_C` of the conjugate operator on the
  restricted state space `[m, ∞) × Z` and uses Perron–Frobenius eigenvectors of `M_γ, M_δ`. We
  use the vectors `v_γ = (I - M_γ)⁻¹ 1` and `V = (I - M_δ)⁻¹ M_δ ψ1` from Lemma `lem:G_oper`
  instead, and a direct comparison argument (`le_fixed_of_super`): a policy `q ≤ w` that
  satisfies the Euler inequality `g_q(w - q(w)) ≤ u'(q(w))` on `[m, ∞)` lies below `c*` there.
  The irreducibility of `K(1-γ)` and `K(1-δ)` assumed in the paper is therefore not needed.
* Convergence uses Fatou's lemma and its reverse along `w → ∞`, as in the paper.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Matrix

set_option linter.unusedSectionVars false

namespace WealthPreference

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z] {M : Model Z} {γ δ ψ : ℝ}

open Model

/-- **Comparison.** If `0 < q ≤ w`, `Ŷ ≥ m` a.s., and `q` satisfies the Euler inequality
`g_q(w - q(w,z)) ≤ u'(q(w,z))` for `w ≥ m`, then `q ≤ c*` on `[m, ∞)`. -/
lemma le_fixed_of_super (hA : Asm2i M) {cs : ℝ → Z → ℝ} (hcs : InC M cs) (hfix : M.T cs = cs)
    {m : ℝ} (hm : 0 < m) (hY : ∀ z, ∀ᵐ q ∂(M.Q z), m ≤ sY q) {q : ℝ → Z → ℝ}
    (hq0 : ∀ w z, 0 < w → 0 < q w z) (hqw : ∀ w z, 0 < w → q w z ≤ w)
    (hint : ∀ w z, m ≤ w → Integrable (M.integrand q (w - q w z)) (M.Q z))
    (hsup : ∀ w z, m ≤ w → M.g q z (w - q w z) ≤ M.up (q w z)) :
    ∀ w z, m ≤ w → q w z ≤ cs w z := by
  set c₀ : ℝ → Z → ℝ := fun w _ => w
  have hc₀ : InC M c₀ := InC_id
  have hn : ∀ n : ℕ, ∀ w z, m ≤ w → q w z ≤ (M.T^[n] c₀) w z := by
    intro n
    induction n with
    | zero => intro w z hw; exact hqw w z (by linarith)
    | succ n ih =>
      intro w z hw
      have hw0 : 0 < w := by linarith
      have hc := T_iterate_mem hA hc₀ n
      rw [Function.iterate_succ_apply']
      by_contra hlt
      simp only [not_le] at hlt
      set c := M.T^[n] c₀
      have hξ := (T_spec hA hc z hw0).1
      have hξw : M.T c w z < w := lt_of_lt_of_le hlt (hqw w z hw0)
      have heul := T_euler_interior hA hc z hw0 hξw
      have hS : 0 ≤ w - q w z := by linarith [hqw w z hw0]
      have h1 : M.g c z (w - M.T c w z) ≤ M.g c z (w - q w z) :=
        g_anti hA hc hS (by linarith) z
      have h2 : M.g c z (w - q w z) ≤ M.g q z (w - q w z) := by
        refine integral_mono_ae (integrand_integrable hA hc hS z) (hint w z hw) ?_
        filter_upwards [ae_good (M := M) z, hY z] with q' hq' hmY
        have hŵ : m ≤ nextW q' (w - q w z) := by
          have := mul_nonneg hq'.2.1 hS; simp only [nextW]; linarith
        have hŵ0 : 0 < nextW q' (w - q w z) := by linarith
        have := up_le_up (M := M) (hq0 _ _ hŵ0) (ih _ (sz q') hŵ)
        simp only [integrand]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hq'.1 hq'.2.1)
      have h3 := hsup w z hw
      have h4 : M.up (q w z) < M.up (M.T c w z) := up_lt_up hξ.1 hlt
      linarith
  intro w z hw
  have hw0 : 0 < w := by linarith
  refine le_of_up_le (M := M) (hcs.pos w z hw0) (hq0 w z hw0) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := thm_existence_ii hA hcs hfix hc₀ ε hε
  have h1 := hN N le_rfl w z hw0
  have h2 : M.up ((M.T^[N] c₀) w z) ≤ M.up (q w z) := up_le_up (hq0 w z hw0) (hn N w z hw)
  linarith [(abs_le.1 h1).1]

lemma exists_eps_scale {γ δ : ℝ} {pγ pδ : ℝ} (hpγ : 1 < pγ) (hpδ : 1 < pδ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ (1 - ε) ^ (-γ) ≤ pγ ∧ (1 - ε) ^ (-δ) ≤ pδ := by
  have ht : ∀ a : ℝ, Tendsto (fun ε : ℝ => (1 - ε) ^ (-a)) (𝓝[>] 0) (𝓝 1) := fun a => by
    have hc : ContinuousAt (fun ε : ℝ => (1 - ε) ^ (-a)) 0 :=
      (continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num))
    have h := hc.tendsto
    rw [sub_zero, Real.one_rpow] at h
    exact tendsto_nhdsWithin_of_tendsto_nhds h
  obtain ⟨ε, h1, h2, hε⟩ := (((ht γ).eventually (gt_mem_nhds hpγ)).and
    (((ht δ).eventually (gt_mem_nhds hpδ)).and (Ioo_mem_nhdsGT one_pos))).exists
  exact ⟨ε, hε.1, hε.2, h1.le, h2.le⟩


/-- `w^δ · integrand = β̂R̂ (ŵ/w)^{-δ} (ŵ^δ c(ŵ,Ẑ)^{-γ} + ψ)`. -/
lemma Phi_eq (hP : PowerUtil M γ δ ψ) {c : ℝ → Z → ℝ} (hc : InC M c) {q : Z × ℝ × ℝ × ℝ}
    (hq : Good q) {S : ℝ} (hS : 0 ≤ S) {w : ℝ} (hw : 0 < w) :
    w ^ δ * M.integrand c S q = sβ q * sR q * ((nextW q S / w) ^ (-δ) *
      (nextW q S ^ δ * c (nextW q S) (sz q) ^ (-γ) + ψ)) := by
  have hŵ := nextW_pos hq hS
  rw [integrand_eq hP hc hq hS]
  have e1 : (nextW q S / w) ^ (-δ) = w ^ δ * nextW q S ^ (-δ) := by
    rw [Real.div_rpow hŵ.le hw.le, Real.rpow_neg hw.le, div_inv_eq_mul, mul_comm]
  have e2 : nextW q S ^ (-δ) * nextW q S ^ δ = 1 := by
    rw [mul_comm]; exact rpow_mul_rpow_neg hŵ δ
  rw [e1]
  calc w ^ δ * (sβ q * sR q * (c (nextW q S) (sz q) ^ (-γ) + ψ * nextW q S ^ (-δ)))
      = sβ q * sR q * (w ^ δ * (nextW q S ^ (-δ) * nextW q S ^ δ) * c (nextW q S) (sz q) ^ (-γ)
        + w ^ δ * nextW q S ^ (-δ) * ψ) := by rw [e2]; ring
    _ = _ := by ring

lemma tendsto_ratio {R Y : ℝ} {c : ℝ → ℝ} (hc : Tendsto (fun w => c w / w) atTop (𝓝 0)) :
    Tendsto (fun w => (R * (w - c w) + Y) / w) atTop (𝓝 R) := by
  have h : Tendsto (fun w => R * (1 - c w / w) + Y / w) atTop (𝓝 (R * (1 - 0) + 0)) :=
    ((hc.const_sub 1).const_mul R).add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [sub_zero, mul_one, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with w hw
  field_simp

section Bounded

variable (hA : Asm2i M) (hP : PowerUtil M γ δ ψ) (hψ : 0 < ψ) (hδγ : δ < γ)
  (hKγ : IntK M γ) (hKδ : IntK M δ) (hsγ : specRad (M.Kneg γ) < 1)
  (hsδ : specRad (M.Kneg δ) < 1) {m : ℝ} (hm : 0 < m) (hY : ∀ z, ∀ᵐ q ∂(M.Q z), m ≤ sY q)
  {cs : ℝ → Z → ℝ} (hcs : InC M cs) (hfix : M.T cs = cs)
include hA hP hψ hδγ hKγ hKδ hsγ hsδ hm hY hcs hfix

/-- **Lemma `lem:upc_ub`, boundedness.** `f(w,z) = w^δ u'(c*(w,z))` is bounded on
`[m, ∞) × Z`. -/
theorem upc_bounded : ∃ B, ∀ w z, m ≤ w → w ^ δ * cs w z ^ (-γ) ≤ B := by
  have hγ := hP.γ_pos
  have hδ := hP.δ_pos
  obtain ⟨pγ, hpγ, hγdec⟩ := (geomDecay_of_specRad hsγ).exists_smul
  obtain ⟨pδ, hpδ, hδdec⟩ := (geomDecay_of_specRad hsδ).exists_smul
  obtain ⟨ε, hε0, hε1, hεγ, hεδ⟩ :=
    exists_eps_scale (γ := γ) (δ := δ) hpγ hpδ
  set lγ := (1 - ε) ^ (-γ)
  set lδ := (1 - ε) ^ (-δ)
  have hlγ : 0 ≤ lγ := Real.rpow_nonneg (by linarith) _
  have hlδ : 0 ≤ lδ := Real.rpow_nonneg (by linarith) _
  set Mγ := lγ • M.Kneg γ
  set Mδ := lδ • M.Kneg δ
  have hMγ : GeomDecay Mγ := hγdec lγ hlγ hεγ
  have hMδ : GeomDecay Mδ := hδdec lδ hlδ hεδ
  have hMγ0 : ∀ i j, 0 ≤ Mγ i j := fun i j => by
    simp only [Mγ, Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hlγ (Kneg_nonneg γ i j)
  have hMδ0 : ∀ i j, 0 ≤ Mδ i j := fun i j => by
    simp only [Mδ, Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hlδ (Kneg_nonneg δ i j)
  -- `v_γ = (I - M_γ)⁻¹ 1 ≥ 1` and `V = (I - M_δ)⁻¹ M_δ ψ1 ≥ 0`.
  set vγ := (1 - Mγ)⁻¹ *ᵥ (fun _ => (1 : ℝ))
  have hvγfix : Mγ *ᵥ vγ + (fun _ => 1) = vγ := (lem_G_oper hMγ _).1
  have hvγ0 : 0 ≤ vγ := fixed_nonneg hMγ0 hMγ (fun _ => zero_le_one)
  have hvγ1 : ∀ z, 1 ≤ vγ z := fun z => by
    have := congrFun hvγfix z
    simp only [Pi.add_apply] at this
    linarith [mulVec_nonneg hMγ0 hvγ0 z]
  set bδ : Z → ℝ := Mδ *ᵥ fun _ => ψ
  have hbδ : 0 ≤ bδ := fun z => mulVec_nonneg hMδ0 (fun _ => hP.ψ_nonneg) z
  set V := (1 - Mδ)⁻¹ *ᵥ bδ
  have hVfix : Mδ *ᵥ V + bδ = V := (lem_G_oper hMδ bδ).1
  have hV0 : 0 ≤ V := fixed_nonneg hMδ0 hMδ hbδ
  have hvγ0' : ∀ z, 0 ≤ vγ z := fun z => hvγ0 z
  have hV0' : ∀ z, 0 ≤ V z := fun z => hV0 z
  -- The supersolution `q_C = g_C^{-1/γ}`, `g_C(w,z) = C v_γ(z) w^{-γ} + V(z) w^{-δ}`.
  set C := ε ^ (-γ)
  have hC : 0 < C := Real.rpow_pos_of_pos hε0 _
  set gC : ℝ → Z → ℝ := fun w z => C * vγ z * w ^ (-γ) + V z * w ^ (-δ)
  set qC : ℝ → Z → ℝ := fun w z => if 0 < w then gC w z ^ (-γ⁻¹) else w
  have hgpos : ∀ w z, 0 < w → 0 < gC w z := fun w z hw => by
    have := mul_nonneg (hV0' z) (Real.rpow_nonneg hw.le (-δ))
    have := mul_pos (mul_pos hC (lt_of_lt_of_le one_pos (hvγ1 z))) (Real.rpow_pos_of_pos hw (-γ))
    simp only [gC]; linarith
  have hgge : ∀ w z, 0 < w → (ε * w) ^ (-γ) ≤ gC w z := fun w z hw => by
    rw [Real.mul_rpow hε0.le hw.le]
    have := mul_nonneg (hV0' z) (Real.rpow_nonneg hw.le (-δ))
    have h1 : C * w ^ (-γ) ≤ C * vγ z * w ^ (-γ) := by
      have := mul_le_mul_of_nonneg_left (hvγ1 z) hC.le
      nlinarith [Real.rpow_pos_of_pos hw (-γ)]
    simp only [gC]; linarith
  have hqC : ∀ w z, 0 < w → qC w z = gC w z ^ (-γ⁻¹) := fun w z hw => by simp [qC, hw]
  have hqpos : ∀ w z, 0 < w → 0 < qC w z := fun w z hw => by
    rw [hqC w z hw]; exact Real.rpow_pos_of_pos (hgpos w z hw) _
  have hupq : ∀ w z, 0 < w → M.up (qC w z) = gC w z := fun w z hw => by
    rw [hP.up_eq _ (hqpos w z hw), hqC w z hw, ← Real.rpow_mul (hgpos w z hw).le, neg_mul_neg,
      inv_mul_cancel₀ hγ.ne', Real.rpow_one]
  have hqε : ∀ w z, 0 < w → qC w z ≤ ε * w := fun w z hw => by
    rw [hqC w z hw]
    have hεw : 0 < ε * w := mul_pos hε0 hw
    have := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hεw _) (hgge w z hw)
      (by simp [hγ.le] : -γ⁻¹ ≤ 0)
    rwa [← Real.rpow_mul hεw.le, neg_mul_neg, mul_inv_cancel₀ hγ.ne', Real.rpow_one] at this
  have hqw : ∀ w z, 0 < w → qC w z ≤ w := fun w z hw => (hqε w z hw).trans (by nlinarith)
  have hqmono : ∀ z, Monotone fun w => qC w z := by
    intro z w w' hww'
    simp only
    by_cases hw : 0 < w
    · have hw' : 0 < w' := lt_of_lt_of_le hw hww'
      rw [hqC w z hw, hqC w' z hw']
      refine Real.rpow_le_rpow_of_nonpos (hgpos w' z hw') ?_ (by simp [hγ.le])
      simp only [gC]
      have h1 := Real.rpow_le_rpow_of_nonpos hw hww' (by linarith : -γ ≤ 0)
      have h2 := Real.rpow_le_rpow_of_nonpos hw hww' (by linarith : -δ ≤ 0)
      have h3 := mul_le_mul_of_nonneg_left h1
        (mul_nonneg hC.le (le_trans zero_le_one (hvγ1 z)))
      have h4 := mul_le_mul_of_nonneg_left h2 (hV0' z)
      linarith
    · have hw0 : w ≤ 0 := not_lt.1 hw
      have : qC w z = w := by simp [qC, hw]
      rw [this]
      by_cases hw' : 0 < w'
      · exact le_trans hw0 (hqpos w' z hw').le
      · have : qC w' z = w' := by simp [qC, hw']
        rw [this]; exact hww'
  -- Integrability of the integrand of `q_C`.
  set Cv := C * ∑ z, vγ z
  set Vψ := ∑ z, V z + ψ
  have hint : ∀ (S : ℝ) z, 0 ≤ S → Integrable (M.integrand qC S) (M.Q z) := by
    intro S z hS
    refine Integrable.mono' (((hA.int_βRup z).const_mul Cv).add
      ((hA.int_βRvp z).const_mul (Vψ * ψ⁻¹))) (integrand_measurable hqmono S).aestronglyMeasurable ?_
    filter_upwards [ae_good (M := M) z] with q hq
    have hŵ := nextW_pos hq hS
    have hYŵ : sY q ≤ nextW q S := by
      have := mul_nonneg hq.2.1 hS; simp only [nextW]; linarith
    have hβR := mul_nonneg hq.1 hq.2.1
    simp only [integrand, Pi.add_apply]
    rw [hupq _ _ hŵ, hP.vp_eq _ hŵ, hP.up_eq _ hq.2.2, hP.vp_eq _ hq.2.2]
    simp only [gC]
    have h1 : nextW q S ^ (-γ) ≤ sY q ^ (-γ) := Real.rpow_le_rpow_of_nonpos hq.2.2 hYŵ (by linarith)
    have h2 : nextW q S ^ (-δ) ≤ sY q ^ (-δ) := Real.rpow_le_rpow_of_nonpos hq.2.2 hYŵ (by linarith)
    have hv1 : vγ (sz q) ≤ ∑ z, vγ z := Finset.single_le_sum (fun z _ => hvγ0' z) (Finset.mem_univ _)
    have hV1 : V (sz q) ≤ ∑ z, V z := Finset.single_le_sum (fun z _ => hV0' z) (Finset.mem_univ _)
    have hn1 := Real.rpow_nonneg hŵ.le (-γ)
    have hn2 := Real.rpow_nonneg hŵ.le (-δ)
    have hy1 := Real.rpow_nonneg hq.2.2.le (-γ)
    have hy2 := Real.rpow_nonneg hq.2.2.le (-δ)
    have hnonneg : 0 ≤ sβ q * sR q * (C * vγ (sz q) * nextW q S ^ (-γ) + V (sz q) *
        nextW q S ^ (-δ) + ψ * nextW q S ^ (-δ)) := by
      have := hvγ0' (sz q); have := hV0' (sz q); have := hP.ψ_nonneg; positivity
    rw [Real.norm_of_nonneg hnonneg]
    have hbound : C * vγ (sz q) * nextW q S ^ (-γ) + V (sz q) * nextW q S ^ (-δ) +
        ψ * nextW q S ^ (-δ) ≤ Cv * sY q ^ (-γ) + Vψ * ψ⁻¹ * (ψ * sY q ^ (-δ)) := by
      have e : Vψ * ψ⁻¹ * (ψ * sY q ^ (-δ)) = Vψ * sY q ^ (-δ) := by field_simp
      rw [e]
      have a1 : C * vγ (sz q) * nextW q S ^ (-γ) ≤ Cv * sY q ^ (-γ) := by
        simp only [Cv]
        have := mul_le_mul_of_nonneg_left hv1 hC.le
        have := hvγ0' (sz q)
        calc C * vγ (sz q) * nextW q S ^ (-γ) ≤ C * vγ (sz q) * sY q ^ (-γ) :=
              mul_le_mul_of_nonneg_left h1 (mul_nonneg hC.le (hvγ0' (sz q)))
          _ ≤ C * (∑ z, vγ z) * sY q ^ (-γ) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv1 hC.le) hy1
      have a2 : V (sz q) * nextW q S ^ (-δ) + ψ * nextW q S ^ (-δ) ≤ Vψ * sY q ^ (-δ) := by
        simp only [Vψ]
        have := hV0' (sz q)
        calc V (sz q) * nextW q S ^ (-δ) + ψ * nextW q S ^ (-δ)
            = (V (sz q) + ψ) * nextW q S ^ (-δ) := by ring
          _ ≤ (V (sz q) + ψ) * sY q ^ (-δ) := mul_le_mul_of_nonneg_left h2 (by linarith)
          _ ≤ (∑ z, V z + ψ) * sY q ^ (-δ) := mul_le_mul_of_nonneg_right (by linarith) hy2
      linarith
    calc sβ q * sR q * (C * vγ (sz q) * nextW q S ^ (-γ) + V (sz q) * nextW q S ^ (-δ) +
          ψ * nextW q S ^ (-δ))
        ≤ sβ q * sR q * (Cv * sY q ^ (-γ) + Vψ * ψ⁻¹ * (ψ * sY q ^ (-δ))) :=
          mul_le_mul_of_nonneg_left hbound hβR
      _ = Cv * (sβ q * sR q * sY q ^ (-γ)) + Vψ * ψ⁻¹ * (sβ q * sR q * (ψ * sY q ^ (-δ))) := by
          ring
  -- The Euler inequality for `q_C`.
  have hsup : ∀ w z, m ≤ w → M.g qC z (w - qC w z) ≤ M.up (qC w z) := by
    intro w z hw
    have hw0 : 0 < w := by linarith
    have hS : (1 - ε) * w ≤ w - qC w z := by linarith [hqε w z hw0]
    have hS0 : 0 ≤ w - qC w z := le_trans (by nlinarith) hS
    rw [hupq w z hw0]
    set A := C * lγ * w ^ (-γ)
    set B := lδ * w ^ (-δ)
    have hA0 : 0 ≤ A := by positivity
    have hB0 : 0 ≤ B := by positivity
    have hbnd : M.g qC z (w - qC w z) ≤
        ∫ q, (sβ q * sR q * sR q ^ (-γ) * vγ (sz q) * A +
          sβ q * sR q * sR q ^ (-δ) * (V (sz q) + ψ) * B) ∂(M.Q z) := by
      refine integral_mono_ae (hint _ z hS0)
        ((((integrable_mul_apply (hKγ z) vγ).mul_const A)).add
          ((integrable_mul_apply (hKδ z) (fun z' => V z' + ψ)).mul_const B)) ?_
      filter_upwards [ae_good (M := M) z] with q hq
      rcases eq_or_lt_of_le hq.2.1 with hR0 | hR0
      · simp [integrand, ← hR0]
      have hŵ := nextW_pos hq hS0
      have hlow : sR q * ((1 - ε) * w) ≤ nextW q (w - qC w z) := by
        have := mul_le_mul_of_nonneg_left hS hq.2.1
        simp only [nextW]; linarith [hq.2.2]
      have hlow0 : 0 < sR q * ((1 - ε) * w) := by
        have : 0 < 1 - ε := by linarith
        positivity
      have hp : ∀ a : ℝ, 0 ≤ a → nextW q (w - qC w z) ^ (-a) ≤
          sR q ^ (-a) * ((1 - ε) ^ (-a) * w ^ (-a)) := fun a ha => by
        rw [← Real.mul_rpow (by linarith) hw0.le, ← Real.mul_rpow hq.2.1 (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos hlow0 hlow (by linarith)
      have hβR := mul_nonneg hq.1 hq.2.1
      simp only [integrand]
      rw [hupq _ _ hŵ, hP.vp_eq _ hŵ]
      have h1 := mul_le_mul_of_nonneg_left (hp γ hγ.le)
        (mul_nonneg hC.le (hvγ0' (sz q)))
      have h2 := mul_le_mul_of_nonneg_left (hp δ hδ.le) (add_nonneg (hV0' (sz q)) hP.ψ_nonneg)
      calc sβ q * sR q * (C * vγ (sz q) * nextW q (w - qC w z) ^ (-γ) +
            V (sz q) * nextW q (w - qC w z) ^ (-δ) + ψ * nextW q (w - qC w z) ^ (-δ))
          = sβ q * sR q * (C * vγ (sz q) * nextW q (w - qC w z) ^ (-γ) +
            (V (sz q) + ψ) * nextW q (w - qC w z) ^ (-δ)) := by ring
        _ ≤ sβ q * sR q * (C * vγ (sz q) * (sR q ^ (-γ) * ((1 - ε) ^ (-γ) * w ^ (-γ))) +
            (V (sz q) + ψ) * (sR q ^ (-δ) * ((1 - ε) ^ (-δ) * w ^ (-δ)))) := by gcongr
        _ = _ := by simp only [A, B, lγ, lδ]; ring
    have heval : ∫ q, (sβ q * sR q * sR q ^ (-γ) * vγ (sz q) * A +
          sβ q * sR q * sR q ^ (-δ) * (V (sz q) + ψ) * B) ∂(M.Q z) =
        C * w ^ (-γ) * (Mγ *ᵥ vγ) z + w ^ (-δ) * (Mδ *ᵥ (V + fun _ => ψ)) z := by
      rw [integral_add (((integrable_mul_apply (hKγ z) vγ).mul_const A))
        ((integrable_mul_apply (hKδ z) (fun z' => V z' + ψ)).mul_const B),
        integral_mul_const, integral_mul_const,
        integral_mul_apply_eq_mulVec z (hKγ z) vγ,
        integral_mul_apply_eq_mulVec z (hKδ z) (fun z' => V z' + ψ)]
      simp only [Mγ, Mδ, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, A, B, Model.Kneg]
      have : (V + fun _ => ψ) = fun z' => V z' + ψ := rfl
      rw [this]; ring
    have hγeq : (Mγ *ᵥ vγ) z = vγ z - 1 := by
      have := congrFun hvγfix z; simp only [Pi.add_apply] at this; linarith
    have hδeq : (Mδ *ᵥ (V + fun _ => ψ)) z = V z := by
      rw [Matrix.mulVec_add]; exact congrFun hVfix z
    rw [heval, hγeq, hδeq] at hbnd
    have := Real.rpow_pos_of_pos hw0 (-γ)
    simp only [gC]; nlinarith
  have hle := le_fixed_of_super hA hcs hfix hm hY hqpos hqw
    (fun w z hw => hint _ z (by linarith [hqw w z (by linarith : (0:ℝ) < w)])) hsup
  refine ⟨∑ z, (C * vγ z * m ^ (δ - γ) + V z), fun w z hw => ?_⟩
  have hw0 : 0 < w := by linarith
  have h1 : cs w z ^ (-γ) ≤ gC w z := by
    rw [← hP.up_eq _ (hcs.pos w z hw0), ← hupq w z hw0]
    exact up_le_up (hqpos w z hw0) (hle w z hw)
  have h2 : w ^ δ * gC w z = C * vγ z * w ^ (δ - γ) + V z := by
    have e1 : w ^ δ * w ^ (-γ) = w ^ (δ - γ) := by rw [← Real.rpow_add hw0, ← sub_eq_add_neg]
    have e2 : w ^ δ * w ^ (-δ) = 1 := rpow_mul_rpow_neg hw0 δ
    simp only [gC]
    calc w ^ δ * (C * vγ z * w ^ (-γ) + V z * w ^ (-δ))
        = C * vγ z * (w ^ δ * w ^ (-γ)) + V z * (w ^ δ * w ^ (-δ)) := by ring
      _ = C * vγ z * w ^ (δ - γ) + V z := by rw [e1, e2, mul_one]
  have h3 : w ^ (δ - γ) ≤ m ^ (δ - γ) := Real.rpow_le_rpow_of_nonpos hm hw (by linarith)
  calc w ^ δ * cs w z ^ (-γ) ≤ w ^ δ * gC w z :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hw0.le _)
    _ = C * vγ z * w ^ (δ - γ) + V z := h2
    _ ≤ C * vγ z * m ^ (δ - γ) + V z := by
        have := mul_le_mul_of_nonneg_left h3 (mul_nonneg hC.le (hvγ0' z)); linarith
    _ ≤ ∑ z, (C * vγ z * m ^ (δ - γ) + V z) :=
        Finset.single_le_sum (f := fun z => C * vγ z * m ^ (δ - γ) + V z)
          (fun z _ => add_nonneg (mul_nonneg (mul_nonneg hC.le (hvγ0' z))
            (Real.rpow_nonneg hm.le _)) (hV0' z)) (Finset.mem_univ z)

/-- **Lemma `lem:upc_ub`.** If moreover `P_z(β̂R̂ > 0) > 0` for all `z`, then
`w^δ u'(c*(w,z)) → v*(z) = ([I - K(1-δ)]⁻¹ K(1-δ) ψ1)(z)` as `w → ∞`, and `v* > 0`. -/
theorem lem_upc_ub (hpos : ∀ z, M.Q z {q | 0 < sβ q * sR q} ≠ 0) :
    (∀ z, 0 < ((1 - M.Kneg δ)⁻¹ *ᵥ (M.Kneg δ *ᵥ fun _ => ψ)) z) ∧
    ∀ z, Tendsto (fun w => w ^ δ * cs w z ^ (-γ)) atTop
      (𝓝 (((1 - M.Kneg δ)⁻¹ *ᵥ (M.Kneg δ *ᵥ fun _ => ψ)) z)) := by
  have hγ := hP.γ_pos
  have hδ := hP.δ_pos
  set K := M.Kneg δ
  have hK0 : ∀ i j, 0 ≤ K i j := Kneg_nonneg δ
  have hKd : GeomDecay K := geomDecay_of_specRad hsδ
  set b : Z → ℝ := K *ᵥ fun _ => ψ
  set vs := (1 - K)⁻¹ *ᵥ b
  have hb0 : 0 ≤ b := fun z => mulVec_nonneg hK0 (fun _ => hψ.le) z
  have hvsfix : K *ᵥ vs + b = vs := (lem_G_oper hKd b).1
  -- `b > 0`, hence `v* ≥ b > 0`.
  have hbpos : ∀ z, 0 < b z := by
    intro z
    have hint := integrable_mul_apply (hKδ z) (fun _ => ψ)
    simp only [b, K, Model.Kneg]
    rw [← integral_mul_apply_eq_mulVec z (hKδ z)]
    have hφ0 : ∀ᵐ q ∂(M.Q z), 0 ≤ sβ q * sR q * sR q ^ (-δ) * ψ := by
      filter_upwards [ae_good (M := M) z] with q hq
      exact mul_nonneg (mul_nonneg (mul_nonneg hq.1 hq.2.1) (Real.rpow_nonneg hq.2.1 _)) hψ.le
    rw [integral_pos_iff_support_of_nonneg_ae hφ0 hint]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 (hpos z)) (measure_mono_ae ?_)
    filter_upwards [ae_good (M := M) z] with q hq hqpos
    have hR : 0 < sR q := by
      rcases eq_or_lt_of_le hq.2.1 with h | h
      · simp only [← h, mul_zero, lt_irrefl] at hqpos
      · exact h
    simp only [Function.mem_support]
    exact (mul_pos (mul_pos hqpos (Real.rpow_pos_of_pos hR _)) hψ).ne'
  have hvs0 : 0 ≤ vs := fixed_nonneg hK0 hKd hb0
  have hvspos : ∀ z, 0 < vs z := fun z => by
    have := congrFun hvsfix z
    simp only [Pi.add_apply] at this
    linarith [mulVec_nonneg hK0 hvs0 z, hbpos z]
  refine ⟨hvspos, ?_⟩
  -- Bounds and zero MPC.
  obtain ⟨B₀, hB₀⟩ := upc_bounded hA hP hψ hδγ hKγ hKδ hsγ hsδ hm hY hcs hfix
  set B := max B₀ 0
  have hB : ∀ w z, m ≤ w → w ^ δ * cs w z ^ (-γ) ≤ B := fun w z hw => (hB₀ w z hw).trans
    (le_max_left _ _)
  have hB0 : 0 ≤ B := le_max_right _ _
  set f : ℝ → Z → ℝ := fun w z => w ^ δ * cs w z ^ (-γ)
  have hf0 : ∀ w z, 0 < w → 0 ≤ f w z := fun w z hw =>
    mul_nonneg (Real.rpow_nonneg hw.le _) (Real.rpow_nonneg (hcs.pos w z hw).le _)
  have hzero : ∀ z, Tendsto (fun w => cs w z / w) atTop (𝓝 0) := fun z =>
    (thm_MPC0_i hA hP hcs hfix hδγ hψ hpos z).1
  have hbdd : ∀ z, IsBoundedUnder (· ≤ ·) atTop (fun w => f w z) := fun z =>
    isBoundedUnder_of_eventually_le (a := B)
      ((eventually_ge_atTop m).mono fun w hw => hB w z hw)
  have hbddb : ∀ z, IsBoundedUnder (· ≥ ·) atTop (fun w => f w z) := fun z =>
    isBoundedUnder_of_eventually_ge (a := 0)
      ((eventually_gt_atTop 0).mono fun w hw => hf0 w z hw)
  set xbar : Z → ℝ := fun z => limsup (fun w => f w z) atTop
  set xlow : Z → ℝ := fun z => liminf (fun w => f w z) atTop
  have hlow0 : ∀ z, 0 ≤ xlow z := fun z =>
    le_liminf_of_le (hbdd z).isCoboundedUnder_ge ((eventually_gt_atTop 0).mono fun w hw => hf0 w z hw)
  have hlowbar : ∀ z, xlow z ≤ xbar z := fun z => liminf_le_limsup (hbdd z) (hbddb z)
  have hbar0 : ∀ z, 0 ≤ xbar z := fun z => (hlow0 z).trans (hlowbar z)
  have hbar_ev : ∀ z, ∀ θ > xbar z, ∀ᶠ w in atTop, f w z < θ := fun z θ hθ =>
    eventually_lt_of_limsup_lt hθ (hbdd z)
  have hlow_ev : ∀ z, ∀ θ < xlow z, ∀ᶠ w in atTop, θ < f w z := fun z θ hθ =>
    eventually_lt_of_lt_liminf hθ (hbddb z)
  -- The Euler equation: `ofReal (f w z) = ∫⁻ ofReal (w^δ integrand)` for large `w`.
  set S : ℝ → Z → ℝ := fun w z => w - cs w z
  have hS0 : ∀ w z, 0 ≤ S w z := fun w z => by simp only [S]; linarith [hcs.le w z]
  set F : Z → ℝ → Z × ℝ × ℝ × ℝ → ℝ := fun z w q => w ^ δ * M.integrand cs (S w z) q
  have hFm : ∀ z w, Measurable fun q => ENNReal.ofReal (F z w q) := fun z w =>
    ENNReal.measurable_ofReal.comp (measurable_const.mul (integrand_measurable hcs.mono _))
  have heq : ∀ z, ∀ᶠ w in atTop, ENNReal.ofReal (f w z) = ∫⁻ q, ENNReal.ofReal (F z w q) ∂(M.Q z) := by
    intro z
    filter_upwards [(hzero z).eventually (gt_mem_nhds one_pos), eventually_gt_atTop 0] with w h1 hw
    have hlt : cs w z < w := by rwa [div_lt_one hw] at h1
    have he := T_euler_interior hA hcs z hw (by rw [hfix]; exact hlt)
    rw [hfix] at he
    simp only [f, F]
    rw [← hP.up_eq _ (hcs.pos w z hw), he]
    exact ofReal_g_eq (γ := δ) hA hcs hw.le (hS0 w z) z
  -- Pointwise behaviour of `F` along `w → ∞` when `β̂R̂ > 0`.
  have hŵ : ∀ z {q : Z × ℝ × ℝ × ℝ}, 0 < sR q →
      Tendsto (fun w => nextW q (S w z) / w) atTop (𝓝 (sR q)) ∧
      Tendsto (fun w => nextW q (S w z)) atTop atTop := by
    intro z q hR
    have h1 : Tendsto (fun w => nextW q (S w z) / w) atTop (𝓝 (sR q)) := by
      simpa [nextW, S] using tendsto_ratio (R := sR q) (Y := sY q) (hzero z)
    refine ⟨h1, ?_⟩
    refine tendsto_atTop_mono' atTop ?_ (tendsto_id.const_mul_atTop (half_pos hR))
    filter_upwards [h1.eventually (lt_mem_nhds (half_lt_self hR)), eventually_gt_atTop 0]
      with w hw hw0
    rw [lt_div_iff₀ hw0] at hw
    exact hw.le
  have hF0 : ∀ z w {q : Z × ℝ × ℝ × ℝ}, sβ q * sR q = 0 → F z w q = 0 := fun z w q h => by
    simp only [F, integrand, h, zero_mul, mul_zero]
  have hβR0 : ∀ {q : Z × ℝ × ℝ × ℝ}, Good q → ¬ 0 < sβ q * sR q → sβ q * sR q = 0 :=
    fun hq h => le_antisymm (not_lt.1 h) (mul_nonneg hq.1 hq.2.1)
  have hRpos : ∀ {q : Z × ℝ × ℝ × ℝ}, Good q → 0 < sβ q * sR q → 0 < sR q := fun hq h =>
    lt_of_le_of_ne hq.2.1 fun h' => by rw [← h', mul_zero] at h; exact lt_irrefl _ h
  have hratio0 : ∀ z w {q : Z × ℝ × ℝ × ℝ}, Good q → 0 < w → 0 ≤ (nextW q (S w z) / w) ^ (-δ) :=
    fun z w q hq hw => Real.rpow_nonneg (div_nonneg (nextW_pos hq (hS0 w z)).le hw.le) _
  -- Pointwise `limsup` bound.
  have hpw_up : ∀ z {q : Z × ℝ × ℝ × ℝ}, Good q →
      ∀ θ > sβ q * sR q * sR q ^ (-δ) * (xbar (sz q) + ψ), ∀ᶠ w in atTop, F z w q < θ := by
    intro z q hq θ hθ
    by_cases hβR : 0 < sβ q * sR q
    swap
    · have h0 := hβR0 hq hβR
      rw [h0, zero_mul, zero_mul] at hθ
      exact Eventually.of_forall fun w => by rw [hF0 z w h0]; exact hθ
    have hR := hRpos hq hβR
    set H : ℝ → ℝ := fun η => sβ q * sR q * (sR q ^ (-δ) * (xbar (sz q) + η + ψ))
    have hH : Tendsto H (𝓝[>] 0) (𝓝 (H 0)) :=
      ((continuous_const.mul (continuous_const.mul ((continuous_const.add continuous_id).add
        continuous_const))).tendsto 0).mono_left nhdsWithin_le_nhds
    refine eventually_lt_of_family (f := fun w => F z w q) H
      (fun η w => sβ q * sR q * ((nextW q (S w z) / w) ^ (-δ) * (xbar (sz q) + η + ψ))) hH
      (Eventually.of_forall fun η =>
        ((((hŵ z hR).1.rpow_const (Or.inl hR.ne')).mul_const _).const_mul _)) ?_ θ
      (by simp only [H]; linarith)
    filter_upwards [self_mem_nhdsWithin] with η hη
    filter_upwards [(hŵ z hR).2.eventually (hbar_ev (sz q) _ (lt_add_of_pos_right _ hη)),
      eventually_gt_atTop 0] with w h1 hw
    simp only [F]
    rw [Phi_eq hP hcs hq (hS0 w z) hw]
    have h1' : nextW q (S w z) ^ δ * cs (nextW q (S w z)) (sz q) ^ (-γ) < xbar (sz q) + η := h1
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
      (hratio0 z w hq hw)) hβR.le
  -- Pointwise `liminf` bound.
  have hpw_low : ∀ z {q : Z × ℝ × ℝ × ℝ}, Good q →
      ∀ θ < sβ q * sR q * sR q ^ (-δ) * (xlow (sz q) + ψ), ∀ᶠ w in atTop, θ < F z w q := by
    intro z q hq θ hθ
    by_cases hβR : 0 < sβ q * sR q
    swap
    · have h0 := hβR0 hq hβR
      rw [h0, zero_mul, zero_mul] at hθ
      exact Eventually.of_forall fun w => by rw [hF0 z w h0]; exact hθ
    have hR := hRpos hq hβR
    set H : ℝ → ℝ := fun η => sβ q * sR q * (sR q ^ (-δ) * (xlow (sz q) - η + ψ))
    have hH : Tendsto H (𝓝[>] 0) (𝓝 (H 0)) :=
      ((continuous_const.mul (continuous_const.mul ((continuous_const.sub continuous_id).add
        continuous_const))).tendsto 0).mono_left nhdsWithin_le_nhds
    refine lt_eventually_of_family (f := fun w => F z w q) H
      (fun η w => sβ q * sR q * ((nextW q (S w z) / w) ^ (-δ) * (xlow (sz q) - η + ψ))) hH
      (Eventually.of_forall fun η =>
        ((((hŵ z hR).1.rpow_const (Or.inl hR.ne')).mul_const _).const_mul _)) ?_ θ
      (by simp only [H]; linarith)
    filter_upwards [self_mem_nhdsWithin] with η hη
    filter_upwards [(hŵ z hR).2.eventually (hlow_ev (sz q) _ (sub_lt_self _ hη)),
      eventually_gt_atTop 0] with w h1 hw
    simp only [F]
    rw [Phi_eq hP hcs hq (hS0 w z) hw]
    have h1' : xlow (sz q) - η < nextW q (S w z) ^ δ * cs (nextW q (S w z)) (sz q) ^ (-γ) := h1
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith)
      (hratio0 z w hq hw)) hβR.le
  -- Upper bound via reverse Fatou.
  have hKv : ∀ (x : Z → ℝ), (∀ z, 0 ≤ x z) → ∀ z, 0 ≤ (K *ᵥ fun z' => x z' + ψ) z :=
    fun x hx z => mulVec_nonneg hK0 (fun z' => add_nonneg (hx z') hψ.le) z
  have hub : ∀ z, ∀ θ > (K *ᵥ fun z' => xbar z' + ψ) z, ∀ᶠ w in atTop, f w z < θ := by
    intro z θ hθ
    have hD := lintegral_G (γ := δ) hKδ (x := fun _ => B) (fun _ => hB0) hψ.le (1 / 2)
      (by norm_num) z
    have hG := lintegral_G (γ := δ) hKδ (x := xbar) hbar0 hψ.le 1 zero_le_one z
    have hdom : ∀ᶠ w in atTop, ∀ᵐ q ∂(M.Q z), ENNReal.ofReal (F z w q) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ (-δ) * (sβ q * sR q * sR q ^ (-δ) * (B + ψ))) := by
      filter_upwards [(hzero z).eventually (gt_mem_nhds (half_pos one_pos)),
        eventually_ge_atTop m, eventually_gt_atTop 0] with w h1 hwm hw0
      filter_upwards [ae_good (M := M) z, hY z] with q hq hYq
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hβR : 0 < sβ q * sR q
      swap
      · rw [hF0 z w (hβR0 hq hβR), hβR0 hq hβR]; simp
      have hR := hRpos hq hβR
      simp only [F]
      rw [Phi_eq hP hcs hq (hS0 w z) hw0]
      have hcs2 : cs w z < w / 2 := by rw [div_lt_iff₀ hw0] at h1; linarith
      have hŵge : sR q * (1 / 2) ≤ nextW q (S w z) / w := by
        rw [le_div_iff₀ hw0]
        simp only [nextW, S]
        nlinarith [hq.2.2]
      have hr : (nextW q (S w z) / w) ^ (-δ) ≤ sR q ^ (-δ) * (1 / 2 : ℝ) ^ (-δ) := by
        rw [← Real.mul_rpow hR.le (by norm_num)]
        exact Real.rpow_le_rpow_of_nonpos (by positivity) hŵge (by linarith)
      have hfB : nextW q (S w z) ^ δ * cs (nextW q (S w z)) (sz q) ^ (-γ) ≤ B :=
        hB _ _ (by have := mul_nonneg hq.2.1 (hS0 w z); simp only [nextW]; linarith)
      have hf0' := hf0 (nextW q (S w z)) (sz q) (nextW_pos hq (hS0 w z))
      calc sβ q * sR q * ((nextW q (S w z) / w) ^ (-δ) *
            (nextW q (S w z) ^ δ * cs (nextW q (S w z)) (sz q) ^ (-γ) + ψ))
          ≤ sβ q * sR q * ((sR q ^ (-δ) * (1 / 2 : ℝ) ^ (-δ)) * (B + ψ)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul hr (by linarith) ?_ (by positivity))
              hβR.le
            simp only [f] at hf0'; linarith
        _ = _ := by ring
    have hlt := eventually_lintegral_lt (hFm z) (by rw [hD]; exact ENNReal.ofReal_ne_top) hdom
      (G := fun q => ENNReal.ofReal (1 ^ (-δ) * (sβ q * sR q * sR q ^ (-δ) * (xbar (sz q) + ψ))))
      (by
        filter_upwards [ae_good (M := M) z] with q hq
        simp only [Real.one_rpow, one_mul]
        exact eventually_ofReal_lt (hpw_up z hq))
      (θ := ENNReal.ofReal θ) (by
        rw [hG, Real.one_rpow, one_mul]
        exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hθ, lt_of_le_of_lt (hKv xbar hbar0 z) hθ⟩)
    filter_upwards [hlt, heq z] with w h1 h2
    rw [← h2] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
  -- Lower bound via Fatou.
  have hlb : ∀ z, ∀ θ < (K *ᵥ fun z' => xlow z' + ψ) z, ∀ᶠ w in atTop, θ < f w z := by
    intro z θ hθ
    by_cases hθ0 : θ < 0
    · filter_upwards [eventually_gt_atTop 0] with w hw
      exact lt_of_lt_of_le hθ0 (hf0 w z hw)
    simp only [not_lt] at hθ0
    have hG := lintegral_G (γ := δ) hKδ (x := xlow) hlow0 hψ.le 1 zero_le_one z
    have hlt := eventually_lt_lintegral (hFm z)
      (G := fun q => ENNReal.ofReal (1 ^ (-δ) * (sβ q * sR q * sR q ^ (-δ) * (xlow (sz q) + ψ))))
      (by
        filter_upwards [ae_good (M := M) z] with q hq
        simp only [Real.one_rpow, one_mul]
        exact ofReal_lt_eventually (hpw_low z hq))
      (θ := ENNReal.ofReal θ) (by
        rw [hG, Real.one_rpow, one_mul]
        exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hθ, lt_of_le_of_lt hθ0 hθ⟩)
    filter_upwards [hlt, heq z] with w h1 h2
    rw [← h2] at h1
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 h1).1
  have hsplit : ∀ x : Z → ℝ, ∀ z, (K *ᵥ fun z' => x z' + ψ) z = affine K b x z := fun x z => by
    have : (fun z' => x z' + ψ) = x + fun _ => ψ := rfl
    rw [this, Matrix.mulVec_add]; rfl
  have hxbar : xbar ≤ vs := le_fixed_of_le_affine hK0 hKd fun z => by
    rw [← hsplit]
    exact le_of_forall_gt_imp_ge_of_dense fun θ hθ =>
      limsup_le_of_le (hbddb z).isCoboundedUnder_le ((hub z θ hθ).mono fun w hw => hw.le)
  have hxlow : vs ≤ xlow := fixed_le_of_affine_le hK0 hKd fun z => by
    rw [← hsplit]
    exact le_of_forall_lt_imp_le_of_dense fun θ hθ =>
      le_liminf_of_le (hbdd z).isCoboundedUnder_ge ((hlb z θ hθ).mono fun w hw => hw.le)
  intro z
  exact tendsto_order.2 ⟨fun a ha => hlow_ev z a (lt_of_lt_of_le ha (hxlow z)),
    fun a ha => hbar_ev z a (lt_of_le_of_lt (hxbar z) ha)⟩


/-- **Theorem `thm:MPC0`**, second part. Under the assumptions of `lem_upc_ub`,
`c*(w,z)/w^{δ/γ} → v*(z)^{-1/γ}` with `v* = [I - K(1-δ)]⁻¹ K(1-δ) ψ1 > 0`. -/
theorem thm_MPC0_ii (hpos : ∀ z, M.Q z {q | 0 < sβ q * sR q} ≠ 0) (z : Z) :
    Tendsto (fun w => cs w z / w ^ (δ / γ)) atTop
      (𝓝 ((((1 - M.Kneg δ)⁻¹ *ᵥ (M.Kneg δ *ᵥ fun _ => ψ)) z) ^ (-γ⁻¹))) := by
  have hγ := hP.γ_pos
  obtain ⟨hvs, hlim⟩ := lem_upc_ub hA hP hψ hδγ hKγ hKδ hsγ hsδ hm hY hcs hfix hpos
  refine ((hlim z).rpow_const (Or.inl (hvs z).ne')).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with w hw
  have hc := hcs.pos w z hw
  rw [Real.mul_rpow (Real.rpow_nonneg hw.le _) (Real.rpow_nonneg hc.le _), ← Real.rpow_mul hw.le,
    ← Real.rpow_mul hc.le, neg_mul_neg, mul_inv_cancel₀ hγ.ne', Real.rpow_one]
  show w ^ (δ * -γ⁻¹) * cs w z = cs w z / w ^ (δ / γ)
  rw [mul_neg, Real.rpow_neg hw.le, div_eq_mul_inv δ γ, mul_comm δ, div_eq_mul_inv, mul_comm]

end Bounded

end WealthPreference
