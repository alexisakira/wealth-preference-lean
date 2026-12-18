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

end Bounded

end WealthPreference
