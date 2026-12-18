import WealthPreference.TcBound
import WealthPreference.Properties

/-!
# Asymptotic marginal propensities to consume (Section 4)

* `mpc_ub_n` (**Lemma `lem:mpc_ub_n`**): for `δ ≥ γ`, `limsup c*(w,z)/w ≤ (Fⁿ1)(z)^{-1/γ}`.
* `thm_MPC0_i` (**Theorem `thm:MPC0`**, first part): for `δ < γ`, `c*(w,z)/w → 0` and
  `c*(w,z) ≤ B w^{δ/γ}` for `w ≥ 1`.
* `thm_MPC1` (**Theorem `thm:MPC1`**, `δ = γ`): `c*(w,z)/w → x₁*(z)^{-1/γ}`.
* `thm_MPC2` (**Theorem `thm:MPC2`**, `δ > γ`): `c*(w,z)/w → x₂*(z)^{-1/γ}`.

Throughout, `cs` is the fixed point `c*` of `T` in `𝒞` (Theorem `thm:existence`).
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Matrix

set_option linter.unusedSectionVars false

namespace WealthPreference

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z] {M : Model Z} {γ δ ψ : ℝ}

open Model

/-! ### Generalities on time iteration from `c₀(w,z) = w` -/

/-- The maximal policy `c₀(w,z) = w` is in `𝒞`. -/
lemma InC_id : InC M (fun w _ => w) :=
  ⟨fun _ => monotone_id, fun _ _ hw => hw, fun _ _ => le_rfl, fun _ => continuousOn_id,
    ⟨0, fun w z _ => by simp⟩⟩

lemma MPCle.mono {c d : ℝ → Z → ℝ} {z : Z} {a : ℝ} (h : MPCle c z a)
    (hdc : ∀ w, 0 < w → d w z ≤ c w z) : MPCle d z a := fun ε hε => by
  filter_upwards [h ε hε, eventually_gt_atTop 0] with w hw hw0 using (hdc w hw0).trans hw

lemma MPCge.mono {c d : ℝ → Z → ℝ} {z : Z} {a : ℝ} (h : MPCge c z a)
    (hcd : ∀ w, 0 < w → c w z ≤ d w z) : MPCge d z a := fun ε hε => by
  filter_upwards [h ε hε, eventually_gt_atTop 0] with w hw hw0 using hw.trans (hcd w hw0)

lemma MPCle.of_le {c : ℝ → Z → ℝ} {z : Z} {a b : ℝ} (h : MPCle c z a) (hab : a ≤ b) :
    MPCle c z b := fun ε hε => by
  filter_upwards [h ε hε, eventually_gt_atTop 0] with w hw hw0 using hw.trans (by nlinarith)

lemma MPCge.of_le {c : ℝ → Z → ℝ} {z : Z} {a b : ℝ} (h : MPCge c z a) (hba : b ≤ a) :
    MPCge c z b := fun ε hε => by
  filter_upwards [h ε hε, eventually_gt_atTop 0] with w hw hw0 using le_trans (by nlinarith) hw

/-- If `MPCle c z a_n` for all `n` and `a_n → a`, then `MPCle c z a`. -/
lemma MPCle_of_tendsto_bound {c : ℝ → Z → ℝ} {z : Z} {a : ℕ → ℝ} {L : ℝ}
    (h : ∀ n, MPCle c z (a n)) (ha : Tendsto a atTop (𝓝 L)) : MPCle c z L := fun ε hε => by
  obtain ⟨n, hn⟩ := (ha.eventually (gt_mem_nhds (show L < L + ε / 2 by linarith))).exists
  filter_upwards [h n (ε / 2) (by linarith), eventually_gt_atTop 0] with w hw hw0
  exact hw.trans (by nlinarith)

/-- If `MPCge c z a_n` for all `n` and `a_n → a`, then `MPCge c z a`. -/
lemma MPCge_of_tendsto_bound {c : ℝ → Z → ℝ} {z : Z} {a : ℕ → ℝ} {L : ℝ}
    (h : ∀ n, MPCge c z (a n)) (ha : Tendsto a atTop (𝓝 L)) : MPCge c z L := fun ε hε => by
  obtain ⟨n, hn⟩ := (ha.eventually (lt_mem_nhds (show L - ε / 2 < L by linarith))).exists
  filter_upwards [h n (ε / 2) (by linarith), eventually_gt_atTop 0] with w hw hw0
  exact le_trans (by nlinarith) hw

section Iterates

variable (hA : Asm2i M) {cs : ℝ → Z → ℝ} (hcs : InC M cs) (hfix : M.T cs = cs)
include hA hcs hfix

/-- `c* ≤ Tⁿ c` whenever `c* ≤ c` (monotonicity of `T`). -/
lemma fixed_le_iterate {c : ℝ → Z → ℝ} (hc : InC M c) (hle : ∀ w z, 0 < w → cs w z ≤ c w z)
    (n : ℕ) : ∀ w z, 0 < w → cs w z ≤ (M.T^[n] c) w z := by
  induction n with
  | zero => exact hle
  | succ n ih =>
    intro w z _
    rw [Function.iterate_succ_apply']
    have := T_monotone hA hcs (T_iterate_mem hA hc n) ih w z
    rwa [hfix] at this

/-- Passing a lower bound on `Tⁿ c` to the limit `c*`. -/
lemma le_fixed_of_iterate {c : ℝ → Z → ℝ} (hc : InC M c) {d : ℝ → ℝ} {z : Z}
    (hd : ∀ w, 0 < w → 0 < d w) (h : ∀ n w, 0 < w → d w ≤ (M.T^[n] c) w z) :
    ∀ w, 0 < w → d w ≤ cs w z := by
  intro w hw
  refine le_of_up_le (M := M) (hcs.pos w z hw) (hd w hw) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := thm_existence_ii hA hcs hfix hc ε hε
  have h1 := hN N le_rfl w z hw
  have h2 : M.up ((M.T^[N] c) w z) ≤ M.up (d w) :=
    up_le_up (hd w hw) (h N w hw)
  linarith [(abs_le.1 h1).1]

end Iterates

/-! ### Lemma `lem:mpc_ub_n` -/

section UB

variable (hA : Asm2i M) (hP : PowerUtil M γ δ ψ) {cs : ℝ → Z → ℝ} (hcs : InC M cs)
  (hfix : M.T cs = cs)
include hA hP hcs hfix

lemma one_le_iterate_F (k : ℕ) (z : Z) : 1 ≤ ((M.F γ δ ψ)^[k] 1) z := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact one_le_Fmap hP.γ_pos (Kneg_nonneg γ) (fun z => bF_nonneg hP.ψ_nonneg z) _
      (iterate_Fmap_nonneg hP.γ_pos (Kneg_nonneg γ) (fun z => bF_nonneg hP.ψ_nonneg z)
        (fun _ => zero_le_one) k) z

/-- **Lemma `lem:mpc_ub_n`** (`δ ≥ γ`). With `x_n = Fⁿ 1`,
`limsup_{w→∞} c*(w,z)/w ≤ x_n(z)^{-1/γ}` for every `n`. -/
theorem mpc_ub_n (hγδ : γ ≤ δ) (hK : IntK M γ) (n : ℕ) (z : Z) :
    MPCle cs z (((M.F γ δ ψ)^[n] 1) z ^ (-γ⁻¹)) := by
  set c₀ : ℝ → Z → ℝ := fun w _ => w
  have hc₀ : InC M c₀ := InC_id
  -- `MPCle (Tⁿ c₀) z (x_n(z)^{-1/γ})` by `lem:Tc_bd` (i).
  have hn : ∀ n, ∀ z, MPCle (M.T^[n] c₀) z (((M.F γ δ ψ)^[n] 1) z ^ (-γ⁻¹)) := by
    intro n
    induction n with
    | zero =>
      intro z ε hε
      filter_upwards [eventually_gt_atTop 0] with w hw
      simp only [Function.iterate_zero, id, Pi.one_apply, Real.one_rpow, c₀]
      nlinarith
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Tc_bd_ub hA hP (T_iterate_mem hA hc₀ n) hγδ hK
        (fun z => lt_of_lt_of_le one_pos (one_le_iterate_F hA hP hcs hfix n z)) ih z
  exact (hn n z).mono fun w hw => fixed_le_iterate hA hcs hfix hc₀
    (fun w z _ => hcs.le w z) n w z hw

end UB

/-! ### Theorem `thm:MPC0`, first part (`δ < γ`) -/

section MPC0

variable (hA : Asm2i M) (hP : PowerUtil M γ δ ψ) {cs : ℝ → Z → ℝ} (hcs : InC M cs)
  (hfix : M.T cs = cs)
include hA hP hcs hfix

/-- **Theorem `thm:MPC0`**, eq. (MPC0_and_speed_conv). If `δ < γ`, `ψ > 0` and
`P_z(β̂R̂ > 0) > 0` for all `z`, then `c*(w,z)/w → 0` and `c*(w,z) ≤ B w^{δ/γ}` for `w ≥ 1`
(so `limsup c*(w,z)/w^{δ/γ} < ∞`). -/
theorem thm_MPC0_i (hδγ : δ < γ) (hψ : 0 < ψ) (hpos : ∀ z, M.Q z {q | 0 < sβ q * sR q} ≠ 0)
    (z : Z) : Tendsto (fun w => cs w z / w) atTop (𝓝 0) ∧
      ∃ B, ∀ w, 1 ≤ w → cs w z ≤ B * w ^ (δ / γ) := by
  have hγ := hP.γ_pos
  have hδ := hP.δ_pos
  refine ⟨tendsto_of_MPCle_MPCge ?_ ?_, ?_⟩
  · have := Tc_bd_zero hA hP hcs hδγ hψ z (hpos z)
    rwa [hfix] at this
  · intro ε hε
    filter_upwards [eventually_gt_atTop 0] with w hw
    have := hcs.pos w z hw; nlinarith
  -- The bound `c* ≤ d^{-1/γ} w^{δ/γ}` with `d = ψ E_z β̂R̂(R̂ + Ŷ)^{-δ}`.
  set φ : Z × ℝ × ℝ × ℝ → ℝ := fun q => sβ q * sR q * (sR q + sY q) ^ (-δ)
  have hφm : Measurable φ :=
    ((measurable_fst.comp measurable_snd).mul (measurable_fst.comp (measurable_snd.comp
      measurable_snd))).mul (((measurable_fst.comp (measurable_snd.comp measurable_snd)).add
      (measurable_snd.comp (measurable_snd.comp measurable_snd))).pow_const _)
  have hφ0 : ∀ᵐ q ∂(M.Q z), 0 ≤ φ q := by
    filter_upwards [ae_good (M := M) z] with q hq
    exact mul_nonneg (mul_nonneg hq.1 hq.2.1) (Real.rpow_nonneg (by linarith [hq.2.1, hq.2.2]) _)
  have hφi : Integrable φ (M.Q z) := by
    refine Integrable.mono' ((hA.int_βRvp z).const_mul ψ⁻¹) hφm.aestronglyMeasurable ?_
    filter_upwards [ae_good (M := M) z] with q hq
    have hβR := mul_nonneg hq.1 hq.2.1
    rw [Real.norm_of_nonneg (mul_nonneg hβR (Real.rpow_nonneg (by linarith [hq.2.1, hq.2.2]) _)),
      hP.vp_eq _ hq.2.2]
    have : (sR q + sY q) ^ (-δ) ≤ sY q ^ (-δ) :=
      Real.rpow_le_rpow_of_nonpos hq.2.2 (by linarith [hq.2.1]) (by linarith)
    calc φ q = sβ q * sR q * (sR q + sY q) ^ (-δ) := rfl
      _ ≤ sβ q * sR q * sY q ^ (-δ) := mul_le_mul_of_nonneg_left this hβR
      _ = ψ⁻¹ * (sβ q * sR q * (ψ * sY q ^ (-δ))) := by field_simp
  set d := ψ * ∫ q, φ q ∂(M.Q z)
  have hd : 0 < d := by
    refine mul_pos hψ ?_
    rw [integral_pos_iff_support_of_nonneg_ae hφ0 hφi]
    refine lt_of_lt_of_le (pos_iff_ne_zero.2 (hpos z)) (measure_mono_ae ?_)
    filter_upwards [ae_good (M := M) z] with q hq hqpos
    simp only [Function.mem_support, φ]
    exact (mul_pos hqpos (Real.rpow_pos_of_pos (by linarith [hq.2.1, hq.2.2]) _)).ne'
  refine ⟨d ^ (-γ⁻¹), fun w hw1 => ?_⟩
  have hw : 0 < w := by linarith
  set ξ := cs w z
  have hξ : 0 < ξ := hcs.pos w z hw
  have hξw : ξ ≤ w := hcs.le w z
  -- `ξ^{-γ} = u'(ξ) ≥ g(w - ξ) ≥ w^{-δ} d`.
  have hg : w ^ (-δ) * d ≤ M.g cs z (w - ξ) := by
    have h1 := hfix ▸ g_le_up_T hA hcs z hw
    obtain ⟨K, hK⟩ := hcs.bdd
    unfold g
    rw [show w ^ (-δ) * d = ∫ q, w ^ (-δ) * ψ * φ q ∂(M.Q z) by
      rw [integral_const_mul]; simp only [d]; ring]
    refine integral_mono_ae ((hφi.const_mul _)) (integrand_integrable hA hcs (by linarith) z) ?_
    filter_upwards [ae_good (M := M) z] with q hq
    have hS : 0 ≤ w - ξ := by linarith
    have hŵ := nextW_pos hq hS
    have hle : nextW q (w - ξ) ≤ w * (sR q + sY q) := by
      simp only [nextW]
      have := mul_le_mul_of_nonneg_left (show w - ξ ≤ w by linarith) hq.2.1
      nlinarith [hq.2.2]
    have hv : ψ * (w * (sR q + sY q)) ^ (-δ) ≤ M.vp (nextW q (w - ξ)) := by
      rw [← hP.vp_eq _ (by nlinarith [hq.2.1, hq.2.2])]
      exact vp_le_vp hŵ hle
    have hu : 0 ≤ M.up (cs (nextW q (w - ξ)) (sz q)) := (M.up_pos _ (hcs.pos _ _ hŵ)).le
    have hβR := mul_nonneg hq.1 hq.2.1
    simp only [integrand, φ]
    rw [Real.mul_rpow hw.le (by linarith [hq.2.1, hq.2.2])] at hv
    calc w ^ (-δ) * ψ * (sβ q * sR q * (sR q + sY q) ^ (-δ))
        = sβ q * sR q * (ψ * (w ^ (-δ) * (sR q + sY q) ^ (-δ))) := by ring
      _ ≤ sβ q * sR q * (M.up (cs (nextW q (w - ξ)) (sz q)) + M.vp (nextW q (w - ξ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hβR
  have hup : w ^ (-δ) * d ≤ ξ ^ (-γ) := by
    rw [← hP.up_eq _ hξ]
    calc w ^ (-δ) * d ≤ M.g cs z (w - ξ) := hg
      _ ≤ M.up (M.T cs w z) := g_le_up_T hA hcs z hw |>.trans_eq' (by rw [hfix])
      _ = M.up ξ := by rw [hfix]
  -- Invert: `ξ ≤ (w^{-δ} d)^{-1/γ} = d^{-1/γ} w^{δ/γ}`.
  have hX : 0 < w ^ (-δ) * d := mul_pos (Real.rpow_pos_of_pos hw _) hd
  have h1 : ξ = (ξ ^ (-γ)) ^ (-γ⁻¹) := by
    rw [← Real.rpow_mul hξ.le, neg_mul_neg, mul_inv_cancel₀ hγ.ne', Real.rpow_one]
  have h2 : (ξ ^ (-γ)) ^ (-γ⁻¹) ≤ (w ^ (-δ) * d) ^ (-γ⁻¹) :=
    Real.rpow_le_rpow_of_nonpos hX hup (by simp [hγ.le])
  have h3 : (w ^ (-δ) * d) ^ (-γ⁻¹) = d ^ (-γ⁻¹) * w ^ (δ / γ) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hw.le _) hd.le, ← Real.rpow_mul hw.le, neg_mul_neg,
      div_eq_mul_inv, mul_comm]
  rw [h1]; linarith

end MPC0

/-! ### Theorem `thm:MPC1` (`δ = γ`) -/

section MPC1

variable (hA : Asm2i M) (hP : PowerUtil M γ γ ψ) {cs : ℝ → Z → ℝ} (hcs : InC M cs)
  (hfix : M.T cs = cs)
include hA hP hcs hfix

/-- The invariant set `𝒞₁ = {c ≥ c̄ w}` of the proof of Theorem `thm:MPC1`:
if `c(w,ẑ) ≥ x*(ẑ)^{-1/γ} w` for all `ẑ`, then `(Tc)(w,z) ≥ x*(z)^{-1/γ} w`. -/
lemma T_ge_of_ge (hK : IntK M γ) {xs : Z → ℝ} (hxs0 : 0 ≤ xs) (hxs : M.F γ γ ψ xs = xs)
    {c : ℝ → Z → ℝ} (hc : InC M c) (hcx : ∀ w z, 0 < w → xs z ^ (-γ⁻¹) * w ≤ c w z)
    (z : Z) {w : ℝ} (hw : 0 < w) : xs z ^ (-γ⁻¹) * w ≤ M.T c w z := by
  have hγ := hP.γ_pos
  have hb : 0 ≤ M.bF γ γ ψ := fun z => bF_nonneg hP.ψ_nonneg z
  set t := (M.Kneg γ *ᵥ xs + M.bF γ γ ψ) z
  have hKe : (M.Kneg γ *ᵥ fun z' => xs z' + ψ) z = t := by
    have := Kneg_add_eq (M := M) (γ := γ) (δ := γ) (ψ := ψ) xs z
    simp only [↓reduceIte] at this; exact this
  have ht0 : 0 ≤ t := by
    rw [← hKe]; exact mulVec_nonneg (Kneg_nonneg γ)
      (fun z' => add_nonneg (hxs0 z') hP.ψ_nonneg) z
  have hcb : xs z ^ (-γ⁻¹) = (1 + t ^ γ⁻¹)⁻¹ := by
    rw [← phi_rpow_neg_inv hγ ht0]
    congr 1
    exact (congrFun hxs z).symm
  set cb := xs z ^ (-γ⁻¹)
  have hpos := one_add_rpow_pos hγ ht0
  have hcb0 : 0 < cb := by rw [hcb]; exact inv_pos.2 hpos
  have hcb1 : cb ≤ 1 := by
    rw [hcb]; exact inv_le_one_of_one_le₀ (by linarith [Real.rpow_nonneg ht0 γ⁻¹])
  obtain ⟨K, hK'⟩ := hc.bdd
  by_contra hlt
  simp only [not_le] at hlt
  set ξ := M.T c w z
  have hξ := (T_spec hA hc z hw).1
  have hξw : ξ < w := lt_of_lt_of_le hlt (by nlinarith)
  have heul := T_euler_interior hA hc z hw hξw
  have hS : 0 ≤ w - ξ := by linarith
  rcases eq_or_lt_of_le hcb1 with h1 | h1
  · -- `c̄(z) = 1`: then `t = 0`, so `β̂R̂ = 0` a.s. and `g = 0`, contradicting `u'(ξ) > 0`.
    have ht : t = 0 := by
      have : (1 + t ^ γ⁻¹)⁻¹ = 1 := by rw [← hcb]; exact h1
      have h2 : t ^ γ⁻¹ = 0 := by
        have := inv_eq_one.1 this; linarith
      exact (Real.rpow_eq_zero ht0 (inv_ne_zero hγ.ne')).1 h2
    have hint : ∫ q, sβ q * sR q * sR q ^ (-γ) * (xs (sz q) + ψ) ∂(M.Q z) = 0 := by
      rw [Model.Kneg] at hKe
      rw [integral_mul_apply_eq_mulVec z (hK z) (fun z' => xs z' + ψ), hKe, ht]
    have hae : ∀ᵐ q ∂(M.Q z), sβ q * sR q * sR q ^ (-γ) * (xs (sz q) + ψ) = 0 := by
      refine (integral_eq_zero_iff_of_nonneg_ae ?_
        (integrable_mul_apply (hK z) (fun z' => xs z' + ψ))).1 hint
      filter_upwards [ae_good (M := M) z] with q hq
      exact mul_nonneg (mul_nonneg (mul_nonneg hq.1 hq.2.1) (Real.rpow_nonneg hq.2.1 _))
        (add_nonneg (hxs0 _) hP.ψ_nonneg)
    have hg0 : M.g c z (w - ξ) = 0 := by
      unfold g
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae, ae_good (M := M) z] with q hq hgood
      have hx1 : 0 < xs (sz q) + ψ := by
        have : 1 ≤ xs (sz q) := by
          rw [← hxs]; exact one_le_Fmap hγ (Kneg_nonneg γ) hb xs hxs0 _
        linarith [hP.ψ_nonneg]
      have hβR : sβ q * sR q = 0 := by
        rcases mul_eq_zero.1 hq with h | h
        · rcases mul_eq_zero.1 h with h' | h'
          · exact h'
          · rw [(Real.rpow_eq_zero hgood.2.1 (by linarith)).1 h', mul_zero]
        · linarith
      simp [integrand, hβR]
    rw [hg0] at heul
    exact absurd heul (M.up_pos ξ hξ.1).ne'
  · -- `c̄(z) < 1`: the Euler equation and `c ≥ c̄ w` give `ξ^{-γ} ≤ (c̄ w)^{-γ}`.
    have hs : 0 < 1 - cb := by linarith
    have hkey : t * ((1 - cb) * w) ^ (-γ) = (cb * w) ^ (-γ) := by
      -- `t = ((1 - c̄)/c̄)^γ`.
      have htc : t ^ γ⁻¹ = (1 - cb) / cb := by
        rw [hcb]; field_simp; ring
      have ht : t = ((1 - cb) / cb) ^ γ := by
        rw [← htc, Real.rpow_inv_rpow ht0 hγ.ne']
      rw [ht, Real.div_rpow hs.le hcb0.le, Real.mul_rpow hs.le hw.le, Real.mul_rpow hcb0.le hw.le,
        Real.rpow_neg hs.le, Real.rpow_neg hcb0.le]
      have h1 : 0 < (1 - cb) ^ γ := Real.rpow_pos_of_pos hs _
      have h2 : 0 < cb ^ γ := Real.rpow_pos_of_pos hcb0 _
      field_simp
    have hbound : M.g c z (w - ξ) ≤ (cb * w) ^ (-γ) := by
      rw [← hkey, ← hKe, Model.Kneg, ← integral_mul_apply_eq_mulVec z (hK z), ← integral_mul_const]
      unfold g
      refine integral_mono_ae (integrand_integrable hA hc hS z)
        ((integrable_mul_apply (hK z) (fun z' => xs z' + ψ)).mul_const _) ?_
      filter_upwards [ae_good (M := M) z] with q hq
      rw [integrand_eq hP hc hq hS]
      rcases eq_or_lt_of_le hq.2.1 with hR0 | hR0
      · rw [← hR0]; simp
      have hβR := mul_nonneg hq.1 hq.2.1
      have hŵ := nextW_pos hq hS
      have hlow : sR q * ((1 - cb) * w) ≤ nextW q (w - ξ) := by
        simp only [nextW]
        have : (1 - cb) * w ≤ w - ξ := by nlinarith
        nlinarith [hq.2.2]
      have hlow0 : 0 < sR q * ((1 - cb) * w) := by positivity
      -- `c(ŵ,Ẑ)^{-γ} ≤ x*(Ẑ) ŵ^{-γ}`.
      have hcx' := hcx _ (sz q) hŵ
      have hxz : 0 < xs (sz q) := by
        have : 1 ≤ xs (sz q) := by
          rw [← hxs]; exact one_le_Fmap hγ (Kneg_nonneg γ) hb xs hxs0 _
        linarith
      have hc1 : c (nextW q (w - ξ)) (sz q) ^ (-γ) ≤ xs (sz q) * nextW q (w - ξ) ^ (-γ) := by
        have := Real.rpow_le_rpow_of_nonpos (mul_pos (Real.rpow_pos_of_pos hxz _) hŵ) hcx'
          (by linarith : -γ ≤ 0)
        rwa [Real.mul_rpow (Real.rpow_pos_of_pos hxz _).le hŵ.le, ← Real.rpow_mul hxz.le,
          neg_mul_neg, inv_mul_cancel₀ hγ.ne', Real.rpow_one] at this
      have hŵγ : nextW q (w - ξ) ^ (-γ) ≤ sR q ^ (-γ) * ((1 - cb) * w) ^ (-γ) := by
        rw [← Real.mul_rpow hq.2.1 (by positivity)]
        exact Real.rpow_le_rpow_of_nonpos hlow0 hlow (by linarith)
      have hsum : c (nextW q (w - ξ)) (sz q) ^ (-γ) + ψ * nextW q (w - ξ) ^ (-γ) ≤
          (xs (sz q) + ψ) * (sR q ^ (-γ) * ((1 - cb) * w) ^ (-γ)) := by
        have := mul_le_mul_of_nonneg_left hŵγ hP.ψ_nonneg
        have := mul_le_mul_of_nonneg_left hŵγ hxz.le
        nlinarith
      calc sβ q * sR q * (c (nextW q (w - ξ)) (sz q) ^ (-γ) + ψ * nextW q (w - ξ) ^ (-γ))
          ≤ sβ q * sR q * ((xs (sz q) + ψ) * (sR q ^ (-γ) * ((1 - cb) * w) ^ (-γ))) :=
            mul_le_mul_of_nonneg_left hsum hβR
        _ = sβ q * sR q * sR q ^ (-γ) * (xs (sz q) + ψ) * ((1 - cb) * w) ^ (-γ) := by ring
    have hcbw : 0 < cb * w := mul_pos hcb0 hw
    have h2 : M.up ξ ≤ M.up (cb * w) := by
      rw [heul, hP.up_eq _ hcbw]; exact hbound
    exact absurd (le_of_up_le hξ.1 hcbw h2) (not_le.2 hlt)

/-- **Theorem `thm:MPC1`.** If `δ = γ` (`u = p(·; γ)`, `v = ψ p(·; γ)` with `ψ ≥ 0`) and
`r(K(1-γ)) < 1`, then `F` has a unique fixed point `x₁* ∈ [1, ∞)^Z` and
`c*(w,z)/w → x₁*(z)^{-1/γ}` for all `z`. -/
theorem thm_MPC1 (hK : IntK M γ) (hspec : specRad (M.Kneg γ) < 1) :
    ∃ xs : Z → ℝ, (∀ z, 1 ≤ xs z) ∧ M.F γ γ ψ xs = xs ∧
      (∀ x, 0 ≤ x → M.F γ γ ψ x = x → x = xs) ∧
      ∀ z, Tendsto (fun w => cs w z / w) atTop (𝓝 (xs z ^ (-γ⁻¹))) := by
  have hγ := hP.γ_pos
  have hb : 0 ≤ M.bF γ γ ψ := fun z => bF_nonneg hP.ψ_nonneg z
  obtain ⟨xs, hxs0, hxs1, hFxs, huniq, hconv⟩ :=
    lem_F_iter_i hγ (Kneg_nonneg γ) hb (geomDecay_of_specRad hspec)
  refine ⟨xs, hxs1, hFxs, huniq, fun z => tendsto_of_MPCle_MPCge ?_ ?_⟩
  · -- Upper bound: `lem:mpc_ub_n` and `Fⁿ 1 → x*`.
    refine MPCle_of_tendsto_bound (fun n => mpc_ub_n hA hP hcs hfix le_rfl hK n z) ?_
    have := (tendsto_pi_nhds.1 (hconv 1 (fun _ => zero_le_one))) z
    exact this.rpow_const (Or.inl (lt_of_lt_of_le one_pos (hxs1 z)).ne')
  · -- Lower bound: `c* ≥ c̄ w` by invariance of `𝒞₁`.
    set c₀ : ℝ → Z → ℝ := fun w _ => w
    have hc₀ : InC M c₀ := InC_id
    have hinv : ∀ n, ∀ w z, 0 < w → xs z ^ (-γ⁻¹) * w ≤ (M.T^[n] c₀) w z := by
      intro n
      induction n with
      | zero =>
        intro w z hw
        have : xs z ^ (-γ⁻¹) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (hxs1 z) (by simp [hγ.le])
        simp only [Function.iterate_zero, id, c₀]; nlinarith
      | succ n ih =>
        intro w z hw
        rw [Function.iterate_succ_apply']
        exact T_ge_of_ge hA hP hcs hfix hK hxs0 hFxs (T_iterate_mem hA hc₀ n) ih z hw
    have hge := le_fixed_of_iterate hA hcs hfix hc₀
      (d := fun w => xs z ^ (-γ⁻¹) * w) (z := z)
      (fun w hw => mul_pos (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (hxs1 z)) _) hw)
      (fun n w hw => hinv n w z hw)
    intro ε hε
    filter_upwards [eventually_gt_atTop 0] with w hw
    nlinarith [hge w hw]

end MPC1

/-! ### Theorem `thm:MPC2` (`δ > γ`) -/

namespace Model

/-- The same model with marginal utility of wealth `ψ₁ w^{-γ}`. -/
noncomputable def withPowerVp (M : Model Z) {γ ψ₁ : ℝ} (hγ : 0 < γ) (hψ₁ : 0 ≤ ψ₁) : Model Z :=
  { M with
    vp := fun w => ψ₁ * w ^ (-γ)
    vp_meas := measurable_const.mul (measurable_id.pow_const _)
    vp_nonneg := fun x hx => mul_nonneg hψ₁ (Real.rpow_nonneg hx.le _)
    vp_anti := fun x hx y _ hxy => mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hx hxy (by linarith)) hψ₁
    vp_cont := continuousOn_const.mul fun x hx =>
      (Real.continuousAt_rpow_const x (-γ) (Or.inl (ne_of_gt hx))).continuousWithinAt }

end Model

section MPC2

variable {cs : ℝ → Z → ℝ}

lemma iterate_le_fixed (hA : Asm2i M) (hcs : InC M cs) (hfix : M.T cs = cs) {c : ℝ → Z → ℝ}
    (hc : InC M c) (hle : ∀ w z, 0 < w → c w z ≤ cs w z) (n : ℕ) :
    ∀ w z, 0 < w → (M.T^[n] c) w z ≤ cs w z := by
  induction n with
  | zero => exact hle
  | succ n ih =>
    intro w z _
    rw [Function.iterate_succ_apply']
    have := T_monotone hA (T_iterate_mem hA hc n) hcs ih w z
    rwa [hfix] at this

/-- **Theorem `thm:MPC2`.** Suppose `δ > γ`, `r(K(1-γ)) < 1`, and Assumption `asmp:RYmin`:
`R̂ ∈ {0} ∪ [m₁, ∞)` and `Ŷ ≥ m₂` a.s. Then `F` has a unique fixed point `x₂* ∈ [1, ∞)^Z` and
`c*(w,z)/w → x₂*(z)^{-1/γ}` for all `z`. -/
theorem thm_MPC2 (hA : Asm2i M) (hP : PowerUtil M γ δ ψ) (hγδ : γ < δ) (hK : IntK M γ)
    (hspec : specRad (M.Kneg γ) < 1) {m₁ m₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (hR : ∀ z, ∀ᵐ q ∂(M.Q z), sR q = 0 ∨ m₁ ≤ sR q) (hY : ∀ z, ∀ᵐ q ∂(M.Q z), m₂ ≤ sY q)
    (hcs : InC M cs) (hfix : M.T cs = cs) :
    ∃ xs : Z → ℝ, (∀ z, 1 ≤ xs z) ∧ M.F γ δ ψ xs = xs ∧
      (∀ x, 0 ≤ x → M.F γ δ ψ x = x → x = xs) ∧
      ∀ z, Tendsto (fun w => cs w z / w) atTop (𝓝 (xs z ^ (-γ⁻¹))) := by
  have hγ := hP.γ_pos
  have hb : 0 ≤ M.bF γ δ ψ := fun z => bF_nonneg hP.ψ_nonneg z
  obtain ⟨xs, hxs0, hxs1, hFxs, huniq, hconv⟩ :=
    lem_F_iter_i hγ (Kneg_nonneg γ) hb (geomDecay_of_specRad hspec)
  refine ⟨xs, hxs1, hFxs, huniq, fun z => tendsto_of_MPCle_MPCge ?_ ?_⟩
  · refine MPCle_of_tendsto_bound (fun n => mpc_ub_n hA hP hcs hfix hγδ.le hK n z) ?_
    have := (tendsto_pi_nhds.1 (hconv 1 (fun _ => zero_le_one))) z
    exact this.rpow_const (Or.inl (lt_of_lt_of_le one_pos (hxs1 z)).ne')
  -- Lower bound. The comparison model `M₁` with `v₁(w) = ψ m₂^{γ-δ} p(w; γ)`.
  set ψ₁ := ψ * m₂ ^ (γ - δ)
  have hψ₁ : 0 ≤ ψ₁ := mul_nonneg hP.ψ_nonneg (Real.rpow_nonneg hm₂.le _)
  set M₁ := M.withPowerVp hγ hψ₁
  have hP₁ : PowerUtil M₁ γ γ ψ₁ := ⟨hγ, hγ, hψ₁, hP.up_eq, fun _ _ => rfl⟩
  have hA₁ : Asm2i M₁ := by
    refine ⟨hA.int_βR, hA.int_βRup, fun z => ?_, hA.spec⟩
    refine ((hA.int_βRup z).const_mul ψ₁).congr ?_
    filter_upwards [ae_good (M := M) z] with q hq
    show ψ₁ * (sβ q * sR q * M.up (sY q)) = sβ q * sR q * (ψ₁ * sY q ^ (-γ))
    rw [hP.up_eq _ hq.2.2]; ring
  obtain ⟨c₁, hc₁, hfix₁⟩ := exists_fixedPoint hA₁
  obtain ⟨x₁, hx₁1, hFx₁, -, hlim₁⟩ := thm_MPC1 hA₁ hP₁ hc₁ hfix₁ hK hspec
  have hc₁M : InC M c₁ := InC.of_up_eq (M₁ := M₁) (M₂ := M) rfl hc₁
  -- `c₁* ≤ c*` by Proposition `prop:monotone_Yv`.
  set dup : Z × ℝ × ℝ × ℝ → Z × ℝ × ℝ × ℝ × ℝ := fun q => (q.1, q.2.1, q.2.2.1, q.2.2.2, q.2.2.2)
  have hdup : Measurable dup :=
    measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
      ((measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        ((measurable_snd.comp (measurable_snd.comp measurable_snd)).prodMk
          (measurable_snd.comp (measurable_snd.comp measurable_snd)))))
  have hmap₁ : ∀ z, M₁.Q z = ((M.Q z).map dup).map proj₁ := fun z => by
    rw [Measure.map_map measurable_proj₁ hdup]
    exact (Measure.map_id (μ := M.Q z)).symm
  have hmap₂ : ∀ z, M.Q z = ((M.Q z).map dup).map proj₂ := fun z => by
    rw [Measure.map_map measurable_proj₂ hdup]
    exact (Measure.map_id (μ := M.Q z)).symm
  have hYν : ∀ z, ∀ᵐ x ∂((M.Q z).map dup), m₂ ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ x.2.2.2.2 := by
    intro z
    have hset : MeasurableSet {x : Z × ℝ × ℝ × ℝ × ℝ | m₂ ≤ x.2.2.2.1 ∧ x.2.2.2.1 ≤ x.2.2.2.2} :=
      (measurableSet_le measurable_const (measurable_fst.comp (measurable_snd.comp
        (measurable_snd.comp measurable_snd)))).inter
        (measurableSet_le (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp
          measurable_snd))) (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
          measurable_snd))))
    rw [ae_map_iff hdup.aemeasurable hset]
    filter_upwards [hY z] with q hq using ⟨hq, le_rfl⟩
  have hv : ∀ x, 0 < x → m₂ ≤ x → M.vp x ≤ M₁.vp x := by
    intro x hx hmx
    show M.vp x ≤ ψ₁ * x ^ (-γ)
    rw [hP.vp_eq _ hx]
    have h1 : x ^ (-δ) = x ^ (γ - δ) * x ^ (-γ) := by
      rw [← Real.rpow_add hx]; ring_nf
    have h2 : x ^ (γ - δ) ≤ m₂ ^ (γ - δ) := Real.rpow_le_rpow_of_nonpos hm₂ hmx (by linarith)
    rw [h1]
    have := mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hx.le (-γ))
    calc ψ * (x ^ (γ - δ) * x ^ (-γ)) ≤ ψ * (m₂ ^ (γ - δ) * x ^ (-γ)) :=
          mul_le_mul_of_nonneg_left this hP.ψ_nonneg
      _ = ψ₁ * x ^ (-γ) := by simp only [ψ₁]; ring
  have hc₁cs : ∀ w z, 0 < w → c₁ w z ≤ cs w z :=
    prop_monotone_Yv hA₁ hA rfl (fun z => (M.Q z).map dup) hmap₁ hmap₂ hYν hv hc₁ hfix₁ hcs hfix
  -- `Tⁿ c₁*` has asymptotic MPC `x_n^{-1/γ}` with `x_n = Fⁿ x₁* → x₂*` (eq. (Tc_lim)).
  have hx₁F : M.F γ δ ψ = Fmap γ (M.Kneg γ) (M.bF γ δ ψ) := rfl
  have hiter : ∀ n z, Tendsto (fun w => (M.T^[n] c₁) w z / w) atTop
      (𝓝 (((M.F γ δ ψ)^[n] x₁) z ^ (-γ⁻¹))) := by
    intro n
    induction n with
    | zero => exact hlim₁
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hpos : ∀ z, 0 < ((M.F γ δ ψ)^[n] x₁) z := fun z => by
        cases n with
        | zero => exact lt_of_lt_of_le one_pos (hx₁1 z)
        | succ k =>
          rw [Function.iterate_succ_apply']
          exact lt_of_lt_of_le one_pos (one_le_Fmap hγ (Kneg_nonneg γ) hb _
            (iterate_Fmap_nonneg hγ (Kneg_nonneg γ) hb
              (fun z => le_trans zero_le_one (hx₁1 z)) k) z)
      exact Tc_lim hA hP (T_iterate_mem hA hc₁M n) hγδ.le hK hm₁ hR hpos ih z
  have hge : ∀ n, MPCge cs z (((M.F γ δ ψ)^[n] x₁) z ^ (-γ⁻¹)) := fun n =>
    (MPCge_of_tendsto (hiter n z)).mono fun w hw =>
      iterate_le_fixed hA hcs hfix hc₁M hc₁cs n w z hw
  refine MPCge_of_tendsto_bound hge ?_
  have := (tendsto_pi_nhds.1 (hconv x₁ (fun z => le_trans zero_le_one (hx₁1 z)))) z
  exact this.rpow_const (Or.inl (lt_of_lt_of_le one_pos (hxs1 z)).ne')

end MPC2

end WealthPreference
