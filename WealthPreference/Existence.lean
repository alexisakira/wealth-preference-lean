import WealthPreference.Operator

/-!
# Theorem `thm:existence` (i), (ii): existence, uniqueness and computability

Under Assumption `asmp:Euler` (i):

* `T_iterate_le`: the iterated Perov bound `d(Tⁿc, Tⁿd) ≤ K(1)ⁿ d(c, d)` (Lemma `lem:Perov-os`
  (a), iterated as in Lemma `lem:Perov-Blackwell`).
* `T_iterate_le_geom`: for every `σ > r(K(1))`, `ρ(Tⁿc, Tⁿd) ≤ C σⁿ` (Gelfand's formula).
* `thm_existence_i`: `T` is a monotone self-map of `𝒞` with a unique fixed point `c*`.
* `thm_existence_ii`: for every `c ∈ 𝒞`, `ρ(Tⁿc, c*) → 0`, and for every `σ > r(K(1))` there is
  `C` with `ρ(Tⁿc, c*) ≤ C σⁿ`, i.e. `limsup ρ(Tⁿc, c*)^{1/n} ≤ r(K(1))`.

Here `ρ(c, d) = sup_{w > 0, z} |u'(c(w, z)) - u'(d(w, z))|` (eq. (rho_metric)); bounds on `ρ`
are stated pointwise. Completeness of `(𝒞, ρ)` (Lemma `lem:metric`) is used only to build the
limit of `Tⁿc₀`, and is carried out inline in `exists_fixedPoint`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Matrix

set_option linter.unusedSectionVars false

namespace WealthPreference

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z] {M : Model Z}

open Model

variable {c d : ℝ → Z → ℝ}

theorem T_iterate_mem (hA : Asm2i M) (hc : InC M c) (n : ℕ) : InC M (M.T^[n] c) := by
  induction n with
  | zero => exact hc
  | succ n ih => rw [Function.iterate_succ_apply']; exact T_mem hA ih

/-- **Lemma `lem:Perov-os` (a)**: if `|u'∘c - u'∘d| ≤ a` (a vector indexed by `z`), then
`|u'∘Tc - u'∘Td| ≤ K(1) a`. -/
theorem T_contraction (hA : Asm2i M) (hc : InC M c) (hd : InC M d) {a : Z → ℝ}
    (ha : ∀ z, 0 ≤ a z) (h : ∀ w z, 0 < w → |M.up (c w z) - M.up (d w z)| ≤ a z) :
    ∀ w z, 0 < w → |M.up (M.T c w z) - M.up (M.T d w z)| ≤ (M.K1 *ᵥ a) z := by
  intro w z hw
  have h1 := T_up_le hA hc hd ha (fun w z hw => by linarith [(abs_le.1 (h w z hw)).2]) w z hw
  have h2 := T_up_le hA hd hc ha (fun w z hw => by linarith [(abs_le.1 (h w z hw)).1]) w z hw
  rw [abs_le]; constructor <;> linarith

/-- Iterated Perov bound: `|u'∘Tⁿc - u'∘Tⁿd| ≤ K(1)ⁿ a`. -/
theorem T_iterate_le (hA : Asm2i M) (hc : InC M c) (hd : InC M d) {a : Z → ℝ}
    (ha : ∀ z, 0 ≤ a z) (h : ∀ w z, 0 < w → |M.up (c w z) - M.up (d w z)| ≤ a z) (n : ℕ) :
    ∀ w z, 0 < w → |M.up ((M.T^[n] c) w z) - M.up ((M.T^[n] d) w z)| ≤ ((M.K1 ^ n) *ᵥ a) z := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    intro w z hw
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ',
      ← Matrix.mulVec_mulVec]
    exact T_contraction hA (T_iterate_mem hA hc n) (T_iterate_mem hA hd n)
      (fun z => mulVec_nonneg (pow_nonneg_of_nonneg (fun i j => K1_nonneg i j) n) ha z) ih w z hw

/-- A number strictly between `r(A)` and `1`. -/
lemma exists_sigma {A : Matrix Z Z ℝ} (h : specRad A < 1) :
    ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ specRad A < ENNReal.ofReal σ := by
  obtain ⟨τ, hτ0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  have hτ1 : τ < 1 := by
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos] at h2
  refine ⟨(τ + 1) / 2, by linarith, by linarith, h1.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
  linarith

/-- Distance bound between two candidate policies. -/
lemma exists_dist_bound (hc : InC M c) (hd : InC M d) :
    ∃ δ, 0 ≤ δ ∧ ∀ w z, 0 < w → |M.up (c w z) - M.up (d w z)| ≤ δ := by
  obtain ⟨Kc, hKc⟩ := hc.bdd
  obtain ⟨Kd, hKd⟩ := hd.bdd
  refine ⟨|Kc| + |Kd|, by positivity, fun w z hw => ?_⟩
  calc |M.up (c w z) - M.up (d w z)|
      ≤ |M.up (c w z) - M.up w| + |M.up w - M.up (d w z)| := abs_sub_le _ _ _
    _ ≤ |Kc| + |Kd| := by
      rw [abs_sub_comm (M.up w)]
      exact add_le_add ((hKc w z hw).trans (le_abs_self _)) ((hKd w z hw).trans (le_abs_self _))

/-- Geometric bound: for `σ > r(K(1))`, `|u'∘Tⁿc - u'∘Tⁿd| ≤ C σⁿ δ` whenever
`|u'∘c - u'∘d| ≤ δ`. -/
theorem T_iterate_le_geom (hA : Asm2i M) {σ C : ℝ}
    (hC : ∀ k : ℕ, ∀ i, ∑ j, |(M.K1 ^ k) i j| ≤ C * σ ^ k)
    (hc : InC M c) (hd : InC M d) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ w z, 0 < w → |M.up (c w z) - M.up (d w z)| ≤ δ) (n : ℕ) :
    ∀ w z, 0 < w → |M.up ((M.T^[n] c) w z) - M.up ((M.T^[n] d) w z)| ≤ C * σ ^ n * δ := by
  intro w z hw
  refine (T_iterate_le hA hc hd (a := fun _ => δ) (fun _ => hδ) h n w z hw).trans ?_
  exact mulVec_pow_le (fun i j => K1_nonneg i j) hC (fun _ => hδ) (fun _ => le_rfl) n z

/-- Fixed points of `T` in `𝒞` are unique (Theorem `thm:existence` (i), uniqueness). -/
theorem T_fixedPoint_unique (hA : Asm2i M) (hc : InC M c) (hd : InC M d)
    (hTc : M.T c = c) (hTd : M.T d = d) : c = d := by
  obtain ⟨σ, hσ0, hσ1, hσ⟩ := exists_sigma hA.spec
  obtain ⟨C, hC0, hC⟩ := exists_rowSum_pow_le M.K1 hσ0 hσ
  obtain ⟨δ, hδ0, hδ⟩ := exists_dist_bound hc hd
  funext w z
  rcases le_or_gt w 0 with hw | hw
  · rw [← hTc, ← hTd, T_of_nonpos c z hw, T_of_nonpos d z hw]
  have hiter := fun n => T_iterate_le_geom hA hC hc hd hδ0 hδ n w z hw
  simp only [Function.iterate_fixed hTc, Function.iterate_fixed hTd] at hiter
  have hlim : Tendsto (fun n : ℕ => C * σ ^ n * δ) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hσ0.le hσ1).const_mul C).mul_const δ
  have h0 : |M.up (c w z) - M.up (d w z)| ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hiter)
  have heq : M.up (c w z) = M.up (d w z) := by have := abs_nonpos_iff.1 h0; linarith
  rcases lt_trichotomy (c w z) (d w z) with h | h | h
  · exact absurd heq (up_lt_up (hc.pos w z hw) h).ne'
  · exact h
  · exact absurd heq (up_lt_up (hd.pos w z hw) h).ne

/-- Existence of a fixed point of `T` in `𝒞`, as the limit of `Tⁿc₀` with `c₀(w, z) = w`
(the completeness argument of Lemma `lem:metric` is carried out here). -/
theorem exists_fixedPoint (hA : Asm2i M) : ∃ c, InC M c ∧ M.T c = c := by
  obtain ⟨σ, hσ0, hσ1, hσ⟩ := exists_sigma hA.spec
  obtain ⟨C, hC0, hC⟩ := exists_rowSum_pow_le M.K1 hσ0 hσ
  set c₀ : ℝ → Z → ℝ := fun w _ => w
  have hc₀ : InC M c₀ :=
    ⟨fun _ => monotone_id, fun _ _ hw => hw, fun _ _ => le_rfl, fun _ => continuousOn_id,
      ⟨0, fun w z _ => by simp [c₀]⟩⟩
  set cs : ℕ → ℝ → Z → ℝ := fun n => M.T^[n] c₀
  have hmem : ∀ n, InC M (cs n) := T_iterate_mem hA hc₀
  obtain ⟨δ₁, hδ₁0, hδ₁⟩ := exists_dist_bound (T_mem hA hc₀) hc₀
  set δ₀ := C * δ₁
  have hδ₀ : 0 ≤ δ₀ := mul_nonneg hC0 hδ₁0
  have hstep : ∀ n w z, 0 < w → |M.up (cs (n + 1) w z) - M.up (cs n w z)| ≤ δ₀ * σ ^ n := by
    intro n w z hw
    have := T_iterate_le_geom hA hC (T_mem hA hc₀) hc₀ hδ₁0 hδ₁ n w z hw
    simp only [cs, ← Function.iterate_succ_apply] at this ⊢
    rw [Function.iterate_succ_apply] at this ⊢
    calc _ ≤ C * σ ^ n * δ₁ := this
      _ = δ₀ * σ ^ n := by simp only [δ₀]; ring
  have hcauchy : ∀ w z, 0 < w → CauchySeq (fun n => M.up (cs n w z)) := fun w z hw =>
    cauchySeq_of_le_geometric σ δ₀ hσ1 fun n => by
      rw [Real.dist_eq, abs_sub_comm]; exact hstep n w z hw
  choose! L hL using fun (p : ℝ × Z) => fun (hp : 0 < p.1) => cauchySeq_tendsto_of_complete
    (hcauchy p.1 p.2 hp)
  have hLlim : ∀ w z, 0 < w → Tendsto (fun n => M.up (cs n w z)) atTop (𝓝 (L (w, z))) :=
    fun w z hw => hL (w, z) hw
  have hLdist : ∀ n w z, 0 < w → |M.up (cs n w z) - L (w, z)| ≤ δ₀ * σ ^ n / (1 - σ) :=
    fun n w z hw => by
      have := dist_le_of_le_geometric_of_tendsto σ δ₀ hσ1 (fun n => by
        rw [Real.dist_eq, abs_sub_comm]; exact hstep n w z hw) (hLlim w z hw) n
      rwa [Real.dist_eq] at this
  have hLge : ∀ w z, 0 < w → M.up w ≤ L (w, z) := fun w z hw =>
    ge_of_tendsto (hLlim w z hw) (Eventually.of_forall fun n =>
      up_le_up (M := M) ((hmem n).pos w z hw) ((hmem n).le w z))
  have hex : ∀ w z, 0 < w → ∃ x ∈ Ioc 0 w, M.up x = L (w, z) := fun w z hw =>
    exists_up_eq hw (hLge w z hw)
  choose! x hx using hex
  classical
  set c : ℝ → Z → ℝ := fun w z => if 0 < w then x w z else w
  have hc_pos : ∀ w z, 0 < w → c w z ∈ Ioc 0 w ∧ M.up (c w z) = L (w, z) := fun w z hw => by
    simp only [c, hw, ↓reduceIte]; exact hx w z hw
  have hc_neg : ∀ w z, w ≤ 0 → c w z = w := fun w z hw => by
    simp only [c, not_lt.2 hw, ↓reduceIte]
  have hLanti : ∀ z w₁ w₂, 0 < w₁ → w₁ ≤ w₂ → L (w₂, z) ≤ L (w₁, z) := fun z w₁ w₂ h1 h =>
    le_of_tendsto_of_tendsto' (hLlim w₂ z (lt_of_lt_of_le h1 h)) (hLlim w₁ z h1) fun n =>
      up_le_up ((hmem n).pos w₁ z h1) ((hmem n).mono z h)
  have hcmono : ∀ z, Monotone (fun w => c w z) := by
    intro z w₁ w₂ h
    simp only
    rcases le_or_gt w₁ 0 with h1 | h1
    · rw [hc_neg w₁ z h1]
      rcases le_or_gt w₂ 0 with h2 | h2
      · rw [hc_neg w₂ z h2]; exact h
      · exact h1.trans (hc_pos w₂ z h2).1.1.le
    · have h2 : 0 < w₂ := lt_of_lt_of_le h1 h
      have e1 := hc_pos w₁ z h1
      have e2 := hc_pos w₂ z h2
      refine le_of_up_le (M := M) e2.1.1 e1.1.1 ?_
      rw [e1.2, e2.2]
      exact hLanti z w₁ w₂ h1 h
  have hLcont : ∀ z, ContinuousOn (fun w => L (w, z)) (Ioi 0) := by
    intro z
    refine TendstoUniformlyOn.continuousOn (F := fun n w => M.up (cs n w z)) (p := atTop) ?_
      (Frequently.of_forall fun n => ?_)
    · rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hlim : Tendsto (fun n : ℕ => δ₀ * σ ^ n / (1 - σ)) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hσ0.le hσ1).const_mul δ₀).div_const
          (1 - σ)
      filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn w hw
      rw [Real.dist_eq, abs_sub_comm]
      exact lt_of_le_of_lt (hLdist n w z hw) hn
    · exact M.up_cont.comp ((hmem n).cont z) fun w hw => (hmem n).pos w z hw
  have hccont : ∀ z, ContinuousOn (fun w => c w z) (Ioi 0) := by
    intro z w₀ hw₀
    have hw₀ : 0 < w₀ := hw₀
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff']
    intro ε hε
    have e0 := hc_pos w₀ z hw₀
    have hLc : Tendsto (fun w => L (w, z)) (𝓝 w₀) (𝓝 (L (w₀, z))) :=
      (hLcont z).continuousAt (Ioi_mem_nhds hw₀)
    have hlow : ∀ᶠ w in 𝓝 w₀, c w₀ z - ε < c w z := by
      rcases le_or_gt (c w₀ z - ε) 0 with h | h
      · filter_upwards [Ioi_mem_nhds hw₀] with w hw
        exact lt_of_le_of_lt h (hc_pos w z hw).1.1
      · have hup : L (w₀, z) < M.up (c w₀ z - ε) := by
          rw [← e0.2]; exact up_lt_up h (by linarith)
        filter_upwards [hLc.eventually (gt_mem_nhds hup), Ioi_mem_nhds hw₀] with w h1 hw
        have := (hc_pos w z hw)
        rw [← this.2] at h1
        exact lt_of_up_lt this.1.1 h h1
    have hupb : ∀ᶠ w in 𝓝 w₀, c w z < c w₀ z + ε := by
      have hpos : 0 < c w₀ z := e0.1.1
      have hup : M.up (c w₀ z + ε) < L (w₀, z) := by
        rw [← e0.2]; exact up_lt_up hpos (by linarith)
      filter_upwards [hLc.eventually (lt_mem_nhds hup), Ioi_mem_nhds hw₀] with w h1 hw
      have := (hc_pos w z hw)
      rw [← this.2] at h1
      exact lt_of_up_lt (by linarith) this.1.1 h1
    filter_upwards [hlow, hupb] with w h1 h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hcbdd : ∀ w z, 0 < w → |M.up (c w z) - M.up w| ≤ δ₀ / (1 - σ) := by
    intro w z hw
    have := hLdist 0 w z hw
    simp only [pow_zero, mul_one, cs, Function.iterate_zero, id, c₀] at this
    rw [(hc_pos w z hw).2, abs_sub_comm]
    exact this
  have hc : InC M c := ⟨hcmono, fun w z hw => (hc_pos w z hw).1.1, fun w z => by
    rcases le_or_gt w 0 with h | h
    · rw [hc_neg w z h]
    · exact (hc_pos w z h).1.2, hccont, ⟨_, hcbdd⟩⟩
  have hconv : ∀ n w z, 0 < w → |M.up (cs n w z) - M.up (c w z)| ≤ δ₀ / (1 - σ) * σ ^ n := by
    intro n w z hw
    rw [(hc_pos w z hw).2, div_mul_eq_mul_div]
    exact hLdist n w z hw
  -- Row sums of `K(1)` are at most `C`.
  have hK1 : ∀ e : ℝ, 0 ≤ e → ∀ z, (M.K1 *ᵥ fun _ => e) z ≤ C * e := by
    intro e he z
    have := mulVec_pow_le (fun i j => K1_nonneg (M := M) i j) hC (a := fun _ => e)
      (fun _ => he) (fun _ => le_rfl) 1 z
    simp only [pow_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hC0 hσ1.le) he)
  have hfix : M.T c = c := by
    funext w z
    rcases le_or_gt w 0 with hw | hw
    · rw [T_of_nonpos c z hw, hc_neg w z hw]
    · have hσ1' : 0 < 1 - σ := by linarith
      have hle : ∀ n : ℕ, |M.up (M.T c w z) - M.up (c w z)| ≤
          C * (δ₀ / (1 - σ) * σ ^ n) + δ₀ / (1 - σ) * σ ^ (n + 1) := by
        intro n
        have he : 0 ≤ δ₀ / (1 - σ) * σ ^ n := by positivity
        have h1 := T_contraction hA hc (hmem n) (a := fun _ => δ₀ / (1 - σ) * σ ^ n)
          (fun _ => he) (fun w z hw => by rw [abs_sub_comm]; exact hconv n w z hw) w z hw
        have h1' := h1.trans (hK1 _ he z)
        have h2 := hconv (n + 1) w z hw
        simp only [cs, Function.iterate_succ_apply'] at h2
        calc |M.up (M.T c w z) - M.up (c w z)|
            ≤ |M.up (M.T c w z) - M.up (M.T (M.T^[n] c₀) w z)| +
                |M.up (M.T (M.T^[n] c₀) w z) - M.up (c w z)| := abs_sub_le _ _ _
          _ ≤ _ := add_le_add h1' h2
      have hlim : Tendsto (fun n : ℕ => C * (δ₀ / (1 - σ) * σ ^ n) + δ₀ / (1 - σ) * σ ^ (n + 1))
          atTop (𝓝 0) := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one hσ0.le hσ1
        have h' : Tendsto (fun n : ℕ => σ ^ (n + 1)) atTop (𝓝 0) :=
          h.comp (tendsto_add_atTop_nat 1)
        simpa using ((h.const_mul (δ₀ / (1 - σ))).const_mul C).add (h'.const_mul (δ₀ / (1 - σ)))
      have h0 : |M.up (M.T c w z) - M.up (c w z)| ≤ 0 :=
        ge_of_tendsto hlim (Eventually.of_forall hle)
      have heq : M.up (M.T c w z) = M.up (c w z) := by
        have := abs_nonpos_iff.1 h0; linarith
      have hT := T_spec hA hc z hw
      have hcp := hc_pos w z hw
      rcases lt_trichotomy (M.T c w z) (c w z) with h | h | h
      · exact absurd heq (up_lt_up hT.1.1 h).ne'
      · exact h
      · exact absurd heq (up_lt_up hcp.1.1 h).ne
  exact ⟨c, hc, hfix⟩

/-- **Theorem `thm:existence` (i).** Under Assumptions `asmp:U` and `asmp:Euler` (i), `T` is a
monotone self-map of `𝒞` with a unique fixed point `c* ∈ 𝒞`. -/
theorem thm_existence_i (hA : Asm2i M) :
    (∀ c, InC M c → InC M (M.T c)) ∧
    (∀ c d, InC M c → InC M d → (∀ w z, 0 < w → c w z ≤ d w z) →
      ∀ w z, M.T c w z ≤ M.T d w z) ∧
    ∃! c, InC M c ∧ M.T c = c := by
  refine ⟨fun c hc => T_mem hA hc, fun c d hc hd h => T_monotone hA hc hd h, ?_⟩
  obtain ⟨c, hc, hfix⟩ := exists_fixedPoint hA
  exact ⟨c, ⟨hc, hfix⟩, fun d hd => T_fixedPoint_unique hA hd.1 hc hd.2 hfix⟩

/-- **Theorem `thm:existence` (ii).** If `c*` is the fixed point, then for every `c ∈ 𝒞` and
every `σ > r(K(1))` there is `C` with `ρ(Tⁿc, c*) ≤ C σⁿ` for all `n`; in particular
`limsup ρ(Tⁿc, c*)^{1/n} ≤ r(K(1))`. -/
theorem thm_existence_ii_rate (hA : Asm2i M) {cs : ℝ → Z → ℝ} (hcs : InC M cs)
    (hfix : M.T cs = cs) (hc : InC M c) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ : specRad M.K1 < ENNReal.ofReal σ) :
    ∃ C, ∀ n : ℕ, ∀ w z, 0 < w → |M.up ((M.T^[n] c) w z) - M.up (cs w z)| ≤ C * σ ^ n := by
  obtain ⟨C, hC0, hC⟩ := exists_rowSum_pow_le M.K1 hσ0 hσ
  obtain ⟨δ, hδ0, hδ⟩ := exists_dist_bound hc hcs
  refine ⟨C * δ, fun n w z hw => ?_⟩
  have := T_iterate_le_geom hA hC hc hcs hδ0 hδ n w z hw
  rw [Function.iterate_fixed hfix] at this
  calc _ ≤ C * σ ^ n * δ := this
    _ = C * δ * σ ^ n := by ring

/-- **Theorem `thm:existence` (ii)**, convergence: `ρ(Tⁿc, c*) → 0` uniformly. -/
theorem thm_existence_ii (hA : Asm2i M) {cs : ℝ → Z → ℝ} (hcs : InC M cs)
    (hfix : M.T cs = cs) (hc : InC M c) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ w z, 0 < w → |M.up ((M.T^[n] c) w z) - M.up (cs w z)| ≤ ε := by
  intro ε hε
  obtain ⟨σ, hσ0, hσ1, hσ⟩ := exists_sigma hA.spec
  obtain ⟨C, hC⟩ := thm_existence_ii_rate hA hcs hfix hc hσ0 hσ
  have hlim : Tendsto (fun n : ℕ => C * σ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hσ0.le hσ1).const_mul C
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually (ge_mem_nhds hε))
  exact ⟨N, fun n hn w z hw => (hC n w z hw).trans (hN n hn)⟩

end WealthPreference
