import WealthPreference.Model

/-!
# The time iteration operator `T` (Section 3.3, Appendix B.2)

**Candidate policies** `𝒞` (`InC`): `c : ℝ → Z → ℝ` is increasing in `w`, positive and
continuous on `w > 0`, `c(w, z) ≤ w`, and `sup_{w > 0, z} |u'(c(w, z)) - u'(w)| < ∞`
(eq. (C4)). (The paper defines `c` on `w > 0` only; we ask `c` to be increasing with `c ≤ w` on
all of `ℝ`, which holds after setting `c(w, z) = w` for `w ≤ 0`.)

**Time iteration operator** (eq. (T_opr)): for `w > 0`, `(Tc)(w, z)` is the unique `ξ ∈ (0, w]`
with `u'(ξ) = max {g_c(w - ξ, z), u'(w)}`, where (eq. (keypart_T_opr))
`g_c(s, z) = E_z β̂R̂ (u'∘c + v')(R̂ s + Ŷ, Ẑ)` is written as a function of saving `s = w - ξ`.
For `w ≤ 0` we set `(Tc)(w, z) = w`.

Results (under Assumption `asmp:Euler` (i)):
* `exists_unique_root`, `T_spec`: **Lemma `lem:welldef_T`**.
* `T_mem`: **Lemma `lem:self_map`**, `T𝒞 ⊆ 𝒞`.
* `T_monotone`: `T` is monotone (Theorem `thm:existence` (i)).
* `T_contraction`: the vector bound `d(Tc, Td) ≤ K(1) d(c, d)` of **Lemma `lem:Perov-os`** (a),
  with `d_z(c, d) = sup_w |u'(c(w, z)) - u'(d(w, z))|`. We prove it directly on `𝒞` instead of
  passing to the conjugate operator `T̃` on marginal utilities (Lemma `lem:conjug`); the two
  arguments are the same.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Matrix

set_option linter.unusedSectionVars false

namespace WealthPreference

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z] {M : Model Z}

/-- The set `𝒞` of candidate consumption policies. -/
structure InC (M : Model Z) (c : ℝ → Z → ℝ) : Prop where
  mono : ∀ z, Monotone (fun w => c w z)
  pos : ∀ w z, 0 < w → 0 < c w z
  le : ∀ w z, c w z ≤ w
  cont : ∀ z, ContinuousOn (fun w => c w z) (Ioi 0)
  bdd : ∃ K, ∀ w z, 0 < w → |M.up (c w z) - M.up w| ≤ K

namespace Model

variable (M) in
/-- Integrand of `g_c`: `β̂R̂ (u'(c(R̂s + Ŷ, Ẑ)) + v'(R̂s + Ŷ))`. -/
noncomputable def integrand (c : ℝ → Z → ℝ) (s : ℝ) (q : Z × ℝ × ℝ × ℝ) : ℝ :=
  sβ q * sR q * (M.up (c (nextW q s) (sz q)) + M.vp (nextW q s))

variable (M) in
/-- `g_c(s, z) = E_z β̂R̂ (u'∘c + v')(R̂ s + Ŷ, Ẑ)`, eq. (keypart_T_opr), with `s = w - ξ`. -/
noncomputable def g (c : ℝ → Z → ℝ) (z : Z) (s : ℝ) : ℝ :=
  ∫ q, M.integrand c s q ∂(M.Q z)

variable (M) in
/-- Dominating function `β̂R̂ (u'(Ŷ) + v'(Ŷ)) + K β̂R̂`. -/
noncomputable def dom (K : ℝ) (q : Z × ℝ × ℝ × ℝ) : ℝ :=
  sβ q * sR q * M.up (sY q) + sβ q * sR q * M.vp (sY q) + K * (sβ q * sR q)

variable (M) in
/-- The function whose root defines `(Tc)(w, z)`: `u'(ξ) - max {g_c(w - ξ, z), u'(w)}`. -/
noncomputable def G (c : ℝ → Z → ℝ) (z : Z) (w ξ : ℝ) : ℝ :=
  M.up ξ - max (M.g c z (w - ξ)) (M.up w)

end Model

open Model

variable {c d : ℝ → Z → ℝ}

lemma integrand_measurable (hc : ∀ z, Monotone (fun w => c w z)) (s : ℝ) :
    Measurable (M.integrand c s) := by
  refine measurable_from_prod_countable_right fun z => ?_
  have hW : Measurable fun p : ℝ × ℝ × ℝ => p.2.1 * s + p.2.2 :=
    (measurable_snd.fst.mul_const s).add measurable_snd.snd
  exact (measurable_fst.mul measurable_snd.fst).mul
    ((M.up_meas.comp ((hc z).measurable.comp hW)).add (M.vp_meas.comp hW))

lemma dom_integrable (hA : Asm2i M) (K : ℝ) (z : Z) : Integrable (M.dom K) (M.Q z) :=
  ((hA.int_βRup z).add (hA.int_βRvp z)).add ((hA.int_βR z).const_mul K)

/-- Pointwise bounds `0 ≤ integrand ≤ dom K`. -/
lemma integrand_bound (hc : InC M c) {K : ℝ} (hK : ∀ w z, 0 < w → |M.up (c w z) - M.up w| ≤ K)
    {s : ℝ} (hs : 0 ≤ s) (z : Z) :
    ∀ᵐ q ∂(M.Q z), 0 ≤ M.integrand c s q ∧ M.integrand c s q ≤ M.dom K q := by
  filter_upwards [Y_le_nextW (M := M) z hs, βR_nonneg (M := M) z] with q hq hβR
  obtain ⟨hY, hYW⟩ := hq
  have hW0 : 0 < nextW q s := lt_of_lt_of_le hY hYW
  have hup0 := M.up_pos _ (hc.pos _ (sz q) hW0)
  have hvp0 := M.vp_nonneg _ hW0
  refine ⟨mul_nonneg hβR (by linarith), ?_⟩
  have h1 := (abs_le.1 (hK _ (sz q) hW0)).2
  have h2 := up_le_up (M := M) hY hYW
  have h3 := vp_le_vp (M := M) hY hYW
  simp only [integrand, dom]
  have : M.up (c (nextW q s) (sz q)) + M.vp (nextW q s) ≤ M.up (sY q) + M.vp (sY q) + K := by
    linarith
  nlinarith

/-- `q ↦ β̂R̂ a(Ẑ)` is integrable. -/
lemma int_βR_mul (hA : Asm2i M) (a : Z → ℝ) (z : Z) :
    Integrable (fun q : Z × ℝ × ℝ × ℝ => sβ q * sR q * a (sz q)) (M.Q z) := by
  refine Integrable.mono' ((hA.int_βR z).norm.mul_const (∑ i, |a i|)) ?_ ?_
  · exact (hA.int_βR z).aestronglyMeasurable.mul
      ((measurable_of_countable a).comp measurable_fst).aestronglyMeasurable
  · filter_upwards with q
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs]
    exact Finset.single_le_sum (f := fun i => |a i|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ _)

lemma integrand_integrable (hA : Asm2i M) (hc : InC M c) {s : ℝ} (hs : 0 ≤ s) (z : Z) :
    Integrable (M.integrand c s) (M.Q z) := by
  obtain ⟨K, hK⟩ := hc.bdd
  refine Integrable.mono' (dom_integrable hA K z)
    (integrand_measurable hc.mono s).aestronglyMeasurable ?_
  filter_upwards [integrand_bound hc hK hs z] with q hq
  rw [Real.norm_of_nonneg hq.1]
  exact hq.2

lemma g_nonneg (hc : InC M c) {s : ℝ} (hs : 0 ≤ s) (z : Z) : 0 ≤ M.g c z s := by
  obtain ⟨K, hK⟩ := hc.bdd
  refine integral_nonneg_of_ae ?_
  filter_upwards [integrand_bound hc hK hs z] with q hq
  exact hq.1

lemma g_le (hA : Asm2i M) (hc : InC M c) {K : ℝ}
    (hK : ∀ w z, 0 < w → |M.up (c w z) - M.up w| ≤ K) {s : ℝ} (hs : 0 ≤ s) (z : Z) :
    M.g c z s ≤ ∫ q, M.dom K q ∂(M.Q z) :=
  integral_mono_ae (integrand_integrable hA hc hs z) (dom_integrable hA K z)
    (by filter_upwards [integrand_bound hc hK hs z] with q hq; exact hq.2)

/-- `g_c` is decreasing in saving. -/
lemma g_anti (hA : Asm2i M) (hc : InC M c) {s₁ s₂ : ℝ} (h0 : 0 ≤ s₁) (h : s₁ ≤ s₂) (z : Z) :
    M.g c z s₂ ≤ M.g c z s₁ := by
  refine integral_mono_ae (integrand_integrable hA hc (h0.trans h) z)
    (integrand_integrable hA hc h0 z) ?_
  filter_upwards [Y_le_nextW (M := M) z h0, M.R_nonneg z, βR_nonneg (M := M) z]
    with q hq hR hβR
  have hW0 : 0 < nextW q s₁ := lt_of_lt_of_le hq.1 hq.2
  have hle : nextW q s₁ ≤ nextW q s₂ := by
    have := mul_le_mul_of_nonneg_left h hR; simp only [nextW]; linarith
  have h1 := up_le_up (M := M) (hc.pos _ (sz q) hW0) (hc.mono (sz q) hle)
  have h2 := vp_le_vp (M := M) hW0 hle
  simp only [integrand]
  exact mul_le_mul_of_nonneg_left (by linarith) hβR

/-- `g_c(·, z)` is continuous on `[0, ∞)` (dominated convergence). -/
lemma g_continuousOn (hA : Asm2i M) (hc : InC M c) (z : Z) :
    ContinuousOn (M.g c z) (Ici 0) := by
  obtain ⟨K, hK⟩ := hc.bdd
  refine continuousOn_of_dominated (bound := M.dom K)
    (fun s _ => (integrand_measurable hc.mono s).aestronglyMeasurable) ?_
    (dom_integrable hA K z) ?_
  · intro s hs
    filter_upwards [integrand_bound hc hK hs z] with q hq
    rw [Real.norm_of_nonneg hq.1]
    exact hq.2
  · filter_upwards [M.R_nonneg z, M.Y_pos z] with q hR hY
    have hmaps : MapsTo (fun s : ℝ => nextW q s) (Ici 0) (Ioi 0) := by
      intro s hs
      have := mul_nonneg hR (show (0 : ℝ) ≤ s from hs)
      simp only [mem_Ioi, nextW]
      linarith
    have hin : ContinuousOn (fun s : ℝ => nextW q s) (Ici 0) :=
      ((continuous_const.mul continuous_id).add continuous_const).continuousOn
    have hcz : ContinuousOn (fun s => c (nextW q s) (sz q)) (Ici 0) :=
      (hc.cont (sz q)).comp hin hmaps
    have hmaps2 : MapsTo (fun s => c (nextW q s) (sz q)) (Ici 0) (Ioi 0) :=
      fun s hs => hc.pos _ _ (hmaps hs)
    exact continuousOn_const.mul ((M.up_cont.comp hcz hmaps2).add (M.vp_cont.comp hin hmaps))

/-- `ξ ↦ G(w, ξ)` is strictly decreasing on `(0, w]`. -/
lemma G_strictAntiOn (hA : Asm2i M) (hc : InC M c) (z : Z) (w : ℝ) :
    StrictAntiOn (fun ξ => M.G c z w ξ) (Ioc 0 w) := by
  intro ξ₁ h₁ ξ₂ h₂ hlt
  have hg : M.g c z (w - ξ₁) ≤ M.g c z (w - ξ₂) :=
    g_anti hA hc (by linarith [h₂.2]) (by linarith) z
  have hmax : max (M.g c z (w - ξ₁)) (M.up w) ≤ max (M.g c z (w - ξ₂)) (M.up w) :=
    max_le_max hg le_rfl
  have hup := up_lt_up (M := M) h₁.1 hlt
  simp only [G]
  linarith

lemma G_continuousOn (hA : Asm2i M) (hc : InC M c) (z : Z) (w : ℝ) :
    ContinuousOn (fun ξ => M.G c z w ξ) (Ioc 0 w) := by
  refine (M.up_cont.mono fun ξ hξ => hξ.1).sub
    (continuous_max.comp_continuousOn (ContinuousOn.prodMk ?_ continuousOn_const))
  refine (g_continuousOn hA hc z).comp (continuous_const.sub continuous_id).continuousOn ?_
  intro ξ hξ
  simp only [mem_Ici]
  linarith [hξ.2]

/-- `u'(x) = L` has a solution `x ∈ (0, w]` when `L ≥ u'(w)`. -/
lemma exists_up_eq {w L : ℝ} (hw : 0 < w) (hL : M.up w ≤ L) : ∃ x ∈ Ioc 0 w, M.up x = L := by
  obtain ⟨ε, hεL, hε0, hεw⟩ : ∃ ε, L ≤ M.up ε ∧ 0 < ε ∧ ε < w := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), L ≤ M.up t := M.up_zero.eventually (eventually_ge_atTop L)
    obtain ⟨ε, h1, h2⟩ := (h1.and (Ioo_mem_nhdsGT hw)).exists
    exact ⟨ε, h1, h2.1, h2.2⟩
  obtain ⟨x, hx, hxL⟩ := intermediate_value_Icc' hεw.le
    (M.up_cont.mono fun t ht => lt_of_lt_of_le hε0 ht.1) ⟨hL, hεL⟩
  exact ⟨x, ⟨lt_of_lt_of_le hε0 hx.1, hx.2⟩, hxL⟩

/-- **Lemma `lem:welldef_T`.** For `w > 0`, the equation (T_opr) has exactly one root
`ξ ∈ (0, w]`. -/
theorem exists_unique_root (hA : Asm2i M) (hc : InC M c) (z : Z) {w : ℝ} (hw : 0 < w) :
    ∃! ξ, ξ ∈ Ioc 0 w ∧ M.G c z w ξ = 0 := by
  obtain ⟨K, hK⟩ := hc.bdd
  set L := max (∫ q, M.dom K q ∂(M.Q z)) (M.up w)
  have hGw : M.G c z w w ≤ 0 := by
    simp only [G]; linarith [le_max_right (M.g c z (w - w)) (M.up w)]
  obtain ⟨ε, hεL, hε0, hεw⟩ : ∃ ε, L ≤ M.up ε ∧ 0 < ε ∧ ε < w := by
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), L ≤ M.up t := M.up_zero.eventually (eventually_ge_atTop L)
    obtain ⟨ε, h1, h2⟩ := (h1.and (Ioo_mem_nhdsGT hw)).exists
    exact ⟨ε, h1, h2.1, h2.2⟩
  have hGε : 0 ≤ M.G c z w ε := by
    simp only [G]
    have hg := g_le hA hc hK (s := w - ε) (by linarith) z
    have : max (M.g c z (w - ε)) (M.up w) ≤ L := max_le_max hg le_rfl
    linarith
  obtain ⟨ξ, hξ, hGξ⟩ := intermediate_value_Icc' hεw.le
    ((G_continuousOn hA hc z w).mono fun t ht => ⟨lt_of_lt_of_le hε0 ht.1, ht.2⟩) ⟨hGw, hGε⟩
  have hξmem : ξ ∈ Ioc 0 w := ⟨lt_of_lt_of_le hε0 hξ.1, hξ.2⟩
  refine ⟨ξ, ⟨hξmem, hGξ⟩, fun s hs => ?_⟩
  exact (G_strictAntiOn hA hc z w).injOn hs.1 hξmem (hs.2.trans hGξ.symm)

namespace Model

variable (M) in
open Classical in
/-- **The time iteration operator** `T`, eq. (T_opr). -/
noncomputable def T (c : ℝ → Z → ℝ) (w : ℝ) (z : Z) : ℝ :=
  if h : 0 < w ∧ ∃ ξ, ξ ∈ Ioc 0 w ∧ M.G c z w ξ = 0 then Classical.choose h.2 else w

end Model

theorem T_spec (hA : Asm2i M) (hc : InC M c) (z : Z) {w : ℝ} (hw : 0 < w) :
    M.T c w z ∈ Ioc 0 w ∧ M.G c z w (M.T c w z) = 0 := by
  have h : 0 < w ∧ ∃ ξ, ξ ∈ Ioc 0 w ∧ M.G c z w ξ = 0 :=
    ⟨hw, (exists_unique_root hA hc z hw).exists⟩
  simp only [T, h]
  exact Classical.choose_spec h.2

theorem T_eq_of_root (hA : Asm2i M) (hc : InC M c) (z : Z) {w ξ : ℝ} (hw : 0 < w)
    (hξ : ξ ∈ Ioc 0 w) (hG : M.G c z w ξ = 0) : M.T c w z = ξ :=
  (exists_unique_root hA hc z hw).unique (T_spec hA hc z hw) ⟨hξ, hG⟩

lemma T_of_nonpos (c : ℝ → Z → ℝ) (z : Z) {w : ℝ} (hw : w ≤ 0) : M.T c w z = w := by
  classical
  simp only [T]
  rw [dite_eq_right_iff.2 (fun h => absurd h.1 (not_lt.2 hw))]

/-- The Euler equation satisfied by `Tc`: `u'(Tc) = max {g_c(w - Tc), u'(w)}`. -/
theorem T_euler (hA : Asm2i M) (hc : InC M c) (z : Z) {w : ℝ} (hw : 0 < w) :
    M.up (M.T c w z) = max (M.g c z (w - M.T c w z)) (M.up w) := by
  have := (T_spec hA hc z hw).2
  simp only [G] at this
  linarith

/-- If `Tc(w, z) < w`, the borrowing constraint does not bind. -/
theorem T_euler_interior (hA : Asm2i M) (hc : InC M c) (z : Z) {w : ℝ} (hw : 0 < w)
    (hlt : M.T c w z < w) : M.up (M.T c w z) = M.g c z (w - M.T c w z) := by
  have h := T_euler hA hc z hw
  have hup : M.up w < M.up (M.T c w z) := up_lt_up (T_spec hA hc z hw).1.1 hlt
  rw [h] at hup ⊢
  exact max_eq_left (le_of_lt (lt_max_iff.1 hup |>.resolve_right (lt_irrefl _)))

/-- `g_c(w - Tc) ≤ u'(Tc)`. -/
theorem g_le_up_T (hA : Asm2i M) (hc : InC M c) (z : Z) {w : ℝ} (hw : 0 < w) :
    M.g c z (w - M.T c w z) ≤ M.up (M.T c w z) := by
  rw [T_euler hA hc z hw]; exact le_max_left _ _

/-- `Tc` is increasing in `w` (Lemma `lem:self_map` (b)). -/
theorem T_mono (hA : Asm2i M) (hc : InC M c) (z : Z) : Monotone (fun w => M.T c w z) := by
  intro w₁ w₂ h
  simp only
  rcases le_or_gt w₁ 0 with h1 | h1
  · rw [T_of_nonpos c z h1]
    rcases le_or_gt w₂ 0 with h2 | h2
    · rw [T_of_nonpos c z h2]; exact h
    · exact h1.trans (T_spec hA hc z h2).1.1.le
  · have h2 : 0 < w₂ := lt_of_lt_of_le h1 h
    by_contra hlt
    replace hlt := not_le.1 hlt
    set ξ₁ := M.T c w₁ z
    set ξ₂ := M.T c w₂ z
    have hs1 := T_spec hA hc z h1
    have hs2 := T_spec hA hc z h2
    have hup : M.up ξ₁ < M.up ξ₂ := up_lt_up hs2.1.1 hlt
    have hg : M.g c z (w₂ - ξ₂) ≤ M.g c z (w₁ - ξ₁) :=
      g_anti hA hc (by linarith [hs1.1.2]) (by linarith) z
    have hmax : max (M.g c z (w₂ - ξ₂)) (M.up w₂) ≤ max (M.g c z (w₁ - ξ₁)) (M.up w₁) :=
      max_le_max hg (up_le_up h1 h)
    rw [← T_euler hA hc z h1, ← T_euler hA hc z h2] at hmax
    linarith

/-- `Tc` is continuous in `w` on `(0, ∞)` (Lemma `lem:self_map` (a)). -/
theorem T_continuousOn (hA : Asm2i M) (hc : InC M c) (z : Z) :
    ContinuousOn (fun w => M.T c w z) (Ioi 0) := by
  intro w₀ hw₀
  have hw₀ : 0 < w₀ := hw₀
  refine ContinuousAt.continuousWithinAt ?_
  set ξ₀ := M.T c w₀ z
  have hs := T_spec hA hc z hw₀
  rw [Metric.continuousAt_iff']
  intro ε hε
  -- Continuity of `w ↦ G(w, s)` at `w₀`, for fixed `s < w₀`.
  have hGcont : ∀ s, 0 < s → s < w₀ → ContinuousAt (fun w => M.G c z w s) w₀ := by
    intro s hs0 hsw
    have hgc : ContinuousAt (fun w => M.g c z (w - s)) w₀ := by
      have h1 : ContinuousAt (fun w : ℝ => w - s) w₀ := continuousAt_id.sub continuousAt_const
      have h2 : ContinuousAt (M.g c z) (w₀ - s) :=
        (g_continuousOn hA hc z).continuousAt (Ici_mem_nhds (by linarith))
      exact ContinuousAt.comp (f := fun w : ℝ => w - s) h2 h1
    exact continuousAt_const.sub (hgc.max (M.up_cont.continuousAt (Ioi_mem_nhds hw₀)))
  have hlow : ∀ᶠ w in 𝓝 w₀, ξ₀ - ε < M.T c w z := by
    rcases le_or_gt (ξ₀ - ε) 0 with hle | hlt
    · filter_upwards [Ioi_mem_nhds hw₀] with w hw
      exact lt_of_le_of_lt hle (T_spec hA hc z hw).1.1
    · set s := ξ₀ - ε
      have hsw : s < w₀ := by linarith [hs.1.2]
      have hGs : 0 < M.G c z w₀ s := by
        have := (G_strictAntiOn hA hc z w₀) ⟨hlt, hsw.le⟩ hs.1 (by linarith)
        simp only [hs.2] at this; exact this
      filter_upwards [(hGcont s hlt hsw).eventually (Ioi_mem_nhds hGs), Ioi_mem_nhds hsw]
        with w hGw hsw'
      have hw : 0 < w := lt_trans hlt hsw'
      by_contra hle
      replace hle := not_lt.1 hle
      have hTs := T_spec hA hc z hw
      have := (G_strictAntiOn hA hc z w).antitoneOn ⟨hTs.1.1, hTs.1.2⟩ ⟨hlt, hsw'.le⟩ hle
      simp only [hTs.2] at this
      exact absurd (hGw : 0 < M.G c z w s) (not_lt.2 this)
  have hup : ∀ᶠ w in 𝓝 w₀, M.T c w z < ξ₀ + ε := by
    rcases hs.1.2.lt_or_eq with hlt | heq
    · set s := min (ξ₀ + ε / 2) ((ξ₀ + w₀) / 2)
      have hs1 : ξ₀ < s := lt_min (by linarith) (by linarith)
      have hs2 : s < w₀ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
      have hs3 : s < ξ₀ + ε := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hs0 : 0 < s := lt_trans hs.1.1 hs1
      have hGs : M.G c z w₀ s < 0 := by
        have := (G_strictAntiOn hA hc z w₀) hs.1 ⟨hs0, hs2.le⟩ hs1
        simp only [hs.2] at this; exact this
      filter_upwards [(hGcont s hs0 hs2).eventually (Iio_mem_nhds hGs), Ioi_mem_nhds hs2]
        with w hGw hsw
      have hw : 0 < w := lt_trans hs0 hsw
      by_contra hle
      replace hle := not_lt.1 hle
      have hTs := T_spec hA hc z hw
      have hle' : s ≤ M.T c w z := le_trans hs3.le hle
      have := (G_strictAntiOn hA hc z w).antitoneOn ⟨hs0, hsw.le⟩ ⟨hTs.1.1, hTs.1.2⟩ hle'
      simp only [hTs.2] at this
      exact absurd (hGw : M.G c z w s < 0) (not_lt.2 this)
    · filter_upwards [Ioi_mem_nhds hw₀, Iio_mem_nhds (by linarith : w₀ < w₀ + ε)] with w hw hw'
      have := (T_spec hA hc z hw).1.2
      rw [show ξ₀ = w₀ from heq]
      exact lt_of_le_of_lt this hw'
  filter_upwards [hlow, hup] with w h1 h2
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- **Lemma `lem:self_map`.** `T` maps `𝒞` into `𝒞`; moreover
`0 ≤ u'(Tc) - u'(w) ≤ max_z E_z β̂R̂(u'(Ŷ) + v'(Ŷ) + M)`. -/
theorem T_mem (hA : Asm2i M) (hc : InC M c) : InC M (M.T c) := by
  obtain ⟨K, hK⟩ := hc.bdd
  set Abar := ∑ z, |∫ q, M.dom K q ∂(M.Q z)|
  refine ⟨T_mono hA hc, fun w z hw => (T_spec hA hc z hw).1.1, fun w z => ?_,
    T_continuousOn hA hc, ⟨Abar, fun w z hw => ?_⟩⟩
  · rcases le_or_gt w 0 with h | h
    · rw [T_of_nonpos c z h]
    · exact (T_spec hA hc z h).1.2
  · have hs := T_spec hA hc z hw
    have hge : M.up w ≤ M.up (M.T c w z) := up_le_up hs.1.1 hs.1.2
    have hg := g_le hA hc hK (s := w - M.T c w z) (by linarith [hs.1.2]) z
    have hg0 := g_nonneg hc (s := w - M.T c w z) (by linarith [hs.1.2]) z
    have hAz : ∫ q, M.dom K q ∂(M.Q z) ≤ Abar :=
      (le_abs_self _).trans (Finset.single_le_sum (f := fun z => |∫ q, M.dom K q ∂(M.Q z)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ z))
    rw [abs_of_nonneg (by linarith), T_euler hA hc z hw]
    rcases le_total (M.g c z (w - M.T c w z)) (M.up w) with h | h
    · rw [max_eq_right h]
      have : 0 ≤ Abar := Finset.sum_nonneg fun _ _ => abs_nonneg _
      linarith
    · rw [max_eq_left h]
      linarith [M.up_pos w hw]

/-- **`T` is monotone** (Theorem `thm:existence` (i)): `c ≤ d` pointwise implies `Tc ≤ Td`. -/
theorem T_monotone (hA : Asm2i M) (hc : InC M c) (hd : InC M d)
    (h : ∀ w z, 0 < w → c w z ≤ d w z) : ∀ w z, M.T c w z ≤ M.T d w z := by
  intro w z
  rcases le_or_gt w 0 with hw | hw
  · rw [T_of_nonpos c z hw, T_of_nonpos d z hw]
  by_contra hlt
  replace hlt := not_le.1 hlt
  set ξ₁ := M.T c w z
  set ξ₂ := M.T d w z
  have hs1 := T_spec hA hc z hw
  have hs2 := T_spec hA hd z hw
  have hup : M.up ξ₁ < M.up ξ₂ := up_lt_up hs2.1.1 hlt
  have he2 := T_euler_interior hA hd z hw (lt_of_lt_of_le hlt hs1.1.2)
  -- `g_d(w - ξ₂) ≤ g_d(w - ξ₁) ≤ g_c(w - ξ₁) ≤ u'(ξ₁)`.
  have h1 : M.g d z (w - ξ₂) ≤ M.g d z (w - ξ₁) := g_anti hA hd (by linarith [hs1.1.2]) (by linarith) z
  have h2 : M.g d z (w - ξ₁) ≤ M.g c z (w - ξ₁) := by
    refine integral_mono_ae (integrand_integrable hA hd (by linarith [hs1.1.2]) z)
      (integrand_integrable hA hc (by linarith [hs1.1.2]) z) ?_
    filter_upwards [Y_le_nextW (M := M) z (s := w - ξ₁) (by linarith [hs1.1.2]),
      βR_nonneg (M := M) z] with q hq hβR
    have hW0 : 0 < nextW q (w - ξ₁) := lt_of_lt_of_le hq.1 hq.2
    have := up_le_up (M := M) (hc.pos _ (sz q) hW0) (h _ (sz q) hW0)
    simp only [integrand]
    exact mul_le_mul_of_nonneg_left (by linarith) hβR
  have h3 := g_le_up_T hA hc z hw
  linarith

/-- One-step comparison: if `u'∘c ≤ u'∘d + a(z)` on `w > 0`, then
`u'∘Tc ≤ u'∘Td + K(1) a`. (Proof of Lemma `lem:Perov-os`, parts (a) and (b).) -/
theorem T_up_le (hA : Asm2i M) (hc : InC M c) (hd : InC M d) {a : Z → ℝ}
    (ha : ∀ z, 0 ≤ a z) (h : ∀ w z, 0 < w → M.up (c w z) ≤ M.up (d w z) + a z) :
    ∀ w z, 0 < w → M.up (M.T c w z) ≤ M.up (M.T d w z) + (M.K1 *ᵥ a) z := by
  intro w z hw
  set ξ₁ := M.T c w z
  set ξ₂ := M.T d w z
  have hs1 := T_spec hA hc z hw
  have hs2 := T_spec hA hd z hw
  have hKa : 0 ≤ (M.K1 *ᵥ a) z := mulVec_nonneg (fun i j => K1_nonneg i j) ha z
  rcases le_or_gt (M.up ξ₁) (M.up ξ₂) with hle | hlt
  · linarith
  · have hξ : ξ₁ < ξ₂ := lt_of_up_lt hs2.1.1 hs1.1.1 hlt
    have he1 := T_euler_interior hA hc z hw (lt_of_lt_of_le hξ hs2.1.2)
    have he2 := g_le_up_T hA hd z hw
    have hs₁ : 0 ≤ w - ξ₁ := by linarith [hs1.1.2]
    have hgd' : M.g d z (w - ξ₁) ≤ M.g d z (w - ξ₂) :=
      g_anti hA hd (by linarith [hs2.1.2]) (by linarith) z
    -- `g_c(s) ≤ g_d(s) + (K(1) a)(z)`.
    have hdiff : M.g c z (w - ξ₁) ≤ M.g d z (w - ξ₁) + (M.K1 *ᵥ a) z := by
      rw [← integral_mul_apply_eq_mulVec z (hA.int_βR z) a, g, g,
        ← integral_add (integrand_integrable hA hd hs₁ z) (int_βR_mul hA a z)]
      refine integral_mono_ae (integrand_integrable hA hc hs₁ z)
        ((integrand_integrable hA hd hs₁ z).add (int_βR_mul hA a z)) ?_
      filter_upwards [Y_le_nextW (M := M) z hs₁, βR_nonneg (M := M) z] with q hq hβR
      have hW0 : 0 < nextW q (w - ξ₁) := lt_of_lt_of_le hq.1 hq.2
      have := h _ (sz q) hW0
      simp only [integrand]
      nlinarith
    linarith
