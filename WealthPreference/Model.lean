import WealthPreference.Spectral

/-!
# The optimal saving problem with wealth preferences (Section 3.1)

**Uncertainty.** The Markov state `z` lives in a finite set `Z`. Given today's state `z`, the
joint law of tomorrow's state, discount factor, return and income `q = (ẑ, β̂, R̂, Ŷ)` is a
probability measure `Q z` on `Z × ℝ × ℝ × ℝ`. The paper's specification (eq. (RY_func)),
`β_t = β(Z_{t-1}, Z_t, ε_t)` etc. with `{Z_t}` a finite Markov chain with transition matrix `P`
and `{ε_t}` i.i.d. with law `π` independent of `{Z_t}`, is the special case
`Q z = Σ_ẑ P(z, ẑ) δ_ẑ ⊗ law(β(z, ẑ, ε), R(z, ẑ, ε), Y(z, ẑ, ε))`.

**Assumption `asmp:U`** is stated for marginal utilities `u' = up` and `v' = vp`: `u'` is
positive, continuous and strictly decreasing on `(0, ∞)` with `u'(0+) = ∞`; `v'` is
nonnegative, continuous and decreasing on `(0, ∞)`. (Values on `(-∞, 0]` are never used.)
The utilities `u, v` themselves only enter Proposition `prop:optimal`, where they are
antiderivatives of `up`, `vp`.

**Matrices.** For `φ : Z × ℝ × ℝ × ℝ → ℝ`, `L_φ(z, ẑ) = E_z[φ 1{Ẑ = ẑ}]` (eq. (lfunc)). Then
`K(θ) = L_{β R^θ}` (eq. (Kmat)); we use `K(1) = L_{βR}` and `K(0) = L_β` here.

**Assumption `asmp:Euler`** (i) and (ii): `Asm2i`, `Asm2ii`.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Matrix

set_option linter.unusedSectionVars false

set_option linter.unusedSectionVars false

namespace WealthPreference

/-- Shock coordinates of `q = (ẑ, β̂, R̂, Ŷ)`. -/
abbrev sz {Z : Type*} (q : Z × ℝ × ℝ × ℝ) : Z := q.1
/-- Discount factor `β̂`. -/
abbrev sβ {Z : Type*} (q : Z × ℝ × ℝ × ℝ) : ℝ := q.2.1
/-- Gross return `R̂`. -/
abbrev sR {Z : Type*} (q : Z × ℝ × ℝ × ℝ) : ℝ := q.2.2.1
/-- Income `Ŷ`. -/
abbrev sY {Z : Type*} (q : Z × ℝ × ℝ × ℝ) : ℝ := q.2.2.2

/-- Next-period wealth `R̂ s + Ŷ` from saving `s`, eq. (os_motion). -/
abbrev nextW {Z : Type*} (q : Z × ℝ × ℝ × ℝ) (s : ℝ) : ℝ := sR q * s + sY q

/-- Primitives of the optimal saving problem (Assumption `asmp:U` and the shock structure). -/
structure Model (Z : Type*) [MeasurableSpace Z] where
  /-- Marginal utility of consumption `u'`. -/
  up : ℝ → ℝ
  /-- Marginal utility of wealth `v'`. -/
  vp : ℝ → ℝ
  /-- Conditional law of `(Ẑ, β̂, R̂, Ŷ)` given `Z = z`. -/
  Q : Z → Measure (Z × ℝ × ℝ × ℝ)
  isProb : ∀ z, IsProbabilityMeasure (Q z)
  up_meas : Measurable up
  vp_meas : Measurable vp
  up_pos : ∀ x, 0 < x → 0 < up x
  up_anti : StrictAntiOn up (Ioi 0)
  up_cont : ContinuousOn up (Ioi 0)
  up_zero : Tendsto up (𝓝[>] 0) atTop
  vp_nonneg : ∀ x, 0 < x → 0 ≤ vp x
  vp_anti : AntitoneOn vp (Ioi 0)
  vp_cont : ContinuousOn vp (Ioi 0)
  β_nonneg : ∀ z, ∀ᵐ q ∂(Q z), 0 ≤ sβ q
  R_nonneg : ∀ z, ∀ᵐ q ∂(Q z), 0 ≤ sR q
  Y_pos : ∀ z, ∀ᵐ q ∂(Q z), 0 < sY q

attribute [instance] Model.isProb

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z]

namespace Model

variable (M : Model Z)

/-- The matrix `L_φ(z, ẑ) = E_z[φ 1{Ẑ = ẑ}]`, eq. (lfunc). -/
noncomputable def L (φ : Z × ℝ × ℝ × ℝ → ℝ) : Matrix Z Z ℝ :=
  fun z z' => ∫ q, {q' : Z × ℝ × ℝ × ℝ | sz q' = z'}.indicator φ q ∂(M.Q z)

/-- `K(1) = L_{βR}`. -/
noncomputable abbrev K1 : Matrix Z Z ℝ := M.L fun q => sβ q * sR q

/-- `K(0) = L_β`. -/
noncomputable abbrev K0 : Matrix Z Z ℝ := M.L fun q => sβ q

end Model

/-- **Assumption `asmp:Euler` (i).** `E_z β̂R̂ < ∞`, `E_z β̂R̂u'(Ŷ) < ∞`, `E_z β̂R̂v'(Ŷ) < ∞`
for all `z`, and `r(K(1)) < 1`. -/
structure Asm2i (M : Model Z) : Prop where
  int_βR : ∀ z, Integrable (fun q => sβ q * sR q) (M.Q z)
  int_βRup : ∀ z, Integrable (fun q => sβ q * sR q * M.up (sY q)) (M.Q z)
  int_βRvp : ∀ z, Integrable (fun q => sβ q * sR q * M.vp (sY q)) (M.Q z)
  spec : specRad M.K1 < 1

/-- **Assumption `asmp:Euler` (ii).** `E_z β̂Ŷ < ∞` for all `z` and `r(K(0)) < 1`. -/
structure Asm2ii (M : Model Z) : Prop where
  int_β : ∀ z, Integrable (fun q => sβ q) (M.Q z)
  int_βY : ∀ z, Integrable (fun q => sβ q * sY q) (M.Q z)
  spec : specRad M.K0 < 1

namespace Model

variable {M : Model Z}

lemma up_lt_up {x y : ℝ} (hx : 0 < x) (hxy : x < y) : M.up y < M.up x :=
  M.up_anti hx (lt_trans hx hxy : 0 < y) hxy

lemma up_le_up {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : M.up y ≤ M.up x :=
  M.up_anti.antitoneOn hx (lt_of_lt_of_le hx hxy : 0 < y) hxy

lemma lt_of_up_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : M.up x < M.up y) : y < x :=
  (M.up_anti.lt_iff_gt hx hy).1 h

lemma le_of_up_le {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : M.up x ≤ M.up y) : y ≤ x :=
  (M.up_anti.le_iff_ge hx hy).1 h

lemma vp_le_vp {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : M.vp y ≤ M.vp x :=
  M.vp_anti hx (lt_of_lt_of_le hx hxy : 0 < y) hxy

/-- Nonnegativity of `β̂R̂`. -/
lemma βR_nonneg (z : Z) : ∀ᵐ q ∂(M.Q z), 0 ≤ sβ q * sR q := by
  filter_upwards [M.β_nonneg z, M.R_nonneg z] with q h1 h2 using mul_nonneg h1 h2

/-- `nextW q s ≥ Ŷ > 0` for `s ≥ 0`. -/
lemma Y_le_nextW (z : Z) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᵐ q ∂(M.Q z), 0 < sY q ∧ sY q ≤ nextW q s := by
  filter_upwards [M.R_nonneg z, M.Y_pos z] with q hR hY
  exact ⟨hY, by have := mul_nonneg hR hs; simp only [nextW]; linarith⟩

/-- For integrable `φ`, `E_z[φ a(Ẑ)] = (L_φ a)(z)`. -/
lemma integral_mul_apply_eq_mulVec {φ : Z × ℝ × ℝ × ℝ → ℝ} (z : Z)
    (hφ : Integrable φ (M.Q z)) (a : Z → ℝ) :
    ∫ q, φ q * a (sz q) ∂(M.Q z) = (M.L φ *ᵥ a) z := by
  have hsplit : ∀ q : Z × ℝ × ℝ × ℝ, φ q * a (sz q) =
      ∑ z', {q' : Z × ℝ × ℝ × ℝ | sz q' = z'}.indicator φ q * a z' := by
    intro q
    rw [Finset.sum_eq_single (sz q)]
    · simp [Set.indicator_of_mem]
    · intro b _ hb
      rw [Set.indicator_of_notMem (by simpa [eq_comm] using hb), zero_mul]
    · simp
  have hmeas : ∀ z', MeasurableSet {q' : Z × ℝ × ℝ × ℝ | sz q' = z'} := fun z' =>
    measurable_fst (measurableSet_singleton z')
  simp_rw [hsplit]
  rw [integral_finsetSum _ fun z' _ => ((hφ.indicator (hmeas z')).mul_const (a z'))]
  simp only [Matrix.mulVec, dotProduct, L, integral_mul_const]

/-- Entries of `L_φ` are nonnegative when `φ ≥ 0` a.e. -/
lemma L_nonneg {φ : Z × ℝ × ℝ × ℝ → ℝ} (hφ : ∀ z, ∀ᵐ q ∂(M.Q z), 0 ≤ φ q) (z z' : Z) :
    0 ≤ M.L φ z z' := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [hφ z] with q hq
  by_cases h : sz q = z'
  · simp [Set.indicator_of_mem, h, hq]
  · simp [Set.indicator_of_notMem, h]

lemma K1_nonneg (z z' : Z) : 0 ≤ M.K1 z z' := L_nonneg βR_nonneg z z'

lemma K0_nonneg (z z' : Z) : 0 ≤ M.K0 z z' := L_nonneg M.β_nonneg z z'

end Model

end WealthPreference
