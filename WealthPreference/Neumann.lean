import WealthPreference.Existence

/-!
# Affine fixed points (Lemma `lem:G_oper`)

For a real square matrix `A` whose powers decay geometrically (`GeomDecay A`, which holds when
`r(A) < 1` by Gelfand's formula), the affine map `G v = A v + b` has the unique fixed point
`v* = (I - A)⁻¹ b`, and `Gⁿ v → v*` for every `v`. For `A ≥ 0`, `G` is monotone, so a
subsolution `v ≤ G v` lies below `v*` and a supersolution `G v ≤ v` above it.
-/

open Filter Topology
open scoped ENNReal Matrix

set_option linter.unusedSectionVars false

namespace WealthPreference

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The powers of `A` decay geometrically: `Σ_j |(Aᵏ)_{ij}| ≤ C σᵏ` with `0 ≤ σ < 1`. -/
def GeomDecay (A : Matrix n n ℝ) : Prop :=
  ∃ C σ : ℝ, 0 ≤ C ∧ 0 ≤ σ ∧ σ < 1 ∧ ∀ k : ℕ, ∀ i, ∑ j, |(A ^ k) i j| ≤ C * σ ^ k

/-- `r(A) < 1` gives geometric decay (Gelfand's formula, `lem:gelfand`). -/
lemma geomDecay_of_specRad {A : Matrix n n ℝ} (h : specRad A < 1) : GeomDecay A := by
  obtain ⟨τ, hτ0, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 h
  have hτ1 : τ < 1 := by
    rwa [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos] at h2
  set σ := (τ + 1) / 2
  have hσ0 : 0 < σ := by simp only [σ]; linarith
  have hσ1 : σ < 1 := by simp only [σ]; linarith
  have hσ : specRad A < ENNReal.ofReal σ :=
    h1.trans_le (ENNReal.ofReal_le_ofReal (by simp only [σ]; linarith))
  obtain ⟨C, hC0, hC⟩ := exists_rowSum_pow_le A hσ0 hσ
  exact ⟨C, σ, hC0, hσ0.le, hσ1, hC⟩

namespace GeomDecay

variable {A : Matrix n n ℝ}

/-- `Aᵏ w → 0`. -/
lemma tendsto_pow_mulVec (h : GeomDecay A) (w : n → ℝ) :
    Tendsto (fun k : ℕ => (A ^ k) *ᵥ w) atTop (𝓝 0) := by
  obtain ⟨C, σ, hC0, hσ0, hσ1, hC⟩ := h
  rw [tendsto_pi_nhds]
  intro i
  set S := ∑ j, |w j|
  have hgeom : Tendsto (fun k : ℕ => C * σ ^ k * S) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one hσ0 hσ1).const_mul C
    simpa using this.mul_const S
  refine squeeze_zero_norm (fun k => ?_) hgeom
  rw [Real.norm_eq_abs]
  calc |((A ^ k) *ᵥ w) i| ≤ ∑ j, |(A ^ k) i j| * |w j| := by
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        exact Finset.sum_congr rfl fun j _ => abs_mul _ _
    _ ≤ ∑ j, |(A ^ k) i j| * S := Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j => |w j|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ j)) (abs_nonneg _)
    _ = (∑ j, |(A ^ k) i j|) * S := by rw [Finset.sum_mul]
    _ ≤ C * σ ^ k * S := mul_le_mul_of_nonneg_right (hC k i)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)

/-- The only solution of `A v = v` is `v = 0`. -/
lemma eq_zero_of_mulVec_eq (h : GeomDecay A) {v : n → ℝ} (hv : A *ᵥ v = v) : v = 0 := by
  have hk : ∀ k : ℕ, (A ^ k) *ᵥ v = v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, hv, ih]
  have := h.tendsto_pow_mulVec v
  simp_rw [hk] at this
  exact tendsto_nhds_unique tendsto_const_nhds this

/-- `I - A` is invertible. -/
lemma isUnit_det (h : GeomDecay A) : IsUnit (1 - A).det := by
  rw [isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  refine hv0 (h.eq_zero_of_mulVec_eq ?_)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv
  exact hv.symm

/-- Geometric decay survives a small scaling: `λ A` decays geometrically for `0 ≤ λ ≤ p`,
for some `p > 1`. -/
lemma exists_smul (h : GeomDecay A) :
    ∃ p : ℝ, 1 < p ∧ ∀ lam : ℝ, 0 ≤ lam → lam ≤ p → GeomDecay (lam • A) := by
  obtain ⟨C, σ, hC0, hσ0, hσ1, hC⟩ := h
  refine ⟨2 / (1 + σ), by rw [lt_div_iff₀ (by linarith)]; linarith, fun lam hl0 hlp => ?_⟩
  have hpσ : 2 / (1 + σ) * σ < 1 := by
    rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  refine ⟨C, lam * σ, hC0, mul_nonneg hl0 hσ0,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlp hσ0) hpσ, fun k i => ?_⟩
  simp only [smul_pow, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (pow_nonneg hl0 k)]
  rw [← Finset.mul_sum, mul_pow]
  calc lam ^ k * ∑ j, |(A ^ k) i j| ≤ lam ^ k * (C * σ ^ k) :=
        mul_le_mul_of_nonneg_left (hC k i) (pow_nonneg hl0 k)
    _ = C * (lam ^ k * σ ^ k) := by ring

end GeomDecay

/-- The affine map `G v = A v + b`. -/
def affine (A : Matrix n n ℝ) (b v : n → ℝ) : n → ℝ := A *ᵥ v + b

/-- **Lemma `lem:G_oper`.** If the powers of `A` decay geometrically (e.g. `r(A) < 1`), then
`v* = (I - A)⁻¹ b` is the unique fixed point of `G v = A v + b`, and `Gⁿ v → v*` for every `v`. -/
theorem lem_G_oper {A : Matrix n n ℝ} (h : GeomDecay A) (b : n → ℝ) :
    affine A b ((1 - A)⁻¹ *ᵥ b) = (1 - A)⁻¹ *ᵥ b ∧
    (∀ u, affine A b u = u → u = (1 - A)⁻¹ *ᵥ b) ∧
    ∀ u, Tendsto (fun k : ℕ => (affine A b)^[k] u) atTop (𝓝 ((1 - A)⁻¹ *ᵥ b)) := by
  set v := (1 - A)⁻¹ *ᵥ b
  have hfix : affine A b v = v := by
    have h1 : (1 - A) *ᵥ v = b := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h.isUnit_det, Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at h1
    simp only [affine]
    rw [← h1]; abel
  refine ⟨hfix, fun u hu => ?_, fun u => ?_⟩
  · have : A *ᵥ (u - v) = u - v := by
      rw [Matrix.mulVec_sub]
      have e1 : A *ᵥ u = u - b := eq_sub_of_add_eq hu
      have e2 : A *ᵥ v = v - b := eq_sub_of_add_eq hfix
      rw [e1, e2]; abel
    exact sub_eq_zero.1 (h.eq_zero_of_mulVec_eq this)
  · have hk : ∀ k : ℕ, (affine A b)^[k] u = v + (A ^ k) *ᵥ (u - v) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        have e2 : A *ᵥ v = v - b := eq_sub_of_add_eq hfix
        rw [Function.iterate_succ_apply', ih]
        simp only [affine]
        rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec_add, e2]
        abel
    simp_rw [hk]
    simpa using (h.tendsto_pow_mulVec (u - v)).const_add v

section Monotone

variable {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j)
include hA

lemma affine_mono {b u u' : n → ℝ} (h : u ≤ u') : affine A b u ≤ affine A b u' := fun i => by
  simp only [affine, Pi.add_apply]
  linarith [mulVec_mono hA h i]

lemma iterate_affine_mono {b u u' : n → ℝ} (h : u ≤ u') (k : ℕ) :
    (affine A b)^[k] u ≤ (affine A b)^[k] u' := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact affine_mono hA ih

/-- A subsolution `u ≤ A u + b` lies below the fixed point. -/
theorem le_fixed_of_le_affine (h : GeomDecay A) {b u : n → ℝ} (hu : u ≤ affine A b u) :
    u ≤ (1 - A)⁻¹ *ᵥ b := by
  have hk : ∀ k : ℕ, u ≤ (affine A b)^[k] u := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact hu.trans (affine_mono hA ih)
  exact ge_of_tendsto' ((lem_G_oper h b).2.2 u) hk

/-- A supersolution `A u + b ≤ u` lies above the fixed point. -/
theorem fixed_le_of_affine_le (h : GeomDecay A) {b u : n → ℝ} (hu : affine A b u ≤ u) :
    (1 - A)⁻¹ *ᵥ b ≤ u := by
  have hk : ∀ k : ℕ, (affine A b)^[k] u ≤ u := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (affine_mono hA ih).trans hu
  exact le_of_tendsto' ((lem_G_oper h b).2.2 u) hk

/-- For `b ≥ 0`, the fixed point is nonnegative. -/
theorem fixed_nonneg (h : GeomDecay A) {b : n → ℝ} (hb : 0 ≤ b) : 0 ≤ (1 - A)⁻¹ *ᵥ b :=
  le_fixed_of_le_affine hA h (fun i => by
    have := hb i
    simp only [affine, Matrix.mulVec_zero, zero_add]
    exact this)

end Monotone

end WealthPreference
