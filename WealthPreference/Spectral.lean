import Mathlib

/-!
# Spectral radius of a nonnegative matrix (Appendix A.1)

* `specRad A`: the spectral radius `r(A)` of a real square matrix, eq. (spectral_radius): the
  largest modulus of a complex eigenvalue, i.e. Mathlib's `spectralRadius ℂ` of `A` viewed as a
  complex matrix.
* `exists_rowSum_pow_le` (**Lemma `lem:gelfand`**, in the form used in the paper): if
  `r(A) < σ`, then `‖Aⁿ‖ ≤ C σⁿ` for all `n` in the row-sum norm. This is Gelfand's formula,
  proved in Mathlib for complex Banach algebras.
* `mulVec_pow_le`: for a nonnegative matrix and `a ≥ 0`, `(Aⁿ a)(i) ≤ C σⁿ max a`.
-/

open Filter Topology
open scoped ENNReal NNReal Matrix

namespace WealthPreference

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The spectral radius `r(A)` of a real square matrix: the largest modulus of its (complex)
eigenvalues, eq. (spectral_radius). -/
noncomputable def specRad (A : Matrix n n ℝ) : ℝ≥0∞ :=
  spectralRadius ℂ (A.map (algebraMap ℝ ℂ))

/-- **Lemma `lem:gelfand`** (consequence used in the paper). If `r(A) < σ`, the row sums of
`|Aᵏ|` are at most `C σᵏ` for some `C ≥ 0` and all `k`. -/
theorem exists_rowSum_pow_le (A : Matrix n n ℝ) {σ : ℝ} (hσ0 : 0 < σ)
    (hσ : specRad A < ENNReal.ofReal σ) :
    ∃ C, 0 ≤ C ∧ ∀ k : ℕ, ∀ i, ∑ j, |(A ^ k) i j| ≤ C * σ ^ k := by
  let _ : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have : CompleteSpace (Matrix n n ℂ) := FiniteDimensional.complete ℂ _
  set a : Matrix n n ℂ := A.map (algebraMap ℝ ℂ)
  -- Row sums of `|Aᵏ|` are bounded by `‖aᵏ‖`.
  have hrow : ∀ k : ℕ, ∀ i, ∑ j, |(A ^ k) i j| ≤ ‖a ^ k‖ := by
    intro k i
    have hak : a ^ k = (A ^ k).map (algebraMap ℝ ℂ) := (Matrix.map_pow A _ k).symm
    rw [hak, Matrix.linfty_opNorm_def]
    have := Finset.le_sup (f := fun i : n => ∑ j : n,
      ‖((A ^ k).map (algebraMap ℝ ℂ)) i j‖₊) (Finset.mem_univ i)
    refine le_trans (le_of_eq ?_) (NNReal.coe_le_coe.2 this)
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.map_apply, Complex.norm_real, Real.norm_eq_abs]
  -- Gelfand's formula.
  have hg := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hg.eventually (gt_mem_nhds hσ))
  have hbig : ∀ k, N ≤ k → 1 ≤ k → ‖a ^ k‖ ≤ σ ^ k := by
    intro k hk hk1
    have h1 := hN k hk
    rw [ENNReal.ofReal_lt_ofReal_iff hσ0] at h1
    have hk0 : k ≠ 0 := by omega
    have h2 : (‖a ^ k‖ ^ (1 / k : ℝ)) ^ k = ‖a ^ k‖ := by
      rw [one_div]; exact Real.rpow_inv_natCast_pow (norm_nonneg _) hk0
    rw [← h2]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (norm_nonneg _) _) h1.le k
  -- Constant for the first `N` powers.
  set C := ∑ k ∈ Finset.range (N + 1), ‖a ^ k‖ / σ ^ k + 1
  have hC0 : 0 ≤ C := by
    have : 0 ≤ ∑ k ∈ Finset.range (N + 1), ‖a ^ k‖ / σ ^ k :=
      Finset.sum_nonneg fun k _ => div_nonneg (norm_nonneg _) (pow_nonneg hσ0.le k)
    linarith
  refine ⟨C, hC0, fun k i => (hrow k i).trans ?_⟩
  have hσk : 0 < σ ^ k := pow_pos hσ0 k
  rcases le_or_gt k N with hk | hk
  · have : ‖a ^ k‖ / σ ^ k ≤ C := by
      have := Finset.single_le_sum (f := fun k => ‖a ^ k‖ / σ ^ k)
        (fun k _ => div_nonneg (norm_nonneg _) (pow_nonneg hσ0.le k))
        (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
      linarith
    rwa [div_le_iff₀ hσk] at this
  · have h := hbig k hk.le (by omega)
    have : σ ^ k ≤ C * σ ^ k := by
      have : 1 ≤ C := by
        have : 0 ≤ ∑ k ∈ Finset.range (N + 1), ‖a ^ k‖ / σ ^ k :=
          Finset.sum_nonneg fun k _ => div_nonneg (norm_nonneg _) (pow_nonneg hσ0.le k)
        linarith
      nlinarith
    linarith

/-- Entries of powers of a nonnegative matrix are nonnegative. -/
lemma pow_nonneg_of_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) (k : ℕ) (i j : n) :
    0 ≤ (A ^ k) i j := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (ih i l) (hA l j)

omit [DecidableEq n] in
/-- `A a ≥ 0` for nonnegative `A` and `a`. -/
lemma mulVec_nonneg {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {a : n → ℝ} (ha : ∀ i, 0 ≤ a i)
    (i : n) : 0 ≤ (A *ᵥ a) i :=
  Finset.sum_nonneg fun j _ => mul_nonneg (hA i j) (ha j)

omit [DecidableEq n] in
/-- Monotonicity of `a ↦ A a` for nonnegative `A`. -/
lemma mulVec_mono {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {a b : n → ℝ} (hab : ∀ i, a i ≤ b i)
    (i : n) : (A *ᵥ a) i ≤ (A *ᵥ b) i :=
  Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hab j) (hA i j)

/-- If `r(A) < σ` and `A ≥ 0`, then `(Aᵏ a)(i) ≤ C σᵏ M` whenever `0 ≤ a ≤ M`. -/
lemma mulVec_pow_le {A : Matrix n n ℝ} (hA : ∀ i j, 0 ≤ A i j) {C σ : ℝ}
    (hC : ∀ k : ℕ, ∀ i, ∑ j, |(A ^ k) i j| ≤ C * σ ^ k) {a : n → ℝ} {M : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hM : ∀ i, a i ≤ M) (k : ℕ) (i : n) :
    ((A ^ k) *ᵥ a) i ≤ C * σ ^ k * M := by
  have hM0 : 0 ≤ M := by
    by_cases h : Nonempty n
    · obtain ⟨j⟩ := h; exact (ha j).trans (hM j)
    · exfalso; exact h ⟨i⟩
  calc ((A ^ k) *ᵥ a) i = ∑ j, (A ^ k) i j * a j := rfl
    _ ≤ ∑ j, |(A ^ k) i j| * M := Finset.sum_le_sum fun j _ => by
        rw [abs_of_nonneg (pow_nonneg_of_nonneg hA k i j)]
        exact mul_le_mul_of_nonneg_left (hM j) (pow_nonneg_of_nonneg hA k i j)
    _ = (∑ j, |(A ^ k) i j|) * M := by rw [Finset.sum_mul]
    _ ≤ C * σ ^ k * M := mul_le_mul_of_nonneg_right (hC k i) hM0

end WealthPreference
