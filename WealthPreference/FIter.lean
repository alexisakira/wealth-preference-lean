import WealthPreference.Neumann

/-!
# The power-transformed affine map (Lemma `lem:F_iter` (i))

For `γ > 0` let `φ(t) = (1 + t^{1/γ})^γ` and, for a nonnegative matrix `A` and `b ≥ 0`,
`F x = φ(A x + b)` (entrywise). If the powers of `A` decay geometrically (e.g. `r(A) < 1`), then
`F` has a unique fixed point `x*` in `ℝ₊^Z` and `Fⁿ x → x*` for every `x ≥ 0`
(`lem_F_iter_i`).

The paper derives this from a fixed-point theorem for monotone concave or convex operators
(`lem:mono_fpt`, cited to Zhang 2013). We use a self-contained argument instead:
* uniqueness from the strict subhomogeneity `φ(λt) < λ φ(t)` for `λ > 1` (`phi_lt_mul`);
* existence and convergence from the monotone iterates `Fⁿ 0 ↑` and `Fⁿ v₁ ↓`, where
  `v₁ = (I - pA)⁻¹(pb + q1)` is the paper's upper bound.
-/

open Filter Topology Set
open scoped Matrix

set_option linter.unusedSectionVars false

namespace WealthPreference

/-- `φ(t) = (1 + t^{1/γ})^γ`. -/
noncomputable def phi (γ t : ℝ) : ℝ := (1 + t ^ γ⁻¹) ^ γ

section Phi

variable {γ : ℝ} (hγ : 0 < γ)
include hγ

lemma one_add_rpow_pos {t : ℝ} (ht : 0 ≤ t) : 0 < 1 + t ^ γ⁻¹ := by
  have := Real.rpow_nonneg ht γ⁻¹; linarith

lemma one_le_phi {t : ℝ} (ht : 0 ≤ t) : 1 ≤ phi γ t :=
  Real.one_le_rpow (by have := Real.rpow_nonneg ht γ⁻¹; linarith) hγ.le

lemma phi_pos {t : ℝ} (ht : 0 ≤ t) : 0 < phi γ t := lt_of_lt_of_le one_pos (one_le_phi hγ ht)

lemma phi_mono {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : phi γ s ≤ phi γ t := by
  unfold phi
  refine Real.rpow_le_rpow (one_add_rpow_pos hγ hs).le ?_ hγ.le
  have := Real.rpow_le_rpow hs hst (inv_pos.2 hγ).le
  linarith

lemma continuous_phi : Continuous (phi γ) := by
  unfold phi
  refine Continuous.rpow_const (continuous_const.add
    (Continuous.rpow_const continuous_id fun _ => Or.inr (inv_pos.2 hγ).le)) fun _ => Or.inr hγ.le

/-- Strict subhomogeneity: `φ(λt) < λ φ(t)` for `λ > 1`, `t ≥ 0`. -/
lemma phi_lt_mul {lam t : ℝ} (hlam : 1 < lam) (ht : 0 ≤ t) : phi γ (lam * t) < lam * phi γ t := by
  have hlam0 : 0 ≤ lam := by linarith
  have ha : 1 < lam ^ γ⁻¹ := Real.one_lt_rpow hlam (inv_pos.2 hγ)
  have htp : 0 ≤ t ^ γ⁻¹ := Real.rpow_nonneg ht _
  unfold phi
  rw [Real.mul_rpow hlam0 ht]
  calc (1 + lam ^ γ⁻¹ * t ^ γ⁻¹) ^ γ < (lam ^ γ⁻¹ * (1 + t ^ γ⁻¹)) ^ γ := by
        refine Real.rpow_lt_rpow (by positivity) ?_ hγ
        nlinarith
    _ = lam * (1 + t ^ γ⁻¹) ^ γ := by
        rw [Real.mul_rpow (Real.rpow_nonneg hlam0 _) (by positivity),
          Real.rpow_inv_rpow hlam0 hγ.ne']

/-- `φ(t) ≤ pt + q` for any `p > 1` and some `q ≥ 0` (since `φ(t)/t → 1`). -/
lemma exists_phi_le_lin {p : ℝ} (hp : 1 < p) : ∃ q, 0 ≤ q ∧ ∀ t, 0 ≤ t → phi γ t ≤ p * t + q := by
  set a := p ^ γ⁻¹
  have ha : 1 < a := Real.one_lt_rpow hp (inv_pos.2 hγ)
  have hp0 : 0 ≤ p := by linarith
  set T0 := (1 / (a - 1)) ^ γ
  have hT0 : 0 ≤ T0 := Real.rpow_nonneg (one_div_nonneg.2 (by linarith)) _
  refine ⟨phi γ T0, (phi_pos hγ hT0).le, fun t ht => ?_⟩
  rcases le_total t T0 with h | h
  · have := phi_mono hγ ht h
    nlinarith
  · have h1 : 1 / (a - 1) ≤ t ^ γ⁻¹ := by
      have := Real.rpow_le_rpow hT0 h (inv_pos.2 hγ).le
      rwa [Real.rpow_rpow_inv (one_div_nonneg.2 (by linarith)) hγ.ne'] at this
    have h2 : 1 + t ^ γ⁻¹ ≤ (p * t) ^ γ⁻¹ := by
      rw [Real.mul_rpow hp0 ht]
      have h3 : 1 ≤ (a - 1) * t ^ γ⁻¹ := by
        rw [div_le_iff₀ (by linarith)] at h1; linarith
      nlinarith
    have : phi γ t ≤ p * t := by
      unfold phi
      calc (1 + t ^ γ⁻¹) ^ γ ≤ ((p * t) ^ γ⁻¹) ^ γ :=
            Real.rpow_le_rpow (one_add_rpow_pos hγ ht).le h2 hγ.le
        _ = p * t := Real.rpow_inv_rpow (mul_nonneg hp0 ht) hγ.ne'
    linarith [(phi_pos hγ hT0).le]

end Phi

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `F x = φ(A x + b)`, eq. (F) and Lemma `lem:F_iter`. -/
noncomputable def Fmap (γ : ℝ) (A : Matrix n n ℝ) (b x : n → ℝ) : n → ℝ :=
  fun z => phi γ ((A *ᵥ x + b) z)

section FIter

variable {γ : ℝ} {A : Matrix n n ℝ} {b : n → ℝ}
  (hγ : 0 < γ) (hA : ∀ i j, 0 ≤ A i j) (hb : 0 ≤ b)
include hγ hA hb

lemma Amul_add_nonneg {x : n → ℝ} (hx : 0 ≤ x) : 0 ≤ A *ᵥ x + b := fun i => by
  have h1 := mulVec_nonneg hA hx i
  have h2 : 0 ≤ b i := hb i
  simp only [Pi.add_apply, Pi.zero_apply]; linarith

lemma Fmap_nonneg (x : n → ℝ) (hx : 0 ≤ x) : 0 ≤ Fmap γ A b x := fun i =>
  (phi_pos hγ (Amul_add_nonneg hγ hA hb hx i)).le

lemma one_le_Fmap (x : n → ℝ) (hx : 0 ≤ x) (i : n) : 1 ≤ Fmap γ A b x i :=
  one_le_phi hγ (Amul_add_nonneg hγ hA hb hx i)

lemma Fmap_mono {x y : n → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : Fmap γ A b x ≤ Fmap γ A b y :=
  fun i => phi_mono hγ (Amul_add_nonneg hγ hA hb hx i)
    (by have := mulVec_mono hA hxy i; simp only [Pi.add_apply]; linarith)

lemma continuous_Fmap : Continuous (Fmap γ A b) := by
  unfold Fmap
  refine continuous_pi fun i => (continuous_phi hγ).comp ?_
  exact (continuous_apply i).comp ((Continuous.matrix_mulVec continuous_const continuous_id).add
    continuous_const)

lemma iterate_Fmap_nonneg {x : n → ℝ} (hx : 0 ≤ x) (k : ℕ) : 0 ≤ (Fmap γ A b)^[k] x := by
  induction k with
  | zero => exact hx
  | succ k ih => rw [Function.iterate_succ_apply']; exact Fmap_nonneg hγ hA hb _ ih

lemma iterate_Fmap_mono {x y : n → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (k : ℕ) :
    (Fmap γ A b)^[k] x ≤ (Fmap γ A b)^[k] y := by
  induction k with
  | zero => exact hxy
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Fmap_mono hγ hA hb (iterate_Fmap_nonneg hγ hA hb hx k) ih

/-- Uniqueness of the fixed point in `ℝ₊^Z` (no condition on `r(A)` is needed). -/
theorem Fmap_fixed_unique {x y : n → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hFx : Fmap γ A b x = x) (hFy : Fmap γ A b y = y) : x = y := by
  -- `x ≤ y`, and symmetrically.
  have key : ∀ x y : n → ℝ, 0 ≤ x → 0 ≤ y → Fmap γ A b x = x → Fmap γ A b y = y → x ≤ y := by
    intro x y hx hy hFx hFy
    intro i
    by_contra hlt
    simp only [not_le] at hlt
    have hy1 : ∀ j, 1 ≤ y j := fun j => by rw [← hFy]; exact one_le_Fmap hγ hA hb y hy j
    obtain ⟨j0, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j => x j / y j)
      ⟨i, Finset.mem_univ i⟩
    set lam := x j0 / y j0
    have hy0 : ∀ j, 0 < y j := fun j => lt_of_lt_of_le one_pos (hy1 j)
    have hxl : ∀ j, x j ≤ lam * y j := fun j => by
      have := hj0 j (Finset.mem_univ j)
      rwa [div_le_iff₀ (hy0 j)] at this
    have hlam : 1 < lam := by
      have := hj0 i (Finset.mem_univ i)
      have h1 : 1 < x i / y i := by rw [one_lt_div (hy0 i)]; exact hlt
      linarith
    -- `x = F x ≤ F(λ y) ≤ φ(λ (A y + b)) < λ φ(A y + b) = λ y`.
    have hlt' : x j0 < lam * y j0 := by
      have hAy := Amul_add_nonneg hγ hA hb hy j0
      calc x j0 = Fmap γ A b x j0 := by rw [hFx]
        _ ≤ phi γ (lam * (A *ᵥ y + b) j0) := by
            refine phi_mono hγ (Amul_add_nonneg hγ hA hb hx j0) ?_
            have h1 : (A *ᵥ x) j0 ≤ (A *ᵥ (lam • y)) j0 := mulVec_mono hA (fun j => by
              simp only [Pi.smul_apply, smul_eq_mul]; exact hxl j) j0
            rw [Matrix.mulVec_smul] at h1
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 ⊢
            have : 0 ≤ b j0 := hb j0
            nlinarith
        _ < lam * phi γ ((A *ᵥ y + b) j0) := phi_lt_mul hγ hlam hAy
        _ = lam * y j0 := by
            congr 1
            exact congrFun hFy j0
    have : lam * y j0 = x j0 := by simp only [lam]; field_simp [(hy0 j0).ne']
    linarith
  exact le_antisymm (key x y hx hy hFx hFy) (key y x hy hx hFy hFx)

/-- **Lemma `lem:F_iter` (i).** If the powers of `A` decay geometrically (e.g. `r(A) < 1`),
then `F x = φ(Ax + b)` has a unique fixed point `x*` in `ℝ₊^Z` (with `x* ≥ 1`), and
`Fⁿ x → x*` for every `x ≥ 0`. -/
theorem lem_F_iter_i (h : GeomDecay A) :
    ∃ xs : n → ℝ, 0 ≤ xs ∧ (∀ i, 1 ≤ xs i) ∧ Fmap γ A b xs = xs ∧
      (∀ x, 0 ≤ x → Fmap γ A b x = x → x = xs) ∧
      ∀ x, 0 ≤ x → Tendsto (fun k : ℕ => (Fmap γ A b)^[k] x) atTop (𝓝 xs) := by
  obtain ⟨C, σ, hC0, hσ0, hσ1, hC⟩ := h
  -- `p > 1` with `pσ < 1`.
  set p := 2 / (1 + σ)
  have hp : 1 < p := by rw [lt_div_iff₀ (by linarith)]; linarith
  have hp0 : 0 ≤ p := by linarith
  have hpσ : p * σ < 1 := by
    simp only [p]; rw [div_mul_eq_mul_div, div_lt_one (by linarith)]; linarith
  have hpA : GeomDecay (p • A) := by
    refine ⟨C, p * σ, hC0, mul_nonneg hp0 hσ0, hpσ, fun k i => ?_⟩
    simp only [smul_pow, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (pow_nonneg hp0 k)]
    rw [← Finset.mul_sum, mul_pow]
    calc p ^ k * ∑ j, |(A ^ k) i j| ≤ p ^ k * (C * σ ^ k) :=
          mul_le_mul_of_nonneg_left (hC k i) (pow_nonneg hp0 k)
      _ = C * (p ^ k * σ ^ k) := by ring
  have hpA0 : ∀ i j, 0 ≤ (p • A) i j := fun i j => by
    simp only [Matrix.smul_apply, smul_eq_mul]; exact mul_nonneg hp0 (hA i j)
  obtain ⟨q0, hq00, hq0⟩ := exists_phi_le_lin hγ hp
  -- Upper bounds `v₁ = (I - pA)⁻¹(pb + q1)` with `Fv₁ ≤ v₁` and `v₁ ≥ q`.
  have hv1 : ∀ q, q0 ≤ q → ∃ v : n → ℝ, 0 ≤ v ∧ (∀ i, q ≤ v i) ∧ Fmap γ A b v ≤ v := by
    intro q hq
    set v := (1 - p • A)⁻¹ *ᵥ (p • b + fun _ => q)
    have hbq : 0 ≤ p • b + fun _ => q := fun i => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have : 0 ≤ b i := hb i; nlinarith
    have hv0 : 0 ≤ v := fixed_nonneg hpA0 hpA hbq
    have hfix := (lem_G_oper hpA (p • b + fun _ => q)).1
    simp only [affine] at hfix
    have hAv0 : 0 ≤ (p • A) *ᵥ v := fun i => mulVec_nonneg hpA0 hv0 i
    refine ⟨v, hv0, fun i => ?_, fun i => ?_⟩
    · have := congrFun hfix i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      have := hAv0 i; have : 0 ≤ b i := hb i
      simp only [Pi.zero_apply] at *
      nlinarith
    · have := congrFun hfix i
      rw [Matrix.smul_mulVec] at this
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      calc Fmap γ A b v i ≤ p * (A *ᵥ v + b) i + q0 :=
            hq0 _ (Amul_add_nonneg hγ hA hb hv0 i)
        _ ≤ v i := by simp only [Pi.add_apply]; linarith
  -- Increasing iterates from `0`.
  set F := Fmap γ A b
  have hF0 : (0 : n → ℝ) ≤ F 0 := Fmap_nonneg hγ hA hb 0 le_rfl
  obtain ⟨v1, hv10, -, hFv1⟩ := hv1 q0 le_rfl
  have hlow_mono : Monotone fun k : ℕ => F^[k] 0 := by
    refine monotone_nat_of_le_succ fun k => ?_
    rw [Function.iterate_succ_apply]
    exact iterate_Fmap_mono hγ hA hb le_rfl hF0 k
  have hup_le : ∀ v : n → ℝ, 0 ≤ v → F v ≤ v → ∀ k : ℕ, F^[k] v ≤ v := by
    intro v hv hFv k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (Fmap_mono hγ hA hb (iterate_Fmap_nonneg hγ hA hb hv k) ih).trans hFv
  have hlow_le : ∀ k, F^[k] 0 ≤ v1 := fun k =>
    (iterate_Fmap_mono hγ hA hb le_rfl hv10 k).trans (hup_le v1 hv10 hFv1 k)
  -- The limit of the increasing iterates is a fixed point.
  have hbdd : BddAbove (range fun k : ℕ => F^[k] 0) := ⟨v1, by rintro _ ⟨k, rfl⟩; exact hlow_le k⟩
  set xs := ⨆ k : ℕ, F^[k] 0
  have hlim : Tendsto (fun k : ℕ => F^[k] 0) atTop (𝓝 xs) := tendsto_atTop_ciSup hlow_mono hbdd
  have hxs0 : 0 ≤ xs := ge_of_tendsto' hlim fun k => iterate_Fmap_nonneg hγ hA hb le_rfl k
  have hFxs : F xs = xs := by
    have h1 : Tendsto (fun k : ℕ => F (F^[k] 0)) atTop (𝓝 (F xs)) :=
      ((continuous_Fmap hγ hA hb).tendsto xs).comp hlim
    have h2 : Tendsto (fun k : ℕ => F (F^[k] 0)) atTop (𝓝 xs) := by
      have := hlim.comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k => ?_
      simp only [Function.comp, Function.iterate_succ_apply']
    exact tendsto_nhds_unique h1 h2
  have huniq : ∀ x, 0 ≤ x → F x = x → x = xs := fun x hx hFx =>
    Fmap_fixed_unique hγ hA hb hx hxs0 hFx hFxs
  refine ⟨xs, hxs0, fun i => ?_, hFxs, huniq, fun x hx => ?_⟩
  · rw [← hFxs]; exact one_le_Fmap hγ hA hb xs hxs0 i
  -- Convergence from `x`: squeeze between `Fⁿ 0` and `Fⁿ v` with `v ≥ x`, `Fv ≤ v`.
  obtain ⟨v, hv0, hvq, hFv⟩ := hv1 (max q0 (∑ i, x i)) (le_max_left _ _)
  have hxv : x ≤ v := fun i => by
    have h1 : x i ≤ ∑ j, x j := Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
    linarith [hvq i, le_max_right q0 (∑ j, x j)]
  have hup_anti : Antitone fun k : ℕ => F^[k] v := by
    refine antitone_nat_of_succ_le fun k => ?_
    rw [Function.iterate_succ_apply]
    exact iterate_Fmap_mono hγ hA hb (Fmap_nonneg hγ hA hb v hv0) hFv k
  set ys : n → ℝ := fun i => ⨅ k : ℕ, F^[k] v i
  have hlim' : Tendsto (fun k : ℕ => F^[k] v) atTop (𝓝 ys) := by
    rw [tendsto_pi_nhds]
    intro i
    exact tendsto_atTop_ciInf (fun k l hkl => hup_anti hkl i)
      ⟨0, by rintro _ ⟨k, rfl⟩; exact iterate_Fmap_nonneg hγ hA hb hv0 k i⟩
  have hys0 : 0 ≤ ys := ge_of_tendsto' hlim' fun k => iterate_Fmap_nonneg hγ hA hb hv0 k
  have hFys : F ys = ys := by
    have h1 : Tendsto (fun k : ℕ => F (F^[k] v)) atTop (𝓝 (F ys)) :=
      ((continuous_Fmap hγ hA hb).tendsto ys).comp hlim'
    have h2 : Tendsto (fun k : ℕ => F (F^[k] v)) atTop (𝓝 ys) := by
      have := hlim'.comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k => ?_
      simp only [Function.comp, Function.iterate_succ_apply']
    exact tendsto_nhds_unique h1 h2
  rw [huniq ys hys0 hFys] at hlim'
  rw [tendsto_pi_nhds]
  intro i
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le (tendsto_pi_nhds.1 hlim i)
    (tendsto_pi_nhds.1 hlim' i)
    (fun k => iterate_Fmap_mono hγ hA hb le_rfl hx k i)
    (fun k => iterate_Fmap_mono hγ hA hb hx hxv k i)

end FIter

end WealthPreference
