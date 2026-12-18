import WealthPreference.FIter
import WealthPreference.PerronFrobenius

/-!
# Lemma `lem:F_iter` (ii)

If `A ≥ 0` is irreducible and `r(A) ≥ 1`, then `F x = φ(A x + b)` has no fixed point in `ℝ₊^Z`
and `Fⁿ x → ∞` entrywise for every `x ≥ 0`. The proof follows the paper: a fixed point would
satisfy `x ≫ A x`, which a positive left Perron eigenvector rules out; the increasing sequence
`Fⁿ 0` is then unbounded in some coordinate, and irreducibility spreads the divergence.
-/

open Filter Topology Matrix Finset

set_option linter.unusedSectionVars false

namespace WealthPreference

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : ℝ}

lemma lt_phi (hγ : 0 < γ) {t : ℝ} (ht : 0 ≤ t) : t < phi γ t := by
  unfold phi
  have h := Real.rpow_lt_rpow (Real.rpow_nonneg ht γ⁻¹) (lt_one_add (t ^ γ⁻¹)) hγ
  rwa [Real.rpow_inv_rpow ht hγ.ne'] at h

variable {A : Matrix n n ℝ} {b : n → ℝ} (hγ : 0 < γ) (hA : ∀ i j, 0 ≤ A i j) (hb : 0 ≤ b)
include hγ hA hb

lemma mulVec_le_Fmap {x : n → ℝ} (hx : 0 ≤ x) (i : n) : (A *ᵥ x) i ≤ Fmap γ A b x i := by
  have h1 := lt_phi hγ (Amul_add_nonneg hγ hA hb hx i)
  have h2 : 0 ≤ b i := hb i
  simp only [Fmap, Pi.add_apply] at h1 ⊢
  linarith

lemma pow_mulVec_le_iterate {x : n → ℝ} (hx : 0 ≤ x) (k : ℕ) :
    (A ^ k) *ᵥ x ≤ (Fmap γ A b)^[k] x := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro i
    rw [Function.iterate_succ_apply', pow_succ', ← Matrix.mulVec_mulVec]
    exact (mulVec_mono hA ih i).trans
      (mulVec_le_Fmap hγ hA hb (iterate_Fmap_nonneg hγ hA hb hx k) i)

/-- **Lemma `lem:F_iter` (ii).** If `A` is irreducible and `r(A) ≥ 1`, then `F` has no fixed
point in `ℝ₊^Z` and `Fⁿ x → ∞` entrywise for every `x ≥ 0`. -/
theorem lem_F_iter_ii [Nonempty n] (hirr : IsIrreducible A) (hr : 1 ≤ specRad A) :
    (∀ x, 0 ≤ x → Fmap γ A b x ≠ x) ∧
      ∀ x, 0 ≤ x → ∀ i, Tendsto (fun k : ℕ => ((Fmap γ A b)^[k] x) i) atTop atTop := by
  set F := Fmap γ A b
  have hnofix : ∀ x, 0 ≤ x → F x ≠ x := by
    intro x hx hfix
    obtain ⟨r, y, hy, heig⟩ := exists_pos_left_eigenvector hA hirr
    have hlt : ∀ i, (A *ᵥ x) i < x i := fun i => by
      have h1 := lt_phi hγ (Amul_add_nonneg hγ hA hb hx i)
      have h2 : 0 ≤ b i := hb i
      have h3 : F x i = x i := congrFun hfix i
      simp only [F, Fmap, Pi.add_apply] at h1 h3
      linarith
    have hxpos : ∀ i, 0 < x i := fun i => lt_of_le_of_lt (mulVec_nonneg hA hx i) (hlt i)
    have hS : 0 < y ⬝ᵥ x := Finset.sum_pos (fun i _ => mul_pos (hy i) (hxpos i)) univ_nonempty
    have h1 : y ⬝ᵥ (A *ᵥ x) = r * (y ⬝ᵥ x) := by
      rw [dotProduct_mulVec, heig, smul_dotProduct, smul_eq_mul]
    have h2 : y ⬝ᵥ (A *ᵥ x) < y ⬝ᵥ x :=
      Finset.sum_lt_sum_of_nonempty univ_nonempty fun i _ =>
        mul_lt_mul_of_pos_left (hlt i) (hy i)
    have hr1 : r < 1 := by nlinarith
    have := (specRad_le_of_pos_left_eigenvector hA hy heig).trans_lt (ENNReal.ofReal_lt_one.2 hr1)
    exact absurd hr (not_le.2 this)
  refine ⟨hnofix, ?_⟩
  set y : ℕ → n → ℝ := fun k => F^[k] 0
  have hy0 : ∀ k, 0 ≤ y k := fun k => iterate_Fmap_nonneg hγ hA hb le_rfl k
  have hymono : Monotone y := monotone_nat_of_le_succ fun k => by
    have := iterate_Fmap_mono hγ hA hb le_rfl (Fmap_nonneg hγ hA hb 0 le_rfl) k
    simpa [y, Function.iterate_succ_apply] using this
  -- Some coordinate diverges.
  obtain ⟨i₀, hi₀⟩ : ∃ i, Tendsto (fun k => y k i) atTop atTop := by
    by_contra h
    push Not at h
    have hbdd : ∀ i, BddAbove (Set.range fun k => y k i) := fun i => by
      by_contra hb'
      exact h i (tendsto_atTop_atTop_of_monotone (fun a b hab => hymono hab i) fun B => by
        rw [not_bddAbove_iff] at hb'
        obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hb' B
        exact ⟨k, hk.le⟩)
    set L : n → ℝ := fun i => ⨆ k, y k i
    have hL : Tendsto y atTop (𝓝 L) := tendsto_pi_nhds.2 fun i =>
      tendsto_atTop_ciSup (fun a b hab => hymono hab i) (hbdd i)
    have hL0 : 0 ≤ L := ge_of_tendsto' hL hy0
    have h1 : Tendsto (fun k => F (y k)) atTop (𝓝 (F L)) :=
      ((continuous_Fmap hγ hA hb).tendsto L).comp hL
    have h2 : Tendsto (fun k => F (y k)) atTop (𝓝 L) := by
      refine (hL.comp (tendsto_add_atTop_nat 1)).congr fun k => ?_
      simp [y, Function.iterate_succ_apply']
    exact hnofix L hL0 (tendsto_nhds_unique h1 h2)
  -- Irreducibility spreads the divergence.
  have hall : ∀ i, Tendsto (fun k => y k i) atTop atTop := by
    intro i
    obtain ⟨m, hm⟩ := exists_pow_pos_of_access hA (hirr i i₀)
    rw [← tendsto_add_atTop_iff_nat m]
    refine tendsto_atTop_mono (fun k => ?_) (hi₀.const_mul_atTop hm)
    have e : y (k + m) = F^[m] (y k) := by
      simp only [y]; rw [add_comm, Function.iterate_add_apply]
    rw [e]
    refine le_trans ?_ (pow_mulVec_le_iterate hγ hA hb (hy0 k) m i)
    exact Finset.single_le_sum (f := fun j => (A ^ m) i j * y k j)
      (fun j _ => mul_nonneg (pow_nonneg_of_nonneg hA m i j) (hy0 k j)) (mem_univ i₀)
  intro x hx i
  exact tendsto_atTop_mono (fun k => iterate_Fmap_mono hγ hA hb le_rfl hx k i) (hall i)

end WealthPreference
