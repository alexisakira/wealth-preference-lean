import WealthPreference.MPC
import WealthPreference.FIterII

/-!
# Proposition `prop:MPC0`: zero asymptotic MPC when `r(K(1-γ)) ≥ 1`

If `K(1-γ)` is irreducible and `r(K(1-γ)) ≥ 1`, then `c*(w,z)/w → 0` for all `z`.

* `δ ≥ γ`: Lemma `lem:F_iter` (ii) gives `Fⁿ 1 → ∞`, and Lemma `lem:mpc_ub_n` bounds the
  asymptotic MPC by `(Fⁿ 1)^{-1/γ} → 0`.
* `δ < γ`, `ψ > 0`: irreducibility and `r ≥ 1` make every row of `K(1-γ)` nonzero, so
  `P_z(β̂R̂ > 0) > 0` and Theorem `thm:MPC0` applies.
* `δ < γ`, `ψ = 0` (not covered by Theorem `thm:MPC0`): `v' = 0`, so the model is also a
  power-utility model with `δ = γ`, and the first case applies.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal Matrix

set_option linter.unusedSectionVars false

namespace WealthPreference

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z] {M : Model Z} {γ δ ψ : ℝ}

/-- An irreducible nonnegative matrix with `r(A) ≥ 1` has no zero row. -/
lemma exists_ne_zero_of_irreducible {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hirr : IsIrreducible A) (hr : 1 ≤ specRad A) (i : n) :
    ∃ j, A i j ≠ 0 := by
  by_contra h
  push Not at h
  by_cases hj : ∃ j, j ≠ i
  · obtain ⟨j, hj⟩ := hj
    rcases Relation.ReflTransGen.cases_head (hirr i j) with h1 | ⟨c, hc, -⟩
    · exact hj h1.symm
    · exact hc.2 (h c)
  · push Not at hj
    have hA : A = 0 := by
      ext k l; rw [hj k, hj l]; exact h i
    have := specRad_le_of_pos_left_eigenvector (M := A) (u := fun _ => 1)
      (fun k l => by rw [hA]; rfl) (fun _ => one_pos) (r := 0) (by rw [hA]; simp)
    rw [ENNReal.ofReal_zero] at this
    exact absurd (hr.trans this) (by simp)

/-- If `P_z(β̂R̂ > 0) = 0`, the row `z` of `K(1-a)` is zero. -/
lemma Kneg_row_zero (a : ℝ) {z : Z} (h : M.Q z {q | 0 < sβ q * sR q} = 0) (z' : Z) :
    M.Kneg a z z' = 0 := by
  unfold Model.Kneg Model.L
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(measure_eq_zero_iff_ae_notMem.1 h), ae_good (M := M) z] with q hq hg
  have h0 : sβ q * sR q = 0 := le_antisymm (not_lt.1 hq) (mul_nonneg hg.1 hg.2.1)
  by_cases hz : sz q = z'
  · simp [Set.indicator_of_mem (show q ∈ {q' : Z × ℝ × ℝ × ℝ | sz q' = z'} from hz), h0]
  · simp [Set.indicator_of_notMem (show q ∉ {q' : Z × ℝ × ℝ × ℝ | sz q' = z'} from hz)]

variable (hA : Asm2i M) {cs : ℝ → Z → ℝ} (hcs : InC M cs) (hfix : M.T cs = cs)
include hA hcs hfix

lemma mpc_zero_of_le (hP : PowerUtil M γ δ ψ) (hγδ : γ ≤ δ) (hK : IntK M γ)
    (hirr : IsIrreducible (M.Kneg γ)) (hr : 1 ≤ specRad (M.Kneg γ)) (z : Z) :
    Tendsto (fun w => cs w z / w) atTop (𝓝 0) := by
  have : Nonempty Z := ⟨z⟩
  have hγ := hP.γ_pos
  have hdiv := (lem_F_iter_ii hγ (Kneg_nonneg γ) (fun z => bF_nonneg (M := M) (γ := γ) (δ := δ) hP.ψ_nonneg z)
    hirr hr).2 1 (fun _ => zero_le_one) z
  have hlim : Tendsto (fun n : ℕ => ((M.F γ δ ψ)^[n] 1) z ^ (-γ⁻¹)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (inv_pos.2 hγ)).comp hdiv
  refine tendsto_of_MPCle_MPCge
    (MPCle_of_tendsto_bound (fun n => mpc_ub_n hA hP hcs hfix hγδ hK n z) hlim) ?_
  intro ε hε
  filter_upwards [eventually_gt_atTop 0] with w hw
  have := hcs.pos w z hw; nlinarith

/-- **Proposition `prop:MPC0`.** If `K(1-γ)` is irreducible and `r(K(1-γ)) ≥ 1`, then
`c*(w,z)/w → 0` for all `z` (for every `ψ ≥ 0`). -/
theorem prop_MPC0 (hP : PowerUtil M γ δ ψ) (hK : IntK M γ) (hirr : IsIrreducible (M.Kneg γ))
    (hr : 1 ≤ specRad (M.Kneg γ)) (z : Z) : Tendsto (fun w => cs w z / w) atTop (𝓝 0) := by
  by_cases hγδ : γ ≤ δ
  · exact mpc_zero_of_le hA hcs hfix hP hγδ hK hirr hr z
  have hδγ : δ < γ := not_le.1 hγδ
  rcases eq_or_lt_of_le hP.ψ_nonneg with hψ | hψ
  · -- `ψ = 0`: also a power-utility model with `δ = γ`.
    have hP' : PowerUtil M γ γ ψ := ⟨hP.γ_pos, hP.γ_pos, hP.ψ_nonneg, hP.up_eq,
      fun w hw => by rw [hP.vp_eq w hw, ← hψ, zero_mul, zero_mul]⟩
    exact mpc_zero_of_le hA hcs hfix hP' le_rfl hK hirr hr z
  · refine (thm_MPC0_i hA hP hcs hfix hδγ hψ (fun z' h => ?_) z).1
    obtain ⟨j, hj⟩ := exists_ne_zero_of_irreducible hirr hr z'
    exact hj (Kneg_row_zero γ h j)

end WealthPreference
