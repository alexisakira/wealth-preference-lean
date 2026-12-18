import WealthPreference.Optimality

/-!
# Warm-glow bequests under random mortality, eq. (bequest_equivalence)

Let `s ∈ (0, 1)` be the survival probability (`q` in the paper) and `β̃_t = β_t / s` the discount
factor before the mortality adjustment, so that `β_t = s β̃_t` is the discount factor of the model.
If death occurs at date `t`, the estate `w_t` gives warm-glow utility `b(w_t)`. After integrating
out the mortality shock, the expected utility through date `T` is eq. (bequest_utility):

`B_{c,T} = E[Σ_{t=0}^T s^t (∏_{i ≤ t} β̃_i) u(c_t) + Σ_{t=1}^T (1-s) s^{t-1} (∏_{i ≤ t} β̃_i) b(w_t)]`.

Pathwise, this sum satisfies the recursion (`bsum`)

`B_T(x) = u(c_0) + β̃_1 ((1-s) b(w_1) + s B_{T-1}(x_1))`, `B_0(x) = u(c_0)`,

which is how we define it. With `v = (1-s)/s · b`, eq. (bequest_equivalence) says
`B_{c,T}(w,z) = V_{c,T}(w,z) - v(w)`, so the bequest problem and the wealth-preference problem
have the same overtaking order (`bequest_overtakes_iff`).
-/

open MeasureTheory ProbabilityTheory Filter Topology Set

set_option linter.unusedSectionVars false

namespace WealthPreference

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z] {M : Model Z}

open Model

/-- The pathwise bequest payoff through date `T`, with survival probability `s`, consumption
utility `u` and bequest utility `b` (see the module docstring). -/
noncomputable def bsum (s : ℝ) (u b : ℝ → ℝ) (c : ℝ → Z → ℝ) :
    (T : ℕ) → ℝ × Z → (Fin T → Shock Z) → ℝ
  | 0, x, _ => u (c x.1 x.2)
  | T + 1, x, p => u (c x.1 x.2) + sβ (p 0) / s *
      ((1 - s) * b (polStep c x (p 0)).1 + s * bsum s u b c T (polStep c x (p 0)) (Fin.tail p))

namespace Model

/-- `B_{c,T}(w, z)`, eq. (bequest_utility). -/
noncomputable def B (M : Model Z) (s : ℝ) (u b : ℝ → ℝ) (c : ℝ → Z → ℝ) (T : ℕ) (w : ℝ)
    (z : Z) : ℝ :=
  ∫ p, bsum s u b c T (w, z) p ∂(M.path T z)

end Model

/-- Pathwise form of eq. (bequest_equivalence). -/
lemma bsum_eq {s : ℝ} (hs : s ≠ 0) (u b : ℝ → ℝ) (c : ℝ → Z → ℝ) :
    ∀ (T : ℕ) (x : ℝ × Z) (p : Fin T → Shock Z),
      bsum s u b c T x p = dsum (polStep c) (fun x => u (c x.1 x.2) + (1 - s) / s * b x.1) T x p
        - (1 - s) / s * b x.1
  | 0, x, p => by simp [bsum]
  | T + 1, x, p => by
    simp only [bsum, dsum]
    rw [bsum_eq hs u b c T]
    field_simp
    ring

/-- **Eq. (bequest_equivalence).** With `v = (1-s)/s · b` and the discount factor `β = s β̃`,
`B_{c,T}(w,z) = V_{c,T}(w,z) - v(w)` whenever the payoff of `V_{c,T}` is integrable. -/
theorem bequest_equivalence {s : ℝ} (hs : s ≠ 0) (u b : ℝ → ℝ) (c : ℝ → Z → ℝ) (T : ℕ) (w : ℝ)
    (z : Z) (hint : Integrable (fun p => dsum (polStep c)
      (fun x => u (c x.1 x.2) + (1 - s) / s * b x.1) T (w, z) p) (M.path T z)) :
    M.B s u b c T w z = M.V u (fun w => (1 - s) / s * b w) c T w z - (1 - s) / s * b w := by
  unfold Model.B Model.V
  simp_rw [bsum_eq hs u b c T]
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]

/-- The bequest problem and the wealth-preference problem with `v = (1-s)/s · b` induce the same
overtaking order: `B_{c₂,T} - B_{c₁,T} = V_{c₂,T} - V_{c₁,T}`. -/
theorem bequest_diff {s : ℝ} (hs : s ≠ 0) (u b : ℝ → ℝ) (c₁ c₂ : ℝ → Z → ℝ) (T : ℕ) (w : ℝ)
    (z : Z) (hint₁ : Integrable (fun p => dsum (polStep c₁)
      (fun x => u (c₁ x.1 x.2) + (1 - s) / s * b x.1) T (w, z) p) (M.path T z))
    (hint₂ : Integrable (fun p => dsum (polStep c₂)
      (fun x => u (c₂ x.1 x.2) + (1 - s) / s * b x.1) T (w, z) p) (M.path T z)) :
    M.B s u b c₂ T w z - M.B s u b c₁ T w z =
      M.V u (fun w => (1 - s) / s * b w) c₂ T w z - M.V u (fun w => (1 - s) / s * b w) c₁ T w z := by
  rw [bequest_equivalence hs u b c₁ T w z hint₁, bequest_equivalence hs u b c₂ T w z hint₂]
  ring

/-- Hence `c₁` overtakes `c₂` in the bequest problem iff it does in the wealth-preference
problem. -/
theorem bequest_overtakes_iff {s : ℝ} (hs : s ≠ 0) (u b : ℝ → ℝ) (c₁ c₂ : ℝ → Z → ℝ)
    (hint₁ : ∀ T w z, 0 < w → Integrable (fun p => dsum (polStep c₁)
      (fun x => u (c₁ x.1 x.2) + (1 - s) / s * b x.1) T (w, z) p) (M.path T z))
    (hint₂ : ∀ T w z, 0 < w → Integrable (fun p => dsum (polStep c₂)
      (fun x => u (c₂ x.1 x.2) + (1 - s) / s * b x.1) T (w, z) p) (M.path T z)) :
    (∀ w z, 0 < w → ∀ ε > 0, ∀ᶠ T in atTop, M.B s u b c₂ T w z - M.B s u b c₁ T w z ≤ ε) ↔
      M.Overtakes u (fun w => (1 - s) / s * b w) c₁ c₂ := by
  unfold Model.Overtakes
  refine forall_congr' fun w => forall_congr' fun z => forall_congr' fun hw =>
    forall₂_congr fun ε _ => eventually_congr (Eventually.of_forall fun T => ?_)
  rw [bequest_diff hs u b c₁ c₂ T w z (hint₁ T w z hw) (hint₂ T w z hw)]

end WealthPreference
