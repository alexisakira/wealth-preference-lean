# Roadmap

Source: Qingyin Ma and Alexis Akira Toda, "Wealth Preferences and the Upper Tail of Consumption",
arXiv:2509.12195 (`wealth_preference_9.tex`).

Labels below are the LaTeX labels in the paper. ✓ = formalized, with no `sorry` and only the
standard axioms (checked by `PaperResults.lean`). ○ = planned. ✗ = not planned.

**Status (Dec 18 2026): Parts A, B and C done. Only `lem:Lphi` (ii) (eq. (rK), an interpretation) remains open.**

## Part A. Optimality and existence (Section 3, Appendix B.1–B.2)

| Result | Status | Lean | Notes |
|---|---|---|---|
| `prop:optimal` (Euler + transversality ⇒ optimal, overtaking criterion) | ✓ | `prop_optimal` | Proved here, not cited. Needs `V_{c,T}` finite for both policies (modeling choice 3) |
| `lem:metric` (`(𝒞, ρ)` complete) | ✓ (inline) | `exists_fixedPoint` | Completeness is proved inside the fixed-point argument rather than as a separate lemma |
| `lem:welldef_T` (`Tc` well defined) | ✓ | `exists_unique_root`, `T_spec` | |
| `lem:self_map` (`T𝒞 ⊆ 𝒞`) | ✓ | `T_mem` | Includes continuity of `Tc` |
| `lem:conjug`, `lem:Perov-os` (Perov contraction with `B = K(1)`) | ✓ | `T_contraction`, `T_iterate_le` | Vector contraction proved directly on `𝒞`; the conjugate operator is not needed |
| `thm:existence` (i) unique fixed point | ✓ | `thm_existence_i` | |
| `thm:existence` (ii) global convergence and rate `r(K(1))` | ✓ | `thm_existence_ii`, `thm_existence_ii_rate` | |
| eq. (s=0), eq. (u's_ub) | ✓ | `exists_eta` | |
| `thm:existence` (iii) Euler, transversality, optimality of `c*` | ✓ | `eulerEq_of_fixed`, `transversality_of_fixed`, `thm_existence_iii` | Removes the "fixed point = optimal policy" hypothesis used in wealth-impossibility-lean |
| `lem:cC0` | ✓ | `T_saving_mono` | Stated for every `c ∈ 𝒞` (see issues) |
| `prop:monotonew` | ✓ | `prop_monotonew` | |
| `prop:monotone_Yv` | ✓ | `prop_monotone_Yv` | Two models with the same `u'`, coupled by a joint law `ν z` of `(Ẑ, β̂, R̂, Ŷ₁, Ŷ₂)` with `Ŷ₁ ≤ Ŷ₂`; `v₂' ≤ v₁'` |
| `prop:binding` (threshold `w̄(z)`) | ✓ | `binding_iff`, `prop_binding` | Stated with `u'(w̄) = E_z β̂R̂(u'(c(R̂·0+Ŷ)) + v'(Ŷ))`, without `(u')⁻¹` or `u'(∞)` |

Preliminaries used by Part A (Appendix A):

| Result | Status | Lean | Notes |
|---|---|---|---|
| `lem:gelfand` | ✓ | `exists_rowSum_pow_le` | From Mathlib's Gelfand formula: for `σ > r(A)`, `Σ_j |(Aᵏ)_{ij}| ≤ C σᵏ` |
| `lem:Lphi` (i), eq. (ln_ope) with `h = 1` | ✓ | `lem_Lphi_i`, `lintegral_prod_eq` | |
| `lem:Lphi` (ii), eq. (rK) | ○ | | Interpretation only; lowest priority |
| `lem:Perov-Blackwell` | ✗ | | Not needed: the contraction is proved directly (see above) |

## Part B. Asymptotic MPCs (Section 4, Appendices A.3 and C)

Power utility (`asmp:power_u`) is `PowerUtil M γ δ ψ`: `u'(c) = c^{-γ}`, `v'(w) = ψ w^{-δ}`,
`γ, δ > 0`, `ψ ≥ 0`. `K(1-a)` is `M.Kneg a`; `IntK M a` says its entries are finite. "MPC"
statements are about `c*(w,z)/w` as `w → ∞`.

| Result | Status | Lean | Notes |
|---|---|---|---|
| `lem:G_oper` | ✓ | `lem_G_oper` | Stated for any `A` whose powers decay geometrically, which `r(A) < 1` gives |
| Perron–Frobenius (existence of a positive left eigenvector) | ✓ | `exists_pos_left_eigenvector`, `specRad_le_of_pos_left_eigenvector` | Copied from reducible-lean |
| `lem:mono_fpt` | ✗ | | Not needed (see finding 1) |
| `lem:F_iter` (i) | ✓ | `lem_F_iter_i` | Reducible `A` allowed, as in the paper |
| `lem:F_iter` (ii) | ✓ | `lem_F_iter_ii` | |
| `lem:Tc_bd` (i), `δ < γ` | ✓ | `Tc_bd_zero` | Needs `ψ > 0` (finding 3) |
| `lem:Tc_bd` (i)–(ii), `δ ≥ γ`, eq. (Tc_lim) | ✓ | `Tc_bd_ub`, `Tc_bd_lb`, `Tc_lim` | |
| `lem:mpc_ub_n` | ✓ | `mpc_ub_n` | |
| `prop:MPC0` | ✓ | `prop_MPC0` | Also covers `ψ = 0`, as the remark after it says |
| `lem:upc_ub` | ✓ | `upc_bounded`, `lem_upc_ub` | Without the irreducibility hypotheses (finding 2) |
| `thm:MPC0` | ✓ | `thm_MPC0_i`, `thm_MPC0_ii` | Second part without the irreducibility hypotheses (finding 2) |
| `thm:MPC2` (`δ > γ`) | ✓ | `thm_MPC2` | |
| `thm:MPC1` (`δ = γ`) | ✓ | `thm_MPC1` | |

### Findings in Part B

1. **`lem:F_iter` (i) without Zhang's theorem.** Uniqueness of the fixed point follows from
   strict subhomogeneity `φ(λt) < λφ(t)` for `λ > 1`, and convergence from monotone iteration
   squeezed between `Fⁿ 0` and `Fⁿ v₁`. Neither `lem:mono_fpt` nor Zhang (2013) is needed.
2. **Irreducibility is not needed in `lem:upc_ub` or the second part of `thm:MPC0`.** The
   paper's bound uses Perron–Frobenius eigenvectors of `K(1-γ)` and `K(1-δ)`. The Lean proof uses
   the vectors `(I - M_γ)⁻¹ 1` and `(I - M_δ)⁻¹ M_δ ψ1` from `lem:G_oper` for slightly scaled-up
   matrices `M_γ, M_δ` with spectral radius still below one, plus a comparison lemma
   (`le_fixed_of_super`): a policy satisfying the Euler inequality on `[m, ∞)` lies below `c*`.
   So only `r(K(1-γ)), r(K(1-δ)) < 1` is used.
3. **`ψ > 0` is used in `lem:Tc_bd` (i) for `δ < γ`.** With `ψ = 0` the wealth term vanishes
   and the claim fails in general. Assumption `asmp:power_u` has `ψ > 0`, so this matches the
   paper; it matters only because Theorem `thm:MPC1` and `prop:MPC0` allow `ψ = 0`.
4. **`lem:Tc_bd` proof.** The Lean proof reduces each bound to the Euler equation at saving
   `(1 - a) w` and Fatou's lemma (or its reverse) along `w → ∞`. The sequences `α_n, λ_n` of the
   paper are not needed.
5. **Finite entries of `K(1-a)`.** Where `K(1-γ)` or `K(1-δ)` is used, finiteness of its entries
   (`IntK`) is an explicit hypothesis, as for `K(0)` in Part A (issue 2).

## Part C. Smaller results

| Result | Status | Lean | Notes |
|---|---|---|---|
| `prop:c_simple`, existence, uniqueness and optimality | ✓ | `prop_c_simple_opt` | The maximizer is unique among all `(c₀, c₁)` with `0 < c₀ < w`, `0 < c₁ ≤ R(w - c₀)` |
| `prop:c_simple` (i) `δ < γ` | ✓ | `prop_c_simple_i` | |
| `prop:c_simple` (ii) `δ = γ` | ✓ | `prop_c_simple_ii` | Also gives `c̄₁ = 1/(1 + (βR^{1-γ}(1+ψ))^{1/γ})` in closed form |
| `prop:c_simple` (iii) `δ > γ` | ✓ | `prop_c_simple_iii` | |
| Example `exmp:const_beta_R` | ✓ | `specRad_L_const`, `exmp_const_beta_R` | General form: if `φ = c ≥ 0` a.s., then `r(L_φ) = c` |
| eq. (bequest_equivalence) and the overtaking order | ✓ | `bequest_equivalence`, `bequest_diff`, `bequest_overtakes_iff` | See modeling choice 8 |

The asymptotic parts (i)–(iii) of `prop:c_simple` are stated for any `c(w) ∈ (0, w)` that solves
eq. (foc_simple) for every `w > 0`; by `prop_c_simple_opt` this is the optimal policy.

## Not planned

* Section 5 (quantitative model, calibration, figures).
* The taxonomy table and the remarks, except where they state a provable claim.

## Modeling choices

1. **Uncertainty.** `Z` is a finite type. For each state `z`, `Q z` is a probability measure on
   `Z × ℝ × ℝ × ℝ`, the joint law of tomorrow's `(Ẑ, β̂, R̂, Ŷ)`; `β̂, R̂ ≥ 0` and `Ŷ > 0` a.s.
   This contains the paper's specification (`Ẑ ∼ P(z, ·)`, `ε̂ ∼ π`, `β̂ = β(z, Ẑ, ε̂)` etc.) as the
   special case where `Q z` is the image of `P(z, ·) ⊗ π`.
2. **Multi-period expectations.** The path measure `path T z` on `(Z × ℝ × ℝ × ℝ)^T` is built
   by recursion on `T` (first shock from `Q z`, the rest from `path (T-1) Ẑ`), and
   `V_{c,T}(w,z)` and the transversality term are integrals against it. The Markov property
   (`lintegral_path_succ`, `integral_path_succ`) is proved from the construction.
3. **Overtaking with possibly infinite utilities.** `u` and `v` may be unbounded below (e.g. log),
   so `V_{c,T}` can be `−∞` (see issue 1). The overtaking comparison `V_{c₂,T} − V_{c₁,T} ≤ ε`
   for large `T` is made among policies whose discounted payoffs `Σ_{t ≤ T} (∏ β_i)(u(c_t) + v(w_t))`
   are integrable for every `T` and every `w > 0` (hypotheses `hfin₁`, `hfin₂` of `prop_optimal`).
   *This replaces the proposal "compare through `E[Σ_t …(differences)]`, which is always well
   defined": that expectation is not always well defined, so integrability is assumed instead.*
4. **Spectral radius.** `r(A)` for a real matrix `A` is Mathlib's `spectralRadius ℂ` of `A` viewed
   as a complex matrix, which equals the largest modulus of an eigenvalue.
5. **Rates.** `limsup_n ρ(Tⁿc, c*)^{1/n} ≤ r` is stated as: for every `σ > r` there is `C` with
   `ρ(Tⁿc, c*) ≤ C σⁿ` for all `n`.
6. **Utility.** The model stores `u'` and `v'` (`up`, `vp`): `u'` is continuous, positive and
   strictly decreasing on `(0, ∞)` with `u' → ∞` at `0`; `v'` is continuous, nonnegative and
   decreasing. `u, v` themselves enter only `prop:optimal`, as antiderivatives (`HasDerivAt`).
   Part B uses the CRRA forms of eq. (CRRA) through `PowerUtil`.
7. **Assumption 2.** `Asm2i` is (i): `E_z β̂R̂ < ∞`, `E_z β̂R̂ u'(Ŷ) < ∞`, `E_z β̂R̂ v'(Ŷ) < ∞`
   and `r(K(1)) < 1`. `Asm2ii` is (ii): `E_z β̂ < ∞`, `E_z β̂Ŷ < ∞` and `r(K(0)) < 1`.

8. **Bequest utility.** With survival probability `s` (the paper's `q`) and `β = s β̃`, the
   pathwise bequest payoff of eq. (bequest_utility) is defined by its one-step recursion
   `B_T(x) = u(c_0) + β̃_1((1-s) b(w_1) + s B_{T-1}(x_1))` (`bsum`), which unrolls to the sum in
   the paper. The identity `B_{c,T} = V_{c,T} - v(w)` assumes that the payoff of `V_{c,T}` is
   integrable, as in modeling choice 3.
9. **Nonempty state space.** `exmp_const_beta_R` assumes `Z` is nonempty (for empty `Z` every
   spectral radius is `0`).

## Issues found in the source

These are minor; none affects a result as intended.

1. **Overtaking needs finite utilities (prop:optimal).** Under the paper's assumptions,
   `V_{c*,T}` can be `−∞`, e.g. with log utility when `E[β̂ log Ŷ] = −∞`, which Assumption 2
   allows. Then `V_{c₂,T} − V_{c*,T}` is undefined, and the proof's step
   `V_{c₂,T} − V_{c₁,T} = E[Σ_t …(differences)]` needs both values finite. The formalization
   assumes integrability of the discounted payoffs (modeling choice 3). A footnote saying that
   the overtaking criterion is applied to policies with finite `V_{c,T}` would close the gap.
2. **`E_z β̂ < ∞` is implicit in Assumption 2 (ii).** `r(K(0)) < 1` presupposes that `K(0)` has
   finite entries, i.e. `E_z β̂ < ∞`. We list it as an explicit hypothesis (`Asm2ii.int_β`).
3. **`lem:cC0` holds on all of `𝒞`.** The proof that `w − Tc(w,z)` is increasing never uses
   `c ∈ 𝒞₀`, so `T𝒞 ⊆ 𝒞₀` for every `c ∈ 𝒞`, and closedness of `𝒞₀` is not needed for
   `prop:monotonew` (the fixed point `c* = Tc*` is in `𝒞₀` directly).
