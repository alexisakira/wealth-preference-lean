# Roadmap

Source: Qingyin Ma and Alexis Akira Toda, "Wealth Preferences and the Upper Tail of Consumption",
arXiv:2509.12195 (`wealth_preference_9.tex`).

Labels below are the LaTeX labels in the paper. ✓ = formalized, with no `sorry` and only the
standard axioms (checked by `PaperResults.lean`). ○ = planned. ✗ = not planned.

**Status (Dec 18 2026): Part A done (Section 3 and the Appendix A results it uses). Part B next.**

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
| `lem:G_oper` (affine fixed point, Neumann series) | ○ | | Moved to Part B, where it is used |
| `lem:Perov-Blackwell` | ✗ | | Not needed: the contraction is proved directly (see above) |

## Part B. Asymptotic MPCs (Section 4, Appendices A.3 and C) — next

| Result | Status | Notes |
|---|---|---|
| `lem:mono_fpt` | ○ | Proved here only for the operators of `lem:F_iter` if the general theorem (Zhang 2013) is too long |
| `lem:F_iter` (i), (ii) | ○ | (ii) uses Perron–Frobenius, copied from reducible-lean |
| `lem:Tc_bd`, `lem:mpc_ub_n` | ○ | |
| `prop:MPC0` (zero MPC when `r(K(1-γ)) ≥ 1`) | ○ | |
| `thm:MPC0` (`δ < γ`: zero MPC, `c* = O(w^{δ/γ})`, and the limit `v*(z)^{-1/γ}`) | ○ | Main result of the paper |
| `thm:MPC2` (`δ > γ`) | ○ | |
| `thm:MPC1` (`δ = γ`) | ○ | |

## Part C. Smaller results — any time

| Result | Status | Notes |
|---|---|---|
| `prop:c_simple` (i)–(iii), two-period model | ○ | Elementary |
| Example `exmp:const_beta_R` (`r(K(θ)) = βR^θ` with constant `β, R`) | ○ | Links to wealth-impossibility-lean |
| eq. (bequest_equivalence): warm-glow bequests give the same overtaking order | ○ | |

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
   Part B will use the CRRA forms of eq. (CRRA).
7. **Assumption 2.** `Asm2i` is (i): `E_z β̂R̂ < ∞`, `E_z β̂R̂ u'(Ŷ) < ∞`, `E_z β̂R̂ v'(Ŷ) < ∞`
   and `r(K(1)) < 1`. `Asm2ii` is (ii): `E_z β̂ < ∞`, `E_z β̂Ŷ < ∞` and `r(K(0)) < 1`.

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
