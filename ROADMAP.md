# Roadmap

Source: Qingyin Ma and Alexis Akira Toda, "Wealth Preferences and the Upper Tail of Consumption",
arXiv:2509.12195 (`wealth_preference_9.tex`).

Labels below are the LaTeX labels in the paper. ✓ = formalized, with no `sorry` and only the
standard axioms (checked by `PaperResults.lean`). ○ = planned. ✗ = not planned.

**Status: proposed scope, awaiting the author's confirmation. No proofs yet.**

## Part A. Optimality and existence (Section 3, Appendix B.1–B.2) — first

| Result | Status | Notes |
|---|---|---|
| `prop:optimal` (Euler + transversality ⇒ optimal, overtaking criterion) | ○ | Proved here, not cited to Toda (EME, Prop. 15.2, Thm. 15.3) |
| `lem:metric` (`(𝒞, ρ)` complete) | ○ | Adapted from wealth-impossibility-lean |
| `lem:welldef_T`, `lem:self_map` (`T` well defined, `T𝒞 ⊆ 𝒞`) | ○ | IVT root and continuity reused |
| `lem:conjug`, `lem:Perov-os` (conjugate operator, Perov contraction with `B = K(1)`) | ○ | New |
| `thm:existence` (i) unique fixed point, monotone self-map | ○ | |
| `thm:existence` (ii) global convergence, `limsup ρ(Tⁿc, c*)^{1/n} ≤ r(K(1))` | ○ | |
| `thm:existence` (iii) transversality and optimality of `c*` | ○ | Removes the "fixed point = optimal policy" hypothesis used in wealth-impossibility-lean |
| `prop:monotonew`, `lem:cC0` | ○ | |
| `prop:monotone_Yv` | ○ | |
| `prop:binding` (threshold `w̄(z)`) | ○ | |

Preliminaries used by Part A (Appendix A):

| Result | Status | Notes |
|---|---|---|
| `lem:gelfand` | ○ | Mathlib's Gelfand formula, transferred to real nonnegative matrices |
| `lem:Lphi` (i) | ○ | Also eq. (ln_ope), `(L_φⁿ h)(z) = E_z[∏ φ_t h(Z_n)]` |
| `lem:Lphi` (ii), eq. (rK) | ○ | Interpretation only; lowest priority |
| `lem:G_oper` (affine fixed point, Neumann series) | ○ | |
| `lem:Perov-Blackwell` | ○ | Proved here (the paper cites Toda 2021, ORL) |

## Part B. Asymptotic MPCs (Section 4, Appendices A.3 and C) — second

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

## Proposed modeling choices (to confirm)

1. **Uncertainty.** `Z` is a finite type with transition matrix `P`; `ε` lives in a measurable
   space with law `π`; `β, R, Y : Z → Z → E → ℝ` are measurable and nonnegative, `Y > 0` a.s.
   One-step expectations are `E_z f(Ẑ, ε̂) = Σ_ẑ P(z, ẑ) ∫ f(ẑ, ε) dπ(ε)`.
2. **Multi-period expectations.** `V_{c,T}` and the transversality term
   `E_{w,z}[(∏ β_i) u'(c_t)(w_t − c_t)]` are defined by the one-step recursion
   (`V_{c,T}(w,z) = (u∘c + v)(w,z) + E_z β̂ V_{c,T-1}(ŵ, Ẑ)`), which equals the path expectation
   by the Markov property. This avoids building the path measure; building it with Mathlib's
   Ionescu-Tulcea kernel (`Kernel.traj`) and proving the two agree can be added later.
3. **Overtaking with possibly infinite utilities.** `u` and `v` may be unbounded below (e.g. log),
   so `V_{c,T}` can be `−∞` and `V_{c₂,T} − V_{c₁,T}` undefined. We compare policies through
   `E[Σ_t (∏ β_i)((u∘c₂ + v) − (u∘c₁ + v))]`, which is always well defined in `[−∞, ∞)` here and
   equals `V_{c₂,T} − V_{c₁,T}` whenever both are finite.
4. **Spectral radius.** `r(A)` for a real matrix `A` is Mathlib's `spectralRadius ℂ` of `A` viewed
   as a complex matrix, which equals the largest modulus of an eigenvalue.
5. **Rates.** `limsup_n ρ(Tⁿc, c*)^{1/n} ≤ r` is stated as: for every `σ > r` there is `C` with
   `ρ(Tⁿc, c*) ≤ C σⁿ` for all `n`.
6. **Utility.** `u, v` are `C¹` on `(0, ∞)`; `u'(0) = ∞` is `u' → ∞` as `w ↓ 0`. Part B uses the
   CRRA forms `p(·; γ)`, `ψ p(·; δ)` of eq. (CRRA).

## Issues found in the source

None yet.
