# Lean proofs for "Wealth Preferences and the Upper Tail of Consumption"

[![Lean](https://github.com/alexisakira/wealth-preference-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/alexisakira/wealth-preference-lean/actions/workflows/lean.yml)

Machine-checked proofs, in [Lean 4](https://lean-lang.org/) and
[Mathlib](https://github.com/leanprover-community/mathlib4), of the results in

* Qingyin Ma and Alexis Akira Toda, "[Wealth Preferences and the Upper Tail of
  Consumption](https://arxiv.org/abs/2509.12195)", arXiv:2509.12195 (2025).

Sections 2–4 are formalized: the two-period economy (`prop:c_simple`); existence, uniqueness,
computability and optimality of the optimal consumption policy (Theorem 1 and Propositions
3.1–3.4); the asymptotic MPCs (`prop:MPC0`, `thm:MPC0`, `thm:MPC1`, `thm:MPC2`) with the
Appendix A results they use; Example `exmp:const_beta_R`; and the warm-glow bequest equivalence.

`PaperResults.lean` lists every formalized result, in paper order, with the Lean
theorems that prove it, and checks that none uses `sorry` (a missing proof) or an axiom beyond
the three standard ones of Mathlib (`propext`, `Classical.choice`, `Quot.sound`). CI runs this
check on every push. `ROADMAP.md` lists the scope, the status of every result, the modeling choices,
and the issues found in the source.

## What Lean checks, and what it does not

Lean checks that each proof is correct, given the Lean statement. It cannot check that the
Lean statement says the same thing as the paper. To make this comparison easy, every
assumption is spelled out in the Lean files, with comments that follow the paper's notation.

## Folder structure

| Path | Content |
|---|---|
| `WealthPreference/CSimple.lean` | The two-period economy (`prop:c_simple`) |
| `WealthPreference/Spectral.lean` | Spectral radius of real matrices, Gelfand's formula in row-sum form (`lem:gelfand`) |
| `WealthPreference/Model.lean` | The model: shocks `(Ẑ, β̂, R̂, Ŷ)`, `u'`, `v'`, matrices `K(1)`, `K(0)`, Assumption 2 |
| `WealthPreference/Operator.lean` | Candidate space `𝒞` and time iteration operator `T` (`lem:welldef_T`, `lem:self_map`) |
| `WealthPreference/Existence.lean` | Perov contraction, unique fixed point and convergence (`thm:existence` (i)–(ii)) |
| `WealthPreference/Paths.lean` | Path measure of the shock process and the Markov property |
| `WealthPreference/Optimality.lean` | Lifetime utility, overtaking, Euler and transversality conditions (`prop:optimal`) |
| `WealthPreference/Transversality.lean` | The fixed point satisfies transversality and is optimal (`thm:existence` (iii)) |
| `WealthPreference/Properties.lean` | Monotonicity, comparative statics, borrowing threshold (`prop:monotonew`, `prop:monotone_Yv`, `prop:binding`) |
| `WealthPreference/Lphi.lean` | Products along paths and `L_φ` (`lem:Lphi` (i), eq. (ln_ope)) |
| `WealthPreference/Neumann.lean` | Affine maps `v ↦ Av + b` with `r(A) < 1` (`lem:G_oper`) |
| `WealthPreference/FIter.lean` | The map `F x = φ(Ax + b)`, unique fixed point when `r(A) < 1` (`lem:F_iter` (i)) |
| `WealthPreference/PerronFrobenius.lean` | Positive left eigenvector of an irreducible nonnegative matrix (from reducible-lean) |
| `WealthPreference/FIterII.lean` | Divergence of `Fⁿ x` when `A` is irreducible and `r(A) ≥ 1` (`lem:F_iter` (ii)) |
| `WealthPreference/Power.lean` | Power utility, `K(1-a)`, asymptotic MPC bounds, Fatou's lemma along `w → ∞` |
| `WealthPreference/TcBound.lean` | Propagation of MPC bounds under `T` (`lem:Tc_bd`, eq. (Tc_lim)) |
| `WealthPreference/MPC.lean` | `lem:mpc_ub_n`, Theorem `thm:MPC0` (first part), `thm:MPC1`, `thm:MPC2` |
| `WealthPreference/UpcUb.lean` | Scaled marginal utility (`lem:upc_ub`) and the power law of Theorem `thm:MPC0` |
| `WealthPreference/PropMPC0.lean` | Zero MPC when `r(K(1-γ)) ≥ 1` (`prop:MPC0`) |
| `WealthPreference/ConstBetaR.lean` | Spectral radius of `K(θ)` with constant `β, R` (`exmp:const_beta_R`) |
| `WealthPreference/Bequest.lean` | Warm-glow bequests under random mortality (eq. (bequest_equivalence)) |
| `ROADMAP.md` | Scope, status of every result, modeling choices, and issues found in the source |
| `LICENSE` | Apache License 2.0 |
| `PaperResults.lean` | Lists each result, in paper order, with the Lean theorems that prove it, and checks their axioms |
| `.github/workflows/lean.yml` | CI: builds the project and runs `PaperResults.lean` on every push |
| `CITATION.cff` | How to cite (GitHub's "Cite this repository" button) |
| `LICENSE` | Apache License 2.0 |

## How to build

Build outside any synced folder (Dropbox, OneDrive): the build folder `.lake` grows to
several GB, mostly the precompiled Mathlib.

**Windows (PowerShell).**

```
# 1. Git (skip if `git --version` works)
winget install --id Git.Git -e

# 2. Lean version manager elan (skip if `elan --version` works); open a new PowerShell window afterwards
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1

# 3. Clone, download compiled Mathlib, then build everything
cd C:\lean
git clone https://github.com/alexisakira/wealth-preference-lean wealth-preference
cd C:\lean\wealth-preference
lake exe cache get
lake build

# 4. Check every result, in paper order
lake env lean PaperResults.lean
```

**macOS and Linux.**

```
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh
# then, in a new terminal:
git clone https://github.com/alexisakira/wealth-preference-lean
cd wealth-preference-lean
lake exe cache get
lake build
lake env lean PaperResults.lean
```

elan reads the file `lean-toolchain` and installs the right Lean version (v4.35.0) itself.
Without `lake exe cache get`, `lake build` compiles all of Mathlib, which takes hours.

The last command prints one line per result, for example

```
OK  prop:c_simple (ii) δ = γ: linear consumption: prop_c_simple_ii
```

A missing proof or a nonstandard axiom gives an error instead.

## Dependencies

* Mathlib (tag v4.35.0).

## Not formalized here

* Section 5 (the quantitative model, calibration and figures).
* Part (ii) of `lem:Lphi` (eq. (rK)), an interpretation.

## Citation

If you use these proofs, please cite the paper. GitHub's "Cite this repository" button
(from `CITATION.cff`) gives the reference in BibTeX and APA.

## License

Apache License 2.0; see [LICENSE](LICENSE). Copyright 2026 Alexis Akira Toda.
