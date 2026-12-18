# Lean proofs for "Wealth Preferences and the Upper Tail of Consumption"

Machine-checked proofs (Lean 4 + Mathlib) of the results in

* Qingyin Ma and Alexis Akira Toda, "[Wealth Preferences and the Upper Tail of Consumption](https://arxiv.org/abs/2509.12195)", arXiv:2509.12195.

Work in progress. Done: Section 3 (existence, uniqueness, computability and optimality of the
optimal consumption policy, Theorem 1 and Propositions 3.1–3.4) with the Appendix A results it
uses. `ROADMAP.md` lists the scope, the modeling choices, the status of every result, and the
issues found in the source.

## Folder structure

| File | Content |
|---|---|
| `WealthPreference/Spectral.lean` | Spectral radius of real matrices, Gelfand's formula in row-sum form (`lem:gelfand`) |
| `WealthPreference/Model.lean` | The model: shocks `(Ẑ, β̂, R̂, Ŷ)`, `u'`, `v'`, matrices `K(1)`, `K(0)`, Assumption 2 |
| `WealthPreference/Operator.lean` | Candidate space `𝒞` and time iteration operator `T` (`lem:welldef_T`, `lem:self_map`) |
| `WealthPreference/Existence.lean` | Perov contraction, unique fixed point and convergence (`thm:existence` (i)–(ii)) |
| `WealthPreference/Paths.lean` | Path measure of the shock process and the Markov property |
| `WealthPreference/Optimality.lean` | Lifetime utility, overtaking, Euler and transversality conditions (`prop:optimal`) |
| `WealthPreference/Transversality.lean` | The fixed point satisfies transversality and is optimal (`thm:existence` (iii)) |
| `WealthPreference/Properties.lean` | Monotonicity, comparative statics, borrowing threshold (`prop:monotonew`, `prop:monotone_Yv`, `prop:binding`) |
| `WealthPreference/Lphi.lean` | Products along paths and `L_φ` (`lem:Lphi` (i), eq. (ln_ope)) |
| `ROADMAP.md` | Scope, status of every result, modeling choices, and issues found in the source |
| `PaperResults.lean` | Lists each result with the Lean theorems that prove it, and checks their axioms |
| `.github/workflows/lean.yml` | CI: builds the project and runs `PaperResults.lean` on every push |

## How to build (Windows)

Clone the repository into a folder outside Dropbox, for example `C:\lean\wealth-preference`:
the build folder `.lake\` is several GB. In PowerShell:

```
# 1. Lean version manager elan (skip if `elan --version` works)
curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1
powershell -ExecutionPolicy Bypass -f elan-init.ps1
del elan-init.ps1

# 2. Clone, download compiled Mathlib, then build everything
cd C:\lean
git clone https://github.com/alexisakira/wealth-preference-lean wealth-preference
cd C:\lean\wealth-preference
lake exe cache get
lake build

# 3. Check every result, in paper order
lake env lean PaperResults.lean
```

## Dependencies

* Mathlib (tag v4.35.0).
