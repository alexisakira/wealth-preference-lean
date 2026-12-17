# Lean proofs for "Wealth Preferences and the Upper Tail of Consumption"

Machine-checked proofs (Lean 4 + Mathlib) of the results in

* Qingyin Ma and Alexis Akira Toda, "[Wealth Preferences and the Upper Tail of Consumption](https://arxiv.org/abs/2509.12195)", arXiv:2509.12195.

Work in progress: `ROADMAP.md` lists the planned scope, the modeling choices, and the status of
every result.

## Folder structure

| File | Content |
|---|---|
| `WealthPreference/Basic.lean` | Placeholder (the model and results are added file by file) |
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
