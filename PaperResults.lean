/-
# Check of all formalized results, in the order of the paper

Run from this folder (after `lake build`):

    lake env lean PaperResults.lean

Each line `#paper "label" name₁ name₂ …` names a result (by its LaTeX label in
the paper) and the Lean theorems that prove it. For each line, Lean checks that every
theorem is fully proved and uses only the three standard axioms of Mathlib (`propext`,
`Classical.choice`, `Quot.sound`). A `sorry` or any other axiom gives an error.
-/
import WealthPreference

open Lean Elab Command WealthPreference

/-- Standard axioms used by Mathlib. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#paper "label" n₁ n₂ …`: check that the theorems `nᵢ` use only standard axioms. -/
elab "#paper " label:str names:ident* : command => do
  let mut shown : Array String := #[]
  for n in names do
    let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo n
    let axs ← liftCoreM <| collectAxioms name
    let bad := axs.filter (fun a => a ∉ standardAxioms)
    unless bad.isEmpty do
      throwErrorAt n m!"{label.getString}: {name} depends on {bad.toList}"
    shown := shown.push (toString n.getId)
  logInfo m!"OK  {label.getString}: {", ".intercalate shown.toList}"

/-! Section 2: the two-period economy -/
#paper "prop:c_simple (unique solution of eq. (foc_simple), unique optimum)" prop_c_simple_opt
#paper "prop:c_simple (i) δ < γ: zero MPC and power law" prop_c_simple_i
#paper "prop:c_simple (ii) δ = γ: linear consumption" prop_c_simple_ii
#paper "prop:c_simple (iii) δ > γ: limit c̄₂ > c̄₁" prop_c_simple_iii

/-! Appendix A: preliminaries -/
#paper "lem:gelfand (Gelfand's formula, row-sum form)" exists_rowSum_pow_le
#paper "eq. (ln_ope) (with h = 1)" lintegral_prod_eq
#paper "lem:Lphi (i)" lem_Lphi_i

/-! Section 3: existence, uniqueness and optimality -/
#paper "lem:welldef_T (Tc is well defined)" exists_unique_root T_spec
#paper "lem:self_map (T maps 𝒞 into 𝒞)" T_mem
#paper "lem:Perov-os (T is a contraction in the vector sense)" T_contraction T_iterate_le
#paper "exmp:const_beta_R (r(K(θ)) = βR^θ)" specRad_L_const exmp_const_beta_R
#paper "thm:existence (i): unique fixed point in 𝒞" thm_existence_i
#paper "thm:existence (ii): convergence of time iteration" thm_existence_ii thm_existence_ii_rate
#paper "prop:optimal (Euler equation + transversality ⇒ optimal)" prop_optimal
#paper "eq. (s=0), eq. (u's_ub)" exists_eta
#paper "thm:existence (iii): the fixed point satisfies Euler and transversality and is optimal" eulerEq_of_fixed transversality_of_fixed thm_existence_iii
#paper "lem:cC0 (saving is increasing in wealth)" T_saving_mono
#paper "prop:monotonew (consumption and saving increase in wealth)" prop_monotonew
#paper "prop:monotone_Yv (comparative statics in income and wealth utility)" prop_monotone_Yv
#paper "prop:binding (borrowing constraint binds iff)" binding_iff prop_binding

/-! Appendix A: preliminaries for Section 4 -/
#paper "lem:G_oper (affine fixed point, Neumann series)" lem_G_oper
#paper "Perron–Frobenius (positive left eigenvector, r(A) bound)" exists_pos_left_eigenvector specRad_le_of_pos_left_eigenvector
#paper "lem:F_iter (i)" lem_F_iter_i
#paper "lem:F_iter (ii)" lem_F_iter_ii

/-! Section 4: asymptotic MPCs (Appendix C) -/
#paper "lem:Tc_bd (δ < γ)" Tc_bd_zero
#paper "lem:Tc_bd (δ ≥ γ), eq. (Tc_lim)" Tc_bd_ub Tc_bd_lb Tc_lim
#paper "lem:mpc_ub_n" mpc_ub_n
#paper "prop:MPC0 (zero MPC when r(K(1-γ)) ≥ 1)" prop_MPC0
#paper "lem:upc_ub" upc_bounded lem_upc_ub
#paper "thm:MPC0 (δ < γ: zero MPC, c* = O(w^{δ/γ}), limit v*^{-1/γ})" thm_MPC0_i thm_MPC0_ii
#paper "thm:MPC2 (δ > γ: same MPC as without wealth preferences)" thm_MPC2
#paper "thm:MPC1 (δ = γ: MPC from the fixed point of F)" thm_MPC1

/-! Section 4: warm-glow bequests -/
#paper "eq. (bequest_equivalence) and the overtaking order" bequest_equivalence bequest_diff bequest_overtakes_iff
