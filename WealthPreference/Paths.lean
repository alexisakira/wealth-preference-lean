import WealthPreference.Model

/-!
# Finite paths of the shock process

The process `{(Z_t, β_t, R_t, Y_t)}` is Markov in `Z_t`: given `Z_t = z`, the next shock
`q_{t+1} = (Z_{t+1}, β_{t+1}, R_{t+1}, Y_{t+1})` has law `Q z`. Every object of Section 3 at a
finite horizon `T` (`V_{c,T}` in eq. (Vc), the transversality term in eq. (tvc)) is an
expectation of a function of the first `T` shocks, so we only need the law `path T z` of
`(q_1, …, q_T)` given `Z_0 = z`, built by iterating `Q` (composition-product of kernels):
`path (T+1) z` is the law of `Fin.cons q p` with `q ∼ Q z` and then `p ∼ path T (Ẑ)`.

The main tools are the first-step decompositions `lintegral_path_succ` and `integral_path_succ`
(the Markov property).

**Discounted sums along a path.** For a state space `X` with a transition `nx : X → S → X`
(next state from today's state and tomorrow's shock) and a function `f : X → ℝ`:
* `dterm f T x p = (∏_{i ≤ T} β_i) f(x_T)`,
* `dsum f T x p = Σ_{t=0}^T (∏_{i ≤ t} β_i) f(x_t)`,
where `x_0 = x`, `x_{t+1} = nx x_t q_{t+1}`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

set_option linter.unusedSectionVars false

namespace WealthPreference

variable {Z : Type*} [MeasurableSpace Z] [Fintype Z] [DecidableEq Z]
  [MeasurableSingletonClass Z]

/-- Shock space `S = Z × ℝ × ℝ × ℝ`. -/
abbrev Shock (Z : Type*) := Z × ℝ × ℝ × ℝ

lemma measurable_cons_pair (T : ℕ) :
    Measurable fun x : Shock Z × (Fin T → Shock Z) => (Fin.cons x.1 x.2 : Fin (T + 1) → Shock Z) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero]; exact measurable_fst
  · simp only [Fin.cons_succ]; exact (measurable_pi_apply j).comp measurable_snd

lemma measurable_sz_snd : Measurable fun x : Z × Shock Z => sz x.2 :=
  measurable_fst.comp measurable_snd

lemma measurable_tail (T : ℕ) :
    Measurable fun p : Fin (T + 1) → Shock Z => Fin.tail p :=
  Measurable.of_eval fun (j : Fin T) => measurable_pi_apply j.succ

namespace Model

variable (M : Model Z)

/-- The one-step kernel `z ↦ Q z`. -/
noncomputable def Qk : Kernel Z (Shock Z) := Kernel.ofFunOfCountable M.Q

instance : IsMarkovKernel M.Qk := ⟨fun z => M.isProb z⟩


/-- Law of the first `T` shocks `(q_1, …, q_T)` given `Z_0 = z`. -/
noncomputable def path : (T : ℕ) → Kernel Z (Fin T → Shock Z)
  | 0 => Kernel.const Z (Measure.dirac Fin.elim0)
  | T + 1 => Kernel.map (M.Qk ⊗ₖ Kernel.comap (path T) (fun x : Z × Shock Z => sz x.2)
      measurable_sz_snd) (fun x => (Fin.cons x.1 x.2 : Fin (T + 1) → Shock Z))

instance isMarkovKernel_path : ∀ T, IsMarkovKernel (M.path T)
  | 0 => by simp only [path]; infer_instance
  | T + 1 => by
    have := isMarkovKernel_path T
    simp only [path]
    exact Kernel.IsMarkovKernel.map _ (measurable_cons_pair T)

variable {M}

/-- **Markov property (first step), Lebesgue integral form.** -/
lemma lintegral_path_succ (T : ℕ) (z : Z) {F : (Fin (T + 1) → Shock Z) → ℝ≥0∞}
    (hF : Measurable F) :
    ∫⁻ p, F p ∂(M.path (T + 1) z) =
      ∫⁻ q, ∫⁻ p, F (Fin.cons q p) ∂(M.path T (sz q)) ∂(M.Q z) := by
  simp only [path]
  rw [Kernel.lintegral_map _ (measurable_cons_pair T) _ hF]
  exact Kernel.lintegral_compProd (f := fun x => F (Fin.cons x.1 x.2)) _ _ _
    (hF.comp (measurable_cons_pair T))

/-- **Markov property (first step), Bochner integral form.** -/
lemma integral_path_succ (T : ℕ) (z : Z) {F : (Fin (T + 1) → Shock Z) → ℝ}
    (hF : Integrable F (M.path (T + 1) z)) :
    ∫ p, F p ∂(M.path (T + 1) z) =
      ∫ q, ∫ p, F (Fin.cons q p) ∂(M.path T (sz q)) ∂(M.Q z) := by
  have hmap : M.path (T + 1) z = ((M.Qk ⊗ₖ Kernel.comap (M.path T)
      (fun x : Z × Shock Z => sz x.2) measurable_sz_snd) z).map
      (fun x => (Fin.cons x.1 x.2 : Fin (T + 1) → Shock Z)) := by
    simp only [path]; rw [Kernel.map_apply _ (measurable_cons_pair T)]
  rw [hmap] at hF ⊢
  rw [integral_map (measurable_cons_pair T).aemeasurable hF.aestronglyMeasurable]
  exact ProbabilityTheory.integral_compProd (f := fun x => F (Fin.cons x.1 x.2))
    (hF.comp_measurable (measurable_cons_pair T))

/-- Integrability consequences of the first-step decomposition. -/
lemma integrable_path_succ (T : ℕ) (z : Z) {F : (Fin (T + 1) → Shock Z) → ℝ}
    (hF : Integrable F (M.path (T + 1) z)) :
    (∀ᵐ q ∂(M.Q z), Integrable (fun p => F (Fin.cons q p)) (M.path T (sz q))) ∧
      Integrable (fun q => ∫ p, F (Fin.cons q p) ∂(M.path T (sz q))) (M.Q z) := by
  have hmap : M.path (T + 1) z = ((M.Qk ⊗ₖ Kernel.comap (M.path T)
      (fun x : Z × Shock Z => sz x.2) measurable_sz_snd) z).map
      (fun x => (Fin.cons x.1 x.2 : Fin (T + 1) → Shock Z)) := by
    simp only [path]; rw [Kernel.map_apply _ (measurable_cons_pair T)]
  rw [hmap] at hF
  have hF' := hF.comp_measurable (measurable_cons_pair T)
  exact ⟨Integrable.ae_of_compProd (f := fun x => F (Fin.cons x.1 x.2)) hF',
    Integrable.integral_compProd (f := fun x => F (Fin.cons x.1 x.2)) hF'⟩

end Model

/-! ### Discounted sums along a path -/

section Disc

variable {X : Type*} [MeasurableSpace X] (nx : X → Shock Z → X)

/-- `dterm f T x p = (∏_{i ≤ T} β_i) f(x_T)`. -/
noncomputable def dterm (f : X → ℝ) : (T : ℕ) → X → (Fin T → Shock Z) → ℝ
  | 0, x, _ => f x
  | T + 1, x, p => sβ (p 0) * dterm f T (nx x (p 0)) (Fin.tail p)

/-- `dsum f T x p = Σ_{t ≤ T} (∏_{i ≤ t} β_i) f(x_t)`. -/
noncomputable def dsum (f : X → ℝ) : (T : ℕ) → X → (Fin T → Shock Z) → ℝ
  | 0, x, _ => f x
  | T + 1, x, p => f x + sβ (p 0) * dsum f T (nx x (p 0)) (Fin.tail p)

variable {nx}

@[simp] lemma dterm_zero (f : X → ℝ) (x : X) (p : Fin 0 → Shock Z) : dterm nx f 0 x p = f x := rfl

@[simp] lemma dterm_cons (f : X → ℝ) (T : ℕ) (x : X) (q : Shock Z) (p : Fin T → Shock Z) :
    dterm nx f (T + 1) x (Fin.cons q p) = sβ q * dterm nx f T (nx x q) p := by
  simp [dterm]

@[simp] lemma dsum_zero (f : X → ℝ) (x : X) (p : Fin 0 → Shock Z) : dsum nx f 0 x p = f x := rfl

@[simp] lemma dsum_cons (f : X → ℝ) (T : ℕ) (x : X) (q : Shock Z) (p : Fin T → Shock Z) :
    dsum nx f (T + 1) x (Fin.cons q p) = f x + sβ q * dsum nx f T (nx x q) p := by
  simp [dsum]

lemma dsum_sub (f g : X → ℝ) : ∀ (T : ℕ) (x : X) (p : Fin T → Shock Z),
    dsum nx (fun x => f x - g x) T x p = dsum nx f T x p - dsum nx g T x p
  | 0, x, p => rfl
  | T + 1, x, p => by
    simp only [dsum]; rw [dsum_sub f g T]; ring

variable (hnx : Measurable fun y : X × Shock Z => nx y.1 y.2)
include hnx

lemma measurable_dterm {f : X → ℝ} (hf : Measurable f) :
    ∀ T, Measurable fun y : X × (Fin T → Shock Z) => dterm nx f T y.1 y.2
  | 0 => by simp only [dterm]; exact hf.comp measurable_fst
  | T + 1 => by
    have h := measurable_dterm hf T
    have hB : Measurable fun y : X × (Fin (T + 1) → Shock Z) =>
        (nx y.1 (y.2 0), Fin.tail y.2) :=
      (hnx.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).prodMk
        ((measurable_tail T).comp measurable_snd)
    have hA : Measurable fun y : X × (Fin (T + 1) → Shock Z) => sβ (y.2 0) :=
      measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd))
    exact hA.mul (h.comp hB)

lemma measurable_dsum {f : X → ℝ} (hf : Measurable f) :
    ∀ T, Measurable fun y : X × (Fin T → Shock Z) => dsum nx f T y.1 y.2
  | 0 => by simp only [dsum]; exact hf.comp measurable_fst
  | T + 1 => by
    have h := measurable_dsum hf T
    have hB : Measurable fun y : X × (Fin (T + 1) → Shock Z) =>
        (nx y.1 (y.2 0), Fin.tail y.2) :=
      (hnx.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).prodMk
        ((measurable_tail T).comp measurable_snd)
    have hA : Measurable fun y : X × (Fin (T + 1) → Shock Z) => sβ (y.2 0) :=
      measurable_fst.comp (measurable_snd.comp ((measurable_pi_apply 0).comp measurable_snd))
    exact (hf.comp measurable_fst).add (hA.mul (h.comp hB))

end Disc

end WealthPreference
