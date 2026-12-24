import CoreLean.WilsonLoop.Core.FibreSymbolSeqComp
import CoreLean.WilsonLoop.Core.FibreSymbolUnique
import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.CompCLM
import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PhaseTwist
import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormCell

/-!
# The composite of a sequence of symbols: fibres and bounds

The symbol of the composite `T_{j-1} ⋯ T_0` of the steps between the levels of a tower is the
composite `seqComp` of the symbols of the steps (`HasFibreSymbol.seqComp`; the existence statement
`exists_hasFibreSymbol_seqComp` does not name it). If the symbols of the steps are contractions, so
is that of the composite, and its derivative on the periodic parts of the Bloch fields is at most
the sum of those of the steps: there is no product of the constants of the levels.

## Main statements

* `norm_cellL_seqComp_le`, `differentiableAt_and_norm_fderiv_phaseTwist_seqComp_le`: the bounds.
* `MomentumPeriodic.seqComp`, `Continuous.seqComp`: the composite is periodic and continuous.
* `HasFibreSymbol.seqComp`: it is the symbol of the composite.

## References

* Supplement `S-sec:symbols` ("Symbols"), `S-eq:linear-setting`.
-/

open Filter Finset Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

section Bound

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {E V : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [AddCommGroup V] [Module ℂ V] (e : RealForm E V)
  {D : ℕ → Type*} [∀ i, Fintype (D i)] {σ : ∀ i, Q → (D i → V) →ₗ[ℂ] (D (i + 1) → V)}
  {x : ∀ i, D i → StrongDual ℝ Q} {b : ℕ → ℝ} {p : Q}

omit [NormedAddCommGroup Q] [NormedSpace ℝ Q] in
/-- A composite of contractions is a contraction. -/
theorem norm_cellL_seqComp_le : ∀ {j : ℕ}, (∀ i < j, ‖e.cellL e (σ i p)‖ ≤ 1) →
    ‖e.cellL e (seqComp (fun i ↦ σ i p) j)‖ ≤ 1
  | 0, _ => by
    rw [seqComp_zero, RealForm.cellL_id]
    exact ContinuousLinearMap.norm_id_le
  | j + 1, h => by
    rw [seqComp_succ, RealForm.cellL_comp (e' := e)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (h j j.lt_succ_self)).trans
        (norm_cellL_seqComp_le fun i hi ↦ h i (hi.trans j.lt_succ_self)))

/-- **The derivative of a composite of contractions on the periodic parts of the fields** is at most
the sum of the bounds of the derivatives. -/
theorem differentiableAt_and_norm_fderiv_phaseTwist_seqComp_le (u : Q) :
    ∀ {j : ℕ}, (∀ i < j, ‖e.cellL e (σ i p)‖ ≤ 1) →
      (∀ i < j, DifferentiableAt ℝ
        (phaseTwist (x (i + 1)) (x i) fun p ↦ e.cellL e (σ i p)) p) →
      (∀ i < j, ‖fderiv ℝ (phaseTwist (x (i + 1)) (x i) fun p ↦ e.cellL e (σ i p)) p u‖ ≤ b i) →
      DifferentiableAt ℝ
        (phaseTwist (x j) (x 0) fun p ↦ e.cellL e (seqComp (fun i ↦ σ i p) j)) p ∧
      ‖fderiv ℝ (phaseTwist (x j) (x 0) fun p ↦ e.cellL e (seqComp (fun i ↦ σ i p) j)) p u‖ ≤
        ∑ i ∈ range j, b i
  | 0, _, _, _ => by
    have h : (phaseTwist (x 0) (x 0) fun p ↦ e.cellL e (seqComp (fun i ↦ σ i p) 0)) =
        fun _ ↦ .id ℂ _ := by
      refine funext fun p ↦ ContinuousLinearMap.ext fun f ↦ ?_
      rw [phaseTwist_apply, seqComp_zero, RealForm.cellL_id]
      exact LinearIsometryEquiv.symm_apply_apply _ _
    rw [h]
    simp
  | j + 1, h1, h2, h3 => by
    obtain ⟨hd, hb⟩ := differentiableAt_and_norm_fderiv_phaseTwist_seqComp_le u
      (fun i hi ↦ h1 i (hi.trans j.lt_succ_self)) (fun i hi ↦ h2 i (hi.trans j.lt_succ_self))
      fun i hi ↦ h3 i (hi.trans j.lt_succ_self)
    have h : (phaseTwist (x (j + 1)) (x 0) fun p ↦ e.cellL e (seqComp (fun i ↦ σ i p) (j + 1))) =
        fun p ↦ phaseTwist (x (j + 1)) (x j) (fun p ↦ e.cellL e (σ j p)) p ∘L
          phaseTwist (x j) (x 0) (fun p ↦ e.cellL e (seqComp (fun i ↦ σ i p) j)) p := by
      rw [← phaseTwist_comp]
      simp only [seqComp_succ, RealForm.cellL_comp (e' := e)]
    rw [h]
    refine ⟨(h2 j j.lt_succ_self).clm_comp_restrictScalars hd,
      (norm_fderiv_clm_comp_restrictScalars_apply_le (h2 j j.lt_succ_self) hd u).trans ?_⟩
    rw [sum_range_succ, norm_phaseTwist, norm_phaseTwist]
    exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (h1 j j.lt_succ_self)).trans hb)
      ((mul_le_of_le_one_right (norm_nonneg _) (norm_cellL_seqComp_le e fun i hi ↦
        h1 i (hi.trans j.lt_succ_self))).trans (h3 j j.lt_succ_self))

end Bound

section Regularity

variable {d : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] {D : ℕ → Type*}
  {σ : ∀ i, EuclideanSpace ℝ (Fin d) → (D i → V) →ₗ[ℂ] (D (i + 1) → V)}

/-- A composite of periodic symbols is periodic. -/
theorem MomentumPeriodic.seqComp (hσ : ∀ i, MomentumPeriodic (σ i)) :
    ∀ j, MomentumPeriodic fun p ↦ WilsonLoop.seqComp (fun i ↦ σ i p) j
  | 0 => fun _ _ _ ↦ rfl
  | j + 1 => fun ℓ hℓ p ↦ by
    have h := MomentumPeriodic.seqComp hσ j ℓ hℓ p
    simp only [seqComp_succ, hσ j ℓ hℓ p, h]

open scoped LinearMap.ModuleTopology in
/-- A composite of continuous symbols is continuous. -/
theorem _root_.Continuous.seqComp [Module.Finite ℂ V] [∀ i, Finite (D i)]
    (hσ : ∀ i, Continuous (σ i)) :
    ∀ j, Continuous fun p ↦ WilsonLoop.seqComp (fun i ↦ σ i p) j
  | 0 => continuous_const
  | j + 1 => (hσ j).linearMap_comp (Continuous.seqComp hσ j)

end Regularity

variable {α : Type*} {l : Filter α} {d : ℕ} {K : α → ℕ} [∀ m, NeZero (K m)]
  {E₀ V₀ : Type*} [NormedAddCommGroup E₀] [InnerProductSpace ℝ E₀] [AddCommGroup V₀]
  [Module ℂ V₀] {D : ℕ → Type*}
  {X : α → ℕ → Type*} [∀ m i, AddAction (Fin d → ZMod (K m)) (X m i)]

/-- **The symbol of a composite of steps is the composite of their symbols**, `seqComp` of the
symbols (`exists_hasFibreSymbol_seqComp`, with the symbol). -/
theorem HasFibreSymbol.seqComp (e₀ : RealForm E₀ V₀) {k : ℕ}
    {c : ∀ m i, i ≤ k → FundamentalChart (Fin d → ZMod (K m)) (D i) (X m i)}
    {T : ∀ m i, (PiLp 2 fun _ : X m i ↦ E₀) →ₗ[ℝ] (PiLp 2 fun _ : X m (i + 1) ↦ E₀)}
    (hT : ∀ᶠ m in l, ∀ i < k, (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m i)).IsIntertwiningMap
      (translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m (i + 1))) (T m i))
    {σ : ∀ i, EuclideanSpace ℝ (Fin d) → (D i → V₀) →ₗ[ℂ] (D (i + 1) → V₀)}
    (hσ : ∀ i (hi : i < k), HasFibreSymbol l (fun m ↦ c m i hi.le) (fun m ↦ c m (i + 1) hi)
      (fun m ↦ (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀) 2) (T m i))
      (σ i)) : ∀ j (hj : j ≤ k),
      HasFibreSymbol l (fun m ↦ c m 0 (Nat.zero_le k)) (fun m ↦ c m j hj)
        (fun m ↦ (RealForm.piLp (fun _ ↦ e₀) 2).extendHom (RealForm.piLp (fun _ ↦ e₀) 2)
          (WilsonLoop.seqComp (T m) j)) fun p ↦ WilsonLoop.seqComp (fun i ↦ σ i p) j
  | 0, _ => by
    simpa only [seqComp_zero, RealForm.extendHom_self, RealForm.extend_id] using
      HasFibreSymbol.id l fun m ↦ c m 0 (Nat.zero_le k)
  | j + 1, hj => by
    have := (HasFibreSymbol.seqComp e₀ hT hσ j (Nat.le_of_succ_le hj)).comp (hσ j hj) <|
      hT.mono fun m hm ↦ (isIntertwiningMap_seqComp
        (ρ := fun i ↦ translationL2 ℝ E₀ (Fin d → ZMod (K m)) (X m i))
        fun i hi ↦ hm i (hi.trans_le (Nat.le_of_succ_le hj))).extendHom_translationL2 e₀ e₀
    simpa only [seqComp_succ, RealForm.extendHom_comp _ (RealForm.piLp (fun _ : X _ j ↦ e₀) 2)]
      using this

end CoreLean.WilsonLoop
