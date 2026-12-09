import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Finset.Piecewise
import CoreLean.WilsonLoop.ForMathlib.Logic.Function.DependsOn

/-!
# The alternating sum over the corners of a box — Core `lem:parameter-expansion`

For a function `f : (ι → R) → G` with values in an additive group, a finite set `σ` of variables
and a base point `s`, the corners of the box of `σ` at `s` are the points `p_τ`, `τ ⊆ σ`, which
are `1` in the variables of `τ`, `0` in those of `σ \ τ`, and `s` elsewhere. Their alternating sum
`Σ_{τ ⊆ σ} (-1)^{#(σ \ τ)} f(p_τ)` is the mixed difference of `f` in the variables of `σ`, the
iterate over `Δ ∈ σ` of `g ↦ g(s(Δ) = 1) - g(s(Δ) = 0)`. It is the value of the coefficient `f_σ`
of the Core's expansion in parameters (`ParamExp.coeff_eq_boxDiff`), and this file gives its
algebra.

## Main definitions

* `ParamExp.boxDiff σ f s`: the alternating sum of `f` over the corners of the box of `σ` at `s`.

## Main statements

* `ParamExp.boxDiff_insert`: the difference over `insert a σ` is the difference over `σ` of
  `p ↦ f(p(a) = 1) - f(p(a) = 0)`.
* `ParamExp.boxDiff_congr`, `ParamExp.boxDiff_eq_zero_of_update`: it reads `f` at the corners only,
  and vanishes if `f` there does not see some `s(Δ)`, `Δ ∈ σ`.
* `ParamExp.boxDiff_map_equiv`: relabelling the variables along an equivalence.
* `ParamExp.boxDiff_add`, `…_sum`, `…_smul`, `ParamExp.map_boxDiff`: it is additive in `f`, and
  commutes with additive maps.
* `ParamExp.boxDiff_union_bilin`: **the difference of a product in separate variables** is the
  product of the differences: over disjoint `σ₁ ∪ σ₂`, of `p ↦ J (f₁ p) (f₂ p)` for a biadditive
  `J`, `f₁` blind to the variables of `σ₂` and `f₂` to those of `σ₁`.

## Implementation notes

The signs are integers acting on `G`, as in Mathlib's `fwdDiff_iter_eq_sum_shift`; the variables
take values in any type `R` with `0` and `1` (the Core's parameters are complex).

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:parameter-expansion`.
-/

open Function

namespace CoreLean

namespace ParamExp

variable {ι R G : Type*} [DecidableEq ι] [Zero R] [One R] [AddCommGroup G]

/-- The alternating sum of `f` over the corners of the box of `σ` at `s`:
`Σ_{τ ⊆ σ} (-1)^{#(σ \ τ)} f(p_τ)`, where `p_τ` is `1` in the variables of `τ`, `0` in those of
`σ \ τ`, and `s` elsewhere. It is the Core's coefficient `f_σ` (`coeff_eq_boxDiff`). -/
def boxDiff (σ : Finset ι) (f : (ι → R) → G) (s : ι → R) : G :=
  ∑ τ ∈ σ.powerset, (-1 : ℤ) ^ (σ \ τ).card • f (τ.piecewise 1 (σ.piecewise 0 s))

/-- The signs of the alternating sum read in any ring acting on `G`. -/
theorem boxDiff_eq_sum_smul (K : Type*) [Ring K] [Module K G] (σ : Finset ι) (f : (ι → R) → G)
    (s : ι → R) :
    boxDiff σ f s =
      ∑ τ ∈ σ.powerset, (-1 : K) ^ (σ \ τ).card • f (τ.piecewise 1 (σ.piecewise 0 s)) :=
  Finset.sum_congr rfl fun τ _ => by rw [← Int.cast_smul_eq_zsmul K, Int.cast_pow, Int.cast_neg,
    Int.cast_one]

/-- Over no variable, the alternating sum is the value at the base point. -/
@[simp]
theorem boxDiff_empty (f : (ι → R) → G) (s : ι → R) : boxDiff ∅ f s = f s := by
  simp [boxDiff]

/-- The alternating sum over `insert a σ` is that over `σ` of the difference in the variable
`a`. -/
theorem boxDiff_insert {σ : Finset ι} {a : ι} (ha : a ∉ σ) (f : (ι → R) → G) (s : ι → R) :
    boxDiff (insert a σ) f s = boxDiff σ (fun p => f (update p a 1) - f (update p a 0)) s := by
  simp only [boxDiff, Finset.sum_powerset_insert ha, smul_sub, Finset.sum_sub_distrib]
  rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1 <;> refine Finset.sum_congr rfl fun τ hτ => ?_
  · have haτ : a ∉ τ := fun h => ha (Finset.mem_powerset.1 hτ h)
    rw [Finset.insert_sdiff_insert, Finset.sdiff_insert_of_notMem ha, Finset.piecewise_insert,
      Finset.piecewise_insert, ← Finset.update_piecewise_of_notMem (hi := haτ), update_idem,
      Pi.one_apply]
  · have haτ : a ∉ τ := fun h => ha (Finset.mem_powerset.1 hτ h)
    rw [Finset.insert_sdiff_of_notMem _ haτ, Finset.card_insert_of_notMem
      (fun h => ha (Finset.mem_sdiff.1 h).1), pow_succ, mul_neg_one, neg_smul,
      Finset.piecewise_insert, ← Finset.update_piecewise_of_notMem (hi := haτ), Pi.zero_apply]

/-- Over one variable, the alternating sum is the difference in that variable. -/
theorem boxDiff_singleton (a : ι) (f : (ι → R) → G) (s : ι → R) :
    boxDiff {a} f s = f (update s a 1) - f (update s a 0) := by
  rw [← insert_empty_eq a, boxDiff_insert (Finset.notMem_empty a), boxDiff_empty]

/-- The alternating sum reads `f` at the corners of the box only. -/
theorem boxDiff_congr {σ : Finset ι} {f g : (ι → R) → G} {s : ι → R}
    (h : ∀ τ ⊆ σ, f (τ.piecewise 1 (σ.piecewise 0 s)) = g (τ.piecewise 1 (σ.piecewise 0 s))) :
    boxDiff σ f s = boxDiff σ g s :=
  Finset.sum_congr rfl fun τ hτ => by rw [h τ (Finset.mem_powerset.1 hτ)]

/-! ### Additivity in the function -/

@[simp]
theorem boxDiff_zero (σ : Finset ι) (s : ι → R) : boxDiff σ (0 : (ι → R) → G) s = 0 := by
  simp [boxDiff]

theorem boxDiff_add (σ : Finset ι) (f g : (ι → R) → G) (s : ι → R) :
    boxDiff σ (f + g) s = boxDiff σ f s + boxDiff σ g s := by
  simp [boxDiff, smul_add, Finset.sum_add_distrib]

theorem boxDiff_neg (σ : Finset ι) (f : (ι → R) → G) (s : ι → R) :
    boxDiff σ (-f) s = -boxDiff σ f s := by
  simp [boxDiff]

theorem boxDiff_sub (σ : Finset ι) (f g : (ι → R) → G) (s : ι → R) :
    boxDiff σ (f - g) s = boxDiff σ f s - boxDiff σ g s := by
  simp [boxDiff, smul_sub, Finset.sum_sub_distrib]

theorem boxDiff_sum {α : Type*} (σ : Finset ι) (t : Finset α) (f : α → (ι → R) → G)
    (s : ι → R) : boxDiff σ (∑ a ∈ t, f a) s = ∑ a ∈ t, boxDiff σ (f a) s := by
  simp only [boxDiff, Finset.sum_apply, Finset.smul_sum]
  exact Finset.sum_comm

theorem boxDiff_smul {M : Type*} [Monoid M] [DistribMulAction M G] (σ : Finset ι) (c : M)
    (f : (ι → R) → G) (s : ι → R) : boxDiff σ (c • f) s = c • boxDiff σ f s := by
  rw [boxDiff, boxDiff, Finset.smul_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [Pi.smul_apply, smul_comm]

/-- Additive maps commute with the alternating sum. -/
theorem map_boxDiff {H F : Type*} [AddCommGroup H] [FunLike F G H] [AddMonoidHomClass F G H]
    (L : F) (σ : Finset ι) (f : (ι → R) → G) (s : ι → R) :
    L (boxDiff σ f s) = boxDiff σ (fun p => L (f p)) s := by
  simp only [boxDiff, map_sum, map_zsmul]

/-! ### Vanishing and relabelling -/

/-- The alternating sum vanishes if, at the corners of the box, `f` takes the same values at
`s(Δ) = 1` and at `s(Δ) = 0` for some `Δ ∈ σ`. -/
theorem boxDiff_eq_zero_of_update {σ : Finset ι} {Δ : ι} (hΔ : Δ ∈ σ) {f : (ι → R) → G}
    {s : ι → R}
    (h : ∀ τ ⊆ σ, f (update (τ.piecewise 1 (σ.piecewise 0 s)) Δ 1) =
      f (update (τ.piecewise 1 (σ.piecewise 0 s)) Δ 0)) :
    boxDiff σ f s = 0 := by
  rw [← Finset.insert_erase hΔ, boxDiff_insert (Finset.notMem_erase Δ σ), ← boxDiff_zero _ s]
  refine boxDiff_congr fun τ hτ => ?_
  have hτσ : τ ⊆ σ := hτ.trans (Finset.erase_subset Δ σ)
  -- a corner of the box of `σ.erase Δ`, with `Δ` updated, is a corner of the box of `σ`
  have hu : ∀ c : R, update (τ.piecewise (1 : ι → R) ((σ.erase Δ).piecewise 0 s)) Δ c =
      update (τ.piecewise (1 : ι → R) (σ.piecewise 0 s)) Δ c := fun c => funext fun i => by
    by_cases hiΔ : i = Δ
    · subst hiΔ
      simp
    · simp only [update_of_ne hiΔ, Finset.piecewise, Finset.mem_erase, hiΔ, ne_eq,
        not_false_eq_true, true_and]
  rw [hu, hu, h τ hτσ, sub_self, Pi.zero_apply]

/-- Relabelling the variables along `e : ι ≃ κ`: the alternating sum over `σ.map e` of `f` at `s`
is the alternating sum over `σ` of `f` read through `e` at `s ∘ e`. -/
theorem boxDiff_map_equiv {κ : Type*} [DecidableEq κ] (e : ι ≃ κ) (σ : Finset ι)
    (f : (κ → R) → G) (s : κ → R) :
    boxDiff (σ.map e.toEmbedding) f s = boxDiff σ (fun p => f (p ∘ e.symm)) (s ∘ e) := by
  refine (Finset.sum_nbij' (fun τ => τ.map e.toEmbedding) (fun τ => τ.map e.symm.toEmbedding)
    (fun τ hτ => by simpa using hτ) (fun τ hτ => ?_) (fun τ _ => by simp [Finset.map_map])
    (fun τ _ => by simp [Finset.map_map]) fun τ _ => ?_).symm
  · rw [Finset.mem_powerset] at hτ ⊢
    intro i hi
    rw [Finset.mem_map_equiv] at hi
    exact (Finset.mem_map' e.toEmbedding).1 (hτ hi)
  · rw [← Finset.map_sdiff, Finset.card_map]
    congr 1
    dsimp only
    congr 1
    funext k
    simp only [comp_apply, Finset.piecewise, Finset.mem_map_equiv, Pi.one_apply, Pi.zero_apply,
      Equiv.apply_symm_apply]

/-! ### Products in separate variables -/

/-- **The alternating sum of a product in separate variables is the product of the alternating
sums** (the factorisation of the derivatives in the proof of the Core's
`lem:fluctuation-identity`(iii)): for disjoint `σ₁`, `σ₂`, a function `f₁` which does not depend on
the variables of `σ₂`, a function `f₂` which does not depend on those of `σ₁`, and a biadditive
`J`, the alternating sum over `σ₁ ∪ σ₂` of `p ↦ J (f₁ p) (f₂ p)` is `J` of the alternating sum of
`f₁` over `σ₁` and that of `f₂` over `σ₂`. -/
theorem boxDiff_union_bilin {H K : Type*} [AddCommGroup H] [AddCommGroup K] (J : G →+ H →+ K)
    {σ₁ σ₂ : Finset ι} (hσ : Disjoint σ₁ σ₂) {f₁ : (ι → R) → G} {f₂ : (ι → R) → H}
    (hf₁ : DependsOn f₁ (↑σ₂)ᶜ) (hf₂ : DependsOn f₂ (↑σ₁)ᶜ) (s : ι → R) :
    boxDiff (σ₁ ∪ σ₂) (fun p => J (f₁ p) (f₂ p)) s = J (boxDiff σ₁ f₁ s) (boxDiff σ₂ f₂ s) := by
  induction σ₁ using Finset.induction_on generalizing f₁ f₂ with
  | empty =>
    -- `f₁` is constant on the corners of the box of `σ₂`
    rw [Finset.empty_union, boxDiff_empty, map_boxDiff (J (f₁ s))]
    refine boxDiff_congr fun τ hτ => ?_
    rw [hf₁.apply_piecewise (disjoint_compl_left.mono_right (Finset.coe_subset.2 hτ)),
      hf₁.apply_piecewise disjoint_compl_left]
  | insert a σ₁ ha ih =>
    have haσ : a ∉ σ₂ := Finset.disjoint_left.1 hσ (Finset.mem_insert_self a σ₁)
    have ha₂ : a ∉ (↑(insert a σ₁) : Set ι)ᶜ := by simp
    rw [Finset.insert_union, boxDiff_insert (by simp [ha, haσ]), boxDiff_insert ha]
    simp_rw [hf₂.apply_update_of_notMem ha₂, ← AddMonoidHom.sub_apply, ← map_sub]
    refine ih (Finset.disjoint_insert_left.1 hσ).2 ?_ (hf₂.mono ?_)
    · exact ((hf₁.update_diff a 1).comp₂ (hf₁.update_diff a 0) (· - ·)).mono Set.sdiff_subset
    · exact Set.compl_subset_compl.2 (by simp [Set.subset_insert])

end ParamExp

end CoreLean
