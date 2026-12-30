module

public import CoreLean.WilsonLoop.Core.PairSpaceNearTrivial
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.LinePolarisation

/-!
# The energy of a complex curvature by polarisation — Core `lem:cell-smooth`

The energy `𝔈_□(F̂)` of the affine field of curvature `F̂` in a cell (Core `eq:cell-energy`,
`RegularFamily.cellEnergy`) is a complex quadratic form in `F̂` on the families with values in
`𝔤^c`: it is the second derivative at `0` of a function which is holomorphic in the curvature.
So its value at `F̂₁ + i F̂₂` is determined by its values at real combinations of `F̂₁` and `F̂₂`,
and Core `lem:cell-energy`, which bounds the energy at the real antisymmetric families, bounds it at
the complex ones ("The quadratic part" of the proof of Core `lem:cell-smooth`).

## Main statements

* `constCurvatureForm_mem_lieC`: the affine field of a family with values in `𝔤^c` has its values
  in `𝔤^c`.
* `RegularFamily.IsRegular.cellEnergy_add_I_smul`: the polarisation identity
  `𝔈(F̂₁ + i F̂₂) = 𝔈(F̂₁) - 𝔈(F̂₂) + (i/2) (𝔈(F̂₁ + F̂₂) - 𝔈(F̂₁ - F̂₂))`.
* `RegularFamily.IsRegular.norm_cellEnergy_le_polarisation`: for `F̂` with values in `𝔤^c`, the
  energy is bounded by the energies of the four families `ℜ F̂`, `ℑ F̂`, `ℜ F̂ + ℑ F̂` and
  `ℜ F̂ - ℑ F̂` with values in `𝔤`.
* `RegularFamily.IsRegular.norm_cellEnergy_le_of_forall_lie`: a bound `K` of the energy at the
  antisymmetric families with values in `𝔤` gives the bound `3 K` at the antisymmetric families
  with values in `𝔤^c`.

## References

* Core `lem:cell-smooth` ("The quadratic part", last paragraph), `lem:cell-energy`,
  `eq:cell-energy`.
-/

@[expose] public section

open Filter
open scoped ComplexStarModule Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedSmallField

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The affine field of a family with values in `𝔤^c` has its values in `𝔤^c`. -/
theorem constCurvatureForm_mem_lieC [NeZero n] {G : GaugeGroup N} (hG : G.LieInput) {a : ℝ}
    {x₀ : Site n} {F : Fin 4 → Fin 4 → Mat} (hF : ∀ κ ν, F κ ν ∈ G.lieC) (ν : Fin 4)
    (x : Site n) : constCurvatureForm a x₀ F ν x ∈ G.lieC :=
  (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).sum_mem fun κ _ ↦
    (G.lieCSubmodule hG).smul_mem _ (hF κ ν))

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {C : CubeSystem} {P : PairSpaceParams N C G} {P₀ : DerivedConstants P.setting.hG C.L}
  {j : ℕ} {hj : j ≤ C.k} {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {α₀ α₁ E₀ κ : ℝ}

namespace RegularFamily

omit [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] in
/-- The energy of a combination of two curvatures is a second derivative along a real line of the
sum of the cell on the plane of their affine fields. -/
theorem cellEnergy_smul_add_smul (a : ℝ) (hG : G.LieInput) (β : ℝ) (Q S : Finset (Site C.size))
    (x₀ : Site C.size) (F₁ F₂ : Fin 4 → Fin 4 → Mat) (p : ℂ × ℂ) :
    E.cellEnergy a hG β Q S x₀ (p.1 • F₁ + p.2 • F₂) =
      iteratedDeriv 2 (fun t : ℝ ↦ (fun w : ℂ × ℂ ↦ E.cellSum a hG β Q S (expMul (a : ℂ)
        (w.1 • constCurvatureForm a x₀ F₁ + w.2 • constCurvatureForm a x₀ F₂) 1))
          ((t : ℂ) • p)) 0 := by
  unfold cellEnergy
  congr 2
  funext t
  simp only [map_add, map_smul, smul_add, smul_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]

/-- **The polarisation of the energy of a cell** (Core `lem:cell-smooth`, "The quadratic part"):
for curvatures `F̂₁`, `F̂₂` with values in `𝔤^c`,
`𝔈(F̂₁ + i F̂₂) = 𝔈(F̂₁) - 𝔈(F̂₂) + (i/2) (𝔈(F̂₁ + F̂₂) - 𝔈(F̂₁ - F̂₂))`.  The energy is the
second derivative of the sum of the cell, which is holomorphic on the plane of the two affine
fields near `0`. -/
theorem IsRegular.cellEnergy_add_I_smul
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hG : G.LieInput) (β : ℝ) (Q S : Finset (Site C.size)) (x₀ : Site C.size)
    {F₁ F₂ : Fin 4 → Fin 4 → Mat} (h₁ : ∀ κ ν, F₁ κ ν ∈ G.lieC) (h₂ : ∀ κ ν, F₂ κ ν ∈ G.lieC) :
    E.cellEnergy (C.spacing 0) hG β Q S x₀ (F₁ + Complex.I • F₂) =
      E.cellEnergy (C.spacing 0) hG β Q S x₀ F₁ -
        E.cellEnergy (C.spacing 0) hG β Q S x₀ F₂ +
        Complex.I / 2 * (E.cellEnergy (C.spacing 0) hG β Q S x₀ (F₁ + F₂) -
          E.cellEnergy (C.spacing 0) hG β Q S x₀ (F₁ - F₂)) := by
  obtain rfl : hG = P.setting.hG := rfl
  set L₁ := constCurvatureForm (C.spacing 0) x₀ F₁
  set L₂ := constCurvatureForm (C.spacing 0) x₀ F₂
  have hmem : ∀ (w : ℂ × ℂ) μ x, (w.1 • L₁ + w.2 • L₂) μ x ∈ G.lieC := fun w μ x ↦
    (G.lieCSubmodule P.setting.hG).add_mem
      ((G.lieCSubmodule P.setting.hG).smul_mem _ (constCurvatureForm_mem_lieC P.setting.hG h₁ μ x))
      ((G.lieCSubmodule P.setting.hG).smul_mem _ (constCurvatureForm_mem_lieC P.setting.hG h₂ μ x))
  have hφ := (hE.analyticAt_cellSum_expMul_comp hP₀ hP hL hα₀ hα₁ β Q S
    (A := fun w : ℂ × ℂ ↦ w.1 • L₁ + w.2 • L₂) (v := 0)
    ((analyticAt_fst.smul analyticAt_const).add (analyticAt_snd.smul analyticAt_const))
    (by simp) hmem).contDiffAt (n := 2)
  have h := hφ.iteratedDeriv_two_comp_ofReal_smul_add_I_smul (1, 0) (0, 1)
  have e (p : ℂ × ℂ) (F : Fin 4 → Fin 4 → Mat) (hF : p.1 • F₁ + p.2 • F₂ = F) :=
    hF ▸ E.cellEnergy_smul_add_smul (C.spacing 0) P.setting.hG β Q S x₀ F₁ F₂ p
  rw [← e _ (F₁ + Complex.I • F₂) (by simp), ← e _ F₁ (by simp), ← e _ F₂ (by simp),
    ← e _ (F₁ + F₂) (by simp), ← e _ (F₁ - F₂) (by simp [sub_eq_add_neg])] at h
  rw [h, smul_eq_mul]

/-- **The energy of a curvature in `𝔤^c` by the energies of real ones** (Core `lem:cell-smooth`,
"The quadratic part"): with `F̂₁ = ℜ F̂` and `F̂₂ = ℑ F̂`, families with values in `𝔤`,
`‖𝔈(F̂)‖ ≤ ‖𝔈(F̂₁)‖ + ‖𝔈(F̂₂)‖ + ½ (‖𝔈(F̂₁ + F̂₂)‖ + ‖𝔈(F̂₁ - F̂₂)‖)`. -/
theorem IsRegular.norm_cellEnergy_le_polarisation
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hG : G.LieInput) (β : ℝ) (Q S : Finset (Site C.size)) (x₀ : Site C.size)
    {F : Fin 4 → Fin 4 → Mat} (hF : ∀ κ ν, F κ ν ∈ G.lieC) :
    ‖E.cellEnergy (C.spacing 0) hG β Q S x₀ F‖ ≤
      ‖E.cellEnergy (C.spacing 0) hG β Q S x₀ fun κ ν ↦ (ℜ (F κ ν) : Mat)‖ +
        ‖E.cellEnergy (C.spacing 0) hG β Q S x₀ fun κ ν ↦ (ℑ (F κ ν) : Mat)‖ +
        (‖E.cellEnergy (C.spacing 0) hG β Q S x₀
            ((fun κ ν ↦ (ℜ (F κ ν) : Mat)) + fun κ ν ↦ (ℑ (F κ ν) : Mat))‖ +
          ‖E.cellEnergy (C.spacing 0) hG β Q S x₀
            ((fun κ ν ↦ (ℜ (F κ ν) : Mat)) - fun κ ν ↦ (ℑ (F κ ν) : Mat))‖) / 2 := by
  have e : F = (fun κ ν ↦ (ℜ (F κ ν) : Mat)) + Complex.I • fun κ ν ↦ (ℑ (F κ ν) : Mat) := by
    funext κ ν
    exact (realPart_add_I_smul_imaginaryPart (F κ ν)).symm
  conv_lhs => rw [e]
  rw [hE.cellEnergy_add_I_smul hP₀ hP hL hα₀ hα₁ hG β Q S x₀
    (fun κ ν ↦ GaugeGroup.lie_subset_lieC (GaugeGroup.realPart_mem_lie (hF κ ν)))
    (fun κ ν ↦ GaugeGroup.lie_subset_lieC (GaugeGroup.imaginaryPart_mem_lie (hF κ ν)))]
  refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) ?_)
  rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_two, one_div, ← div_eq_inv_mul]
  gcongr
  exact norm_sub_le _ _

/-- **A bound of the energy at the real families bounds it at the complex ones** (Core
`lem:cell-smooth`, last paragraph): if the energy is at most `K` at every antisymmetric family
with values in `𝔤` and entries of norm at most `2 f`, it is at most `3 K` at every antisymmetric
family with values in `𝔤^c` and entries of norm at most `f`. -/
theorem IsRegular.norm_cellEnergy_le_of_forall_lie
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hP₀ : P₀.Good) (hP : P.setting.consts.SameNumbers P₀) (hL : 28 ≤ C.L) (hα₀ : 0 < α₀)
    (hα₁ : 0 < α₁) (hG : G.LieInput) (β : ℝ) (Q S : Finset (Site C.size)) (x₀ : Site C.size)
    {F : Fin 4 → Fin 4 → Mat} (hF : ∀ κ ν, F κ ν ∈ G.lieC) (hanti : ∀ κ ν, F ν κ = -F κ ν)
    {f K : ℝ} (hf : ∀ κ ν, ‖F κ ν‖ ≤ f)
    (hK : ∀ W : Fin 4 → Fin 4 → Mat, (∀ κ ν, W κ ν ∈ G.lie) → (∀ κ ν, W ν κ = -W κ ν) →
      (∀ κ ν, ‖W κ ν‖ ≤ 2 * f) → ‖E.cellEnergy (C.spacing 0) hG β Q S x₀ W‖ ≤ K) :
    ‖E.cellEnergy (C.spacing 0) hG β Q S x₀ F‖ ≤ 3 * K := by
  set Fr : Fin 4 → Fin 4 → Mat := fun κ ν ↦ (ℜ (F κ ν) : Mat)
  set Fi : Fin 4 → Fin 4 → Mat := fun κ ν ↦ (ℑ (F κ ν) : Mat)
  have hr κ ν : Fr κ ν ∈ G.lie := GaugeGroup.realPart_mem_lie (hF κ ν)
  have hi κ ν : Fi κ ν ∈ G.lie := GaugeGroup.imaginaryPart_mem_lie (hF κ ν)
  have hrn κ ν : ‖Fr κ ν‖ ≤ f := (realPart.norm_le _).trans (hf κ ν)
  have hin κ ν : ‖Fi κ ν‖ ≤ f := (imaginaryPart.norm_le _).trans (hf κ ν)
  have hra κ ν : Fr ν κ = -Fr κ ν := by simp [Fr, hanti κ ν]
  have hia κ ν : Fi ν κ = -Fi κ ν := by simp [Fi, hanti κ ν]
  have hf₀ : 0 ≤ f := (norm_nonneg _).trans (hf 0 0)
  have h₁ := hK Fr hr hra fun κ ν ↦ (hrn κ ν).trans (by linarith)
  have h₂ := hK Fi hi hia fun κ ν ↦ (hin κ ν).trans (by linarith)
  have h₃ := hK (Fr + Fi) (fun κ ν ↦ (G.lieSubmodule hG).add_mem (hr κ ν) (hi κ ν))
    (fun κ ν ↦ by simp [hra κ ν, hia κ ν, add_comm])
    fun κ ν ↦ (norm_add_le _ _).trans (by linarith [hrn κ ν, hin κ ν])
  have h₄ := hK (Fr - Fi) (fun κ ν ↦ (G.lieSubmodule hG).sub_mem (hr κ ν) (hi κ ν))
    (fun κ ν ↦ by simp only [Pi.sub_apply, hra κ ν, hia κ ν]; abel)
    fun κ ν ↦ (norm_sub_le _ _).trans (by linarith [hrn κ ν, hin κ ν])
  refine (hE.norm_cellEnergy_le_polarisation hP₀ hP hL hα₀ hα₁ hG β Q S x₀ hF).trans ?_
  linarith

end RegularFamily

end CoreLean.WilsonLoop
