module

public import CoreLean.WilsonLoop.Core.LinkFamily
public import CoreLean.WilsonLoop.Core.MovedPairForms
public import CoreLean.WilsonLoop.Core.ThirdPairInside
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Units

/-!
# The third pair as a holomorphic family

Core, `prop:third-pair-base`, "The base as a transform of the minimiser".  Of the objects from which
the third pair `(R, 𝕁_R)` is formed only the third configuration `c₁`, the transformation `k₁` of
its frame and the inner transformation `w'` depend on the parameters, holomorphically; the gauge
field `U_R` does not.  So the transformation `t` and the configuration `R = c₁^t` are holomorphic
functions of the parameters; and at the real parameters, where `k₁` and `w'` have their values in
`G`, so has `t`.

## Main definitions

* `ThirdPairData.withThird`: the data with other `c₁`, `k₁` and `w'`.
* `ThirdPairData.IsHolomorphicFamily`: holomorphic families of `c₁`, `k₁` and `w'` on a set of
  sites, over an open set of parameters with real points.

## Main statements

* `ThirdPairData.gauge_mem_of_mem_lieC`, `ThirdPairData.gauge_mem_of_mem_carrier`: `t` has its
  values in `G^c`, or in `G`, if its factors have.
* `ThirdPairData.IsHolomorphicFamily.analyticOnNhd_gauge`,
  `ThirdPairData.IsHolomorphicFamily.analyticOnNhd_config`: `t` and `R` are holomorphic.
* `ThirdPairData.IsHolomorphicFamily.gauge_mem_carrier`: `t` is real at the real points.

## Implementation notes

* **Where the factors are read.**  The Core has `w'` next to `𝒲₂` only, and `k₁` outside `𝒲₂`.  The
  holomorphy is asked where `t` reads them: that of `w'` in `𝒲₂` and where `χ_♯ ≠ 0`, that of `k₁`
  outside `𝒲₂` where `χ_♯ ≠ 1`.  The values in `G` at the real points are asked at all sites:
  continue the transformations by `1`.

## References

* Core, `prop:third-pair-base`, `eq:third-pair`, `eq:third-pair-gauge`, `lem:real-points`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

namespace ThirdPairData

variable {S : Scales}

/-- **The data with other objects which depend on the parameters** (Core, `prop:third-pair-base`,
"The base as a transform of the minimiser"): the third configuration `c`, the transformation `k` of
its frame, and the inner transformation `w`.  The gauge field `U_R` is the same. -/
def withThird (D : ThirdPairData N S) (c : Config N S.size) (k w : Site S.size → GLN) :
    ThirdPairData N S :=
  { D with third := c, frameGauge := k, innerGauge := w }

variable {D : ThirdPairData N S} {x : Site S.size} {G : GaugeGroup N}

/-- The gauge field `U_R` does not depend on the parameters. -/
theorem gaugeField_withThird (c : Config N S.size) (k w : Site S.size → GLN) :
    (D.withThird c k w).gaugeField = D.gaugeField := rfl

/-! ### The values of `t` -/

/-- **The values of `t` lie in a subgroup** which contains the values of its factors: `w'` is read
in `𝒲₂` and where `χ_♯ ≠ 0`, and the exponential where `χ_♯` is between zero and one. -/
theorem gauge_mem {H : Subgroup GLN}
    (hinner : x ∈ D.hole ∨ D.smooth x ≠ 0 → D.innerGauge x ∈ H) (hreal : D.realGauge x ∈ H)
    (hsurface : D.surfaceGauge x ∈ H) (hbox : D.boxGauge x ∈ H) (hframe : D.frameGauge x ∈ H)
    (htwist : x ∉ D.hole → D.smooth x ≠ 0 → D.smooth x ≠ 1 → expU (Complex.I • D.twist x) ∈ H) :
    D.gauge x ∈ H := by
  by_cases hx : x ∈ D.hole
  · rw [gauge, ite_eq_left hx, coreGauge]
    refine inv_mem (mul_mem (mul_mem (hinner (.inl hx)) hreal) ?_)
    split_ifs
    exacts [one_mem _, hsurface]
  by_cases h₀ : D.smooth x = 0
  · rw [gauge_of_smooth_eq_zero hx h₀]
    exact mul_mem hbox (inv_mem hframe)
  rw [gauge, ite_eq_right hx]
  split_ifs with h₁
  · exact inv_mem (mul_mem (mul_mem (hinner (.inr h₀)) hreal) hsurface)
  · exact mul_mem (mul_mem (htwist hx h₀ h₁) hbox) (inv_mem hframe)

/-- **`t` has its values in the complexified group** if its factors have and if `log ϖ` has its
values in `𝔤^c` where `χ_♯` is between zero and one. -/
theorem gauge_mem_of_mem_lieC (hG : G.LieInput) (hGc : G.carrier ≤ G.complexified)
    (hinner : x ∈ D.hole ∨ D.smooth x ≠ 0 → D.innerGauge x ∈ G.complexified)
    (hreal : D.realGauge x ∈ G.carrier) (hsurface : D.surfaceGauge x ∈ G.carrier)
    (hbox : D.boxGauge x ∈ G.carrier) (hframe : D.frameGauge x ∈ G.complexified)
    (hlog : x ∉ D.hole → D.smooth x ≠ 0 → D.smooth x ≠ 1 →
      LogM (D.transition x : Mat) ∈ G.lieC) : D.gauge x ∈ G.complexified := by
  refine gauge_mem hinner (hGc hreal) (hGc hsurface) (hGc hbox) hframe fun hx h₀ h₁ ↦ ?_
  rw [← mul_one Complex.I]
  refine expU_I_mul_smul_mem_complexified hG 1 ((G.lieCSubmodule hG).neg_mem ?_)
  exact (G.lieCSubmodule hG).smul_mem _ ((G.lieCSubmodule hG).smul_mem _ (hlog hx h₀ h₁))

/-- **`t` has its values in `G`** if its factors have, and if `ϖ` is near `1` where `χ_♯` is between
zero and one: `λ` has its values in `𝔤` there. -/
theorem gauge_mem_of_mem_carrier {r : ℝ} (hr : G.IsLogRadius r)
    (hinner : D.innerGauge x ∈ G.carrier) (hreal : D.realGauge x ∈ G.carrier)
    (hsurface : D.surfaceGauge x ∈ G.carrier) (hbox : D.boxGauge x ∈ G.carrier)
    (hframe : D.frameGauge x ∈ G.carrier)
    (hϖ : x ∉ D.hole → D.smooth x ≠ 0 → D.smooth x ≠ 1 → ‖(D.transition x : Mat) - 1‖ ≤ r) :
    D.gauge x ∈ G.carrier := by
  refine gauge_mem (fun _ ↦ hinner) hreal hsurface hbox hframe fun hx h₀ h₁ ↦
    G.expU_I_smul_mem ?_
  have h := hr.smul_logM_mem_lie (mul_mem (mul_mem hbox (inv_mem hframe))
    (mul_mem (mul_mem hinner hreal) hsurface)) (hϖ hx h₀ h₁)
  have := G.smul_mem_lie h (-D.smooth x)
  rwa [one_div, Complex.inv_I, Complex.ofReal_neg, neg_smul] at this

/-! ### Holomorphic families -/

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **`t` is holomorphic** at a parameter at which its factors are and at which `ϖ` is near `1`
where `χ_♯` is between zero and one. -/
theorem analyticAt_gauge {c : E → Config N S.size} {k w : E → Site S.size → GLN} {p : E}
    (hk : x ∉ D.hole → D.smooth x ≠ 1 → AnalyticAt ℂ (fun q ↦ (k q x : Mat)) p)
    (hw : x ∈ D.hole ∨ D.smooth x ≠ 0 → AnalyticAt ℂ (fun q ↦ (w q x : Mat)) p)
    (hϖ : x ∉ D.hole → D.smooth x ≠ 0 → D.smooth x ≠ 1 →
      ‖((D.withThird (c p) (k p) (w p)).transition x : Mat) - 1‖ < 1) :
    AnalyticAt ℂ (fun q ↦ ((D.withThird (c q) (k q) (w q)).gauge x : Mat)) p := by
  by_cases hx : x ∈ D.hole
  · have e (q) : (D.withThird (c q) (k q) (w q)).gauge x =
        (w q x * D.realGauge x * D.coreGauge x)⁻¹ := ite_eq_left hx
    simp only [e]
    refine AnalyticAt.val_units_inv ?_
    simp only [Units.val_mul]
    exact ((hw (.inl hx)).fun_mul analyticAt_const).fun_mul analyticAt_const
  by_cases h₀ : D.smooth x = 0
  · have e (q) : (D.withThird (c q) (k q) (w q)).gauge x = D.boxGauge x * (k q x)⁻¹ :=
      gauge_of_smooth_eq_zero (D := D.withThird (c q) (k q) (w q)) hx h₀
    simp only [e, Units.val_mul]
    exact analyticAt_const.fun_mul (hk hx (by rw [h₀]; exact zero_ne_one)).val_units_inv
  have hκ : AnalyticAt ℂ
      (fun q ↦ ((w q x * D.realGauge x * D.surfaceGauge x : GLN) : Mat)) p := by
    simp only [Units.val_mul]
    exact ((hw (.inr h₀)).fun_mul analyticAt_const).fun_mul analyticAt_const
  by_cases h₁ : D.smooth x = 1
  · have e (q) : (D.withThird (c q) (k q) (w q)).gauge x =
        (w q x * D.realGauge x * D.surfaceGauge x)⁻¹ := (ite_eq_right hx).trans (ite_eq_left h₁)
    simp only [e]
    exact hκ.val_units_inv
  have hk' := (hk hx h₁).val_units_inv
  have e (q) : (D.withThird (c q) (k q) (w q)).gauge x =
      expU (Complex.I • (D.withThird (c q) (k q) (w q)).twist x) * D.boxGauge x * (k q x)⁻¹ :=
    (ite_eq_right hx).trans (ite_eq_right h₁)
  have hT : AnalyticAt ℂ
      (fun q ↦ ((D.withThird (c q) (k q) (w q)).transition x : Mat)) p := by
    have e' (q) : (D.withThird (c q) (k q) (w q)).transition x =
      D.boxGauge x * (k q x)⁻¹ * (w q x * D.realGauge x * D.surfaceGauge x) := rfl
    simp only [e', Units.val_mul (_ * _) (_ * _ * _), Units.val_mul (D.boxGauge x) _]
    exact (analyticAt_const.fun_mul hk').fun_mul hκ
  have hL : AnalyticAt ℂ (fun q ↦ (D.withThird (c q) (k q) (w q)).twist x) p := by
    unfold twist logTransition
    have hl : AnalyticAt ℂ
        (fun q ↦ LogM ((D.withThird (c q) (k q) (w q)).transition x : Mat)) p :=
      (analyticOnNhd_LogM _ (hϖ hx h₀ h₁)).comp_of_eq hT rfl
    exact ((hl.fun_const_smul (c := -Complex.I)).fun_const_smul (c := (D.smooth x : ℂ))).fun_neg
  simp only [e, Units.val_mul]
  exact ((analyticAt_expU hL Complex.I).fun_mul analyticAt_const).fun_mul hk'

variable (D G) in
/-- **The objects of the third pair which depend on the parameters, as holomorphic functions**
(Core, `prop:third-pair-base`: "the parameters on which `c₁`, `k₁`, and `w'` depend
holomorphically"; "at real parameters `k₁`, `w'` [...] have their values in `G`"), on a set `Λ` of
sites, over an open set `P` of parameters with the real points `sℝ`. -/
structure IsHolomorphicFamily (Λ : Finset (Site S.size)) (P sℝ : Set E)
    (c : E → Config N S.size) (k w : E → Site S.size → GLN) : Prop where
  hasRealPoints : HasRealPoints N P sℝ
  analyticOnNhd_third : ∀ b ∈ bondsIn Λ, AnalyticOnNhd ℂ (fun p ↦ (c p b.1 b.2 : Mat)) P
  analyticOnNhd_frameGauge : ∀ x ∈ Λ, x ∉ D.hole → D.smooth x ≠ 1 →
    AnalyticOnNhd ℂ (fun p ↦ (k p x : Mat)) P
  analyticOnNhd_innerGauge : ∀ x ∈ Λ, x ∈ D.hole ∨ D.smooth x ≠ 0 →
    AnalyticOnNhd ℂ (fun p ↦ (w p x : Mat)) P
  frameGauge_mem : ∀ p ∈ P, ∀ x, k p x ∈ G.complexified
  frameGauge_mem_carrier : ∀ p ∈ sℝ, ∀ x, k p x ∈ G.carrier
  innerGauge_mem_carrier : ∀ p ∈ sℝ, ∀ x, w p x ∈ G.carrier

/-- **Constant objects** with values in `G` are a holomorphic family: every parameter is real. -/
theorem isHolomorphicFamily_const (hGc : G.carrier ≤ G.complexified) {P : Set E} (hP : IsOpen P)
    (Λ : Finset (Site S.size)) (c : Config N S.size) {k w : Site S.size → GLN}
    (hk : ∀ x, k x ∈ G.carrier) (hw : ∀ x, w x ∈ G.carrier) :
    D.IsHolomorphicFamily G Λ P P (fun _ ↦ c) (fun _ ↦ k) (fun _ ↦ w) where
  hasRealPoints := hP.hasRealPoints_self
  analyticOnNhd_third _ _ := analyticOnNhd_const
  analyticOnNhd_frameGauge _ _ _ _ := analyticOnNhd_const
  analyticOnNhd_innerGauge _ _ _ := analyticOnNhd_const
  frameGauge_mem _ _ x := hGc (hk x)
  frameGauge_mem_carrier _ _ := hk
  innerGauge_mem_carrier _ _ := hw

namespace IsHolomorphicFamily

variable {Λ : Finset (Site S.size)} {P sℝ : Set E} {c : E → Config N S.size}
  {k w : E → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The family on a smaller set of sites. -/
theorem mono (h : D.IsHolomorphicFamily G Λ P sℝ c k w) {Λ' : Finset (Site S.size)}
    (hΛ : Λ' ⊆ Λ) : D.IsHolomorphicFamily G Λ' P sℝ c k w :=
  { h with
    analyticOnNhd_third := fun b hb ↦ h.analyticOnNhd_third b (bondsIn_mono hΛ hb)
    analyticOnNhd_frameGauge := fun x hx ↦ h.analyticOnNhd_frameGauge x (hΛ hx)
    analyticOnNhd_innerGauge := fun x hx ↦ h.analyticOnNhd_innerGauge x (hΛ hx) }

variable (h : D.IsHolomorphicFamily G Λ P sℝ c k w)
include h

/-- **The transformation `t` is a holomorphic function of the parameters.** -/
theorem analyticOnNhd_gauge (hx : x ∈ Λ)
    (hϖ : ∀ p ∈ P, x ∉ D.hole → D.smooth x ≠ 0 → D.smooth x ≠ 1 →
      ‖((D.withThird (c p) (k p) (w p)).transition x : Mat) - 1‖ < 1) :
    AnalyticOnNhd ℂ (fun p ↦ ((D.withThird (c p) (k p) (w p)).gauge x : Mat)) P := fun p hp ↦
  analyticAt_gauge (fun h₁ h₂ ↦ h.analyticOnNhd_frameGauge x hx h₁ h₂ p hp)
    (fun h₁ ↦ h.analyticOnNhd_innerGauge x hx h₁ p hp) (hϖ p hp)

/-- **The configuration `R = c₁^t` is a holomorphic function of the parameters.** -/
theorem analyticOnNhd_config
    (hϖ : ∀ p ∈ P, ∀ x ∈ Λ, x ∉ D.hole → D.smooth x ≠ 0 → D.smooth x ≠ 1 →
      ‖((D.withThird (c p) (k p) (w p)).transition x : Mat) - 1‖ < 1)
    {b : Fin 4 × Site S.size} (hb : b ∈ bondsIn Λ) :
    AnalyticOnNhd ℂ (fun p ↦ ((D.withThird (c p) (k p) (w p)).config b.1 b.2 : Mat)) P := by
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  intro p hp
  have e (q) : (D.withThird (c q) (k q) (w q)).config b.1 b.2 =
      (D.withThird (c q) (k q) (w q)).gauge b.2 * c q b.1 b.2 *
        ((D.withThird (c q) (k q) (w q)).gauge (b.2 + unit _ b.1))⁻¹ := rfl
  simp only [e, Units.val_mul]
  exact (((h.analyticOnNhd_gauge h₁ fun p hp ↦ hϖ p hp _ h₁) p hp).fun_mul
    (h.analyticOnNhd_third b hb p hp)).fun_mul
      ((h.analyticOnNhd_gauge h₂ fun p hp ↦ hϖ p hp _ h₂) p hp).val_units_inv

/-- **`t` has its values in `G` at the real points.** -/
theorem gauge_mem_carrier {r : ℝ} (hr : G.IsLogRadius r) (hreal : ∀ x, D.realGauge x ∈ G.carrier)
    (hsurface : ∀ x, D.surfaceGauge x ∈ G.carrier) (hbox : ∀ x, D.boxGauge x ∈ G.carrier) {p : E}
    (hp : p ∈ sℝ)
    (hϖ : x ∉ D.hole → D.smooth x ≠ 0 → D.smooth x ≠ 1 →
      ‖((D.withThird (c p) (k p) (w p)).transition x : Mat) - 1‖ ≤ r) :
    (D.withThird (c p) (k p) (w p)).gauge x ∈ G.carrier :=
  gauge_mem_of_mem_carrier (D := D.withThird (c p) (k p) (w p)) hr
    (h.innerGauge_mem_carrier p hp x) (hreal x) (hsurface x) (hbox x)
    (h.frameGauge_mem_carrier p hp x) hϖ

end IsHolomorphicFamily

end Family

end ThirdPairData

end CoreLean.WilsonLoop

end
