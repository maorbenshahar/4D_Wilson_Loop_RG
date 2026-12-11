import CoreLean.WilsonLoop.Core.MarkedActivity
import CoreLean.WilsonLoop.Core.MeanIntegral

/-!
# The activity of a marked polymer — the forms of `lem:marked-activity`

The Core's `lem:marked-activity` (`Continuum Limit Drafts/BALABAN_CORE.tex`) bounds the activity
`𝖧_{𝔊'}(M)` of a marked polymer `M` of `π_{n+1}`, `𝔊' = 𝔊(M)`, by
`‖𝒳_{𝔊'}‖_sup e^{(L⁴ + 1)#(D')} e^{15κ m_D} e^{-9/10 κ d_{n+1}(M; D')}`
(`eq:marked-activity-bound`, `FluctuationGeometry.markedActivityBound`), at the background
quadruple or at a quadruple of the case (b) for `M`, and in its part "With a mean" for the
activities with a mean, with `e^{((1 + θ)L⁴ + 1)#(D')}`.  The summation is
`IsActivitySetting.norm_activity_pairSum_le_marked` (`Core/MarkedActivity.lean`), for any family
of terms bounded by `e^{θ #(Z₀)}` times the right side of `eq:activity-term-general` and any union
`M` of cubes each component of which meets `D'`.  This file gives the lemma's forms for the terms
of the data.

## Main statements

* `IsActivitySetting.norm_activity_pairSum_restrictTerms_le_marked`: the summation in the case (b).
* `IsActivityTermConstants.norm_activity_paramTermOfFactors_le_marked`,
  `IsActivityTermConstants.norm_activity_paramTerm_le_marked`: **`eq:marked-activity-bound`** at
  the background, for the factors `𝔠_{𝐃,P}` of `lem:activity-term` and for those of the cut-offs,
  for data whose marks are all those of `𝔊'`; `..._activityRestrict_..._le_marked`: in the case (b).
* `IsMeanTermConstants.norm_activity_paramTerm_le_marked`,
  `IsMeanTermConstants.norm_activity_activityRestrict_paramTerm_le_marked`: **"With a mean"**,
  `θ = C_m η_m² M⁴`, at the background and in the case (b), for data whose marks are all those of
  `𝔊'`.

## Implementation notes

* **The data.**  The forms are stated for data whose marks are all those of `𝔊'`: `D = D^#` is
  `K.markedUnion univ` and `X_sup` bounds the product of all the marked factors.
* **The holomorphy** of the activities is that of `lem:activity-sum`, which does not use the
  absence of marked factors: `IsActivityTermConstants.differentiableOn_activity_paramTerm`,
  `differentiableOn_activity_activityRestrict_paramTerm`, and their forms with a mean
  `IsMeanTermConstants.differentiableOn_activity_paramTerm`,
  `differentiableOn_activity_activityRestrict_paramTerm`.
* **The components of `M` meet `D'`.**  The summation asks it of `M`.  It holds for a marked
  polymer `M` every set `D_G` of which with cubes in `M` lies in `M`
  (`FluctuationGeometry.IsProper.inter_activityCentre_nonempty`), as for the members of a family of
  marked polymers, but not for every marked polymer
  (`Cubes.not_forall_isMarkedPolymer_inter_biUnion_marksIn_nonempty`).

## References

* Core, `lem:marked-activity`, `lem:activity-term`, `lem:activity-sum`, `lem:data-mean`,
  `lem:fluctuation-identity` (marked polymers, `𝔊(M)`), `lem:contracted-geometry`(v).
-/

open Finset

noncomputable section

universe u

namespace CoreLean.WilsonLoop

open Cubes

/-! ### The summation in the case (b) -/

namespace IsActivitySetting

variable {T F P ι 𝔊 E' : Type*} {E : 𝔊 → Type*} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [CompleteSpace E'] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup cA CA θ : ℝ} {f : P → Finset ι → Finset T → (G.Idx → ℂ) → E'}
  {K𝔠 : Finset ι → Finset T → ℝ} {Z : Finset G.Idx}
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
include hS

/-- **The summation of `lem:marked-activity` in the case (b)** (Core): for a family of terms of the
case (b) for a union `M` of cubes of `π_{n+1}`, bounded at the pairs of the activity pairs of `M`
by `e^{θ #(Z₀)}` times the right side of `eq:activity-term-general` with numbers
`K_𝔠 ≤ K w^{#P}` there, the activity `H̃(M)` of the terms restricted to `M` satisfies the bound of
`IsActivitySetting.norm_activity_pairSum_le_marked`. -/
theorem norm_activity_pairSum_restrictTerms_le_marked (hA : IsActivitySumSetting g G K κ κ₁)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1)
    (hf : IsBoundedActivityTermFamilyOn g G K κ₁ 𝓛 Z f
      (K.activityTermBound θ κ E₀ εV M Xsup K𝔠 cA))
    {Kc w : ℝ} (hKc : 0 ≤ Kc)
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → IsActivityPair g G Z (K.pairUnion 𝒟 B) →
      K𝔠 𝒟 B ≤ Kc * w ^ #B)
    (hw : 0 ≤ w)
    (hε : 324 * markedActivityConstant θ ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w ≤ 1)
    (hZ : ∀ C ∈ components Z, (C ∩ K.markedCentre g G univ).Nonempty) {l : P} (hl : l ∈ 𝓛) :
    ‖activity g G (K.pairSum (K.restrictTerms g G Z f l)) Z‖ ≤
      K.markedActivityBound g G univ θ κ (Xsup * Kc) Z :=
  hS.norm_activity_pairSum_le_marked hA hθ₀ hθ₁
    (hf.restrictTerms_activityTermBound (hS.Xsup_nonneg hl) hS.cA_pos.le hS.E₀_pos.le
      hS.εV_pos.le (fun _ _ _ ↦ by positivity) hK𝔠)
    hKc (fun _ _ _ ↦ le_rfl) hw hε hZ hl

end IsActivitySetting

/-! ### `eq:marked-activity-bound` for the terms of the data -/

namespace IsActivityTermConstants

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P E' : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  {n : ℕ} [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P} {Z : Finset G.Idx}
  {𝔠 : Finset ι → Finset T → (T → F) → ℂ} {K𝔠 : Finset ι → Finset T → ℝ}
  (hc : IsActivityTermConstants.{u} c γf CB cA CA)
  (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)

section Background

variable (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
include hc hS hO

/-- **`eq:marked-activity-bound` for the factors `𝔠_{𝐃,P}`** (Core, `lem:marked-activity`, at the
background): in the setting of `lem:activity-term`, in that of `lem:marked-activity`
(`IsActivitySumSetting`), with factors `𝔠_{𝐃,P}` as in the last statement of `lem:activity-term`,
not depending on `λ`, with `K_𝔠 ≤ K w^{#P}` for a `w ≥ 0` with `324 ε_M(w) ≤ 1`, the activity
`𝖧_𝔠(M)` satisfies
`‖𝖧_𝔠(M)‖ ≤ X_sup K e^{(L⁴ + 1)#(D')} e^{15κ m_D} e^{-9/10 κ d_{n+1}(M; D')}` for every union `M`
of cubes of `π_{n+1}` each component of which meets `D'`.  `K ≥ 0` follows from `𝔠_{∅,∅}`. -/
theorem norm_activity_paramTermOfFactors_le_marked
    (h𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 →
      K.IsActivityFactor ν 𝒟 (K.pairUnion 𝒟 B) t (cA / M ^ 4) (K𝔠 𝒟 B) (𝔠 𝒟 B))
    (hA : IsActivitySumSetting g G K κ κ₁) {Kc w : ℝ}
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ Kc * w ^ #B) (hw : 0 ≤ w)
    (hε : 324 * markedActivityConstant 0 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w ≤ 1)
    (hZ : ∀ C ∈ components Z, (C ∩ K.markedCentre g G univ).Nonempty) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTermOfFactors K m c O l 0 𝔠) Z‖ ≤
      K.markedActivityBound g G univ 0 κ (Xsup * Kc) Z :=
  hS.norm_activity_pairSum_le_marked hA le_rfl zero_le_one
    ((hc.isBoundedActivityTermFamily_factorParamTerm hS hO h𝔠).mono_bound fun _ _ _ _ ↦
      FluctuationGeometry.activityTermBound_zero.ge)
    (by simpa using (h𝔠 ∅ ∅ (empty_subset _)).nonneg.trans (hK𝔠 ∅ ∅ (empty_subset _)))
    hK𝔠 hw hε hZ hl

/-- **`lem:marked-activity`**, `eq:marked-activity-bound` (Core), at the background: in the setting
of `lem:activity-term`, in that of `lem:marked-activity` (`IsActivitySumSetting`: `L ≥ 49`,
`κ ≥ 10κ₂`, `κ₁ = 4κ`), if `324 ε_M ≤ 1` for `ε_M = ε_M(e^{-½γ₂r²})`, `γ₂ = c_A M⁻⁴`, `r = t/2`,
the activity `𝖧(M)` of the data, whose marks are those of `D = D^#` (`K.markedUnion univ`),
satisfies `‖𝖧(M)‖ ≤ X_sup e^{(L⁴ + 1)#(D')} e^{15κ m_D} e^{-9/10 κ d_{n+1}(M; D')}` for every
union `M` of cubes of `π_{n+1}` each component of which meets `D'`.  It is the case of the factors
of the cut-offs, `K = 1`. -/
theorem norm_activity_paramTerm_le_marked (hA : IsActivitySumSetting g G K κ κ₁)
    (hε : 324 * markedActivityConstant 0 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    (hZ : ∀ C ∈ components Z, (C ∩ K.markedCentre g G univ).Nonempty) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTerm K m c O l 0) Z‖ ≤ K.markedActivityBound g G univ 0 κ Xsup Z := by
  have h := hc.norm_activity_paramTermOfFactors_le_marked hS hO
    (fun 𝒟 B _ ↦ hS.isActivityFactor_cutoffFactor 𝒟 B) hA (Kc := 1) (fun _ _ _ ↦ (one_mul _).ge)
    cutoffWeight_pos.le hε hZ hl
  rwa [mul_one, ← hc.activity_paramTerm_eq hS hO hl] at h

end Background

section CaseB

variable (hO : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γf (cA / M ^ 4) CB)
include hc hS hO

/-- **`eq:marked-activity-bound` for the factors `𝔠_{𝐃,P}` in the case (b)** (Core,
`lem:marked-activity` at a quadruple of the case (b) for `M`): the bound of
`norm_activity_paramTermOfFactors_le_marked` for the activity `𝖧_𝔠(M)` of the case (b), with the
bounds of the walk expansions for the activity pairs of `M` only (`IsActivityOperatorsOn`). -/
theorem norm_activity_activityRestrict_paramTermOfFactors_le_marked
    (h𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 →
      K.IsActivityFactor ν 𝒟 (K.pairUnion 𝒟 B) t (cA / M ^ 4) (K𝔠 𝒟 B) (𝔠 𝒟 B))
    (hA : IsActivitySumSetting g G K κ κ₁) {Kc w : ℝ}
    (hK𝔠 : ∀ 𝒟 B, B ⊆ K.outerBonds 𝒟 → K𝔠 𝒟 B ≤ Kc * w ^ #B) (hw : 0 ≤ w)
    (hε : 324 * markedActivityConstant 0 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA w ≤ 1)
    (hZ : ∀ C ∈ components Z, (C ∩ K.markedCentre g G univ).Nonempty) (hl : l ∈ 𝓛) :
    ‖activity g G (activityRestrict g G Z (D.paramTermOfFactors K m c O l 0 𝔠)) Z‖ ≤
      K.markedActivityBound g G univ 0 κ (Xsup * Kc) Z := by
  rw [FluctuationData.activityRestrict_paramTermOfFactors]
  exact hS.norm_activity_pairSum_restrictTerms_le_marked hA le_rfl zero_le_one
    ((hc.isBoundedActivityTermFamilyOn_factorParamTerm hS hO h𝔠).mono_bound fun _ _ _ _ ↦
      FluctuationGeometry.activityTermBound_zero.ge)
    (by simpa using (h𝔠 ∅ ∅ (empty_subset _)).nonneg.trans (hK𝔠 ∅ ∅ (empty_subset _)))
    (fun 𝒟 B hB _ ↦ hK𝔠 𝒟 B hB) hw hε hZ hl

/-- **`lem:marked-activity` in the case (b)**, `eq:marked-activity-bound` (Core): the bound of
`norm_activity_paramTerm_le_marked` for the activity `𝖧(M)` formed at a quadruple of the case (b)
for `M` (of `f(Z₀; ·)` restricted to `M`). -/
theorem norm_activity_activityRestrict_paramTerm_le_marked (hA : IsActivitySumSetting g G K κ κ₁)
    (hε : 324 * markedActivityConstant 0 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    (hZ : ∀ C ∈ components Z, (C ∩ K.markedCentre g G univ).Nonempty) (hl : l ∈ 𝓛) :
    ‖activity g G (activityRestrict g G Z (D.paramTerm K m c O l 0)) Z‖ ≤
      K.markedActivityBound g G univ 0 κ Xsup Z := by
  have h := hc.norm_activity_activityRestrict_paramTermOfFactors_le_marked hS hO
    (fun 𝒟 B _ ↦ hS.isActivityFactor_cutoffFactor 𝒟 B) hA (Kc := 1) (fun _ _ _ ↦ (one_mul _).ge)
    cutoffWeight_pos.le hε hZ hl
  rwa [mul_one, ← hc.activity_activityRestrict_paramTerm_eq hS hO hl] at h

end CaseB

end IsActivityTermConstants

/-! ### "With a mean" -/

namespace IsMeanTermConstants

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB Cν cA CA Cm : ℝ}
  {T ι 𝔊 P E' : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
  {n : ℕ} [NeZero n] {g G : CubeGrid n} {K : FluctuationGeometry T ι 𝔊 g.Idx}
  {D : FluctuationData T F P ι 𝔊 E} {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t κ₁ δI M Xsup ηm : ℝ} {a : P → (T → F) × (T → F)}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P} {Z : Finset G.Idx}
  (hc : IsMeanTermConstants.{u} c γf CB Cν cA CA Cm)
  (hS : IsMeanActivitySetting K D m c ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA ηm Cν a)
include hc hS

/-- **`lem:marked-activity`, "With a mean"** (Core), at the background, for data whose marks are
all those of `𝔊'`: in the setting of `lem:activity-term` and `lem:data-mean`(iii)
(`IsMeanActivitySetting`, with the constants `(κ, E₀, ε_V)` and the threshold `4/3 t` for the data
shifted by `Re ã`), in that of `lem:marked-activity` (`IsActivitySumSetting`), with
`θ = C_m η_m² M⁴ ≤ 1` and `324 ε^θ_M ≤ 1` for `ε^θ_M = ε^θ_M(e^{-½γ₂r²})`, `r = 2/3 t`, the
activity `𝖧^ã(M)` with the mean satisfies
`‖𝖧^ã(M)‖ ≤ X_sup e^{((1 + θ)L⁴ + 1)#(D')} e^{15κ m_D} e^{-9/10 κ d_{n+1}(M; D')}` for every union
`M` of cubes of `π_{n+1}` each component of which meets `D'`.  The families of the terms with the
mean are bounded (`isBoundedActivityTermFamily_pairParamTerm`), so the summation applies. -/
theorem norm_activity_paramTerm_le_marked
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hA : IsActivitySumSetting g G K κ κ₁) (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 324 * markedActivityConstant (Cm * ηm ^ 2 * M ^ 4) ((G.side / g.side : ℕ) : ℝ) M κ E₀
      εV cA (cutoffWeight cA M (4 / 3 * t)) ≤ 1)
    (hZ : ∀ C ∈ components Z, (C ∩ K.markedCentre g G univ).Nonempty) (hl : l ∈ 𝓛) :
    ‖activity g G (D.paramTerm K m c O l (a l)) Z‖ ≤
      K.markedActivityBound g G univ (Cm * ηm ^ 2 * M ^ 4) κ Xsup Z := by
  have h := (hS.isActivitySetting hl).norm_activity_pairSum_le_marked hA
    (hc.mul_sq_mul_pow_nonneg _ _) hθ (hc.isBoundedActivityTermFamily_pairParamTerm hS hO)
    zero_le_one (fun _ _ _ ↦ (one_mul _).ge) cutoffWeight_pos.le hε hZ hl
  rw [mul_one] at h
  rw [hc.activity_paramTerm_eq hS hO hl]
  exact h

/-- **`lem:marked-activity`, "With a mean", in the case (b)** (Core), for data whose marks are all
those of `𝔊'`: the bound of `norm_activity_paramTerm_le_marked` for the activity with a mean
formed at a quadruple of the case (b) for `M` (`IsActivityOperatorsOn`). -/
theorem norm_activity_activityRestrict_paramTerm_le_marked
    (hO : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hA : IsActivitySumSetting g G K κ κ₁) (hθ : Cm * ηm ^ 2 * M ^ 4 ≤ 1)
    (hε : 324 * markedActivityConstant (Cm * ηm ^ 2 * M ^ 4) ((G.side / g.side : ℕ) : ℝ) M κ E₀
      εV cA (cutoffWeight cA M (4 / 3 * t)) ≤ 1)
    (hZ : ∀ C ∈ components Z, (C ∩ K.markedCentre g G univ).Nonempty) (hl : l ∈ 𝓛) :
    ‖activity g G (activityRestrict g G Z (D.paramTerm K m c O l (a l))) Z‖ ≤
      K.markedActivityBound g G univ (Cm * ηm ^ 2 * M ^ 4) κ Xsup Z := by
  have h := (hS.isActivitySetting hl).norm_activity_pairSum_restrictTerms_le_marked hA
    (hc.mul_sq_mul_pow_nonneg _ _) hθ (hc.isBoundedActivityTermFamilyOn_pairParamTerm hS hO)
    zero_le_one (fun _ _ _ _ ↦ (one_mul _).ge) cutoffWeight_pos.le hε hZ hl
  rw [mul_one] at h
  rw [hc.activity_activityRestrict_paramTerm_eq hS hO hl]
  exact h

end IsMeanTermConstants

end CoreLean.WilsonLoop
