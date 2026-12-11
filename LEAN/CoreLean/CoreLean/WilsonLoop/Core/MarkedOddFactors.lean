import CoreLean.OddFactors
import CoreLean.WilsonLoop.Core.LocalFactor
import CoreLean.WilsonLoop.Core.MarkedActivityCases
import CoreLean.WilsonLoop.Core.SingleMark

/-!
# Odd marked factors — `lem:odd-factors`

The Core's `lem:odd-factors` (`Continuum Limit Drafts/BALABAN_CORE.tex`): in the setting of
`lem:marked-activity`, at the background or in the case (b), let the cut-offs be even, the
potentials `𝐕 = 𝐕^ev + 𝐕^od` with `𝐕^ev` even and `𝐕^od` odd under `A ↦ -A`, and `R' > R ≥ 1`
such that the potentials `𝐕^ev + u𝐕^od` satisfy `eq:data-potential-bounds` with the same
constants for every `|u| < R'`.  Then `eq:marked-activity-bound` holds with
`‖𝒳^ev‖_sup + R⁻¹‖𝒳^od‖_sup` in the place of `‖𝒳_{𝔊'}‖_sup`, for the even and the odd parts
`𝒳^ev`, `𝒳^od` of the product `𝒳_{𝔊'}` of the marked factors.

The proof is the Core's.  The product of the marked factors is a single factor on `D^#`
(`FluctuationData.paramTerm_prodMarks`), and the activity is additive in a single factor
(`IsActivityTermConstants.activity_paramTerm_singleMark_add`), so `𝖧 = 𝖧(𝒳^ev) + 𝖧(𝒳^od)`.
`lem:marked-activity` bounds `𝖧(𝒳^ev)`.  The data with the potentials `𝐕^ev + u𝐕^od` and the
factor `𝒳^od`, in the parameters `(λ, u)`, are in the setting of `lem:activity-term` on
`𝓛 × {|u| < R'}` (`IsActivitySetting.addSmulPotential_singleMark`), so `u ↦ 𝖧(𝒳^od; u)` is
holomorphic and bounded by the right side `B` of `eq:marked-activity-bound`; it is odd by
`lem:activity-parameters`(i) with `ι(λ, u) = (λ, -u)` and the sign `-1`
(`FluctuationData.IsEvenOddSplitting.isParityCompatible_singleMark`), and upstream's
`CoreLean.OddFactors.odd_factors` (the lemma of Schwarz) gives `‖𝖧(𝒳^od; 1)‖ ≤ B/R`.

## Main definitions

* `FluctuationData.IsEvenOddSplitting`: the hypotheses of `lem:odd-factors` on the data, the
  splitting `𝐕 = 𝐕^ev + 𝐕^od` and the bounds of the potentials `𝐕^ev + u𝐕^od`.

## Main statements

* `FluctuationData.IsEvenOddSplitting.of_parts`: the even and the odd parts of `𝐕` are a
  splitting if the potentials `𝐕^ev + u𝐕^od` have the bounds.
* `IsActivitySetting.singleMark`, `IsActivitySetting.addSmulPotential_singleMark`: the settings of
  `lem:activity-term` for a single factor, and for the data of the proof with the parameter `u`.
* `IsActivityTermConstants.activity_paramTerm_singleMark_add`: the activity is additive in a
  single factor (the proof of `lem:odd-factors`: "the construction is linear in the marked
  factor").
* `IsActivityTermConstants.norm_activity_paramTerm_le_marked_odd`: **`lem:odd-factors`** at the
  background, for data whose marks are all those of `𝔊'`.
* `IsActivityTermConstants.norm_activity_restrictParamTerm_le_marked_odd`: **`lem:odd-factors`**
  for the activity `𝖧_{𝔊(M)}(M)` of a marked polymer `M` every set `D_G` of which with cubes in `M`
  lies in `M`; `..._of_isMarkedPolymer`: for every marked polymer, not proved (as
  `norm_activity_restrictParamTerm_le_marked_of_isMarkedPolymer`).
* `IsActivityTermConstants.norm_activity_activityRestrict_paramTerm_le_marked_odd`:
  **`lem:odd-factors` in the case (b)**, not proved here, and its forms
  `norm_activity_activityRestrict_restrictParamTerm_le_marked_odd` (proved from it) and
  `..._of_isMarkedPolymer` (not proved) for the activity `𝖧_{𝔊(M)}(M)`.

## Implementation notes

* **The even and the odd parts** of the potentials are given, as in the Core, with
  `𝐕 = 𝐕^ev + 𝐕^od` (`FluctuationData.IsEvenOddSplitting`), at every field: the Core defines them
  where `ν(A(b)) < t` only, a region symmetric under `A ↦ -A`, and the parts of `𝐕` always extend
  them (`FluctuationData.IsEvenOddSplitting.of_parts`).  They are then the parts of `𝐕`
  (`evenPart_add_of_even_of_odd`), which carries the conditions of `def:fluctuation-data`(ii) on
  `𝐕` to them.  The bounds `‖𝒳^ev‖_sup`,
  `‖𝒳^od‖_sup` are any numbers which bound the parts of `𝒳_{𝔊'}` where `ν(A(b)) < t` on the bonds
  of `S` in `D`, the support of the single factor.
* **The values of the product** lie in a space of finite dimension, as the Core's tensor products of
  spaces of finite dimension: the single factor is a marked factor of `def:fluctuation-data`(iii).

## References

* Core, `lem:odd-factors` and its proof, `lem:marked-activity`, `lem:activity-parameters`(i),
  `def:fluctuation-data`, `def:fluctuation-activities`.
-/

open Finset Metric

noncomputable section

universe u

namespace CoreLean.WilsonLoop

open Cubes FluctuationData

namespace FluctuationGeometry

variable {T ι 𝔊 : Type*} {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx}

/-- `D'` of the product of the marked factors as a single factor on `D^#` is that of the marks. -/
theorem markedCentre_univ_prodMarks [Fintype 𝔊] :
    K.prodMarks.markedCentre g G univ = K.markedCentre g G univ := by
  rw [markedCentre, markedCentre, markedUnion_univ_singleMark]

/-- The bound of `eq:marked-activity-bound` for the product of the marked factors as a single
factor on `D^#` is that of the marks. -/
theorem markedActivityBound_univ_prodMarks [Fintype 𝔊] (θ κ X : ℝ) (Z : Finset G.Idx) :
    K.prodMarks.markedActivityBound g G univ θ κ X Z =
      K.markedActivityBound g G univ θ κ X Z := by
  rw [markedActivityBound, markedActivityBound, markedCentre_univ_prodMarks,
    markedUnion_univ_singleMark]

/-- The bound of `eq:marked-activity-bound` is linear in the prefactor. -/
theorem markedActivityBound_eq_mul (s : Finset 𝔊) (θ κ X : ℝ) (Z : Finset G.Idx) :
    K.markedActivityBound g G s θ κ X Z = X * K.markedActivityBound g G s θ κ 1 Z := by
  simp only [markedActivityBound, one_mul, mul_assoc]

end FluctuationGeometry

/-! ### The splitting of the potentials and the data of the proof -/

namespace FluctuationData

section Splitting

variable {T F P ι 𝔊 : Type*} {E : 𝔊 → Type*} [AddCommGroup F] [Module ℝ F]

/-- **The hypotheses of `lem:odd-factors` on the data** (Core): the cut-offs are even, the
potentials are `𝐕 = 𝐕^ev + 𝐕^od` with `𝐕^ev` even and `𝐕^od` odd under `A ↦ -A`, and the
potentials `𝐕^ev + u𝐕^od` satisfy `eq:data-potential-bounds` with the constants `κ, E₀, ε_V` for
every `|u| < R'`.

The Core defines `𝐕^ev`, `𝐕^od` where `ν(A(b)) < t`; here they are any functions with the
parities and the sum, for instance the even and the odd parts of `𝐕` (`of_parts`), which are the
Core's below the threshold, a region symmetric under `A ↦ -A` and the only one the bounds read. -/
structure IsEvenOddSplitting (D : FluctuationData T F P ι 𝔊 E) (Y : DomainGeometry T ι)
    (ν : Seminorm ℝ F) (𝓛 : Set P) (κ E₀ εV t : ℝ) (Vev Vod : ι → P → (T → F) → ℂ) (R' : ℝ) :
    Prop where
  /-- The cut-offs are even. -/
  isEvenCutoffs : D.IsEvenCutoffs
  /-- `𝐕 = 𝐕^ev + 𝐕^od`. -/
  potential_eq : D.potential = Vev + Vod
  /-- `𝐕^ev` is even. -/
  even : ∀ y l, (Vev y l).Even
  /-- `𝐕^od` is odd. -/
  odd : ∀ y l, (Vod y l).Odd
  /-- The potentials `𝐕^ev + u𝐕^od`, `|u| < R'`, satisfy `eq:data-potential-bounds`. -/
  hasPotentialBounds : ∀ u ∈ ball (0 : ℂ) R', Y.HasPotentialBounds ν 𝓛 κ E₀ εV t (Vev + u • Vod)

/-- **The splitting of the potentials into their even and their odd parts**: for even cut-offs,
if the potentials `𝐕^ev + u𝐕^od` of the even and the odd parts of `𝐕` satisfy
`eq:data-potential-bounds` for every `|u| < R'`, these parts are a splitting of
`lem:odd-factors`. -/
theorem IsEvenOddSplitting.of_parts {D : FluctuationData T F P ι 𝔊 E} {Y : DomainGeometry T ι}
    {ν : Seminorm ℝ F} {𝓛 : Set P} {κ E₀ εV t R' : ℝ} (hχ : D.IsEvenCutoffs)
    (hb : ∀ u ∈ ball (0 : ℂ) R', Y.HasPotentialBounds ν 𝓛 κ E₀ εV t
      ((fun y l ↦ evenPart (D.potential y l)) + u • fun y l ↦ oddPart (D.potential y l))) :
    D.IsEvenOddSplitting Y ν 𝓛 κ E₀ εV t (fun y l ↦ evenPart (D.potential y l))
      (fun y l ↦ oddPart (D.potential y l)) R' where
  isEvenCutoffs := hχ
  potential_eq := funext fun y ↦ funext fun l ↦ (evenPart_add_oddPart (D.potential y l)).symm
  even _ _ := evenPart_even _
  odd _ _ := oddPart_odd _
  hasPotentialBounds := hb

variable {D : FluctuationData T F P ι 𝔊 E} {Y : DomainGeometry T ι} {ν : Seminorm ℝ F}
  {𝓛 : Set P} {κ E₀ εV t R' : ℝ} {Vev Vod : ι → P → (T → F) → ℂ}

/-- A splitting of `lem:odd-factors` does not read the marked factors. -/
theorem IsEvenOddSplitting.withMarks (hV : D.IsEvenOddSplitting Y ν 𝓛 κ E₀ εV t Vev Vod R')
    {𝔊' : Type*} {E' : 𝔊' → Type*} (S : 𝔊' → Finset T) (X : (G' : 𝔊') → P → (T → F) → E' G') :
    (D.withMarks S X).IsEvenOddSplitting Y ν 𝓛 κ E₀ εV t Vev Vod R' :=
  ⟨hV.isEvenCutoffs, hV.potential_eq, hV.even, hV.odd, hV.hasPotentialBounds⟩

/-- A splitting of `lem:odd-factors` holds for the data with the marks `f G'`. -/
theorem IsEvenOddSplitting.comapMarks (hV : D.IsEvenOddSplitting Y ν 𝓛 κ E₀ εV t Vev Vod R')
    {𝔊' : Type*} (f : 𝔊' → 𝔊) :
    (D.comapMarks f).IsEvenOddSplitting Y ν 𝓛 κ E₀ εV t Vev Vod R' :=
  ⟨hV.isEvenCutoffs, hV.potential_eq, hV.even, hV.odd, hV.hasPotentialBounds⟩

end Splitting

variable {T F P ι 𝔊 E'' : Type*} {E : 𝔊 → Type*} [NormedAddCommGroup E''] [NormedSpace ℂ E'']
  {D : FluctuationData T F P ι 𝔊 E} {Vev Vod : ι → P → (T → F) → ℂ} {S : Finset T}
  {X : P → (T → F) → E''}

/-- The data with the potentials `V'` of the data with the potentials `V` are the data with the
potentials `V'`. -/
@[simp]
theorem withPotential_withPotential (V V' : ι → P → (T → F) → ℂ) :
    (D.withPotential V).withPotential V' = D.withPotential V' :=
  rfl

/-- **The data of the proof of `lem:odd-factors` satisfy the hypotheses of
`lem:activity-parameters`(i)** at `(λ, u)` and `(λ, -u)`, with the sign `-1` of the factor: for a
splitting `𝐕 = 𝐕^ev + 𝐕^od` of `lem:odd-factors` and an odd factor `𝒳`, the data with the
potentials `𝐕^ev + u𝐕^od` and the single factor `𝒳` (Core: "`𝐕^ev(Y; -A) - u𝐕^od(Y; -A) =
𝐕^ev(Y; A) + u𝐕^od(Y; A)`"). -/
theorem IsEvenOddSplitting.isParityCompatible_singleMark [AddCommGroup F] [Module ℝ F]
    {Y : DomainGeometry T ι} {ν : Seminorm ℝ F} {𝓛 : Set P} {κ E₀ εV t R' : ℝ}
    (hV : D.IsEvenOddSplitting Y ν 𝓛 κ E₀ εV t Vev Vod R') (hX : ∀ l, (X l).Odd) (l : P)
    (u : ℂ) :
    (((D.withPotential Vev).addSmulPotential Vod).singleMark S fun p ↦ X p.1).IsParityCompatible
      (l, u) (l, -u) fun _ ↦ -1 where
  isEvenCutoffs := hV.isEvenCutoffs
  potential_neg y A := by
    change Vev y l (-A) + -u * Vod y l (-A) = Vev y l A + u * Vod y l A
    rw [hV.even y l A, hV.odd y l A]
    ring
  marked_neg _ A := by
    change X l (-A) = (-1 : ℂ) • X l A
    rw [hX l A, neg_one_smul]

/-- **At `u = 1` the data of the proof of `lem:odd-factors` are the data with the factor `𝒳`**,
the potentials being `𝐕 = 𝐕^ev + 𝐕^od`. -/
theorem paramTerm_addSmulPotential_singleMark_one {Q Q' W : Type*} [Fintype T] [DecidableEq T]
    [Fintype ι] [DecidableEq Q] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W]
    [NormedSpace ℂ W] (hV : D.potential = Vev + Vod) (K₁ : FluctuationGeometry T ι PUnit Q)
    (c : FibrePairing F W) (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W) (l : P)
    (a : (T → F) × (T → F)) :
    (((D.withPotential Vev).addSmulPotential Vod).singleMark S fun p ↦ X p.1).paramTerm K₁
        (singleProd E'') c (fun p ↦ O p.1) (l, 1) a =
      (D.singleMark S X).paramTerm K₁ (singleProd E'') c O l a := by
  have h1 : ((D.withPotential Vev).addSmulPotential Vod).comapParam (fun l ↦ (l, (1 : ℂ))) =
      D := by
    rw [comapParam_addSmulPotential, addPotential_eq_withPotential, withPotential_withPotential]
    exact withPotential_eq_self _ (by rw [one_smul, hV]; rfl)
  exact congrArg (fun D' ↦ (D'.singleMark S X).paramTerm K₁ (singleProd E'') c O l a) h1

end FluctuationData

/-! ### The settings of the single factors -/

namespace IsActivitySetting

variable {T F P ι 𝔊 E' E'' Q : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊]
  [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] [NormedAddCommGroup E''] [NormedSpace ℂ E''] [MeasurableSpace E'']
  {K : FluctuationGeometry T ι 𝔊 Q} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup cA CA : ℝ} {X : P → (T → F) → E''} {C : ℝ}
  (h : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
include h

/-- **The setting of `lem:activity-term` for a single factor** `𝒳` on a set `X₀` of cubes (Core,
the proof of `lem:odd-factors`), a local factor on the bonds of `S` in `X₀` with the bound `C`. -/
theorem singleMark (X₀ : Finset Q) (hX : IsLocalFactor ν 𝓛 t (K.bondsIn X₀) X C) :
    IsActivitySetting (K.singleMark X₀) (D.singleMark (K.bondsIn X₀) X) (singleProd E'') ν 𝓛 κ E₀
      εV t κ₁ δI M C cA CA :=
  h.of_isData _ (h.isData.withMarks fun _ ↦ hX) (fun _ ↦ rfl) h.isOpen
    fun l hl A hA ↦ hX.norm_le l hl A (hA PUnit.unit)

/-- **The setting of `lem:activity-term` for the data of the proof of `lem:odd-factors`** (Core:
"the potentials `𝐕^ev + u𝐕^od`, `|u| < R'`, with the factor `𝒳^od`, are data with the parameter
`u`, the potentials being affine in `u`"): for a splitting `𝐕 = 𝐕^ev + 𝐕^od` of
`lem:odd-factors` and a single factor `𝒳` on a set `X₀`, the data with the potentials
`𝐕^ev + u𝐕^od` and the factor `𝒳`, in the parameters `(λ, u)`, are in the setting on
`𝓛 × {|u| < R'}`. -/
theorem addSmulPotential_singleMark [MeasurableNeg F] (X₀ : Finset Q)
    {Vev Vod : ι → P → (T → F) → ℂ} {R' : ℝ}
    (hV : D.IsEvenOddSplitting K.toDomainGeometry ν 𝓛 κ E₀ εV t Vev Vod R') (hR' : 0 < R')
    (hX : IsLocalFactor ν 𝓛 t (K.bondsIn X₀) X C) :
    IsActivitySetting (K.singleMark X₀)
      (((D.withPotential Vev).addSmulPotential Vod).singleMark (K.bondsIn X₀) fun p ↦ X p.1)
      (singleProd E'') ν (𝓛 ×ˢ ball (0 : ℂ) R') κ E₀ εV t κ₁ δI M C cA CA := by
  have hVe (y : ι) : IsLocalFunction ν 𝓛 t (K.toDomainGeometry.bonds y) (Vev y) := by
    simpa only [hV.potential_eq, Pi.add_apply,
      evenPart_add_of_even_of_odd (hV.even y _) (hV.odd y _)] using
      (h.isData.isLocalFunction_potential y).evenPart
  have hVo (y : ι) : IsLocalFunction ν 𝓛 t (K.toDomainGeometry.bonds y) (Vod y) := by
    simpa only [hV.potential_eq, Pi.add_apply,
      oddPart_add_of_even_of_odd (hV.even y _) (hV.odd y _)] using
      (h.isData.isLocalFunction_potential y).oddPart
  have hmaps : Set.MapsTo Prod.fst (𝓛 ×ˢ ball (0 : ℂ) R') 𝓛 := fun _ hp ↦ hp.1
  refine h.of_isData _ ?_ (fun _ ↦ rfl) (h.isOpen.prod isOpen_ball)
    fun p hp A hA ↦ hX.norm_le p.1 hp.1 A (hA PUnit.unit)
  refine IsData.withMarks ?_ fun _ ↦ hX.comp differentiableOn_fst hmaps
  exact (h.isData.withPotential hVe
    (by simpa using hV.hasPotentialBounds 0 (mem_ball_self hR'))).addSmulPotential hVo
    hV.hasPotentialBounds

end IsActivitySetting

/-! ### The activity is additive in a single factor -/

/-- **The activity is additive** in families `f(Z₀; ·)` analytic near the unit boxes of the pairs
`(Z, Z₀)` (at the parameters `0` on the centres) where `f = f₁ + f₂` on these boxes. -/
theorem activity_add_of_eqOn {n : ℕ} [NeZero n] {g G : CubeGrid n} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [CompleteSpace E']
    {f f₁ f₂ : Finset g.Idx → (G.Idx → ℂ) → E'} {Z : Finset G.Idx}
    (hf : ∀ Z₀, IsActivityPair g G Z Z₀ →
      AnalyticOnNhd ℂ (f Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0))
    (hf₁ : ∀ Z₀, IsActivityPair g G Z Z₀ →
      AnalyticOnNhd ℂ (f₁ Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0))
    (hf₂ : ∀ Z₀, IsActivityPair g G Z Z₀ →
      AnalyticOnNhd ℂ (f₂ Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0))
    (h : ∀ Z₀, IsActivityPair g G Z Z₀ →
      Set.EqOn (f Z₀) (f₁ Z₀ + f₂ Z₀) (ParamExp.unitBox (Z \ CubeGrid.activityCentre g G Z₀) 0)) :
    activity g G f Z = activity g G f₁ Z + activity g G f₂ Z := by
  rw [← activity_add hf₁ hf₂]
  refine activity_congr fun Z₀ hZ₀ ↦ ?_
  rw [activityTerm_def, activityTerm_def]
  exact ParamExp.coeff_congr_of_eqOn (hf Z₀ hZ₀) ((hf₁ Z₀ hZ₀).add (hf₂ Z₀ hZ₀)) (h Z₀ hZ₀)

namespace IsActivityTermConstants

open FluctuationData FluctuationGeometry

variable {F W : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W] [NormedSpace ℂ W]
  {c : FibrePairing F W} {γf CB cA CA : ℝ}
  {T ι 𝔊 P E' : Type u} {E : 𝔊 → Type u} [Fintype T] [DecidableEq T] [Fintype ι]
  [Fintype 𝔊] [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)]
  [∀ G, BorelSpace (E G)] [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E']
  [MeasurableSpace E'] [BorelSpace E'] {n : ℕ} [NeZero n] {g G : CubeGrid n}
  {K : FluctuationGeometry T ι 𝔊 g.Idx} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup : ℝ}
  {O : P → Finset g.Idx → (G.Idx → ℂ) → ConditioningOperators T W} {l : P} {Z : Finset G.Idx}
  (hc : IsActivityTermConstants.{u} c γf CB cA CA)
include hc

omit [Fintype 𝔊] [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  [∀ G, FiniteDimensional ℂ (E G)] [∀ G, MeasurableSpace (E G)] [∀ G, BorelSpace (E G)] in
/-- **The activity is additive in a single factor** (Core, the proof of `lem:odd-factors`: "the
construction of `def:fluctuation-activities` is linear in the marked factor"), at the background:
for single factors `𝒳`, `𝒳'` on the bonds `S` such that the data with `𝒳`, `𝒳'` and `𝒳 + 𝒳'`
are in the setting of `lem:activity-term`, `𝖧(Z; 𝒳 + 𝒳') = 𝖧(Z; 𝒳) + 𝖧(Z; 𝒳')`. -/
theorem activity_paramTerm_singleMark_add {K₁ : FluctuationGeometry T ι PUnit.{u + 1} g.Idx}
    {S : Finset T} {X X' : P → (T → F) → E'} {C C' C'' : ℝ}
    (hS : IsActivitySetting K₁ (D.singleMark S X) (singleProd E') ν 𝓛 κ E₀ εV t κ₁ δI M C cA CA)
    (hS' : IsActivitySetting K₁ (D.singleMark S X') (singleProd E') ν 𝓛 κ E₀ εV t κ₁ δI M C'
      cA CA)
    (hS'' : IsActivitySetting K₁ (D.singleMark S (X + X')) (singleProd E') ν 𝓛 κ E₀ εV t κ₁ δI M
      C'' cA CA)
    (hO : IsBackgroundActivityOperators c K₁ O κ₁ 𝓛 γf (cA / M ^ 4) CB) (hl : l ∈ 𝓛)
    (Z : Finset G.Idx) :
    activity g G ((D.singleMark S (X + X')).paramTerm K₁ (singleProd E') c O l 0) Z =
      activity g G ((D.singleMark S X).paramTerm K₁ (singleProd E') c O l 0) Z +
        activity g G ((D.singleMark S X').paramTerm K₁ (singleProd E') c O l 0) Z := by
  refine activity_add_of_eqOn
    (fun Z₀ h ↦ hc.analyticOnNhd_paramTerm hS'' h.nonempty (hO _ h.nonempty) hl _)
    (fun Z₀ h ↦ hc.analyticOnNhd_paramTerm hS h.nonempty (hO _ h.nonempty) hl _)
    (fun Z₀ h ↦ hc.analyticOnNhd_paramTerm hS' h.nonempty (hO _ h.nonempty) hl _)
    fun Z₀ h s hs ↦ ?_
  have hp : (s, l) ∈ CubeGrid.activityDomain g G Z₀ (CubeGrid.activityCentre g G Z₀)ᶜ κ₁ 𝓛 :=
    ⟨hS.unitBox_subset_activityPolydisc_compl Z₀ _ hs, hl⟩
  exact paramTerm_singleMark_add K₁ S X X' c O
    (hc.isCondIntegrable_resummedTerm hS h.nonempty disjoint_compl_left (hO _ h.nonempty) hp)
    (hc.isCondIntegrable_resummedTerm hS' h.nonempty disjoint_compl_left (hO _ h.nonempty) hp)

/-- **`lem:odd-factors`** (Core), at the background, for data whose marks are all those of `𝔊'`:
in the setting of `lem:marked-activity` (that of `norm_activity_paramTerm_le_marked`), let the
cut-offs be even, the potentials `𝐕 = 𝐕^ev + 𝐕^od` with `𝐕^ev` even and `𝐕^od` odd under
`A ↦ -A`, and `R' > R ≥ 1` such that the potentials `𝐕^ev + u𝐕^od` satisfy
`eq:data-potential-bounds` with the constants of the setting for every `|u| < R'`.  If `X^ev`,
`X^od` bound the even and the odd parts `𝒳^ev`, `𝒳^od` of the product `𝒳 = m(𝒳_G)_G` of the
marked factors where `ν(A(b)) < t` on the bonds of `S` in `D = D^#`, then
`‖𝖧(M)‖ ≤ (X^ev + R⁻¹X^od) e^{(L⁴ + 1)#(D')} e^{15κ m_D} e^{-9/10 κ d_{n+1}(M; D')}` for every union
`M` of cubes of `π_{n+1}` each component of which meets `D'`. -/
theorem norm_activity_paramTerm_le_marked_odd
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hA : IsActivitySumSetting g G K κ κ₁)
    (hε : 324 * markedActivityConstant 0 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    (hZ : ∀ C ∈ components Z, (C ∩ K.markedCentre g G univ).Nonempty) (hl : l ∈ 𝓛)
    {Vev Vod : ι → P → (T → F) → ℂ} {R R' : ℝ}
    (hV : D.IsEvenOddSplitting K.toDomainGeometry ν 𝓛 κ E₀ εV t Vev Vod R') (hR : 1 ≤ R)
    (hRR' : R < R')
    {Xev Xod : ℝ}
    (hXev : ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ K.bondsIn (K.markedUnion univ), ν (A b) < t) →
      ‖evenPart (fun A ↦ m fun G ↦ D.marked G l A) A‖ ≤ Xev)
    (hXod : ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ K.bondsIn (K.markedUnion univ), ν (A b) < t) →
      ‖oddPart (fun A ↦ m fun G ↦ D.marked G l A) A‖ ≤ Xod) :
    ‖activity g G (D.paramTerm K m c O l 0) Z‖ ≤
      K.markedActivityBound g G univ 0 κ (Xev + R⁻¹ * Xod) Z := by
  set S := K.bondsIn (K.markedUnion univ)
  set 𝒳 : P → (T → F) → E' := fun l A ↦ m fun G ↦ D.marked G l A
  set b := K.markedActivityBound g G univ 0 κ 1 Z
  have hXe : IsLocalFactor ν 𝓛 t S (fun l ↦ evenPart (𝒳 l)) Xev :=
    hS.isLocalFactor_prod.evenPart.of_norm_le hXev
  have hXo : IsLocalFactor ν 𝓛 t S (fun l ↦ oddPart (𝒳 l)) Xod :=
    hS.isLocalFactor_prod.oddPart.of_norm_le hXod
  -- The settings of the single factors on `D^#`.
  have hsingle {X : P → (T → F) → E'} {C : ℝ} (hX : IsLocalFactor ν 𝓛 t S X C) :=
    hS.singleMark (K.markedUnion univ) hX
  have hO₁ := hO.withMarks fun _ : PUnit.{u + 1} ↦ K.markedUnion univ
  have hA₁ := hA.withMarks fun _ : PUnit.{u + 1} ↦ K.markedUnion univ
  have hZ₁ : ∀ C ∈ components Z, (C ∩ K.prodMarks.markedCentre g G univ).Nonempty := by
    rwa [markedCentre_univ_prodMarks]
  -- `𝖧 = 𝖧(𝒳^ev) + 𝖧(𝒳^od)`.
  have hsplit : activity g G (D.paramTerm K m c O l 0) Z =
      activity g G ((D.singleMark S fun l ↦ evenPart (𝒳 l)).paramTerm K.prodMarks
        (singleProd E') c O l 0) Z +
      activity g G ((D.singleMark S fun l ↦ oddPart (𝒳 l)).paramTerm K.prodMarks
        (singleProd E') c O l 0) Z := by
    have h𝒳 : D.prodMarks K m =
        D.singleMark S ((fun l ↦ evenPart (𝒳 l)) + fun l ↦ oddPart (𝒳 l)) := by
      rw [show ((fun l ↦ evenPart (𝒳 l)) + fun l ↦ oddPart (𝒳 l)) = 𝒳 from
        funext fun l ↦ evenPart_add_oddPart (𝒳 l)]
    rw [← D.paramTerm_prodMarks K m c O l 0, h𝒳]
    exact hc.activity_paramTerm_singleMark_add (hsingle hXe) (hsingle hXo)
      (hsingle (hXe.add hXo)) hO₁ hl Z
  -- `lem:marked-activity` for `𝒳^ev`.
  have hHev := hc.norm_activity_paramTerm_le_marked (hsingle hXe) hO₁ hA₁ hε hZ₁ hl
  rw [markedActivityBound_univ_prodMarks, markedActivityBound_eq_mul] at hHev
  -- The data with the potentials `𝐕^ev + u𝐕^od` and the factor `𝒳^od`, with the parameter `u`.
  set 𝒰 := ((D.withPotential Vev).addSmulPotential Vod).singleMark S fun p ↦ oddPart (𝒳 p.1)
  have hS𝒰 :=
    hS.addSmulPotential_singleMark (K.markedUnion univ) hV (by linarith) hXo
  have hmaps : Set.MapsTo Prod.fst (𝓛 ×ˢ ball (0 : ℂ) R') 𝓛 := fun _ hp ↦ hp.1
  have hO𝒰 := (hO.comp differentiableOn_fst hmaps).withMarks
    fun _ : PUnit.{u + 1} ↦ K.markedUnion univ
  set H : ℂ → E' := fun u ↦ activity g G
    (𝒰.paramTerm K.prodMarks (singleProd E') c (fun p ↦ O p.1) (l, u) 0) Z
  -- `𝖧(𝒳^od; u)` is holomorphic, bounded by `X^od b`, and odd.
  have hd : DifferentiableOn ℂ H (ball 0 R') :=
    (hc.differentiableOn_activity_paramTerm hS𝒰 hO𝒰 Z).comp
      ((differentiable_const l).prodMk differentiable_id).differentiableOn fun _ hu ↦ ⟨hl, hu⟩
  have hb (u : ℂ) (hu : u ∈ ball (0 : ℂ) R') : ‖H u‖ ≤ Xod * b := by
    have := hc.norm_activity_paramTerm_le_marked hS𝒰 hO𝒰 hA₁ hε hZ₁ (l := (l, u)) ⟨hl, hu⟩
    rwa [markedActivityBound_univ_prodMarks, markedActivityBound_eq_mul] at this
  have hodd (u : ℂ) : H (-u) = -H u := by
    simpa using (hV.isParityCompatible_singleMark (S := S) (fun l ↦ oddPart_odd (𝒳 l)) l
      u).activity_paramTerm_eq_smul K.prodMarks c (singleProd E') (O := fun p ↦ O p.1) rfl 0 Z
  -- At `u = 1` the data are those of `𝒳^od`.
  have h1 : H 1 = activity g G ((D.singleMark S fun l ↦ oddPart (𝒳 l)).paramTerm K.prodMarks
      (singleProd E') c O l 0) Z := by
    exact congrArg (activity g G · Z) (paramTerm_addSmulPotential_singleMark_one hV.potential_eq
      (X := fun l ↦ oddPart (𝒳 l)) K.prodMarks c O l 0)
  rw [hsplit, ← h1, markedActivityBound_eq_mul]
  exact OddFactors.odd_factors hR hRR' hHev hd hb hodd

section MarkedPolymer

variable {E'' : Type u} [NormedAddCommGroup E''] [NormedSpace ℂ E''] [FiniteDimensional ℂ E'']
  [MeasurableSpace E''] [BorelSpace E'']
  {m' : ContinuousMultilinearMap ℂ (fun x : (marksIn (K.markedCover g G) Z : Set 𝔊) ↦ E x) E''}

omit [FiniteDimensional ℂ E'] [MeasurableSpace E'] [BorelSpace E'] in
/-- **`lem:odd-factors`** (Core), at the background, for the activity `𝖧_{𝔊'}(M)` of the data
with the marks `𝔊' = 𝔊(M)` of a marked polymer `M` every set `D_G` of which with cubes in `M` lies
in `M`: in the setting of `lem:activity-term` for the data, in that of `lem:marked-activity`, for
a proper geometry, with even cut-offs and the potentials `𝐕 = 𝐕^ev + 𝐕^od` of
`norm_activity_paramTerm_le_marked_odd`, if `X^ev`, `X^od` bound the even and the odd parts of a
product `𝒳_{𝔊'} = m'(𝒳_G)_{G ∈ 𝔊'}` where `ν(A(b)) < t` on the bonds of `S` in `D = D^#(𝔊')`, then
`‖𝖧_{𝔊'}(M)‖ ≤ (X^ev + R⁻¹X^od) e^{(L⁴ + 1)#(D')} e^{15κ m_D} e^{-9/10 κ d_{n+1}(M; D')}`.  For a
bare marked polymer see `norm_activity_restrictParamTerm_le_marked_odd_of_isMarkedPolymer`. -/
theorem norm_activity_restrictParamTerm_le_marked_odd
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB) (hK : K.IsProper)
    (hA : IsActivitySumSetting g G K κ κ₁) (hM : IsMarkedPolymer (K.markedCover g G) Z)
    (hD : ∀ x, (K.markedCover g G x ∩ Z).Nonempty → K.markedCover g G x ⊆ Z)
    (hε : 324 * markedActivityConstant 0 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    (hl : l ∈ 𝓛) {Vev Vod : ι → P → (T → F) → ℂ} {R R' : ℝ}
    (hV : D.IsEvenOddSplitting K.toDomainGeometry ν 𝓛 κ E₀ εV t Vev Vod R') (hR : 1 ≤ R)
    (hRR' : R < R')
    {Xev Xod : ℝ}
    (hXev : ∀ l ∈ 𝓛, ∀ A : T → F,
      (∀ b ∈ K.bondsIn (K.markedUnion (marksIn (K.markedCover g G) Z)), ν (A b) < t) →
        ‖evenPart (fun A ↦ m' fun x ↦ D.marked x l A) A‖ ≤ Xev)
    (hXod : ∀ l ∈ 𝓛, ∀ A : T → F,
      (∀ b ∈ K.bondsIn (K.markedUnion (marksIn (K.markedCover g G) Z)), ν (A b) < t) →
        ‖oddPart (fun A ↦ m' fun x ↦ D.marked x l A) A‖ ≤ Xod) :
    ‖activity g G (D.restrictParamTerm K (marksIn (K.markedCover g G) Z) m' c O l 0) Z‖ ≤
      K.markedActivityBound g G (marksIn (K.markedCover g G) Z) 0 κ (Xev + R⁻¹ * Xod) Z := by
  obtain ⟨_, hS'⟩ := hS.exists_comapMarks Subtype.val m'
  have hU := FluctuationGeometry.markedUnion_univ_restrictMarks (K := K)
    (marksIn (K.markedCover g G) Z)
  have h := hc.norm_activity_paramTerm_le_marked_odd hS' (hO.comapMarks Subtype.val)
    (hA.comapMarks Subtype.val) hε (hK.inter_markedCentre_restrictMarks_nonempty hM hD) hl
    (hV.comapMarks _) hR hRR' (fun l hl A hA ↦ hXev l hl A (hU ▸ hA))
    (fun l hl A hA ↦ hXod l hl A (hU ▸ hA))
  rwa [FluctuationGeometry.markedActivityBound_univ_restrictMarks] at h

omit [FiniteDimensional ℂ E'] [MeasurableSpace E'] [BorelSpace E'] in
/-- **`lem:odd-factors`** (Core), at the background, for the activity `𝖧_{𝔊(M)}(M)` of a **marked
polymer** `M`: the bound of `norm_activity_restrictParamTerm_le_marked_odd` without asking that
every set `D_G` with cubes in `M` lie in `M`.

Not proved, for the reason given at
`IsActivityTermConstants.norm_activity_restrictParamTerm_le_marked_of_isMarkedPolymer`: the
Core's proof of `lem:marked-activity` bounds each component of `M` through the cubes of `D'` it
contains, which some marked polymers lack (suspected gap in the Core's proof, tentative); the
Core's proof of `lem:odd-factors` uses `lem:marked-activity` for the single factors on `D`. -/
theorem norm_activity_restrictParamTerm_le_marked_odd_of_isMarkedPolymer
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hO : IsBackgroundActivityOperators c K O κ₁ 𝓛 γf (cA / M ^ 4) CB) (hK : K.IsProper)
    (hA : IsActivitySumSetting g G K κ κ₁) (hM : IsMarkedPolymer (K.markedCover g G) Z)
    (hε : 324 * markedActivityConstant 0 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    (hl : l ∈ 𝓛) {Vev Vod : ι → P → (T → F) → ℂ} {R R' : ℝ}
    (hV : D.IsEvenOddSplitting K.toDomainGeometry ν 𝓛 κ E₀ εV t Vev Vod R') (hR : 1 ≤ R)
    (hRR' : R < R')
    {Xev Xod : ℝ}
    (hXev : ∀ l ∈ 𝓛, ∀ A : T → F,
      (∀ b ∈ K.bondsIn (K.markedUnion (marksIn (K.markedCover g G) Z)), ν (A b) < t) →
        ‖evenPart (fun A ↦ m' fun x ↦ D.marked x l A) A‖ ≤ Xev)
    (hXod : ∀ l ∈ 𝓛, ∀ A : T → F,
      (∀ b ∈ K.bondsIn (K.markedUnion (marksIn (K.markedCover g G) Z)), ν (A b) < t) →
        ‖oddPart (fun A ↦ m' fun x ↦ D.marked x l A) A‖ ≤ Xod) :
    ‖activity g G (D.restrictParamTerm K (marksIn (K.markedCover g G) Z) m' c O l 0) Z‖ ≤
      K.markedActivityBound g G (marksIn (K.markedCover g G) Z) 0 κ (Xev + R⁻¹ * Xod) Z := by
  sorry

end MarkedPolymer

/-! ### The case (b) -/

section CaseB

/-- **`lem:odd-factors` in the case (b)** (Core), for data whose marks are all those of `𝔊'`: the
bound of `norm_activity_paramTerm_le_marked_odd` for the activity `𝖧(M)` formed at a quadruple of
the case (b) for `M` whose operators do not depend on the parameter `u` (`IsActivityOperatorsOn`,
the operators of the data with the parameter `u` being `O(λ)` at `(λ, u)`).

Not proved here.  The proof is that of `norm_activity_paramTerm_le_marked_odd`, with
`norm_activity_activityRestrict_paramTerm_le_marked`,
`differentiableOn_activity_activityRestrict_paramTerm` and the additivity of the restricted
activity in a single factor. -/
theorem norm_activity_activityRestrict_paramTerm_le_marked_odd
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hO : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γf (cA / M ^ 4) CB)
    (hA : IsActivitySumSetting g G K κ κ₁)
    (hε : 324 * markedActivityConstant 0 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    (hZ : ∀ C ∈ components Z, (C ∩ K.markedCentre g G univ).Nonempty) (hl : l ∈ 𝓛)
    {Vev Vod : ι → P → (T → F) → ℂ} {R R' : ℝ}
    (hV : D.IsEvenOddSplitting K.toDomainGeometry ν 𝓛 κ E₀ εV t Vev Vod R') (hR : 1 ≤ R)
    (hRR' : R < R')
    {Xev Xod : ℝ}
    (hXev : ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ K.bondsIn (K.markedUnion univ), ν (A b) < t) →
      ‖evenPart (fun A ↦ m fun G ↦ D.marked G l A) A‖ ≤ Xev)
    (hXod : ∀ l ∈ 𝓛, ∀ A : T → F, (∀ b ∈ K.bondsIn (K.markedUnion univ), ν (A b) < t) →
      ‖oddPart (fun A ↦ m fun G ↦ D.marked G l A) A‖ ≤ Xod) :
    ‖activity g G (activityRestrict g G Z (D.paramTerm K m c O l 0)) Z‖ ≤
      K.markedActivityBound g G univ 0 κ (Xev + R⁻¹ * Xod) Z := by
  sorry

variable {E'' : Type u} [NormedAddCommGroup E''] [NormedSpace ℂ E''] [FiniteDimensional ℂ E'']
  [MeasurableSpace E''] [BorelSpace E'']
  {m' : ContinuousMultilinearMap ℂ (fun x : (marksIn (K.markedCover g G) Z : Set 𝔊) ↦ E x) E''}

omit [FiniteDimensional ℂ E'] [MeasurableSpace E'] [BorelSpace E'] in
/-- **`lem:odd-factors` in the case (b)** (Core), for the activity `𝖧_{𝔊(M)}(M)` of a marked
polymer `M` every set `D_G` of which with cubes in `M` lies in `M`: the bound of
`norm_activity_restrictParamTerm_le_marked_odd` for the activity formed at a quadruple of the
case (b) for `M`.  For a bare marked polymer see
`norm_activity_activityRestrict_restrictParamTerm_le_marked_odd_of_isMarkedPolymer`. -/
theorem norm_activity_activityRestrict_restrictParamTerm_le_marked_odd
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hO : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γf (cA / M ^ 4) CB) (hK : K.IsProper)
    (hA : IsActivitySumSetting g G K κ κ₁) (hM : IsMarkedPolymer (K.markedCover g G) Z)
    (hD : ∀ x, (K.markedCover g G x ∩ Z).Nonempty → K.markedCover g G x ⊆ Z)
    (hε : 324 * markedActivityConstant 0 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    (hl : l ∈ 𝓛) {Vev Vod : ι → P → (T → F) → ℂ} {R R' : ℝ}
    (hV : D.IsEvenOddSplitting K.toDomainGeometry ν 𝓛 κ E₀ εV t Vev Vod R') (hR : 1 ≤ R)
    (hRR' : R < R')
    {Xev Xod : ℝ}
    (hXev : ∀ l ∈ 𝓛, ∀ A : T → F,
      (∀ b ∈ K.bondsIn (K.markedUnion (marksIn (K.markedCover g G) Z)), ν (A b) < t) →
        ‖evenPart (fun A ↦ m' fun x ↦ D.marked x l A) A‖ ≤ Xev)
    (hXod : ∀ l ∈ 𝓛, ∀ A : T → F,
      (∀ b ∈ K.bondsIn (K.markedUnion (marksIn (K.markedCover g G) Z)), ν (A b) < t) →
        ‖oddPart (fun A ↦ m' fun x ↦ D.marked x l A) A‖ ≤ Xod) :
    ‖activity g G (activityRestrict g G Z
        (D.restrictParamTerm K (marksIn (K.markedCover g G) Z) m' c O l 0)) Z‖ ≤
      K.markedActivityBound g G (marksIn (K.markedCover g G) Z) 0 κ (Xev + R⁻¹ * Xod) Z := by
  obtain ⟨_, hS'⟩ := hS.exists_comapMarks Subtype.val m'
  have hU := FluctuationGeometry.markedUnion_univ_restrictMarks (K := K)
    (marksIn (K.markedCover g G) Z)
  have h := hc.norm_activity_activityRestrict_paramTerm_le_marked_odd hS'
    (hO.comapMarks Subtype.val) (hA.comapMarks Subtype.val) hε
    (hK.inter_markedCentre_restrictMarks_nonempty hM hD) hl (hV.comapMarks _) hR hRR'
    (fun l hl A hA ↦ hXev l hl A (hU ▸ hA)) (fun l hl A hA ↦ hXod l hl A (hU ▸ hA))
  rwa [FluctuationGeometry.markedActivityBound_univ_restrictMarks] at h

omit [FiniteDimensional ℂ E'] [MeasurableSpace E'] [BorelSpace E'] in
/-- **`lem:odd-factors` in the case (b)** (Core), for the activity `𝖧_{𝔊(M)}(M)` of a **marked
polymer** `M`: the bound of `norm_activity_activityRestrict_restrictParamTerm_le_marked_odd`
without asking that every set `D_G` with cubes in `M` lie in `M`.

Not proved, for the reason given at
`norm_activity_restrictParamTerm_le_marked_odd_of_isMarkedPolymer`. -/
theorem norm_activity_activityRestrict_restrictParamTerm_le_marked_odd_of_isMarkedPolymer
    (hS : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (hO : IsActivityOperatorsOn c K O Z κ₁ 𝓛 γf (cA / M ^ 4) CB) (hK : K.IsProper)
    (hA : IsActivitySumSetting g G K κ κ₁) (hM : IsMarkedPolymer (K.markedCover g G) Z)
    (hε : 324 * markedActivityConstant 0 ((G.side / g.side : ℕ) : ℝ) M κ E₀ εV cA
      (cutoffWeight cA M t) ≤ 1)
    (hl : l ∈ 𝓛) {Vev Vod : ι → P → (T → F) → ℂ} {R R' : ℝ}
    (hV : D.IsEvenOddSplitting K.toDomainGeometry ν 𝓛 κ E₀ εV t Vev Vod R') (hR : 1 ≤ R)
    (hRR' : R < R')
    {Xev Xod : ℝ}
    (hXev : ∀ l ∈ 𝓛, ∀ A : T → F,
      (∀ b ∈ K.bondsIn (K.markedUnion (marksIn (K.markedCover g G) Z)), ν (A b) < t) →
        ‖evenPart (fun A ↦ m' fun x ↦ D.marked x l A) A‖ ≤ Xev)
    (hXod : ∀ l ∈ 𝓛, ∀ A : T → F,
      (∀ b ∈ K.bondsIn (K.markedUnion (marksIn (K.markedCover g G) Z)), ν (A b) < t) →
        ‖oddPart (fun A ↦ m' fun x ↦ D.marked x l A) A‖ ≤ Xod) :
    ‖activity g G (activityRestrict g G Z
        (D.restrictParamTerm K (marksIn (K.markedCover g G) Z) m' c O l 0)) Z‖ ≤
      K.markedActivityBound g G (marksIn (K.markedCover g G) Z) 0 κ (Xev + R⁻¹ * Xod) Z := by
  sorry

end CaseB

end IsActivityTermConstants

end CoreLean.WilsonLoop
