module

public import CoreLean.WilsonLoop.Core.BoxBackground
public import CoreLean.WilsonLoop.Core.FreeDataEntryGauge
public import CoreLean.NearDerivIIIComplex

/-!
# The holomorphic family of the critical fields with free data

`prop:free-data`(iii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) continues the critical
extensions of an outer field to complex outer fields: for `B'` on the outer bonds with values in
`𝔤^c` and `‖B'‖_∞ ≤ ε` there is `B(B')` on `𝖻_Λ`, holomorphic in `B'` and `0` on the bonds `𝗀_Λ`,
such that `e^{iB(B')} e^{iB'} V^e` is critical for real `B'`.  The definition of the box at a pair
(`def:box-pair`(i)) uses "the function `B(B')` of `prop:free-data`(iii)".  This file makes it a
definite function: such a family is unique, because the critical extensions form one orbit and the
bonds `𝗀_Λ` fix the gauge (`lem:box-gauges`(ii)), so that `B(B')` is determined at real `B'`.

## Main definitions

* `CoreLean.WilsonLoop.CubeTestParams.IsFreeDataFamily`: the properties of `B(B')`.
* `CoreLean.WilsonLoop.CubeTestParams.freeDataFamily`: such a family, chosen; `0` if there is none.

## Main statements

* `CoreLean.WilsonLoop.CubeTestParams.FreeDataProperty.isFreeDataFamily_freeDataFamily`: it is one
  under the conclusion of `prop:free-data`.
* `CoreLean.WilsonLoop.CubeTestParams.IsFreeDataFamily.eq`: two families agree on the polydisc.

## References

* Core, `prop:free-data`(i), (iii), `lem:box-gauges`(ii), `def:box-pair`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)) (s : ℝ)

/-- **The function `B(B')` of `prop:free-data`(iii)** (Core) for the outer field `V`, its extension
`V^e`, the radius `ε` of the polydisc and the bound `β` (the Core's `B₈ M⁶ ε`): a function of the
fields `B'` on the outer bonds with values in `𝔤^c` and `‖B'‖_∞ ≤ ε`, with values in the fields on
`𝖻_Λ` with values in `𝔤^c`, holomorphic, `0` on `𝗀_Λ` and at most `β`, such that for `B'` with
values in `𝔤` the field `e^{iB(B')} e^{iB'} V^e` is in the critical orbit of the outer field
`e^{iB'} V`. -/
structure IsFreeDataFamily (V Ve : GField G (C.cellNum n)) (ε β : ℝ)
    (Bf : (C.outerBonds n hn Z Λ → lieCSubmodule P.hG) →
      C.bondsMeeting n hn Λ → lieCSubmodule P.hG) : Prop where
  differentiableOn : DifferentiableOn ℂ Bf (Metric.closedBall 0 ε)
  eq_zero_of_mem_entryBonds : ∀ B', ‖B'‖ ≤ ε → ∀ c, c.1 ∈ C.entryBonds n hn Λ → Bf B' c = 0
  norm_le : ∀ B', ‖B'‖ ≤ ε → ‖Bf B'‖ ≤ β
  mem_freeCriticalSet : ∀ B' : C.outerBonds n hn Z Λ → G.lie, (∀ c, ‖(B' c : Mat)‖ ≤ ε) →
    ∃ B : C.bondsMeeting n hn Λ → G.lie,
      (∀ c, (B c : Mat) = Bf (fun c ↦ ⟨B' c, lie_subset_lieC (B' c).2⟩) c) ∧
      GField.vary _ B 1 (GField.vary _ B' 1 Ve) ∈
        P.freeCriticalSet 𝔱 n hn Z Λ s (GField.vary _ B' 1 V)

open Classical in
/-- **The function `B(B')` of `prop:free-data`(iii)** (Core, `def:box-pair`(i)): a family
`IsFreeDataFamily`, chosen; `0` if there is none.  On the polydisc `‖B'‖_∞ ≤ ε` it does not depend
on the choice (`IsFreeDataFamily.eq`); off the polydisc its values have no meaning. -/
def freeDataFamily (V Ve : GField G (C.cellNum n)) (ε β : ℝ) :
    (C.outerBonds n hn Z Λ → lieCSubmodule P.hG) →
      C.bondsMeeting n hn Λ → lieCSubmodule P.hG :=
  if h : ∃ Bf, P.IsFreeDataFamily 𝔱 n hn Z Λ s V Ve ε β Bf then h.choose else 0

variable {P 𝔱 n hn Z Λ s} {V Ve : GField G (C.cellNum n)} {ε β : ℝ}

theorem isFreeDataFamily_freeDataFamily
    (h : ∃ Bf, P.IsFreeDataFamily 𝔱 n hn Z Λ s V Ve ε β Bf) :
    P.IsFreeDataFamily 𝔱 n hn Z Λ s V Ve ε β (P.freeDataFamily 𝔱 n hn Z Λ s V Ve ε β) := by
  rw [freeDataFamily, dite_eq_left_of_eq_true (eq_true h)]
  exact h.choose_spec

/-- **`prop:free-data`(iii) gives the family.** -/
theorem FreeDataProperty.isFreeDataFamily_freeDataFamily {B₈ : ℝ} (hε : 0 ≤ ε) (hB₈ : 0 ≤ B₈)
    (H : P.FreeDataProperty 𝔱 n hn Z Λ V Ve ε s B₈) :
    P.IsFreeDataFamily 𝔱 n hn Z Λ s V Ve ε (B₈ * (C.M : ℝ) ^ 6 * ε)
      (P.freeDataFamily 𝔱 n hn Z Λ s V Ve ε (B₈ * (C.M : ℝ) ^ 6 * ε)) := by
  refine CubeTestParams.isFreeDataFamily_freeDataFamily ?_
  obtain ⟨Bf, hd, h₀, hb, hr⟩ := H.holomorphic
  have h (B' : C.outerBonds n hn Z Λ → lieCSubmodule P.hG) (hB' : ‖B'‖ ≤ ε) c :
      ‖(B' c : Mat)‖ ≤ ε := (norm_le_pi_norm B' c).trans hB'
  exact ⟨Bf, hd.mono fun B' hB' ↦ h B' (mem_closedBall_zero_iff.1 hB'),
    fun B' hB' ↦ h₀ B' (h B' hB'), fun B' hB' ↦
      (pi_norm_le_iff_of_nonneg (by positivity)).2 (hb B' (h B' hB')), hr⟩

namespace IsFreeDataFamily

variable {Bf Bf' : (C.outerBonds n hn Z Λ → lieCSubmodule P.hG) →
  C.bondsMeeting n hn Λ → lieCSubmodule P.hG}

/-- A family on a polydisc is one on every smaller polydisc, and the bound may be increased. -/
theorem mono (H : P.IsFreeDataFamily 𝔱 n hn Z Λ s V Ve ε β Bf) {ε' β' : ℝ} (hε : ε' ≤ ε)
    (hβ : β ≤ β') : P.IsFreeDataFamily 𝔱 n hn Z Λ s V Ve ε' β' Bf where
  differentiableOn := H.differentiableOn.mono (Metric.closedBall_subset_closedBall hε)
  eq_zero_of_mem_entryBonds B' hB' := H.eq_zero_of_mem_entryBonds B' (hB'.trans hε)
  norm_le B' hB' := (H.norm_le B' (hB'.trans hε)).trans hβ
  mem_freeCriticalSet B' hB' := H.mem_freeCriticalSet B' fun c ↦ (hB' c).trans hε

/-- **At real outer fields the family is determined** (Core, `lem:box-gauges`(ii)): the critical
extension which agrees with `e^{iB'} V^e` on `𝗀_Λ` is unique, and so is its exponent. -/
theorem eq_of_mem_lie (H : P.IsFreeDataFamily 𝔱 n hn Z Λ s V Ve ε β Bf)
    (H' : P.IsFreeDataFamily 𝔱 n hn Z Λ s V Ve ε β Bf') (hβ : β < Real.log 2)
    (hR : C.IsFreeDataRegion n hn Z Λ) {B' : C.outerBonds n hn Z Λ → lieCSubmodule P.hG}
    (hB' : ‖B'‖ ≤ ε) (hr : ∀ c, (B' c : Mat) ∈ G.lie)
    (hO : P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s (GField.vary _ (fun c ↦ ⟨B' c, hr c⟩) 1 V)) :
    Bf B' = Bf' B' := by
  have hn' : ∀ c, ‖(B' c : Mat)‖ ≤ ε := fun c ↦ (norm_le_pi_norm B' c).trans hB'
  obtain ⟨B₁, h₁, hW₁⟩ := H.mem_freeCriticalSet (fun c ↦ ⟨B' c, hr c⟩) hn'
  obtain ⟨B₂, h₂, hW₂⟩ := H'.mem_freeCriticalSet (fun c ↦ ⟨B' c, hr c⟩) hn'
  have key {B : C.bondsMeeting n hn Λ → G.lie} {U : GField G (C.cellNum n)}
      (hB : ∀ c, c.1 ∈ C.entryBonds n hn Λ → (B c : Mat) = 0) :
      ∀ b ∈ C.entryBonds n hn Λ, GField.vary _ B 1 U b.1 b.2 = U b.1 b.2 := fun b hb ↦ by
    have hb' := Scales.entryBonds_subset_bondsMeeting _ hb
    rw [GField.vary_of_mem _ _ _ hb']
    exact mul_eq_right.2 (Subtype.ext (by simp [hB ⟨b, hb'⟩ hb]))
  have hWW := (hO.existsUnique_eq_on_entryBonds hR _).unique
    ⟨hW₁, key fun c hc ↦ (h₁ c).trans
      (congrArg Subtype.val (H.eq_zero_of_mem_entryBonds B' hB' c hc))⟩
    ⟨hW₂, key fun c hc ↦ (h₂ c).trans
      (congrArg Subtype.val (H'.eq_zero_of_mem_entryBonds B' hB' c hc))⟩
  funext c
  have hc := congrFun₂ hWW c.1.1 c.1.2
  rw [GField.vary_of_mem _ _ _ c.2, GField.vary_of_mem _ _ _ c.2, mul_left_inj] at hc
  have he : NormedSpace.exp (Complex.I • (B₁ c : Mat)) =
      NormedSpace.exp (Complex.I • (B₂ c : Mat)) := by
    simpa using congrArg (fun g : G.carrier ↦ ((g : (Mat)ˣ) : Mat)) hc
  have hl {A : Mat} (hA : ‖A‖ ≤ β) : ‖Complex.I • A‖ < Real.log 2 := by
    rw [norm_smul, Complex.norm_I, one_mul]; exact hA.trans_lt hβ
  have hb₁ : ‖(B₁ c : Mat)‖ ≤ β := by
    rw [h₁ c]; exact (norm_le_pi_norm (Bf B') c).trans (H.norm_le B' hB')
  have hb₂ : ‖(B₂ c : Mat)‖ ≤ β := by
    rw [h₂ c]; exact (norm_le_pi_norm (Bf' B') c).trans (H'.norm_le B' hB')
  have := (LogM_exp (hl hb₁)).symm.trans ((congrArg LogM he).trans (LogM_exp (hl hb₂)))
  exact Subtype.ext ((h₁ c).symm.trans ((smul_right_injective Mat Complex.I_ne_zero this).trans
    (h₂ c)))

/-- **The function `B(B')` is definite** (Core, `prop:free-data`(iii), `def:box-pair`(i)): two
families agree on the complex polydisc, if the critical extensions of the real outer fields near `V`
form one orbit (`prop:free-data`(i)).  They agree at real `B'` (`eq_of_mem_lie`), and are
holomorphic. -/
theorem eq (H : P.IsFreeDataFamily 𝔱 n hn Z Λ s V Ve ε β Bf)
    (H' : P.IsFreeDataFamily 𝔱 n hn Z Λ s V Ve ε β Bf') (hβ : β < Real.log 2)
    (hR : C.IsFreeDataRegion n hn Z Λ)
    (hO : ∀ B' : C.outerBonds n hn Z Λ → G.lie, (∀ c, ‖(B' c : Mat)‖ ≤ ε) →
      P.HasFreeCriticalOrbit 𝔱 n hn Z Λ s (GField.vary _ B' 1 V))
    {B' : C.outerBonds n hn Z Λ → lieCSubmodule P.hG} (hB' : ‖B'‖ ≤ ε) : Bf B' = Bf' B' := by
  have hreal {B' : C.outerBonds n hn Z Λ → lieCSubmodule P.hG} (hB' : ‖B'‖ ≤ ε)
      (hr : ∀ c, (B' c : Mat) ∈ G.lie) : Bf B' = Bf' B' :=
    H.eq_of_mem_lie H' hβ hR hB' hr (hO _ fun c ↦ (norm_le_pi_norm B' c).trans hB')
  rcases (norm_nonneg B').trans hB' |>.eq_or_lt with hε | hε
  · refine hreal hB' fun c ↦ ?_
    rw [show B' = 0 from norm_le_zero_iff.1 (hB'.trans_eq hε.symm)]
    exact G.zero_mem_lie
  have hball : Set.EqOn Bf Bf' (Metric.ball 0 ε) := fun Z hZ ↦ sub_eq_zero.1 <|
    RetainedSmallField.real_points_lieC G G.isClosed_mats P.hG Metric.isOpen_ball (convex_ball 0 ε)
      (V := {Z | (∀ c, (Z c : Mat) ∈ G.lie) ∧ Z ∈ Metric.ball 0 ε}) (fun _ h ↦ h.2)
      (fun _ h ↦ h.1) (fun Z₀ hZ₀ ↦ by
        obtain ⟨δ, hδ, h⟩ := Metric.isOpen_ball.mem_nhds hZ₀.2 |> Metric.mem_nhds_iff.1
        exact ⟨δ, hδ, fun Z hZ hZn ↦ ⟨hZ, h (mem_ball_iff_norm.2 hZn)⟩⟩)
      ⟨0, fun _ ↦ G.zero_mem_lie, Metric.mem_ball_self hε⟩
      (F := fun Z ↦ Bf Z - Bf' Z)
      ((H.differentiableOn.sub H'.differentiableOn).mono Metric.ball_subset_closedBall)
      (fun Z hZ ↦ sub_eq_zero.2 (hreal (mem_ball_zero_iff.1 hZ.2).le hZ.1)) Z hZ
  exact hball.of_subset_closure H.differentiableOn.continuousOn H'.differentiableOn.continuousOn
    Metric.ball_subset_closedBall (closure_ball _ hε.ne').ge (mem_closedBall_zero_iff.2 hB')

end IsFreeDataFamily

end CubeTestParams

end CoreLean.WilsonLoop
