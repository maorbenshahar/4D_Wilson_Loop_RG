module

public import CoreLean.WilsonLoop.Core.MovedFamilies
import CoreLean.SS6p

/-!
# The constants of the moved families

Supplement `lem:moved-families` uses two sets of constants: `a₆, c₁₅` of Core
`prop:space-stability`(ii), and `C_ra, c_ra` of Supplement `lem:regular-averages`. We name the
properties these constants have, so that a statement can be made for given constants and the
same constants can be shared with other results (Supplement `prop:two-run-potentials` uses the
constants of `lem:regular-averages` together with the radius of `lem:moved-families`).

## Main definitions

* `SpaceStabilityConstants hG R P a₆ c₁₅`: the conclusion of Core `prop:space-stability`(ii)
  for the derived numbers `P` of `R`, with the constants `a₆, c₁₅`.
* `RegularAverageSourceBounds`, `RegularAverageLiftBounds`, `RegularAverageFieldBounds`,
  `RegularAverageRemainderBounds`: parts (i) (the averages of `ψ` and `K`, and the transpose of
  the lift), (ii) and (iii) of Supplement `lem:regular-averages` with the numbers `C, c`.
* `RegularAverageConstants G L C c`: the numbers `C ≥ 1`, `c ∈ (0, 1]` with all four bounds.

## Main statements

* `exists_spaceStabilityConstants`: Core `prop:space-stability`(ii).
* `SpaceStabilityConstants.mono`, `RegularAverageConstants.mono`: smaller radii and a larger
  `C` keep the properties.

## Implementation notes

The lattice of run B is `s.fine` and its scale index `j + 1` is the scale `j` of run A. The
norms of run B are taken on `X⁺ = plusDomain A X` with the transports of `U`, those of run A on
`X` with the transports of `s.twoRunAverage U`. The existence of the constants of
`lem:regular-averages` is `exists_regularAverageConstants` (in `MovedFamiliesTheorem`), from
one existence statement per part.

## References

Supplement `lem:regular-averages`, `lem:moved-families`, `def:regular-families`.
Core `prop:space-stability`.
-/

@[expose] public section

noncomputable section

open Set Metric
open scoped Matrix.Norms.L2Operator

namespace CoreLean

open Lattices SeqDom SequenceAverages SequenceOperators MultiscaleAverages RetainedSmallField
  RetainedVariational PairConcrete LatticePaths WilsonLoop

variable {N : ℕ} {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace WilsonLoop

/-! ### The constants of Core `prop:space-stability`(ii) -/

/-- **The constants `a₆, c₁₅` of Core `prop:space-stability`(ii)** for the derived numbers `P` of
`R`: positive, and the moved pairs of the representatives of `𝔘^c_j(X; α₀/2, α₁/2)` by the fields
with the five numbers at most `ρ ≤ c₁₅ min{α₀, α₁}` are representatives of `𝔘^c_j(X; α₀, α₁)`
with the same real part, for `α₀, α₁ ≤ a₆` (the statement of `space_stability_ii`). -/
def SpaceStabilityConstants [NeZero N] (hG : G.LieInput) (R : SeqDom) (P : DerivedConstants hG R.L)
    (a₆ c₁₅ : ℝ) : Prop :=
  0 < a₆ ∧ 0 < c₁₅ ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R.L → Q.P.SameNumbers P →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ {j : ℕ}, j ≤ S.k → ∀ {X : Set (Tor (ellT S.L S.mT))} {α₀ α₁ : ℝ}, 0 ≤ α₀ → 0 ≤ α₁ →
      α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ {q : RetainedSmallField.PairOn (N := N) S X} {U : SupportedConfig S (fineSet S X) N}
      {A' : XBonds S X → Mat},
      PairSpaceRep Q j X (α₀ / 2) (α₁ / 2) (α₀ / 2) q U A' →
    ∀ (A : Form1 N (SequenceAverages.N0 S)), (∀ μ x, A μ x ∈ G.lieC) →
    ∀ (ψ' : Form0 N (SequenceAverages.N0 S)), (∀ y, ψ' y ∈ G.lieC) → ∀ {ρ : ℝ},
      ρ ≤ c₁₅ * min α₀ α₁ →
      sp S.L S.k j * sup1On S X A ≤ ρ →
      sp S.L S.k j ^ 2 * supGradOn S X (supportedConfigValue S (fineSet S X) U) A ≤ ρ →
      sp S.L S.k j ^ 2 * holderGradOn S X j (supportedConfigValue S (fineSet S X) U) Q.βd A ≤ ρ →
      sp S.L S.k j ^ 2 * sup0On S X ψ' ≤ ρ →
      sp S.L S.k j ^ 2 * holder0On S X j (supportedConfigValue S (fineSet S X) U) Q.βd ψ' ≤ ρ →
      PairSpaceRep Q j X α₀ α₁ α₀ (movedPair S hG q A ψ') U (movedRepForm S A' A) ∧
        movedPair S hG q A ψ' ∈ pairSpace₂ Q j X α₀ α₁

/-- **Core `prop:space-stability`(ii)**: constants `a₆, c₁₅` exist. -/
theorem exists_spaceStabilityConstants [NeZero N] [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hG : G.LieInput) (R : SeqDom) (P : DerivedConstants hG R.L)
    (hP : P.Good) : ∃ a₆ c₁₅ : ℝ, SpaceStabilityConstants hG R P a₆ c₁₅ := by
  obtain ⟨a, c, ha, hc, h⟩ := space_stability_ii G hG G.isClosed_mats G.isConnected_carrier R P hP
  exact ⟨a, c, ha, hc, h⟩

/-- Smaller positive constants `a₆, c₁₅` keep the property of Core `prop:space-stability`(ii). -/
theorem SpaceStabilityConstants.mono [NeZero N] {hG : G.LieInput} {R : SeqDom}
    {P : DerivedConstants hG R.L} {a₆ c₁₅ a₆' c₁₅' : ℝ} (h : SpaceStabilityConstants hG R P a₆ c₁₅)
    (ha : 0 < a₆') (ha' : a₆' ≤ a₆) (hc : 0 < c₁₅') (hc' : c₁₅' ≤ c₁₅) :
    SpaceStabilityConstants hG R P a₆' c₁₅' := by
  refine ⟨ha, hc, ?_⟩
  intro S Q hL hP hϱ hm j hj X α₀ α₁ h₀ h₁ h₀' h₁' q U A' hq A hA ψ' hψ' ρ hρ
  exact h.2.2 S Q hL hP hϱ hm hj h₀ h₁ (h₀'.trans ha') (h₁'.trans ha') hq A hA ψ' hψ'
    (hρ.trans (mul_le_mul_of_nonneg_right hc' (le_min h₀ h₁)))

/-! ### The constants of Supplement `lem:regular-averages` -/

/-- **Supplement `lem:regular-averages`(i)** with the numbers `C, c`: on a domain `X` of the scale
`j` of run A, for a gauge field `U` of run B on `X⁺` whose plaquettes are at most
`α_r (a_{-1}/a_j)²`, `α_r ≤ c`, the averages `Q'₁ψ`, `Q^{(2)}_1K` (with the transports of `M(U)`
on `X`) keep the suprema and the Hölder numbers up to `C α_r (a₀/a_j)` times the supremum. -/
def RegularAverageSourceBounds [NeZero N] (G : GaugeGroup N) (L : ℕ) (C c : ℝ) : Prop :=
  ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L → ∀ {j : ℕ}, 1 ≤ j → j ≤ A.k →
  ∀ {X : Set (Tor (ellT A.L A.mT))}, IsLocDomain A j X →
  ∀ {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ},
    (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ, U μ x ∈ G.carrier) →
    (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet s.fine (plusDomain A X)) μ ν x →
      hs ((CoreLean.plaq U μ ν x : Mat) - 1) ≤
        αr * (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2) →
    0 ≤ αr → αr ≤ c →
  ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 1 →
  ∀ (K : Form2 N (SequenceAverages.N0 s.fine)) (ψ : Form0 N (SequenceAverages.N0 s.fine)),
    sup0On A X (firstQp U ψ) ≤ sup0On s.fine (plusDomain A X) ψ ∧
    sup2On A X (firstQ2 U K) ≤ sup2On s.fine (plusDomain A X) K ∧
    holder0On A X j (s.twoRunAverage U) β (firstQp U ψ) ≤
      holder0On s.fine (plusDomain A X) (j + 1) U β ψ +
        C * αr * (a0 A / sp A.L A.k j) * sup0On s.fine (plusDomain A X) ψ ∧
    holder2On A X j (s.twoRunAverage U) β (firstQ2 U K) ≤
      holder2On s.fine (plusDomain A X) (j + 1) U β K +
        C * αr * (a0 A / sp A.L A.k j) * sup2On s.fine (plusDomain A X) K

/-- **Supplement `lem:regular-averages`(i), the last bound**: `‖𝓛(U)ᵀp‖_∞ ≤ C‖p‖_∞` on the
interior bonds of `X` against the interior bonds of `X⁺`. -/
def RegularAverageLiftBounds [NeZero N] (G : GaugeGroup N) (L : ℕ) (C c : ℝ) : Prop :=
  ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L → ∀ {j : ℕ}, 1 ≤ j → j ≤ A.k →
  ∀ {X : Set (Tor (ellT A.L A.mT))}, IsLocDomain A j X →
  ∀ {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ},
    (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ, U μ x ∈ G.carrier) →
    (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet s.fine (plusDomain A X)) μ ν x →
      hs ((CoreLean.plaq U μ ν x : Mat) - 1) ≤
        αr * (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2) →
    0 ≤ αr → αr ≤ c → ∀ (p : Form1 N (SequenceAverages.N0 s.fine)),
    supInteriorOn A X (s.torusLiftT U p) ≤ C * supInteriorOn s.fine (plusDomain A X) p

/-- **Supplement `lem:regular-averages`(ii)** with the numbers `C, c`: the linear part `Q₁ = Q(U)`
of the first average. -/
def RegularAverageFieldBounds [NeZero N] (G : GaugeGroup N) (L : ℕ) (C c : ℝ) : Prop :=
  ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L → ∀ {j : ℕ}, 1 ≤ j → j ≤ A.k →
  ∀ {X : Set (Tor (ellT A.L A.mT))}, IsLocDomain A j X →
  ∀ {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ},
    (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ, U μ x ∈ G.carrier) →
    (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet s.fine (plusDomain A X)) μ ν x →
      hs ((CoreLean.plaq U μ ν x : Mat) - 1) ≤
        αr * (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2) →
    0 ≤ αr → αr ≤ c →
  ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 1 → ∀ (Z : Form1 N (SequenceAverages.N0 s.fine)),
    sup1On A X (firstQ U Z) ≤ C * sup1On s.fine (plusDomain A X) Z ∧
    sp A.L A.k j ^ 2 * supGradOn A X (s.twoRunAverage U) (firstQ U Z) ≤
      sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U Z +
        C * αr * (a0 A / sp A.L A.k j) * (sp A.L A.k j * sup1On s.fine (plusDomain A X) Z) ∧
    sp A.L A.k j ^ 2 * holderGradOn A X j (s.twoRunAverage U) β (firstQ U Z) ≤
      sp A.L A.k j ^ 2 * holderGradOn s.fine (plusDomain A X) (j + 1) U β Z +
        C * αr * (a0 A / sp A.L A.k j) ^ (1 - β) *
          (sp A.L A.k j * sup1On s.fine (plusDomain A X) Z +
            sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U Z)

/-- **Supplement `lem:regular-averages`(iii)** with the numbers `C, c`: the difference of the
remainders `r₁` of `eq:moved-average-field` at `U`. -/
def RegularAverageRemainderBounds [NeZero N] (G : GaugeGroup N) (L : ℕ) (C c : ℝ) : Prop :=
  ∀ {A : SeqDom} (s : A.IsLocalShift), A.L = L → ∀ {j : ℕ}, 1 ≤ j → j ≤ A.k →
  ∀ {X : Set (Tor (ellT A.L A.mT))}, IsLocDomain A j X →
  ∀ {U : Config N (SequenceAverages.N0 s.fine)} {αr : ℝ},
    (∀ μ, ∀ x ∈ bondsOf (fineSet s.fine (plusDomain A X)) μ, U μ x ∈ G.carrier) →
    (∀ μ ν x, μ ≠ ν → PlaqIn (fineSet s.fine (plusDomain A X)) μ ν x →
      hs ((CoreLean.plaq U μ ν x : Mat) - 1) ≤
        αr * (a0 s.fine / sp s.fine.L s.fine.k (j + 1)) ^ 2) →
    0 ≤ αr → αr ≤ c →
  ∀ {β : ℝ}, β ∈ Ioo (0 : ℝ) 1 → ∀ {Z₁ Z₂ : Form1 N (SequenceAverages.N0 s.fine)} {ϱ₁ ϱ₂ : ℝ},
    sp A.L A.k j * sup1On s.fine (plusDomain A X) Z₁ +
      sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U Z₁ ≤ ϱ₁ →
    sp A.L A.k j * sup1On s.fine (plusDomain A X) Z₂ +
      sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U Z₂ ≤ ϱ₂ →
    2 * ϱ₁ + ϱ₂ ≤ c →
    FieldBounds A X j (s.twoRunAverage U) β
      (C * (a0 A / sp A.L A.k j) ^ (1 - β) * (2 * ϱ₁ + ϱ₂) * ϱ₂)
      (firstRemainder U (aC s.fine) (Z₁ + Z₂) - firstRemainder U (aC s.fine) Z₁)

/-- The numbers `C_ra ≥ 1`, `c_ra ∈ (0, 1]` of Supplement `lem:regular-averages`, parts
(i)–(iii). -/
structure RegularAverageConstants [NeZero N] (G : GaugeGroup N) (L : ℕ) (C c : ℝ) : Prop where
  one_le : 1 ≤ C
  pos : 0 < c
  le_one : c ≤ 1
  source : RegularAverageSourceBounds G L C c
  lift : RegularAverageLiftBounds G L C c
  field : RegularAverageFieldBounds G L C c
  remainder : RegularAverageRemainderBounds G L C c

/-! ### Monotonicity in the constants -/

section Mono

variable [NeZero N] {L : ℕ} {C c C' c' : ℝ}

theorem RegularAverageSourceBounds.mono (h : RegularAverageSourceBounds G L C c) (hC : C ≤ C')
    (hc : c' ≤ c) : RegularAverageSourceBounds G L C' c' := by
  intro A s hA j hj hjk X hX U αr hU hplaq hαr hαrc β hβ K ψ
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h s hA hj hjk hX hU hplaq hαr (hαrc.trans hc) hβ K ψ
  have ha : 0 ≤ a0 A / sp A.L A.k j :=
    div_nonneg (a0_pos (S := A)).le (Lattices.sp_pos (k := A.k) A.Lpos j).le
  refine ⟨h₁, h₂, h₃.trans ?_, h₄.trans ?_⟩ <;>
  · gcongr
    exact supOn_nonneg fun _ ↦ norm_nonneg _

theorem RegularAverageLiftBounds.mono (h : RegularAverageLiftBounds G L C c) (hC : C ≤ C')
    (hc : c' ≤ c) : RegularAverageLiftBounds G L C' c' := by
  intro A s hA j hj hjk X hX U αr hU hplaq hαr hαrc p
  refine (h s hA hj hjk hX hU hplaq hαr (hαrc.trans hc) p).trans ?_
  gcongr
  exact supOn_nonneg fun _ ↦ norm_nonneg _

theorem RegularAverageFieldBounds.mono (h : RegularAverageFieldBounds G L C c) (hC : C ≤ C')
    (hc : c' ≤ c) : RegularAverageFieldBounds G L C' c' := by
  intro A s hA j hj hjk X hX U αr hU hplaq hαr hαrc β hβ Z
  obtain ⟨h₁, h₂, h₃⟩ := h s hA hj hjk hX hU hplaq hαr (hαrc.trans hc) hβ Z
  have hsp := (Lattices.sp_pos (k := A.k) A.Lpos j).le
  have ha : 0 ≤ a0 A / sp A.L A.k j := div_nonneg (a0_pos (S := A)).le hsp
  have h1 : 0 ≤ sup1On s.fine (plusDomain A X) Z := supOn_nonneg fun _ ↦ norm_nonneg _
  have h2 : 0 ≤ supGradOn s.fine (plusDomain A X) U Z := supOn_nonneg fun _ ↦ norm_nonneg _
  refine ⟨h₁.trans (by gcongr), h₂.trans (by gcongr), h₃.trans (by gcongr)⟩

theorem RegularAverageRemainderBounds.mono (h : RegularAverageRemainderBounds G L C c)
    (hC : C ≤ C') (hc : c' ≤ c) : RegularAverageRemainderBounds G L C' c' := by
  intro A s hA j hj hjk X hX U αr hU hplaq hαr hαrc β hβ Z₁ Z₂ ϱ₁ ϱ₂ h₁ h₂ hϱ
  have hsp := (Lattices.sp_pos (k := A.k) A.Lpos j).le
  have hnorm : ∀ Z : Form1 N (SequenceAverages.N0 s.fine), 0 ≤
      sp A.L A.k j * sup1On s.fine (plusDomain A X) Z +
        sp A.L A.k j ^ 2 * supGradOn s.fine (plusDomain A X) U Z := fun Z ↦
    add_nonneg (mul_nonneg hsp (supOn_nonneg fun _ ↦ norm_nonneg _))
      (mul_nonneg (sq_nonneg _) (supOn_nonneg fun _ ↦ norm_nonneg _))
  have hϱ₁ := (hnorm Z₁).trans h₁
  have hϱ₂ := (hnorm Z₂).trans h₂
  refine (h s hA hj hjk hX hU hplaq hαr (hαrc.trans hc) hβ h₁ h₂ (hϱ.trans hc)).of_le ?_
  have ha : 0 ≤ (a0 A / sp A.L A.k j) ^ (1 - β) :=
    Real.rpow_nonneg (div_nonneg (a0_pos (S := A)).le hsp) _
  gcongr

end Mono

/-- A larger `C` and a smaller positive `c` keep the numbers of Supplement
`lem:regular-averages`. -/
theorem RegularAverageConstants.mono [NeZero N] {L : ℕ} {C c C' c' : ℝ}
    (h : RegularAverageConstants G L C c) (hC : C ≤ C') (hc : 0 < c') (hc' : c' ≤ c) :
    RegularAverageConstants G L C' c' where
  one_le := h.one_le.trans hC
  pos := hc
  le_one := hc'.trans h.le_one
  source := RegularAverageSourceBounds.mono h.source hC hc'
  lift := RegularAverageLiftBounds.mono h.lift hC hc'
  field := RegularAverageFieldBounds.mono h.field hC hc'
  remainder := RegularAverageRemainderBounds.mono h.remainder hC hc'

end WilsonLoop

end CoreLean
