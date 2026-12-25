module

public import CoreLean.WilsonLoop.Core.BoxLandauGauge
public import CoreLean.WilsonLoop.Core.ReducedRegions

/-!
# The Landau gauge of the background of the box — `prop:box-general`(iii)

The third part of `prop:box-general` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) for the
components of a label: when `U^r_0` is taken in the axial gauge, its averages on the bonds in `Λ_X`
are near `1`, and a gauge transformation `u_0` of the points of the fine lattice in `Λ_X` takes it
to `e^{ia₀𝔸_0}` there, with the bounds `eq:box-landau` of `𝔸_0` on `Z''_n`.

## Main definitions

* `CoreLean.WilsonLoop.MinimiserConstants.IsBoxLandauConstants`: the numbers `c₁₀`, `C₁₄` of
  `prop:box-general` for its part (iii).

## Main statements

* `CoreLean.WilsonLoop.HasSupportBackgroundField.exists_isBoxLandauConstants`:
  **`prop:box-general`(iii)**, with the numbers `c₁₀`, `C₁₄` for which the part (i) holds.

## Implementation notes

* **The numbers.**  The numbers of the part (i) (`MinimiserConstants.IsBoxGeneralConstants`) remain
  such when `c₁₀` is made smaller and `C₁₄` larger (`IsBoxGeneralConstants.mono`), so that one pair
  serves both parts, as in the Core.
* **The background field on a support** is a hypothesis, `HasSupportBackgroundField`
  (`thm:background-field` with `thm:support`), as in the other uses of the theorem.
* **The continuation.**  `U^r_0` is a field on `X`.  The statement is about every field of the torus
  which continues it: the averages on the bonds in `Λ_X`, the gauge transformation and `𝔸_0` read
  `U^r_0` in `Λ_X` only.

## References

* Core, `prop:box-general`(iii), `eq:box-landau`, `eq:box-general-smallness`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`Z''_n` is at the distance `M a_n` from the complement of `Λ_X`** (Core, the proof of
`prop:box-general`(iii)): `Z''_n = W_{n₀}^{∼3}` and `Λ_X = W_{n₀}^{∼4}`. -/
theorem Label.IsSmallOld.distGE_reducedRegion_self {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {Q : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld Q X) :
    DistGE (C.M * C.L ^ n) (ℓ.reducedRegion Q X n) (ℓ.treatedBox Q X)ᶜ := by
  have h2 := hX.isActive.baseOrder_add_one_lt
  rw [hX.reducedRegion_self]
  refine (distGE_oldNbhd (ℓ := ℓ) (X := X) (j := Q.baseOrder C n) (by omega) 3 1).mono ?_
    Subset.rfl Subset.rfl
  have h := hX.isActive.r_side_baseOrder ℓ.ord_le
  rw [CubeSystem.r_side, CubeSystem.pi_side] at h
  rw [one_mul, h]

variable {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The conclusion of `prop:box-general`(i) with larger bounds. -/
theorem CubeTestParams.BoxBackgroundProperty.mono {C : CubeSystem} {P : CubeTestParams C G}
    {𝔱 : TransportRule G C.toScales} {n : ℕ} {hn : n ≤ C.k} {Z Λ : Finset (Site C.size)} {s : ℝ}
    {V : GField G (C.cellNum n)} {εp εb εb' α : ℝ}
    (H : P.BoxBackgroundProperty 𝔱 n hn Z Λ s V εp εb α) (h : εb ≤ εb') :
    P.BoxBackgroundProperty 𝔱 n hn Z Λ s V εp εb' α where
  __ := H
  norm_sub_one_le σ η b hb := (H.norm_sub_one_le σ η b hb).trans h

variable [NeZero N] {r : ℝ} {L : ℕ}

namespace MinimiserConstants

variable (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)

variable {K hr hG} in
/-- **The numbers of `prop:box-general`(i) may be changed** (Core): `c₁₀` to a smaller positive
number and `C₁₄` to a larger one. -/
theorem IsBoxGeneralConstants.mono {eMc : ℕ} {c₉ B₈ c₁₀ c₁₀' C₁₄ C₁₄' : ℝ}
    (h : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) (hc₀ : 0 < c₁₀') (hc : c₁₀' ≤ c₁₀)
    (hC : C₁₄ ≤ C₁₄') : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀' C₁₄' where
  pos := hc₀
  property C hL heMc hM₂ 𝔱 n ℓ Q X hX ε hε h16 h5 V hV :=
    (h.property C hL heMc hM₂ 𝔱 n ℓ Q X hX ε hε (h16.trans (by linarith)) (h5.trans (by linarith))
      V hV).mono (by gcongr)

/-- **The numbers `c₁₀`, `C₁₄` of `prop:box-general` for its part (iii)** (Core), at the numbers `K`
of `thm:minimiser` and `Kd` of `thm:background-field`, the block size `M_c = L^{eMc}` of the minimal
sequences and the number `c₉` of `prop:free-data`: for every small and old component `X` of a label
of the order `n`, every `ε > 0` with `M^{16} ε ≤ 5 c₁₀` and `M^5 R_n ε ≤ 5 c₁₀`, every field `V` of
`T^{(n)}` whose plaquettes in `X` are at most `ε`, every isometry `r` (a signed permutation of the
coordinates) and `U^r_0` in the axial gauge of the transports `ax` or `m`, the conclusion of
`prop:box-general`(iii) (`CubeTestParams.BoxLandauProperty`) holds with the bound `C₁₄ M⁷ ε / 5`,
for every continuation `F` of `U^r_0`, the bounds `eq:box-landau` on `Z''_n`. -/
def IsBoxLandauConstants (Kd : BackgroundFieldNumbers) (eMc : ℕ) (c₉ c₁₀ C₁₄ : ℝ) : Prop :=
  ∀ (C : CubeSystem), C.L = L → ∀ (heMc : eMc ≤ C.mT), eMc ≤ C.eM₂ →
    ∀ (t : RetainedGauge.TransportRule) (n : ℕ) (ℓ : Label C n) (Q : OperationParams)
      (X : Finset (C.pi n ℓ.ord_le).Idx), ℓ.IsSmallOld Q X →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀ → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀ →
      ∀ V : GField G (C.cellNum n),
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε V →
      ∀ (σ : Equiv.Perm (Fin 4)) (η : Fin 4 → Bool) (F : GField G C.size),
      SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) F =
        (K.cubeTestParams hr hG C eMc heMc).boxMinimiser
          (TransportRule.ofRetained C.toScales hr hG t) n ℓ.ord_le
          ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox Q X) (c₉ * (C.M : ℝ)⁻¹ ^ 10)
          (LatticeSymm.signedPerm σ η) V →
      (K.cubeTestParams hr hG C eMc heMc).BoxLandauProperty n ℓ.ord_le (ℓ.treatedBox Q X)
        (ℓ.reducedRegion Q X n) F (Kd.trivialRadius K.a₁v) Kd.B₆ (C₁₄ * (C.M : ℝ) ^ 7 * ε / 5)

end MinimiserConstants

/-- **`prop:box-general`(iii)** (Core, the background of the box at a regular outer field).  Let `K`
be numbers of `thm:minimiser` at which its conclusion holds, `Kd` numbers at which
`thm:background-field` holds on the supports, `M_c ≥ L R₂ M₁` a block size of the minimal sequences,
and `c₁₀`, `C₁₄` numbers of `prop:box-general`(i).  Then there are a smaller `c₁₀' > 0` and a larger
`C₁₄'` with which both (i) and (iii) hold.

The Core's proof: `α = B₃B₈M⁶ε` is the constant of the regularity of `U^r_0`, and
`ϑ = C_sα + C₁₄M⁷ε/5` bounds the averages (`cor:axial-straight`); the restriction of `U^r_0` to
`Λ_X` is minimal for its averages, and so is the transform of `e^{ia₀𝔸_0}`; the three quantities
are at most `2B₆ϑ`. -/
theorem HasSupportBackgroundField.exists_isBoxLandauConstants {hr : G.IsLogRadius r}
    {hG : G.LieInput} (hL28 : 28 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) {Pn : PropagatorNumbers L K.R₂} {Kd : BackgroundFieldNumbers}
    (hS : HasSupportBackgroundField K hr hG Pn Kd) {eMc : ℕ}
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) {c₉ B₈ c₁₀ C₁₄ : ℝ} (hB₈ : 1 ≤ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ c₁₀' C₁₄' : ℝ, c₁₀' ≤ c₁₀ ∧ C₁₄ ≤ C₁₄' ∧
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀' C₁₄' ∧
      K.IsBoxLandauConstants hr hG Kd eMc c₉ c₁₀' C₁₄' := by
  obtain ⟨C', hC', c, hc, H⟩ := hS.exists_boxLandauProperty hL28 hK
  have hB₃ := K.one_le_B₃
  have ha₁ := K.a₁v_pos
  have hc₁₀ := hb.pos
  set C₀ := max C₁₄ 0 with hC₀
  have hC₀' : 0 ≤ C₀ := le_max_right _ _
  set D := K.B₃ * B₈ + C₀ / 5 with hD
  have hB : 1 ≤ K.B₃ * B₈ := one_le_mul_of_one_le_of_one_le hB₃ hB₈
  have hD₁ : 0 < D := by positivity
  set c' := min c₁₀ (min (c / (5 * D)) (K.a₁v / (5 * B₈))) with hc'
  have hc'₀ : 0 < c' := by positivity
  have hle₁ : c' ≤ c₁₀ := min_le_left _ _
  have hle₂ : c' * (5 * D) ≤ c :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
  have hle₃ : c' * (5 * B₈) ≤ K.a₁v :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have hCle : C₁₄ ≤ max C₀ (5 * (C' * D)) := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨c', max C₀ (5 * (C' * D)), hle₁, hCle, hb.mono hc'₀ hle₁ hCle, ?_⟩
  intro C hL heMc hM₂ t n ℓ Q X hX ε hε h16 h5 V hV σ η F hF
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have h7 : (C.M : ℝ) ^ 7 * ε ≤ 5 * c' :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le).trans h16
  have h6 : (C.M : ℝ) ^ 6 * ε ≤ (C.M : ℝ) ^ 7 * ε :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le
  have hprop := (hb.property C hL heMc hM₂ (TransportRule.ofRetained C.toScales hr hG t) n ℓ Q X hX
    ε hε (h16.trans (by linarith)) (h5.trans (by linarith)) V hV).mono
      (εb' := C₀ * (C.M : ℝ) ^ 7 * ε / 5) (by gcongr; exact le_max_left _ _)
  have hx : 0 ≤ (C.M : ℝ) ^ 7 * ε := by positivity
  have hsum : K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε + C₀ * (C.M : ℝ) ^ 7 * ε / 5 ≤
      D * ((C.M : ℝ) ^ 7 * ε) := by
    have := mul_le_mul_of_nonneg_left h6 (zero_le_one.trans hB)
    rw [hD]
    linarith
  refine (H C hL eMc heMc hM₂ hMc t n ℓ.ord_le _ _ hX.isFreeDataRegion _ V _ _ _ hprop ?_
    (by positivity) (by positivity) ?_ σ η F hF _ hX.distGE_reducedRegion_self).mono ?_
  · nlinarith
  · exact hsum.trans (by nlinarith)
  · refine (mul_le_mul_of_nonneg_left hsum (zero_le_one.trans hC')).trans ?_
    have := mul_le_mul_of_nonneg_right (le_max_right C₀ (5 * (C' * D))) hx
    linarith

end CoreLean.WilsonLoop
