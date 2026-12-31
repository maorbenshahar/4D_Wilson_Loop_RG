module

public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.ProductionConstant

/-!
# The thresholds of the constants of the class — [WL] `app:constants`(b)

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `app:constants`, group (b)
of the derived constants) fixes the constants of the inductive class in an order: first the rates
(the reserve `ν`, `c_att`, `c'_*`, `ν_×`, `c_𝖿`, …), each bounded above in terms of the earlier
constants, then the amplitudes (`C_lt`, `C_χ`, `C_{S'}`, `C_cr`, `C_𝐑`, `C^𝐑_cr`, …), each
bounded below in terms of the rates and of the representations through `c_𝒞`, and nondecreasing
in `c_𝒞`.  Each step of the proof of `thm:inductive-step` asks some of these bounds.  This file
collects them as *thresholds* which can be raised step by step: a cap on every rate, a lower bound
on the constants `C_fam`, `C_□` fixed before `c_𝒞`, and, for every amplitude, a lower bound which is
a function of the rates and nondecreasing in `c_𝒞`.  Two families of thresholds have a common
refinement (their supremum), and every family is met by constants which are nondecreasing in
`c_𝒞`.

## Main definitions

* `ClassRates`: the constants of the class fixed before `c_𝒞`: those of `DressedLoopConstants`, the
  rate `c_τ` of the small parameters and the rates of the remainders.
* `DressedRunConstants.rates`: the rates of constants of the class.
* `InductiveAmplitude`: the names of the amplitudes which the thresholds bound below.
* `InductiveThresholds`: caps on the rates, lower bounds on `C_fam`, `C_□`, and a threshold for
  each amplitude, as a function of the rates nondecreasing in `c_𝒞`; with its order and supremum.
* `DressedRunConstants.IsInductiveChoice`: constants of the class meet the thresholds at `c_𝒞`,
  with the relations of `app:constants`(b) among the amplitudes.
* `InductiveThresholds.toConstants`: the constants which meet the thresholds with equality.

## Main statements

* `DressedRunConstants.IsInductiveChoice.anti`: constants which meet larger thresholds meet
  smaller ones.
* `InductiveThresholds.isInductiveChoice_toConstants`,
  `InductiveThresholds.monotone_toConstants`: the constants of `toConstants` meet the thresholds
  and are nondecreasing in `c_𝒞` (`DressedRunConstants.AmplitudeLE`).

## Implementation notes

The thresholds of the amplitudes are functions of the rates, since the estimates of a step read
the rates both in their hypotheses (the class at the step `n`) and in their conclusions (the class
at the step `n + 1`): a smaller reserve `ν` weakens the hypotheses, and asks larger amplitudes (for
instance the constant `Ĉ` of `eq:generation-constant` grows as `ν` decreases).  The relations which
read the amplitudes of the constants themselves (`C_cr ≥ C_{S'}`, `C_c ≥ 1 + 2(1 + Ĉ) C_{S'}`, …)
are fields of `DressedRunConstants.IsInductiveChoice`.

## References

* [WL] `app:constants`(b), `app:conditions`, `eq:size-constant`, `eq:sup-constant`,
  `eq:generation-constant`, `thm:flat-part`, `prop:new-deviation`, `lem:cross-wrapping`(i).
* Supplement `S-prop:operation-groups`(iv).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The rates -/

/-- **The constants of the class fixed before `c_𝒞`** ([WL] `app:constants`(b)): those of
`DressedLoopConstants` (the reserve `ν`, the rates `c_att`, `c'_*`, the constants `c_𝖿`, `c_F`,
`β_d` of the space of the step, and `C_fam`, `C_□`), the rate `c_τ` of the small parameters
(`eq:class-parameters`) and the rates `c^T_E`, `c^Z`, `ν_×`, `c^R_E`, `c_⋆` of the remainders
(`eq:step-remainder`).  The constants of the class which may grow with `c_𝒞` are functions of
these (`InductiveThresholds`). -/
structure ClassRates (Λ : ℝ) extends DressedLoopConstants Λ where
  /-- `c_τ`. -/
  cτ : ℝ
  /-- `c^T_E`. -/
  cET : ℝ
  /-- `c^Z`. -/
  cZ : ℝ
  /-- `ν_×`. -/
  νx : ℝ
  /-- `c^R_E`. -/
  cER : ℝ
  /-- `c_⋆`. -/
  cstar : ℝ

/-- **The rates of constants of the class**: the constants which `DressedRunConstants.AmplitudeLE`
keeps fixed. -/
def DressedRunConstants.rates {Λ A₁ p₀ : ℝ} (c : DressedRunConstants Λ A₁ p₀) : ClassRates Λ where
  toDressedLoopConstants := c.toDressedLoopConstants
  cτ := c.params.cτ
  cET := c.remainder.cET
  cZ := c.remainder.cZ
  νx := c.remainder.νx
  cER := c.remainder.cER
  cstar := c.remainder.cstar

/-- **The rates of the class** which the thresholds bound above (`InductiveThresholds.caps`). -/
inductive InductiveRate
  | ν | catt | cmark | cf | cF | βd | cτ | cET | cZ | νx | cER | cstar

/-- **The rate of a name.** -/
def ClassRates.rate {Λ : ℝ} (r : ClassRates Λ) : InductiveRate → ℝ
  | .ν => r.ν
  | .catt => r.catt
  | .cmark => r.cmark
  | .cf => r.cf
  | .cF => r.cF
  | .βd => r.βd
  | .cτ => r.cτ
  | .cET => r.cET
  | .cZ => r.cZ
  | .νx => r.νx
  | .cER => r.cER
  | .cstar => r.cstar

/-! ### The amplitudes -/

/-- **The amplitudes of the class which grow with `c_𝒞`** ([WL] `app:constants`(b)), each bounded
below by a threshold (`InductiveThresholds.amplitude`). -/
inductive InductiveAmplitude
  /-- `C_α` of `prop:rooted-sums`, which gives `C_{S'}` by `eq:size-constant`. -/
  | sizeAlpha
  /-- `Ĉ` of `eq:generation-constant`, which gives `C_c` by `eq:sup-constant`. -/
  | generation
  /-- `C_new / C_{S'} = 4 C_g / c_an` of `prop:new-deviation`, which gives `C_χ = 2 C_new`. -/
  | newRatio
  /-- `C_𝐑` of Supplement `S-prop:operation-groups`(iv), which gives `C^𝐑_cr ≥ 2 C_𝐑`. -/
  | operation
  /-- `C_ζ` of `thm:flat-part`, which gives `C^𝒦_E = 2 C_{S'} + 2 C_ζ`. -/
  | zeta
  /-- `C_lt` of `eq:scalar-bounds`. -/
  | localTerm
  /-- The constant `C` of the attached term `C ρ̂_k e^{-c_att d_k(𝔫)/M}` of `eq:insertion-bound`. -/
  | attached
  /-- The constant `C` of the marks term `C ρ_{t,k} 𝔪_k(𝔫)` of `eq:insertion-bound`. -/
  | mark
  /-- `C̄_Z` of `eq:torus-limit`. -/
  | torus
  /-- `C^R_E` of `prop:r-flat-part`. -/
  | rRemainder
  /-- `C^{𝐑×}_E` of `prop:r-flat-part`. -/
  | rCross
  /-- `C_τ` of `eq:class-parameters`. -/
  | tau
  /-- `C_ρ` of `eq:class-parameters`. -/
  | rho
  /-- `C_t` of `eq:class-parameters`. -/
  | rhoT
  /-- The constant of `ρ̂_k = C ρ_k` (`def:dressed-loop`(ii)). -/
  | rhoHat
  /-- The constant of `τ̂_k² = max(τ_k², C ρ̂_k)` (`eq:scalar-bounds`). -/
  | tauHat

/-! ### The thresholds -/

/-- **Thresholds of the constants of the class** ([WL] `app:constants`(b), `app:conditions`): caps
`caps` on the rates (the conditions of `app:conditions` which bound a rate above), lower bounds
`caps.Cfam`, `caps.Cblock` on `C_fam` and `C_□`, and for each amplitude `a` a lower bound
`amplitude a r` as a function of the rates `r`, nondecreasing in `c_𝒞`.  The caps form rates of the
class, and satisfy the relations `ν_× ≤ min(ν_e, ν/(2u_⋆))` and `c_att ≤ ν/(14 C_box u_⋆)` of
`app:constants`(b) (upstream issue #111). -/
structure InductiveThresholds (Λ : ℝ) where
  /-- The caps on the rates, and the lower bounds `C_fam`, `C_□`. -/
  caps : ClassRates Λ
  cτ_pos : 0 < caps.cτ
  cET_pos : 0 < caps.cET
  cZ_pos : 0 < caps.cZ
  νx_pos : 0 < caps.νx
  cER_pos : 0 < caps.cER
  cstar_pos : 0 < caps.cstar
  νx_le : caps.νx ≤ extentRate caps.ν Λ
  νx_le_unit : caps.νx ≤ caps.ν / (2 * unitConstant Λ)
  catt_le_unit : caps.catt ≤ caps.ν / (14 * boxConstant * unitConstant Λ)
  /-- The threshold of each amplitude, as a function of the rates, nondecreasing in `c_𝒞`. -/
  amplitude : InductiveAmplitude → ClassRates Λ → ℝ →o ℝ

namespace InductiveThresholds

variable {Λ : ℝ}

/-- **The order of the thresholds**: `T ≤ T'` if `T'` asks more: its caps on the rates are at most
those of `T`, and its lower bounds on `C_fam`, `C_□` and its thresholds of the amplitudes are at
least those of `T`. -/
structure Le (T T' : InductiveThresholds Λ) : Prop where
  rate_le : ∀ i, T'.caps.rate i ≤ T.caps.rate i
  Cfam_le : T.caps.Cfam ≤ T'.caps.Cfam
  Cblock_le : T.caps.Cblock ≤ T'.caps.Cblock
  amplitude_le : T.amplitude ≤ T'.amplitude

instance : Preorder (InductiveThresholds Λ) where
  le := Le
  le_refl _ :=
    { rate_le _ := le_rfl, Cfam_le := le_rfl, Cblock_le := le_rfl, amplitude_le := le_rfl }
  le_trans _ _ _ h h' :=
    { rate_le i := (h'.rate_le i).trans (h.rate_le i), Cfam_le := h.Cfam_le.trans h'.Cfam_le,
      Cblock_le := h.Cblock_le.trans h'.Cblock_le,
      amplitude_le := h.amplitude_le.trans h'.amplitude_le }

theorem le_def {T T' : InductiveThresholds Λ} : T ≤ T' ↔ T.Le T' :=
  Iff.rfl

/-- From `x ≤ f y` and `x' ≤ f y'` follows `min x x' ≤ f (min y y')`: the relations among the caps
survive the minimum. -/
theorem min_le_apply_min {f : ℝ → ℝ} {x x' y y' : ℝ} (h : x ≤ f y) (h' : x' ≤ f y') :
    min x x' ≤ f (min y y') := by
  rcases le_total y y' with hy | hy
  · rw [min_eq_left hy]
    exact (min_le_left _ _).trans h
  · rw [min_eq_right hy]
    exact (min_le_right _ _).trans h'

/-- **The common refinement of two thresholds**: the smaller caps, the larger lower bounds and the
larger thresholds of the amplitudes. -/
instance : Max (InductiveThresholds Λ) where
  max T T' :=
    { caps :=
        { ν := min T.caps.ν T'.caps.ν
          ν_pos := lt_min T.caps.ν_pos T'.caps.ν_pos
          ν_le_one := (min_le_left _ _).trans T.caps.ν_le_one
          catt := min T.caps.catt T'.caps.catt
          catt_pos := lt_min T.caps.catt_pos T'.caps.catt_pos
          catt_le := min_le_apply_min (f := (extentRate · Λ / 8)) T.caps.catt_le T'.caps.catt_le
          cmark := min T.caps.cmark T'.caps.cmark
          cmark_pos := lt_min T.caps.cmark_pos T'.caps.cmark_pos
          cmark_le := min_le_apply_min (f := (extentRate · Λ / 4)) T.caps.cmark_le
            T'.caps.cmark_le
          cf := min T.caps.cf T'.caps.cf
          cf_pos := lt_min T.caps.cf_pos T'.caps.cf_pos
          cF := min T.caps.cF T'.caps.cF
          cF_pos := lt_min T.caps.cF_pos T'.caps.cF_pos
          cF_le_one := (min_le_left _ _).trans T.caps.cF_le_one
          βd := min T.caps.βd T'.caps.βd
          βd_pos := lt_min T.caps.βd_pos T'.caps.βd_pos
          βd_lt_one := (min_le_left _ _).trans_lt T.caps.βd_lt_one
          Cfam := max T.caps.Cfam T'.caps.Cfam
          Cfam_nonneg := T.caps.Cfam_nonneg.trans (le_max_left _ _)
          Cblock := max T.caps.Cblock T'.caps.Cblock
          Cblock_nonneg := T.caps.Cblock_nonneg.trans (le_max_left _ _)
          cτ := min T.caps.cτ T'.caps.cτ
          cET := min T.caps.cET T'.caps.cET
          cZ := min T.caps.cZ T'.caps.cZ
          νx := min T.caps.νx T'.caps.νx
          cER := min T.caps.cER T'.caps.cER
          cstar := min T.caps.cstar T'.caps.cstar }
      cτ_pos := lt_min T.cτ_pos T'.cτ_pos
      cET_pos := lt_min T.cET_pos T'.cET_pos
      cZ_pos := lt_min T.cZ_pos T'.cZ_pos
      νx_pos := lt_min T.νx_pos T'.νx_pos
      cER_pos := lt_min T.cER_pos T'.cER_pos
      cstar_pos := lt_min T.cstar_pos T'.cstar_pos
      νx_le := min_le_apply_min (f := (extentRate · Λ)) T.νx_le T'.νx_le
      νx_le_unit := min_le_apply_min (f := (· / (2 * unitConstant Λ))) T.νx_le_unit T'.νx_le_unit
      catt_le_unit := min_le_apply_min (f := (· / (14 * boxConstant * unitConstant Λ)))
        T.catt_le_unit T'.catt_le_unit
      amplitude := T.amplitude ⊔ T'.amplitude }

theorem le_sup_left (T T' : InductiveThresholds Λ) : T ≤ T ⊔ T' :=
  { rate_le i := by cases i <;> exact min_le_left _ _
    Cfam_le := le_max_left _ _
    Cblock_le := le_max_left _ _
    amplitude_le := (_root_.le_sup_left : T.amplitude ≤ T.amplitude ⊔ T'.amplitude) }

theorem le_sup_right (T T' : InductiveThresholds Λ) : T' ≤ T ⊔ T' :=
  { rate_le i := by cases i <;> exact min_le_right _ _
    Cfam_le := le_max_right _ _
    Cblock_le := le_max_right _ _
    amplitude_le := (_root_.le_sup_right : T'.amplitude ≤ T.amplitude ⊔ T'.amplitude) }

end InductiveThresholds

/-! ### Constants which meet the thresholds -/

/-- **The production constant grows with `C_α`** ([WL] `eq:size-constant`), for `ν ≥ 0`. -/
theorem monotone_productionConstant {ν : ℝ} (β₀ : ℝ) (hν : 0 ≤ ν) :
    Monotone (productionConstant ν β₀) := fun _ _ h ↦ by
  unfold productionConstant
  have : 0 ≤ (1 + β₀) ^ 6 := by positivity
  gcongr

namespace DressedRunConstants

variable {Λ A₁ p₀ : ℝ}

/-- **Constants of the class meet thresholds at `c_𝒞 = x`** ([WL] `app:constants`(b), in its
order), for the constant `β₀` of the construction:
* the rates are at most their caps, and `C_fam`, `C_□` at least their lower bounds; the relations
  `ν_× ≤ ν/(2 u_⋆)` and `c_att ≤ ν/(14 C_box u_⋆)` of `app:constants`(b) hold (upstream issue #111;
  `ν_× ≤ ν_e` and `c_att ≤ ν_e/8` are fields of the constants);
* the constants of the small parameters (`eq:class-parameters`), `C_lt`, and the constants of the
  attached and the marks terms of `eq:insertion-bound` are at least their thresholds;
* `C_{S'} ≥ (6 e^{2ν}/ν)(1 + β₀)⁶ C_α` (`eq:size-constant`), `C_cr ≥ C_{S'}`,
  `C^𝒦_E ≥ 2 C_{S'} + 2 C_ζ` (`thm:flat-part`), `C_c ≥ 1 + 2(1 + Ĉ) C_{S'}` (`eq:sup-constant`) and
  `C_χ ≥ 2 C_new = 2 (4 C_g/c_an) C_{S'}` (`prop:new-deviation`, after `eq:new-tail`);
* `C^𝐑_cr ≥ 2 C_𝐑` (Supplement `S-prop:operation-groups`(iv), `lem:cross-wrapping`(i); upstream
  issue #92), and `C̄_Z`, `C^R_E`, `C^{𝐑×}_E` are at least their thresholds (`eq:torus-limit`,
  `prop:r-flat-part`).

The thresholds of the amplitudes are read at the rates of the constants.  [WL] defines `C_{S'}`,
`C^𝒦_E`, `C_c`, `C_χ` by these formulas; larger constants give weaker bounds. -/
structure IsInductiveChoice (c : DressedRunConstants Λ A₁ p₀) (β₀ : ℝ)
    (T : InductiveThresholds Λ) (x : ℝ) : Prop where
  rate_le : ∀ i, c.rates.rate i ≤ T.caps.rate i
  νx_le_unit : c.remainder.νx ≤ c.ν / (2 * unitConstant Λ)
  catt_le_unit : c.catt ≤ c.ν / (14 * boxConstant * unitConstant Λ)
  Cfam_le : T.caps.Cfam ≤ c.Cfam
  Cblock_le : T.caps.Cblock ≤ c.Cblock
  Cτ_le : T.amplitude .tau c.rates x ≤ c.params.Cτ
  Cρ_le : T.amplitude .rho c.rates x ≤ c.params.Cρ
  Ct_le : T.amplitude .rhoT c.rates x ≤ c.params.Ct
  Cρhat_le : T.amplitude .rhoHat c.rates x ≤ c.params.Cρhat
  Cτhat_le : T.amplitude .tauHat c.rates x ≤ c.params.Cτhat
  Clt_le : T.amplitude .localTerm c.rates x ≤ c.Clt
  Catt_le : T.amplitude .attached c.rates x ≤ c.Catt
  Cmark_le : T.amplitude .mark c.rates x ≤ c.Cmark
  productionConstant_le : productionConstant c.ν β₀ (T.amplitude .sizeAlpha c.rates x) ≤ c.CS'
  CS'_le_Ccr : c.CS' ≤ c.remainder.Ccr
  CEK_le : 2 * c.CS' + 2 * T.amplitude .zeta c.rates x ≤ c.remainder.CEK
  Cc_le : 1 + 2 * (1 + T.amplitude .generation c.rates x) * c.CS' ≤ c.Cc
  Cχ_le : 2 * T.amplitude .newRatio c.rates x * c.CS' ≤ c.Cχ
  CRcr_le : 2 * T.amplitude .operation c.rates x ≤ c.CRcr
  CZ_le : T.amplitude .torus c.rates x ≤ c.remainder.CZ
  CER_le : T.amplitude .rRemainder c.rates x ≤ c.remainder.CER
  CERx_le : T.amplitude .rCross c.rates x ≤ c.remainder.CERx

/-- **Constants which meet larger thresholds meet smaller ones.** -/
theorem IsInductiveChoice.anti {c : DressedRunConstants Λ A₁ p₀} {β₀ : ℝ}
    {T T' : InductiveThresholds Λ} {x : ℝ} (hT : T ≤ T') (h : c.IsInductiveChoice β₀ T' x) :
    c.IsInductiveChoice β₀ T x where
  rate_le i := (h.rate_le i).trans (hT.rate_le i)
  νx_le_unit := h.νx_le_unit
  catt_le_unit := h.catt_le_unit
  Cfam_le := hT.Cfam_le.trans h.Cfam_le
  Cblock_le := hT.Cblock_le.trans h.Cblock_le
  Cτ_le := (hT.amplitude_le _ _ x).trans h.Cτ_le
  Cρ_le := (hT.amplitude_le _ _ x).trans h.Cρ_le
  Ct_le := (hT.amplitude_le _ _ x).trans h.Ct_le
  Cρhat_le := (hT.amplitude_le _ _ x).trans h.Cρhat_le
  Cτhat_le := (hT.amplitude_le _ _ x).trans h.Cτhat_le
  Clt_le := (hT.amplitude_le _ _ x).trans h.Clt_le
  Catt_le := (hT.amplitude_le _ _ x).trans h.Catt_le
  Cmark_le := (hT.amplitude_le _ _ x).trans h.Cmark_le
  productionConstant_le :=
    (monotone_productionConstant β₀ c.ν_pos.le (hT.amplitude_le _ _ x)).trans
      h.productionConstant_le
  CS'_le_Ccr := h.CS'_le_Ccr
  CEK_le := by
    have := hT.amplitude_le .zeta c.rates x
    exact le_trans (by gcongr) h.CEK_le
  Cc_le := by
    have := hT.amplitude_le .generation c.rates x
    have := c.CS'_nonneg
    exact le_trans (by gcongr) h.Cc_le
  Cχ_le := by
    have := hT.amplitude_le .newRatio c.rates x
    have := c.CS'_nonneg
    exact le_trans (by gcongr) h.Cχ_le
  CRcr_le := le_trans (by gcongr; exact hT.amplitude_le .operation c.rates x) h.CRcr_le
  CZ_le := (hT.amplitude_le _ _ x).trans h.CZ_le
  CER_le := (hT.amplitude_le _ _ x).trans h.CER_le
  CERx_le := (hT.amplitude_le _ _ x).trans h.CERx_le

end DressedRunConstants

namespace InductiveThresholds

variable {Λ : ℝ} (T : InductiveThresholds Λ)

/-- **The threshold of an amplitude at the caps**, made nonnegative: `max(T_a(caps, x), 0)`. -/
def amplitudeAt (a : InductiveAmplitude) (x : ℝ) : ℝ :=
  max (T.amplitude a T.caps x) 0

theorem amplitudeAt_nonneg (a : InductiveAmplitude) (x : ℝ) : 0 ≤ T.amplitudeAt a x :=
  le_max_right _ _

theorem le_amplitudeAt (a : InductiveAmplitude) (x : ℝ) :
    T.amplitude a T.caps x ≤ T.amplitudeAt a x :=
  le_max_left _ _

theorem monotone_amplitudeAt (a : InductiveAmplitude) : Monotone (T.amplitudeAt a) :=
  fun _ _ h ↦ max_le_max ((T.amplitude a T.caps).monotone h) le_rfl

/-- **The production constant of the thresholds** `C_{S'} = (6 e^{2ν}/ν)(1 + β₀)⁶ C_α`
([WL] `eq:size-constant`), at the cap of `ν` and the threshold of `C_α`. -/
def productionAt (β₀ x : ℝ) : ℝ :=
  productionConstant T.caps.ν β₀ (T.amplitudeAt .sizeAlpha x)

theorem productionAt_nonneg (β₀ x : ℝ) : 0 ≤ T.productionAt β₀ x :=
  productionConstant_nonneg β₀ T.caps.ν_pos.le (T.amplitudeAt_nonneg _ x)

theorem monotone_productionAt (β₀ : ℝ) : Monotone (T.productionAt β₀) :=
  (monotone_productionConstant β₀ T.caps.ν_pos.le).comp (T.monotone_amplitudeAt _)

variable {A₁ p₀ : ℝ}

/-- **The constants which meet the thresholds** ([WL] `app:constants`(b)): the rates are the caps,
and every amplitude is its threshold at the caps, or the formula of `app:constants`(b) in the
constants before it (`C_{S'}` by `eq:size-constant`, `C_cr = C_{S'}`, `C^𝒦_E = 2 C_{S'} + 2 C_ζ`,
`C_c = 1 + 2(1 + Ĉ) C_{S'}`, `C_χ = 2 (4 C_g/c_an) C_{S'}`, `C^𝐑_cr = 2 C_𝐑`). -/
def toConstants (β₀ x : ℝ) : DressedRunConstants Λ A₁ p₀ where
  toDressedLoopConstants := T.caps.toDressedLoopConstants
  params :=
    { Cτ := T.amplitudeAt .tau x
      cτ := T.caps.cτ
      Cρ := T.amplitudeAt .rho x
      Ct := T.amplitudeAt .rhoT x
      Cρhat := T.amplitudeAt .rhoHat x
      Cτhat := T.amplitudeAt .tauHat x
      Cτ_nonneg := T.amplitudeAt_nonneg _ x
      cτ_pos := T.cτ_pos
      Cρ_nonneg := T.amplitudeAt_nonneg _ x
      Ct_nonneg := T.amplitudeAt_nonneg _ x
      Cρhat_nonneg := T.amplitudeAt_nonneg _ x
      Cτhat_nonneg := T.amplitudeAt_nonneg _ x }
  remainder :=
    { CEK := 2 * T.productionAt β₀ x + 2 * T.amplitudeAt .zeta x
      cET := T.caps.cET
      CZ := T.amplitudeAt .torus x
      cZ := T.caps.cZ
      Ccr := T.productionAt β₀ x
      νx := T.caps.νx
      CER := T.amplitudeAt .rRemainder x
      cER := T.caps.cER
      CERx := T.amplitudeAt .rCross x
      cstar := T.caps.cstar
      CEK_nonneg := add_nonneg (mul_nonneg zero_le_two (T.productionAt_nonneg β₀ x))
        (mul_nonneg zero_le_two (T.amplitudeAt_nonneg _ x))
      CZ_nonneg := T.amplitudeAt_nonneg _ x
      Ccr_nonneg := T.productionAt_nonneg β₀ x
      CER_nonneg := T.amplitudeAt_nonneg _ x
      CERx_nonneg := T.amplitudeAt_nonneg _ x
      cET_pos := T.cET_pos
      cZ_pos := T.cZ_pos
      νx_pos := T.νx_pos
      cER_pos := T.cER_pos
      cstar_pos := T.cstar_pos }
  νx_le := T.νx_le
  Clt := T.amplitudeAt .localTerm x
  Clt_nonneg := T.amplitudeAt_nonneg _ x
  Cχ := 2 * T.amplitudeAt .newRatio x * T.productionAt β₀ x
  Cχ_nonneg :=
    mul_nonneg (mul_nonneg zero_le_two (T.amplitudeAt_nonneg _ x)) (T.productionAt_nonneg β₀ x)
  Catt := T.amplitudeAt .attached x
  Catt_nonneg := T.amplitudeAt_nonneg _ x
  Cmark := T.amplitudeAt .mark x
  Cmark_nonneg := T.amplitudeAt_nonneg _ x
  CS' := T.productionAt β₀ x
  CS'_nonneg := T.productionAt_nonneg β₀ x
  CRcr := 2 * T.amplitudeAt .operation x
  CRcr_nonneg := by have := T.amplitudeAt_nonneg .operation x; positivity
  Cc := 1 + 2 * (1 + T.amplitudeAt .generation x) * T.productionAt β₀ x
  Cc_nonneg := by
    have := T.productionAt_nonneg β₀ x
    have := T.amplitudeAt_nonneg .generation x
    positivity

@[simp]
theorem rates_toConstants (β₀ x : ℝ) : (T.toConstants β₀ x : DressedRunConstants Λ A₁ p₀).rates =
    T.caps :=
  rfl

/-- **The constants of `toConstants` meet the thresholds.** -/
theorem isInductiveChoice_toConstants (β₀ x : ℝ) :
    (T.toConstants β₀ x : DressedRunConstants Λ A₁ p₀).IsInductiveChoice β₀ T x where
  rate_le _ := le_rfl
  νx_le_unit := T.νx_le_unit
  catt_le_unit := T.catt_le_unit
  Cfam_le := le_rfl
  Cblock_le := le_rfl
  Cτ_le := T.le_amplitudeAt _ x
  Cρ_le := T.le_amplitudeAt _ x
  Ct_le := T.le_amplitudeAt _ x
  Cρhat_le := T.le_amplitudeAt _ x
  Cτhat_le := T.le_amplitudeAt _ x
  Clt_le := T.le_amplitudeAt _ x
  Catt_le := T.le_amplitudeAt _ x
  Cmark_le := T.le_amplitudeAt _ x
  productionConstant_le :=
    monotone_productionConstant β₀ T.caps.ν_pos.le (T.le_amplitudeAt _ x)
  CS'_le_Ccr := le_rfl
  CEK_le := add_le_add le_rfl (mul_le_mul_of_nonneg_left (T.le_amplitudeAt _ x) zero_le_two)
  Cc_le := add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (T.le_amplitudeAt _ x)) zero_le_two) (T.productionAt_nonneg β₀ x))
  Cχ_le := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (T.le_amplitudeAt _ x)
    zero_le_two) (T.productionAt_nonneg β₀ x)
  CRcr_le := mul_le_mul_of_nonneg_left (T.le_amplitudeAt _ x) zero_le_two
  CZ_le := T.le_amplitudeAt _ x
  CER_le := T.le_amplitudeAt _ x
  CERx_le := T.le_amplitudeAt _ x

/-- **The constants of `toConstants` are nondecreasing in `c_𝒞`** ([WL] `app:constants`(b):
"nondecreasing functions of `c_𝒞`"), for the order `DressedRunConstants.AmplitudeLE`: the rates do
not depend on `c_𝒞`, and the amplitudes grow with their thresholds. -/
theorem monotone_toConstants (β₀ : ℝ) :
    Monotone (T.toConstants β₀ : ℝ → DressedRunConstants Λ A₁ p₀) := fun x y hxy ↦ by
  have hS := T.monotone_productionAt β₀ hxy
  have hS0 := T.productionAt_nonneg β₀ x
  have hA (a) := T.monotone_amplitudeAt a hxy
  exact
    { toDressedLoopConstants_eq := rfl
      params_le :=
        { cτ_eq := rfl, Cτ_le := hA _, Cρ_le := hA _, Ct_le := hA _, Cρhat_le := hA _,
          Cτhat_le := hA _ }
      remainder_le :=
        { cET_eq := rfl, cZ_eq := rfl, νx_eq := rfl, cER_eq := rfl, cstar_eq := rfl,
          CEK_le := add_le_add (mul_le_mul_of_nonneg_left hS zero_le_two)
            (mul_le_mul_of_nonneg_left (hA _) zero_le_two)
          CZ_le := hA _, Ccr_le := hS, CER_le := hA _, CERx_le := hA _ }
      Clt_le := hA _
      Cχ_le := mul_le_mul (mul_le_mul_of_nonneg_left (hA _) zero_le_two) hS hS0
        (mul_nonneg zero_le_two (T.amplitudeAt_nonneg _ y))
      Catt_le := hA _
      Cmark_le := hA _
      CS'_le := hS
      CRcr_le := mul_le_mul_of_nonneg_left (hA _) zero_le_two
      Cc_le := add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hA _))
        zero_le_two) hS hS0
        (mul_nonneg zero_le_two (add_nonneg zero_le_one (T.amplitudeAt_nonneg _ y)))) }

end InductiveThresholds

end CoreLean.WilsonLoop
