module

public import CoreLean.WilsonLoop.Core.BoundaryLayerCutoff
public import CoreLean.WilsonLoop.Core.ChainSourceSum
public import CoreLean.WilsonLoop.Core.StepFieldPairs

/-!
# The moduli of the first differences of the fields of a link

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the proof of `prop:chain-excess`, "The sources of
the links": the steps which bound the sum `S(x) = n^β_𝒜(x) + e'_E(x)` of the sources of a link, with
the modulus `[𝒜]_β` of the first differences, by the sources of the chain.  They are statements on
one setting, or on two of which one is finer.

## Main statements

* `gradIncrement_reverse`: the increment of the first differences along the reversed path.
* `LocalisedSetting.unit_le_of_sc_le`, `LocalisedSetting.unit_restrict_le`: the fact (a), the
  numbers `N(c; x) + [c]_β(x)` in a smaller unit, and in the units of a finer setting.
* `LocalisedSetting.gradIncrement_le_unitHolder_right`: the increment between two sites of one layer
  by the modulus at the second one.
* `LocalisedSetting.unit_product_le`: the fact (d), the numbers of the field `𝒜` of a link with
  `e^{ia₀𝒜} = e^{ia₀c₁}e^{ia₀c₂}e^{ia₀c₃}`.
* `LocalisedSetting.IsFormBoundAt.unitHolder_le_of_sc_eq`: `[c]_β(x)` from the third condition of
  `eq:base`, at the sites where the spacing is the unit.
* `LocalisedSetting.IsCollarFlow.unitNorm_add_unitHolder_le_of_sc_eq`: `eq:link-field-holder` for
  the first link, `N(𝔶; x) + [𝔶]_β(x) ≤ 2C_fl m` at the sites where the spacing is the unit.
* `LocalisedSetting.linkSource_le`: the bound of `S(x)` by a majorant of its terms.

## Implementation notes

**The logarithm.**  The field `𝒜` of `lem:chain-link` is the logarithm of a product.  The
conclusions of the lemma, `IsChainLink`, bound it at the sites within `a₀` of the domain only, while
its modulus at a site next to the boundary of the domain reads it at the distance `a(x)`, on bonds
of `Y'^∼`. There the product determines `𝒜` if `a₀‖𝒜‖ ≤ 1/2`, which is a hypothesis of
`unit_product_le` at the bonds where the factors are near the identity
(`LocalisedSetting.IsLogMove`); for the field of a link it is `IsChainLink.isLogMove`.

## References

* Core `prop:chain-excess`, `eq:link-field-holder`, `eq:flow`, `eq:flow-holder-sources`,
  `eq:unit-norms`, `lem:product`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks LatticeKappa Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {G : GaugeGroup N} {S : Scales} {U : Config N S.size} {c : Form1 N S.size}
  {x z : Site S.size}

/-- **The increment of the first differences along the reversed path** is the same (Core,
`eq:unit-norms`), for a gauge field. -/
theorem gradIncrement_reverse (hU : IsGField G U) (γ : List (Bond S.size)) :
    gradIncrement U c z x (γ.map Bond.rev).reverse = gradIncrement U c x z γ := by
  refine Pi.norm_congr fun i ↦ ?_
  have h (M : Mat) : Ad (U.hol γ) (Ad (U.hol γ)⁻¹ M) = M := by
    simpa using Ad_inv_Ad (U.hol γ)⁻¹ M
  rw [hol_rev, ← norm_neg, neg_sub, ← G.opNorm_Ad (hU.hol_mem γ), Ad_sub, h]

namespace LocalisedSetting

variable {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {𝔖 : LocalisedSetting he R he' R'}
  {β m : ℝ}

/-- The sites at an `ℓ^∞`-distance of at most `2a(x) + 1` from `x` lie in `X`: then the numbers
`N(c; x)` and `[c]_β(x)` read `c` on the bonds of `X` only. -/
theorem isInnerSite_of_d1_le (hx : ∀ z, dinf x z ≤ 2 * S.L ^ 𝔖.D.toDomSeq.sc x + 1 → z ∈ 𝔖.X)
    {p : Site S.size} (hp : d1 x p ≤ S.L ^ 𝔖.D.toDomSeq.sc x) : IsInnerSite 𝔖.X p := by
  have h₀ := pow_pos S.L_pos (𝔖.D.toDomSeq.sc x)
  have h₁ := (dinf_le_d1 x p).trans hp
  have h₂ {q : Site S.size} {k : ℕ} (hq : dinf x q ≤ k) (μ : Fin 4) :
      dinf x (q + unit _ μ) ≤ k + 1 :=
    (dinf_triangle _ q _).trans (Nat.add_le_add hq (dinf_self_add_unit q μ))
  exact fun ν ↦ ⟨mem_bondsIn.2 ⟨hx _ (h₁.trans (by omega)), hx _ ((h₂ h₁ ν).trans (by omega))⟩,
    fun μ ↦ mem_bondsIn.2 ⟨hx _ ((h₂ h₁ μ).trans (by omega)),
      hx _ ((h₂ (h₂ h₁ μ) ν).trans (by omega))⟩⟩

/-- **The bounds near a site from its numbers**, for a site which need not lie in the domain: if
`N(c; x) + [c]_β(x) ≤ m`, then `N(c; ·) ≤ 5m` within `a(x)` of `x`. -/
theorem isUnitBoundAt_of_add_le (hU : IsGField G U) (hβ : 0 ≤ β)
    (hx : ∀ z, dinf x z ≤ 2 * S.L ^ 𝔖.D.toDomSeq.sc x + 1 → z ∈ 𝔖.X)
    (h : unitNorm U c (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U c x ≤ m) :
    IsUnitBoundAt S U c (𝔖.D.toDomSeq.sc x) (S.L ^ 𝔖.D.toDomSeq.sc x) β x (5 * m) m := by
  have h₀ := unitNorm_nonneg (U := U) (c := c) (x := x) (𝔖.D.spacingAt_pos x).le
  have h₁ : 0 ≤ 𝔖.unitHolder β U c x := unitHolder_nonneg
  have hxY : x ∈ (ofSeqOn 𝔖.D 𝔖.X).Y := mem_filter.2 ⟨hx x (by simp),
    fun z hz ↦ hx z (((dinf_comm x z).trans_le (𝔖.D.mem_unitCube.1 hz)).trans (Nat.le_succ _))⟩
  exact isUnitBoundAt_of_unitHolder_le (𝔖 := ofSeqOn 𝔖.D 𝔖.X) hU hβ hxY
    ((le_add_of_nonneg_right h₁).trans h) ((le_add_of_nonneg_left h₀).trans h)

/-- **The numbers of a field at a site in a smaller unit** (Core, the fact (a) of the proof of
`prop:chain-excess`): for a setting with a smaller unit at the site `x` and a smaller set of sites
with fields, two configurations which agree on this set, and a smaller exponent. -/
theorem unit_le_of_sc_le {f f' Q Q' : ℕ} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT}
    {𝔖' : LocalisedSetting hf Q hf' Q'} (hX : 𝔖'.X ⊆ 𝔖.X)
    (hsc : 𝔖'.D.toDomSeq.sc x ≤ 𝔖.D.toDomSeq.sc x) {U' : Config N S.size} {β' : ℝ}
    (hU : EqOnBondsIn 𝔖'.X U' U) (hβ₀ : 0 ≤ β') (hβ : β' ≤ β)
    (hx' : ∀ z, dinf x z ≤ 2 * S.L ^ 𝔖'.D.toDomSeq.sc x + 1 → z ∈ 𝔖'.X) :
    unitNorm U' c (𝔖'.D.spacingAt x) x + 𝔖'.unitHolder β' U' c x ≤
      unitNorm U c (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U c x := by
  have h₀ := isInnerSite_of_d1_le hx' (p := x) (by simp [d1_self])
  have ha : 𝔖'.D.spacingAt x ≤ 𝔖.D.spacingAt x := S.spacing_monotone hsc
  refine add_le_add ?_ ((unitHolder_le_iff unitHolder_nonneg).2 fun z hz γ hne hd hγ ↦ ?_)
  · rw [unitNorm_congr hU (mem_bondsIn.1 (h₀ 0).1).1 fun μ ↦ (mem_bondsIn.1 (h₀ μ).1).2]
    exact unitNorm_mono_unit (𝔖'.D.spacingAt_pos x).le ha
  rw [gradIncrement_congr (D := 𝔖'.D) hU (fun p hp ↦ hx' p (((dinf_comm x p).trans_le
    (𝔖'.D.mem_unitCube.1 hp)).trans (Nat.le_succ _))) hγ hd]
  have hg : 0 ≤ gradIncrement U c x z γ := norm_nonneg _
  calc _ ≤ 𝔖.D.spacingAt x ^ 2 * gradIncrement U c x z γ :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (𝔖'.D.spacingAt_pos x).le ha 2) hg
    _ ≤ _ := (gradIncrement_le_unitHolder (hX hz) hne (hd.trans
        (Nat.pow_le_pow_right S.L_pos hsc)) hγ).trans (mul_le_mul_of_nonneg_left
          (Scales.div_L_pow_rpow_le hsc hβ₀ hβ hd) unitHolder_nonneg)

/-- **The numbers of a field in the units of a finer setting** (Core, the fact (a) of the proof of
`prop:chain-excess`): for a setting whose sequence and whose set of sites with fields are smaller,
and the restrictions of one field to the two sets. -/
theorem unit_restrict_le {f f' Q Q' : ℕ} {hf : f ≤ S.mT} {hf' : f' ≤ S.mT}
    {𝔖' : LocalisedSetting hf Q hf' Q'} (hX : 𝔖'.X ⊆ 𝔖.X) (hΩ : ∀ i, 𝔖'.D.Ω i ⊆ 𝔖.D.Ω i)
    (V : GField G S.size) (c : Form1 N S.size) (hβ : 0 ≤ β)
    (hx' : ∀ z, dinf x z ≤ 2 * S.L ^ 𝔖'.D.toDomSeq.sc x + 1 → z ∈ 𝔖'.X) :
    unitNorm ((SupportField.restrict 𝔖'.X V).extend 1).toConfig c (𝔖'.D.spacingAt x) x +
        𝔖'.unitHolder β ((SupportField.restrict 𝔖'.X V).extend 1).toConfig c x ≤
      unitNorm ((SupportField.restrict 𝔖.X V).extend 1).toConfig c (𝔖.D.spacingAt x) x +
        𝔖.unitHolder β ((SupportField.restrict 𝔖.X V).extend 1).toConfig c x :=
  unit_le_of_sc_le hX ((𝔖.D.toDomSeq.mem_iff x _).1 (hΩ _ (𝔖'.D.toDomSeq.mem_sc x)))
    ((SupportField.eqOnBondsIn_toConfig_extend_restrict 𝔖'.X V 1).trans
      ((SupportField.eqOnBondsIn_toConfig_extend_restrict 𝔖.X V 1).mono hX).symm) hβ le_rfl hx'

/-- **The increment between two sites of one layer by the modulus at the second one** (Core,
`eq:unit-norms`): `a(x)²‖Ad_{U(γ)}(∇c)(z) - (∇c)(x)‖ ≤ [c]_β(z)(|z - x|₁/a(x))^β`, if `a(z) = a(x)`,
by the reversed path. -/
theorem gradIncrement_le_unitHolder_right (hU : IsGField G U) {γ : List (Bond S.size)}
    (hxX : x ∈ 𝔖.X) (hne : x ≠ z) (hsc : 𝔖.D.toDomSeq.sc z = 𝔖.D.toDomSeq.sc x)
    (hd : d1 x z ≤ S.L ^ 𝔖.D.toDomSeq.sc x) (hγ : IsShortest x z γ) :
    𝔖.D.spacingAt x ^ 2 * gradIncrement U c x z γ ≤
      𝔖.unitHolder β U c z * ((d1 x z : ℝ) / S.L ^ 𝔖.D.toDomSeq.sc x) ^ β := by
  have h := gradIncrement_le_unitHolder (U := U) (c := c) (β := β) hxX hne.symm
    (by rwa [d1_comm, hsc]) (isShortest_reverse hγ)
  rwa [gradIncrement_reverse hU, d1_comm, hsc, DomainSeq.spacingAt, hsc] at h

/-- **The numbers of the field of a link** (Core, the fact (d) of the proof of `prop:chain-excess`,
`lem:product`): if `e^{ia₀𝒜} = e^{ia₀c₁}e^{ia₀c₂}e^{ia₀c₃}` on the bonds of `Y'^∼`, with
`a₀‖𝒜‖ ≤ 1/2` where the `a₀‖c_i‖` are at most `1/2048`, and `N(c_i; x) + [c_i]_β(x) ≤ m_i` for small
`m_i`, then
`N(𝒜; x) + [𝒜]_β(x) ≤ 2070(m₁ + m₂ + m₃)`. -/
theorem unit_product_le {A c₁ c₂ c₃ : Form1 N S.size} {m₁ m₂ m₃ : ℝ} (hU : IsGField G U)
    (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1)
    (hx : ∀ z, dinf x z ≤ 2 * S.L ^ 𝔖.D.toDomSeq.sc x + 1 → z ∈ 𝔖.X)
    (hA : ∀ b ∈ bondsIn 𝔖.X, expU ((Complex.I * (S.spacing 0 : ℂ)) • A b.1 b.2) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • c₁ b.1 b.2) *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • c₂ b.1 b.2) *
          expU ((Complex.I * (S.spacing 0 : ℂ)) • c₃ b.1 b.2))
    (hA' : ∀ b ∈ bondsIn 𝔖.X, S.spacing 0 * ‖c₁ b.1 b.2‖ ≤ 1 / 2048 →
      S.spacing 0 * ‖c₂ b.1 b.2‖ ≤ 1 / 2048 → S.spacing 0 * ‖c₃ b.1 b.2‖ ≤ 1 / 2048 →
        S.spacing 0 * ‖A b.1 b.2‖ ≤ 1 / 2)
    (h₁ : unitNorm U c₁ (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U c₁ x ≤ m₁)
    (h₂ : unitNorm U c₂ (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U c₂ x ≤ m₂)
    (h₃ : unitNorm U c₃ (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U c₃ x ≤ m₃)
    (hm : m₁ + m₂ + m₃ ≤ 1 / 10240) :
    unitNorm U A (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U A x ≤ 2070 * (m₁ + m₂ + m₃) := by
  have hm₀ {c' : Form1 N S.size} {m' : ℝ}
      (h : unitNorm U c' (𝔖.D.spacingAt x) x + 𝔖.unitHolder β U c' x ≤ m') : 0 ≤ m' :=
    (add_nonneg (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le) unitHolder_nonneg).trans h
  have a₁ := hm₀ h₁
  have a₂ := hm₀ h₂
  have a₃ := hm₀ h₃
  have H₁ := isUnitBoundAt_of_add_le hU hβ₀ hx h₁
  have H₂ := isUnitBoundAt_of_add_le hU hβ₀ hx h₂
  have H₃ := isUnitBoundAt_of_add_le hU hβ₀ hx h₃
  have H₁₂ := H₁.movedForm hU le_rfl hβ₁ H₂ (by linarith)
  have H := H₁₂.movedForm hU le_rfl hβ₁ H₃ (by linarith)
  have hs {M : Mat} {m' : ℝ} (h : S.spacing (𝔖.D.toDomSeq.sc x) * ‖M‖ ≤ m') (hm' : m' ≤ 1 / 512) :
      S.spacing 0 * ‖M‖ < 1 / 4 :=
    (((mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg M)).trans
      h).trans hm').trans_lt (by norm_num)
  have q₁ : 5 * m₁ ≤ 1 / 512 := by linarith
  have q₂ : 5 * m₂ ≤ 1 / 512 := by linarith
  have q₃ : 5 * m₃ ≤ 1 / 512 := by linarith
  have q₁₂ : 2 * (5 * m₁ + 5 * m₂) ≤ 1 / 512 := by linarith
  have q : 2 * (2 * (5 * m₁ + 5 * m₂) + 5 * m₃) ≤ 1 / 512 := by linarith
  have hs' {M : Mat} {m' : ℝ} (h : S.spacing (𝔖.D.toDomSeq.sc x) * ‖M‖ ≤ 5 * m')
      (hm' : m' ≤ 1 / 10240) : S.spacing 0 * ‖M‖ ≤ 1 / 2048 :=
    ((mul_le_mul_of_nonneg_right (S.spacing_monotone (Nat.zero_le _)) (norm_nonneg M)).trans
      h).trans (by linarith)
  -- the logarithm is the form of the product
  have key {ν : Fin 4} {p : Site S.size} (hb : (ν, p) ∈ bondsIn 𝔖.X)
      (b₁ : S.spacing (𝔖.D.toDomSeq.sc x) * ‖c₁ ν p‖ ≤ 5 * m₁)
      (b₂ : S.spacing (𝔖.D.toDomSeq.sc x) * ‖c₂ ν p‖ ≤ 5 * m₂)
      (b₃ : S.spacing (𝔖.D.toDomSeq.sc x) * ‖c₃ ν p‖ ≤ 5 * m₃)
      (b₁₂ : S.spacing (𝔖.D.toDomSeq.sc x) * ‖movedForm (S.spacing 0) c₁ c₂ ν p‖ ≤
        2 * (5 * m₁ + 5 * m₂))
      (b₀ : S.spacing (𝔖.D.toDomSeq.sc x) *
        ‖movedForm (S.spacing 0) (movedForm (S.spacing 0) c₁ c₂) c₃ ν p‖ ≤
          2 * (2 * (5 * m₁ + 5 * m₂) + 5 * m₃)) :
      movedForm (S.spacing 0) (movedForm (S.spacing 0) c₁ c₂) c₃ ν p = A ν p := by
    refine eq_of_expU_I_smul_eq (S.spacing_pos 0) ((hs b₀ q).le.trans (by norm_num))
      (hA' (ν, p) hb (hs' b₁ (by linarith)) (hs' b₂ (by linarith)) (hs' b₃ (by linarith))) ?_
    rw [expU_movedForm (hs b₁₂ q₁₂) (hs b₃ q₃), expU_movedForm (hs b₁ q₁) (hs b₂ q₂)]
    exact (hA (ν, p) hb).symm
  have H' := H.congr_form (c' := A) fun p hp ν ↦ by
    have hb := isInnerSite_of_d1_le hx hp ν
    have b₁ := H₁.mul_norm_le hU hp ν
    have b₂ := H₂.mul_norm_le hU hp ν
    have b₃ := H₃.mul_norm_le hU hp ν
    have b₁₂ := H₁₂.mul_norm_le hU hp ν
    have b₀ := H.mul_norm_le hU hp ν
    exact ⟨key hb.1 b₁.1 b₂.1 b₃.1 b₁₂.1 b₀.1, fun μ ↦
      key (hb.2 μ) (b₁.2 μ) (b₂.2 μ) (b₃.2 μ) (b₁₂.2 μ) (b₀.2 μ)⟩
  obtain ⟨r₁, r₂⟩ := H'.unitNorm_le_and_unitHolder_le (𝔖 := 𝔖) (by positivity) rfl
  exact (add_le_add r₁ r₂).trans (by linarith)

/-- **The modulus of the first differences in the unit** (Core, the proof of `prop:chain-excess`):
at a site `x` where the spacing of the localised sequence is the unit, the second part of
`IsFormBoundAt`, whose exponent `(1 + β_d)/2` is at least `β`, bounds `[c]_β(x)`. -/
theorem IsFormBoundAt.unitHolder_le_of_sc_eq {βd : ℝ} {U : Config N S.size} {c : Form1 N S.size}
    {x : Site S.size} {τ : ℝ} (h : 𝔖.IsFormBoundAt βd U c x x τ) (hβ₀ : 0 ≤ β)
    (hβ : β ≤ (1 + βd) / 2) (hsc : 𝔖.D'.toDomSeq.sc x = 𝔖.D.toDomSeq.sc x) :
    𝔖.unitHolder β U c x ≤ τ := by
  have h₀ := (unitNorm_nonneg (𝔖.D.spacingAt_pos x).le).trans h.1
  refine (unitHolder_le_iff h₀).2 fun z hz γ _ hd hγ ↦ ?_
  have h := h.2 z hz γ hγ (hsc ▸ hd)
  rw [DomainSeq.spacingAt, DomainSeq.spacingAt, hsc, ← sq] at h
  exact h.trans (mul_le_mul_of_nonneg_left (Scales.div_L_pow_rpow_le le_rfl hβ₀ hβ hd) h₀)

section Flow

variable [NeZero N] [NeZero R'] {hG : G.LieInput} {ν : FlowNumbers} {Cfl cg : ℝ}
  {Cβ : ℝ → ℝ} {V : SupportField G 𝔖.X} {Z : MinimiserCentre G S} {t τ₀ : ℝ} {I : FlowArgument N S}
  {y : Form1 N S.size} {g : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **`eq:link-field-holder` for the first link** (Core, the proof of `prop:chain-excess`): at a
site `x` where the spacing of the localised sequence is the unit, the second part of the bound
`eq:flow`, whose exponent `(1 + β_d)/2` is at least `β`, bounds the modulus of the first differences
in the unit.  So `N(𝔶; x) + [𝔶]_β(x) ≤ 2C_fl m`, if `n_𝒜(x) + e_E(x) ≤ m`; no modulus of `𝒜` enters.
-/ theorem IsCollarFlow.unitNorm_add_unitHolder_le_of_sc_eq
    (h : 𝔖.IsCollarFlow hG ν Cfl cg Cβ V Z t τ₀ I y g) (hCfl : 0 ≤ Cfl) (hβ₀ : 0 ≤ β)
    (hβ : β ≤ (1 + ν.βd) / 2) (hx : x ∈ 𝔖.Y) (hsc : 𝔖.D'.toDomSeq.sc x = 𝔖.D.toDomSeq.sc x)
    (hm : 𝔖.weightedUnitNorm ν.rate (V.extend 1).toConfig I.move x +
      𝔖.dataNorm ν.rate I.exponent x ≤ m) :
    unitNorm (V.extend 1).toConfig y (𝔖.D.spacingAt x) x +
      𝔖.unitHolder β (V.extend 1).toConfig y x ≤ 2 * Cfl * m := by
  have h := (h.isFormBoundAt x hx).mono (mul_le_mul_of_nonneg_left hm hCfl)
  linarith only [h.1, h.unitHolder_le_of_sc_eq hβ₀ hβ hsc]

omit [NeZero N] in
/-- **The sum of the sources of a link by a majorant** (Core, the proof of `prop:chain-excess`, the
fact (b)): let `F ≥ 0` grow at most like the weights of the suprema `eq:flow-holder-sources`,
`e^{-½δ d'(x, y)}F(y) ≤ F(x)`, let `N(𝒜; y) + [𝒜]_β(y) ≤ aF(y)` at the sites of `Y'^+`, and
`n_𝒜 + e_E ≤ bF` on `Y'`.  Then `S(x) ≤ (a + b)F(x)`.  The number `‖E(c)‖` is one of the terms of
`e_E(c_-)`, so that the rate `δ` of `e_E` is no loss. -/
theorem linkSource_le {δ a b : ℝ} {A : Form1 N S.size} {E : LayerValues Mat S}
    {F : Site S.size → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hF₀ : ∀ y, 0 ≤ F y)
    (hF : ∀ x y, Real.exp (-(δ / 2) * 𝔖.D'.siteDist x y) * F y ≤ F x)
    (hA : ∀ y ∈ 𝔖.plusSites, unitNorm U A (𝔖.D.spacingAt y) y + 𝔖.unitHolder β U A y ≤ a * F y)
    (hE : ∀ y ∈ 𝔖.Y, 𝔖.weightedUnitNorm δ U A y + 𝔖.dataNorm δ E y ≤ b * F y) (x : Site S.size) :
    𝔖.linkSource δ β U A E x ≤ (a + b) * F x := by
  have key {t c : ℝ} (hc : 0 ≤ c) {y : Site S.size} (ht : t ≤ c * F y) :
      Real.exp (-(δ / 2) * 𝔖.D'.siteDist x y) * t ≤ c * F x := by
    refine (mul_le_mul_of_nonneg_left ht (Real.exp_nonneg _)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hF x y) hc
  have hFx := hF₀ x
  rw [linkSource, add_mul]
  refine add_le_add (Real.sSup_le (by rintro _ ⟨y, hy, rfl⟩; exact key ha (hA y hy))
    (by positivity)) ((dataNorm_le_iff (by positivity)).2 fun i hi c hc hcY ↦ key hb ?_)
  have hy : (S.cells i hi).centre c.2 ∈ 𝔖.Y := (Scales.mem_bondsWithin.1 hcY).1
  refine le_trans ?_ ((le_add_of_nonneg_left weightedUnitNorm_nonneg).trans (hE _ hy))
  have h := (dataNorm_le_iff (𝔖 := 𝔖) (δ := δ) (E := E)
    (x := (S.cells i hi).centre c.2) dataNorm_nonneg).1 le_rfl i hi c hc hcY
  simpa using h

end Flow

end LocalisedSetting

end CoreLean.WilsonLoop
