module

public import CoreLean.WilsonLoop.Core.LayerRepresentativeBase
public import CoreLean.WilsonLoop.Core.ReferenceBases
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiserExists

/-!
# One choice of the constants for the bases of the chain

Core `lem:root-base`, `lem:layer-base` and `lem:layer-representative` read the numbers of
`thm:minimiser` and `thm:background-field`, the block size `M_c`, and the numbers `c_Q`, `C_Q`,
`C'_Q`, `K_Λ` and `K_lr`.  Each of the inputs of their proofs is an existence theorem with an order
of choice of its own.  Here one choice satisfies all of them.

## Main definitions

* `MinimiserConstants.IsLayerConstants`: the numbers `c_Q`, `C_Q`, `C'_Q`, `K_Λ`, `K_lr` are
  constants of the three lemmas, for the numbers `K` of `thm:minimiser`, `Kd` of
  `thm:background-field`, `ν` of `lem:collar-flow` and the block size `M_c = L^{eMc}`.
* `MinimiserConstants.layerBaseThreshold`: the bound of `ε₁ = 2L²α` in `lem:layer-base`.

## Main statements

* **`MinimiserConstants.eventually_exists_isLayerConstants`**: the numbers exist, in the order of
  the Core: `K`; then `C_Q` and `K_Λ`; then `Kd`, with `C'_d` large and `δ₂` small; then `M_c`
  large; then `ν`; then `c_Q` small, `C'_Q` and `K_lr` large.  At each step every choice within the
  bounds is allowed, so that the numbers can be shared with other results.
* `MinimiserConstants.eventually_exists_forall_isLayerConstants`: such numbers exist, for every
  `C_d ≥ 1`, every exponent `β_d` and every large `M_c`.
* Monotonicity: `IsLocalReferenceConstants.mono`, `HasReferenceBases.mono`, `HasLayerBases.mono`,
  `IsLayerConstants.mono`.

## Implementation notes

* **The bounds do not conflict.**  `a^v_0` is small in terms of `G`, `r_G` and `L`, which is a
  threshold of `orbitRegime`; `δ₂ ≤ δ₀` is chosen before `M_c`, which is large in terms of `δ₂`;
  `C'_d` is large in terms of `K`, `C_d` and `B₆`; and the numbers of the last step depend on all
  the earlier ones, with `c_Q` bounded from above only and `C'_Q`, `K_lr` from below only.
* **`C_Q`** is `C_R B₃` with a number `C_R ≥ 1` of `lem:local-reference`(i), and `K_Λ` is a function
  of the exponent `β_d`.
* The number `c_R` of `lem:local-reference`(i) occurs as `B₃ c_Q`, which `HasReferenceBases` allows.

## References

Core `lem:root-base`, `lem:layer-base`, `lem:layer-representative`, `lem:reference-field`,
`lem:local-reference`, `thm:minimiser`, `thm:background-field`, `eq:layer-condition`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### Monotonicity -/

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {Kd : BackgroundFieldNumbers} {ν : FlowNumbers} {eMc : ℕ}

/-- `lem:local-reference`(i) holds with a smaller `c_R > 0` and a larger `C_R`. -/
theorem IsLocalReferenceConstants.mono {cR cR' CR CR' : ℝ}
    (h : K.IsLocalReferenceConstants hG eMc cR CR) (hpos : 0 < cR') (hc : cR' ≤ cR)
    (hC : CR ≤ CR') : K.IsLocalReferenceConstants hG eMc cR' CR' where
  pos := hpos
  nonneg := h.nonneg.trans hC
  isReferenceField hL _ _ _ _ _ he hR _ hn h1 _ _ hM _ h𝔖 hsupp _ hα hαc _ hU :=
    (h.isReferenceField hL he hR hn h1 hM h𝔖 hsupp hα (hαc.trans hc) hU).mono
      (mul_le_mul_of_nonneg_right hC hα)

/-- `lem:reference-field`(ii) holds with a smaller `c_Q > 0` and a larger `C'_Q`. -/
theorem HasReferenceBases.mono {cQ cQ₁ CQ' CQ₁' : ℝ}
    (h : K.HasReferenceBases hr hG Kd ν eMc cQ CQ') (hpos : 0 < cQ₁) (hc : cQ₁ ≤ cQ)
    (hC : CQ' ≤ CQ₁') : K.HasReferenceBases hr hG Kd ν eMc cQ₁ CQ₁' := by
  refine ⟨hpos, fun hL _ _ _ _ hM _ h1 hn _ _ h𝔖 hsupp _ _ _ _ _ he hR _ W hX hΩ _ hε hεc hCε
    hCd _ _ hV hU hb ↦ ?_⟩
  have hle := mul_le_mul_of_nonneg_right hC hε
  exact (h.2 hL hM h1 hn h𝔖 hsupp he hR W hX hΩ hε (hεc.trans hc) (hle.trans hCε) hCd hV hU
    hb).mono hle

/-- `lem:layer-representative` in one setting holds with a larger `K_lr`. -/
theorem HasLayerBases.mono {Klr Klr' : ℝ} (h : K.HasLayerBases hr hG Kd ν eMc Klr)
    (hK : Klr ≤ Klr') : K.HasLayerBases hr hG Kd ν eMc Klr' := by
  intro S hL hmT _ _ _ _ h1 hsupp n hΩn _ _ _ _ _ he hR _ W _ hX hY hΩ _ _ _ hεB hCd hV hU t ht href
    hax σ β hσ hβn hβ hsmall
  exact (h hL hmT h1 hsupp hΩn he hR W hX hY hΩ hεB hCd hV hU ht href hax hσ hβn hβ
    ((mul_le_mul_of_nonneg_right hK (by positivity)).trans hsmall)).mono
      (mul_le_mul_of_nonneg_right hK (by positivity))

/-! ### The constants of the three lemmas -/

variable (K hr hG Kd ν eMc) in
/-- **The constants of `lem:root-base`, `lem:layer-base` and `lem:layer-representative`** (Core):
the numbers `c_Q`, `C_Q`, `C'_Q` of `lem:reference-field`, the multiplier `K_Λ` of the boxes in
`def:chain-base` and the number `K_lr`, for the numbers `K` of `thm:minimiser`, `Kd` of
`thm:background-field`, `ν` of `lem:collar-flow` and the block size `M_c = L^{eMc}`.  The fields are
the inputs of the proofs of the lemmas.  `eventually_exists_isLayerConstants` gives such numbers. -/
structure IsLayerConstants (cQ CQ CQ' KΛ Klr : ℝ) : Prop where
  /-- `thm:minimiser`. -/
  isMinimalOrbit : K.IsMinimalOrbit hr hG
  /-- `thm:background-field` on supports (`lem:support-moved-minimiser`). -/
  hasSupportMovedMinimiser : HasSupportMovedMinimiser K hr hG Kd
  /-- `lem:local-reference`(i), with `c_R = B₃ c_Q` and `C_R = C_Q / B₃`. -/
  isLocalReferenceConstants : K.IsLocalReferenceConstants hG eMc (K.B₃ * cQ) (CQ / K.B₃)
  /-- `C_Q ≥ B₃`, that is `C_R ≥ 1`. -/
  B₃_le : K.B₃ ≤ CQ
  /-- `C'_Q ≥ C_Q` and `C'_Q ≥ 2 B₆ C_d`. -/
  max_le : max CQ (2 * Kd.B₆ * Kd.Cd) ≤ CQ'
  /-- `lem:reference-field`(ii). -/
  hasReferenceBases : K.HasReferenceBases hr hG Kd ν eMc cQ CQ'
  /-- The exponent `β_b = (1 + β_d)/2` lies in `(0, 1)`. -/
  βd_mem : ν.βd ∈ Set.Ioo (-1 : ℝ) 1
  /-- `lem:box-gauge` at the regions of the chain, with `K_Λ ≥ 216 max {1, B₄(β_b)/B₃}`. -/
  hasRootBoxGauges : ∃ B₄ : ℝ → ℝ, K.HasRootBoxGauges hG B₄ ∧
    216 * max 1 (B₄ ((1 + ν.βd) / 2) / K.B₃) ≤ KΛ
  /-- `lem:layer-representative` in one setting, with `K_lr ≥ K₁ max {1, 2L²C_Q}`. -/
  hasLayerBases : ∃ K₁, 0 ≤ K₁ ∧ K.HasLayerBases hr hG Kd ν eMc K₁ ∧
    K₁ * max 1 (2 * (L : ℝ) ^ 2 * CQ) ≤ Klr

namespace IsLayerConstants

variable {cQ CQ CQ' KΛ Klr : ℝ}

theorem cQ_pos (h : K.IsLayerConstants hr hG Kd ν eMc cQ CQ CQ' KΛ Klr) : 0 < cQ :=
  h.hasReferenceBases.1

theorem CQ_pos (h : K.IsLayerConstants hr hG Kd ν eMc cQ CQ CQ' KΛ Klr) : 0 < CQ :=
  K.B₃_pos.trans_le h.B₃_le

theorem CQ_le (h : K.IsLayerConstants hr hG Kd ν eMc cQ CQ CQ' KΛ Klr) : CQ ≤ CQ' :=
  (le_max_left _ _).trans h.max_le

theorem CQ'_pos (h : K.IsLayerConstants hr hG Kd ν eMc cQ CQ CQ' KΛ Klr) : 0 < CQ' :=
  h.CQ_pos.trans_le h.CQ_le

/-- The constants of the lemmas remain such for a smaller `c_Q > 0` and larger `C'_Q`, `K_Λ`,
`K_lr`. -/
theorem mono (h : K.IsLayerConstants hr hG Kd ν eMc cQ CQ CQ' KΛ Klr) {cQ₁ CQ₁' KΛ₁ Klr₁ : ℝ}
    (hpos : 0 < cQ₁) (hc : cQ₁ ≤ cQ) (hC : CQ' ≤ CQ₁') (hΛ : KΛ ≤ KΛ₁) (hK : Klr ≤ Klr₁) :
    K.IsLayerConstants hr hG Kd ν eMc cQ₁ CQ CQ₁' KΛ₁ Klr₁ :=
  { h with
    isLocalReferenceConstants := h.isLocalReferenceConstants.mono (mul_pos K.B₃_pos hpos)
      (mul_le_mul_of_nonneg_left hc K.B₃_nonneg) le_rfl
    max_le := h.max_le.trans hC
    hasReferenceBases := h.hasReferenceBases.mono hpos hc hC
    hasRootBoxGauges := h.hasRootBoxGauges.imp fun _ h ↦ ⟨h.1, h.2.trans hΛ⟩
    hasLayerBases := h.hasLayerBases.imp fun _ h ↦ ⟨h.1, h.2.1, h.2.2.trans hK⟩ }

/-- The constants for `K` are those for the numbers of `thm:minimiser` of a setting which has them:
the type of these numbers depends on the log radius `r_G`, so the setting shares them with `K` by an
equality of the pairs `(r_G, K)`, as in `MinimiserConstants.ForallRuns`. -/
theorem transport (h : K.IsLayerConstants hr hG Kd ν eMc cQ CQ CQ' KΛ Klr) {r' : ℝ}
    {K' : MinimiserConstants G r' L} (hK : (⟨r', K'⟩ : Σ r, MinimiserConstants G r L) = ⟨r, K⟩)
    (hr' : G.IsLogRadius r') : K'.IsLayerConstants hr' hG Kd ν eMc cQ CQ CQ' KΛ Klr := by
  cases hK
  exact h

end IsLayerConstants

/-! ### The bound of `ε₁` -/

variable (K Kd eMc) in
/-- **The bound of `ε₁ = 2L²α` in `lem:layer-base`** (Core):
`min {2c₂, ε_⋆, c_Q, (8C'_Q)⁻¹, a^v_1 R₂ M₁/(54M)}`, for the block size `M` of the labels. -/
def layerBaseThreshold (cQ CQ' : ℝ) (M : ℕ) : ℝ :=
  min (2 * regAvgSmallConst G r L) (min (K.εStar Kd eMc)
    (min cQ (min (8 * CQ')⁻¹ (K.a₁v * K.R₂ * K.M₁ / (54 * M)))))

theorem le_layerBaseThreshold_iff {cQ CQ' ε : ℝ} {M : ℕ} :
    ε ≤ K.layerBaseThreshold Kd eMc cQ CQ' M ↔ ε ≤ 2 * regAvgSmallConst G r L ∧
      ε ≤ K.εStar Kd eMc ∧ ε ≤ cQ ∧ ε ≤ (8 * CQ')⁻¹ ∧
      ε ≤ K.a₁v * K.R₂ * K.M₁ / (54 * M) := by
  simp only [layerBaseThreshold, le_min_iff]

/-- The bound of `ε₁` is positive, so that the hypotheses of `lem:layer-base` can be met. -/
theorem IsLayerConstants.layerBaseThreshold_pos {cQ CQ CQ' KΛ Klr : ℝ}
    (h : K.IsLayerConstants hr hG Kd ν eMc cQ CQ CQ' KΛ Klr) {M : ℕ} (hM : 0 < M) :
    0 < K.layerBaseThreshold Kd eMc cQ CQ' M := by
  have h₁ := h.CQ'_pos
  have h₂ := regAvgSmallConst_pos G hr.pos K.L_pos
  have h₃ := K.a₁v_pos
  have h₄ : (0 : ℝ) < K.R₂ := Nat.cast_pos.2 K.R₂_pos
  have h₅ : (0 : ℝ) < K.M₁ := Nat.cast_pos.2 K.M₁_pos
  exact lt_min (by positivity) (lt_min (K.εStar_pos Kd eMc) (lt_min h.cQ_pos
    (lt_min (by positivity) (by positivity))))

/-! ### The choice -/

/-- **The constants of `lem:root-base`, `lem:layer-base` and `lem:layer-representative` can be
chosen together** (Core), for a compact connected group and `L ≥ 28`, before the scales, the torus,
the labels, the domains and the data.  In the order of the Core:

* bounds `B₀` of `B₆` and `δ₀ > 0` of the rate `δ₂`, which depend on `G`, `r_G` and `L`;
* the numbers `K` of `thm:minimiser`, `M₁` and `R₂` large and then `a^v_0` small;
* `C_Q`, and `K_Λ` as a function of the exponent `β_d`;
* the numbers `Kd` of `thm:background-field` with bounded `C_d` and `B₆`, `δ₂ ≤ δ₀` and `C'_d`
  large;
* the block size `M_c = L^{eMc}` with the first condition of `eq:layer-condition` and
  `M_c ≥ r₁(1/2, δ₂/2)`;
* the numbers `ν` of `lem:collar-flow`, with a radius of the polydisc for which
  `thm:background-field` holds;
* `c_Q > 0` small, `C'_Q` and `K_lr` large.

The number `C_R` of `lem:local-reference`(i) is that of the named open statement
`eventually_exists_isLocalReferenceConstants`. -/
theorem eventually_exists_isLayerConstants [ConnectedSpace G.carrier] (hr : G.IsLogRadius r)
    (hG : G.LieInput) (hL : 28 ≤ L) :
    ∃ B₀ δ₀ : ℝ, 0 < δ₀ ∧ ∀ᶠ K in orbitRegime L hr hG, ∃ (CQ : ℝ) (KΛ : ℝ → ℝ),
      ∀ Cd B : ℝ, ∃ c : ℝ, ∀ Kd : BackgroundFieldNumbers, Kd.Cd ≤ Cd → B₀ ≤ Kd.B₆ → Kd.B₆ ≤ B →
      c ≤ Kd.Cd' → Kd.δ₂ ≤ δ₀ → ∀ eMc : ℕ, L * (K.R₂ + 1) * K.M₁ ≤ L ^ eMc →
      summationR1 L (1 / 2) (Kd.δ₂ / 2) ≤ ((L ^ eMc : ℕ) : ℝ) → ∀ ν : FlowNumbers,
      ν.βd ∈ Set.Ioo (-1 : ℝ) 1 → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → ν.bound = Kd.B₆ →
      ∀ εc : ℝ, 0 < εc → Kd.Cd' * εc ≤ K.a₁v → ν.radius ≤ Kd.Cd * εc →
      ∃ cQ₀ CQ₀ Klr₀ : ℝ, 0 < cQ₀ ∧ ∀ cQ CQ' Klr : ℝ, 0 < cQ → cQ ≤ cQ₀ → CQ₀ ≤ CQ' →
        Klr₀ ≤ Klr → K.IsLayerConstants hr hG Kd ν eMc cQ CQ CQ' (KΛ ν.βd) Klr := by
  obtain ⟨B₀, δ₀, C₀, hδ₀, hC₀, hdecay⟩ :=
    eventually_hasSupportFieldDecay (G := G) (L := L) hr hG (by omega)
  obtain ⟨c₀, hc₀, hlayer⟩ := exists_hasLayerBases (G := G) hr hG L
  refine ⟨B₀, δ₀, hδ₀, ?_⟩
  filter_upwards [hdecay, eventually_isMinimalOrbit, eventually_exists_rootBoxGauges hr hG hL,
    eventually_exists_isLocalReferenceConstants hr hG hL,
    eventually_holds ⟨0, 0, fun _ _ ↦ c₀, fun _ _ ↦ hc₀⟩]
    with K hdecay hK ⟨B₄, hB₄⟩ ⟨R₁, c₅, B₂, _, _, _, href⟩ hT
  obtain ⟨CR, hCR⟩ : ∃ CR, CR = max 1 (9 * B₂ * (L : ℝ) ^ 3 * R₁ * K.M₁) := ⟨_, rfl⟩
  have hCR₁ : 1 ≤ CR := hCR ▸ le_max_left _ _
  refine ⟨CR * K.B₃, fun βd ↦ 216 * max 1 (B₄ ((1 + βd) / 2) / K.B₃), fun Cd B ↦ ?_⟩
  obtain ⟨c₁, hc₁⟩ := hdecay Cd B
  obtain ⟨c₂, hc₂⟩ := hlayer hK hT.a₀v_le Cd B
  refine ⟨max c₁ c₂, fun Kd hCd hB₀ hB hCd' hδ₂ eMc hMc hr₁ ν hβd hν₀ hν₁ hνb εc hεc hεca hνr ↦ ?_⟩
  obtain ⟨hS, hD⟩ := hc₁ Kd hCd hB₀ hB ((le_max_left _ _).trans hCd')
  have hMc' : L * K.R₂ * K.M₁ ≤ L ^ eMc :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))).trans hMc
  have hβ₀ : 0 < (1 + ν.βd) / 2 := by linarith [hβd.1]
  have hβ₁ : (1 + ν.βd) / 2 < 1 := by linarith [hβd.2]
  have hR := (href eMc hMc).mono (href eMc hMc).pos le_rfl
    (hCR ▸ le_max_right 1 _ : 9 * B₂ * (L : ℝ) ^ 3 * R₁ * K.M₁ ≤ CR)
  obtain ⟨cQ₀, CQ₀, hcQ₀, hcR, hCQ₀, hQ⟩ :=
    K.exists_hasReferenceBases hK hS hMc' hR hν₀ hν₁ hνb hεc hεca hνr hβ₀ hβ₁
  obtain ⟨K₀, hK₀⟩ := hc₂ hCd hB ((le_max_right _ _).trans hCd') hS hC₀ (hD hδ₂) hMc' hr₁ hν₀ hν₁
    hνb hεc hεca hνr hβ₀ hβ₁
  refine ⟨cQ₀, CQ₀, max K₀ 0 * max 1 (2 * (L : ℝ) ^ 2 * (CR * K.B₃)), hcQ₀,
    fun cQ CQ' Klr hcQ hcQ' hCQ hKlr ↦ ?_⟩
  exact {
    isMinimalOrbit := hK
    hasSupportMovedMinimiser := hS
    isLocalReferenceConstants := by
      rw [mul_div_cancel_right₀ _ K.B₃_pos.ne']
      exact hR.mono (mul_pos K.B₃_pos hcQ)
        ((mul_le_mul_of_nonneg_left hcQ' K.B₃_nonneg).trans hcR) le_rfl
    B₃_le := le_mul_of_one_le_left K.B₃_nonneg hCR₁
    max_le := hCQ₀.trans hCQ
    hasReferenceBases := hQ cQ CQ' hcQ hcQ' hCQ
    βd_mem := hβd
    hasRootBoxGauges := ⟨B₄, hB₄, le_rfl⟩
    hasLayerBases := ⟨_, le_max_right _ _, hK₀ _ (le_max_left _ _), hKlr⟩ }

/-- **There are constants of `lem:root-base`, `lem:layer-base` and `lem:layer-representative`**
(Core): for every `C_d ≥ 1`, the numbers `K` of the regime of `thm:minimiser` have numbers `Kd` of
`thm:background-field` with this `C_d`, such that for every large block size `M_c = L^{eMc}`, every
exponent `β_d` and every rate `δ` there are the numbers `ν` of `lem:collar-flow`, with a polydisc of
a radius `ρ > 0`, and the numbers of `IsLayerConstants`.  So the conditions of
`eventually_exists_isLayerConstants` can be met. -/
theorem eventually_exists_forall_isLayerConstants [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) {Cd : ℝ} (hCd : 1 ≤ Cd) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ Kd : BackgroundFieldNumbers, Kd.Cd = Cd ∧
      ∀ᶠ eMc : ℕ in Filter.atTop, L * (K.R₂ + 1) * K.M₁ ≤ L ^ eMc ∧
        ∀ βd ∈ Set.Ioo (-1 : ℝ) 1, ∀ δ : ℝ, ∃ ρ > 0, ∃ cQ CQ CQ' KΛ Klr : ℝ,
          K.IsLayerConstants hr hG Kd (K.flowNumbers ρ Kd.B₆ δ βd) eMc cQ CQ CQ' KΛ Klr := by
  obtain ⟨B₀, δ₀, hδ₀, h⟩ := eventually_exists_isLayerConstants (G := G) hr hG hL
  filter_upwards [h] with K ⟨CQ, KΛ, h⟩
  obtain ⟨c, hc⟩ := h Cd (max B₀ 0)
  obtain ⟨Kd, h₁, h₂, h₃, h₄⟩ :=
    BackgroundFieldNumbers.exists_le_Cd' hCd (le_max_right B₀ 0) hδ₀ c
  refine ⟨Kd, h₁, ?_⟩
  filter_upwards [K.eventually_le_blockSize (L * (K.R₂ + 1) * K.M₁),
    eventually_summationR1_le_mul_pow (L := L) (by omega) (1 / 2) (Kd.δ₂ / 2) one_pos]
    with eMc hMc hr₁
  refine ⟨hMc, fun βd hβd δ ↦ ?_⟩
  have hε : 0 < K.a₁v / Kd.Cd' := div_pos K.a₁v_pos Kd.Cd'_pos
  obtain ⟨cQ₀, CQ₀, Klr₀, hcQ₀, hQ⟩ := hc Kd h₁.le (h₂ ▸ le_max_left _ _) h₂.le h₄ h₃.le eMc hMc
    (by rwa [one_mul, ← Nat.cast_pow] at hr₁) (K.flowNumbers (Kd.Cd * (K.a₁v / Kd.Cd')) Kd.B₆ δ βd)
    hβd rfl rfl rfl _ hε (mul_div_cancel₀ _ Kd.Cd'_pos.ne').le le_rfl
  exact ⟨_, mul_pos Kd.Cd_pos hε, cQ₀, CQ, CQ₀, KΛ βd, Klr₀,
    hQ cQ₀ CQ₀ Klr₀ hcQ₀ le_rfl le_rfl le_rfl⟩

end MinimiserConstants

end CoreLean.WilsonLoop
