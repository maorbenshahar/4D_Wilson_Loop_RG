module

public import CoreLean.WilsonLoop.Core.LinkRepairCollar
public import CoreLean.WilsonLoop.Core.ChainCentreArgument
public import CoreLean.WilsonLoop.Core.ChainCollars
public import CoreLean.WilsonLoop.Core.ChainSecondDefined
public import CoreLean.WilsonLoop.Core.ThirdExistsDomainsBaseCentre
public import CoreLean.WilsonLoop.Core.ThirdExistsDomainsSites
public import CoreLean.WilsonLoop.Core.ThirdExistsMovesLink

/-!
# The bases of the third configuration from a base for the chain

`lem:third-exists` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) compares the transformation
`k₂ = h₂g₂⁻¹` at a pair with that at its real part.  In
`MinimiserConstants.exists_hasThirdHypothesesOn_at_complexPair` this is the hypothesis that there is
a real base over the reference field (`Label.AreSmallOld.IsCentreBase`) whose transformation in the
second link is near that of the base of the pair.  Here both are derived from `def:chain-base`: the
base `W₀` of the pair is the value at a parameter `b` of a family, whose value at a real parameter
`b_r` is the real base, and both transformations are within `τ₀` of `1`.

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.IsBaseGauge.anchorBound`: two transformations of a family
  are near each other.
* `CoreLean.WilsonLoop.Label.AreSmallOld.exists_isCentreBase_of_isChainBase`: the bases at the real
  parameters of a base for the chain satisfy `IsCentreBase`, and the transformations of the second
  link are within `4τ₀` of each other on the boundary layer of `Y₁`.
* `CoreLean.WilsonLoop.Label.spacingAt_mul_norm_le_of_unitNorm_AdF1_le`: the bound of `𝐇₁` from that
  of `Ad_{k₂}^{-1}𝐇₁`, as in `eq:third-exists`.

## References

* Core, `lem:third-exists`, `def:chain-base`, `prop:first-configuration`,
  `prop:second-configuration`, `prop:membership-moves`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- `‖gg'⁻¹ - 1‖ ≤ 4τ` and `‖(gg'⁻¹)⁻¹ - 1‖ ≤ 4τ`, if `g` and `g'` are within `τ ≤ ½` of `1`. -/
theorem anchorBound_mul_inv {g g' : GLN} {τ : ℝ} (hτ : τ ≤ 1 / 2) (hg : ‖(g : Mat) - 1‖ ≤ τ)
    (hg' : ‖(g' : Mat) - 1‖ ≤ τ) : AnchorBound (g * g'⁻¹) (4 * τ) := by
  have key {u v : GLN} (hu : ‖(u : Mat) - 1‖ ≤ τ) (hv : ‖(v : Mat) - 1‖ ≤ τ) :
      ‖((u * v⁻¹ : GLN) : Mat) - 1‖ ≤ 4 * τ := by
    have h₀ : 0 ≤ τ := (norm_nonneg _).trans hu
    have h₁ := v.norm_inv_sub_one_le_two_mul hv hτ
    have e : ((u * v⁻¹ : GLN) : Mat) - 1 =
        ((u : Mat) - 1) * (((v⁻¹ : GLN) : Mat) - 1) + ((u : Mat) - 1) +
          (((v⁻¹ : GLN) : Mat) - 1) := by
      rw [Units.val_mul]
      noncomm_ring
    rw [e]
    have h₂ := (norm_mul_le ((u : Mat) - 1) (((v⁻¹ : GLN) : Mat) - 1)).trans
      (mul_le_mul hu h₁ (norm_nonneg _) h₀)
    refine (norm_add₃_le).trans ?_
    nlinarith
  exact ⟨key hg hg', by rw [mul_inv_rev, inv_inv]; exact key hg' hg⟩

omit [CompactSpace G.carrier] in
/-- **The transformations of a base at two parameters are near each other** (Core, the proof of
`lem:third-exists`, by `def:chain-base`(iii)). -/
theorem LocalisedSetting.IsBaseGauge.anchorBound {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT}
    {he' : e' ≤ S.mT} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'} {hG : G.LieInput}
    {ν : FlowNumbers} {s sℝ : Set E} {U : GField G S.size} {F : E → Form1 N S.size} {τ : ℝ}
    {Z : MinimiserCentre G S} {g : E → Site S.size → GLN}
    (h : 𝔖.IsBaseGauge hG ν s sℝ U F τ Z g) (hτ : τ ≤ 1 / 2) {b b' : E} (hb : b ∈ s) (hb' : b' ∈ s)
    {x : Site S.size} (hx : x ∈ 𝔖.Y) : AnchorBound (g b x * (g b' x)⁻¹) (4 * τ) :=
  anchorBound_mul_inv hτ (h.norm_sub_one_le b hb x hx) (h.norm_sub_one_le b' hb' x hx)

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The form of a base with values in `G` is real** (Core, `def:chain-base`(iii),
`lem:logarithm`): if `e^{ia₀𝐒}U` has its value in `G` at a bond, for a gauge field `U`, and `𝐒` is
in `𝔤^c` there with `a₀‖𝐒‖ < log 2`, then `𝐒` is in `𝔤` there. -/
theorem mem_lie_of_expMul_mem_carrier {S : Scales} (hG : G.LieInput) {U : GField G S.size}
    {F : Form1 N S.size} {d : Fin 4 × Site S.size} (hF : F d.1 d.2 ∈ G.lieC)
    (hn : S.spacing 0 * ‖F d.1 d.2‖ < Real.log 2)
    (h : expMul (S.spacing 0 : ℂ) F U.toConfig d.1 d.2 ∈ G.carrier) : F d.1 d.2 ∈ G.lie := by
  refine form_mem_lie_of_eq_moveC (V := AverageHolo.moveC 1 (((S.spacing 0 : ℝ) : ℂ) • F)) hG rfl hn
    hF (G.unitary _ ?_)
  have h' := G.carrier.mul_mem h (G.carrier.inv_mem (U d.1 d.2).2)
  convert h' using 1
  simp [AverageHolo.moveC, expMul, mul_smul, GField.toConfig]

namespace Label.AreSmallOld

/-- **The real bases of `lem:third-exists` from a base for the chain** (Core, `def:chain-base`,
`lem:third-exists`, "at its real part").  For the numbers of `thm:minimiser` and the numbers `ν` of
the chain there is `c > 0`, which does not depend on the space of the parameters, with the following
property.  Let `U` and `W₀(b) = e^{ia₀𝐒₀(b)}U`,
`b ∈ s`, be a base for the chain with constants `t, τ₀ ≤ c`, on `Y ⊇ Y₃^∼`.  Let `Z^r` and `Z^r_2`
be any centres of `U` for the first two links, as in the hypotheses of `prop:first-configuration`
and `prop:second-configuration` on the centre of the chain, and let the conditions of the boxes
hold on `U` with the number `ε`.  Then there are families `g₃` and `g₂` of transformations of
`W₀(b)` about these centres in the two links, as in `def:chain-base`(iii), such that at every real
parameter `b_r ∈ s`

* `W₀(b_r)` with `g₃(b_r)` and `g₂(b_r)` is a real base for the first two links (`IsCentreBase`);
* `g₂(b)g₂(b_r)⁻¹` and its inverse are within `4τ₀` of `1` on the boundary layer of `Y₁`, for every
  `b ∈ s`.

These are the hypotheses on the base of the centre in
`MinimiserConstants.exists_hasThirdHypothesesOn_at_complexPair`, for a pair over `W₀(b)`.  The
domain `Y₁` may be a union of cubes of either grid; the conditions of `def:chain-base` in the third
setting, here on a domain `X₁`, are not used. -/
theorem exists_isCentreBase_of_isChainBase {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ}
    {K : MinimiserConstants G r L} {eMc : ℕ} {ν : FlowNumbers} (hK : K.IsMinimalOrbit hr hG)
    (hMc : K.R₂ * K.M₁ ≤ L ^ eMc) (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hδ : 0 ≤ ν.rate)
    (hbd : 0 ≤ ν.bound) (hrad : 0 < ν.radius) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.UsesMinimiserConstants K hr hG eMc →
      ∀ {hL : 28 ≤ C.L} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳},
      1 ≤ P.oldOrder n → P.oldOrder n < n →
      ∀ {Y₁ Y : Finset (Site C.size)} {X₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx},
      ℓ.IsChainDomains 𝔫.toBoundaryParams 𝒳 Y₁ ((C.pi n ℓ.ord_le).unionSites Y₂)
        ((C.pi n ℓ.ord_le).unionSites Y₃) Y → ℓ.IsConfigDomain 𝒳 Y₂ →
      ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s sℝ : Set E} {U : GField G C.size}
        {F : E → Form1 N C.size} {KΛ t τ₀ : ℝ},
      h𝒳.IsChainBase 𝔫.toBoundaryParams hL ν X₁ Y₂ Y₃ Y s sℝ U F KΛ t τ₀ →
      0 ≤ t → t ≤ c → 0 ≤ τ₀ → τ₀ ≤ c →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {sΛ tΛ : ℝ}
        {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
        {Zr Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G}, Z.base = U →
      h𝒳.IsFirstCentre hL 𝔫 R sΛ ν Y₃ z Zr Z t → h𝒳.IsSecondCentre hL 𝔫 R sΛ ν Y₂ z Zr₂ Z t tΛ →
      ∀ {c₉ B₈ ρ B₆ C₃ ε : ℝ} {A' : Form1 N C.size}, 0 ≤ ε →
      ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y₃ U A' z →
      ∃ g₃ g₂ : E → Site C.size → GLN,
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₃)).IsBaseGauge
          𝔫.cubeTest.hG ν s sℝ U F τ₀ Zr g₃ ∧
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsBaseGauge
          𝔫.cubeTest.hG ν s sℝ U F τ₀ Zr₂ g₂ ∧
        ∀ bᵣ ∈ s, bᵣ ∈ sℝ →
          h𝒳.IsCentreBase hL 𝔫 R sΛ ν Y₃ Y₂ z Z Zr Zr₂ hr c₉ B₈ ρ B₆ C₃ t τ₀ ε
            ⟨expMul (C.spacing 0 : ℂ) (F bᵣ) U.toConfig, F bᵣ, g₃ bᵣ⟩ (g₂ bᵣ) ∧
          ∀ b ∈ s, ∀ x ∈ ℓ.boundaryLayer 𝔫.toBoundaryParams Y₁,
            AnchorBound (g₂ b x * (g₂ bᵣ x)⁻¹) (4 * τ₀) := by
  obtain ⟨c₁, K₁, hc₁, hK₁, Hg⟩ :=
    LocalisedSetting.HasBaseGauges.exists_isBaseGauge (G := G) hr hG L
  obtain ⟨c₂, hc₂, Harg⟩ := exists_isFirstArgument_of_isFlowBase (G := G) hr L
  have ha₁ := K.a₁v_pos
  have hB₃ := K.B₃_nonneg
  -- one threshold for the five conditions
  obtain ⟨c₀, hc₀, h₀₁, h₀₂, h₀₃, h₀₄, h₀₅⟩ : ∃ c₀ > 0, K₁ * (c₀ + c₀) ≤ c₁ ∧
      K.B₃ * (K₁ * (c₀ + c₀)) ≤ c₁ ∧ K₁ * (c₀ + c₀) ≤ K.a₁v ∧ K₁ * c₀ ≤ ν.radius ∧
        ν.bound * (K₁ * c₀) ≤ c₁ := by
    obtain ⟨A, hA⟩ : ∃ A, A = 2 * K₁ * (1 + K.B₃ + ν.bound) := ⟨_, rfl⟩
    have hA₀ : 0 < A := by rw [hA]; positivity
    refine ⟨min (c₁ / A) (min (K.a₁v / A) (ν.radius / A)), by positivity, ?_⟩
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, c₀ = min (c₁ / A) (min (K.a₁v / A) (ν.radius / A)) := ⟨_, rfl⟩
    have hc₀' : 0 ≤ c₀ := by rw [hc₀]; positivity
    have h₁ := (le_div_iff₀' hA₀).1 (hc₀.le.trans (min_le_left _ _))
    have h₂ := (le_div_iff₀' hA₀).1 (hc₀.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h₃ := (le_div_iff₀' hA₀).1 (hc₀.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hK₁c : 0 ≤ K₁ * c₀ := by positivity
    have hAc : A * c₀ = 2 * (K₁ * c₀) + 2 * (K.B₃ * (K₁ * c₀)) + 2 * (ν.bound * (K₁ * c₀)) := by
      rw [hA]; ring
    have hB := mul_nonneg hB₃ hK₁c
    have hb := mul_nonneg hbd hK₁c
    rw [← hc₀]
    refine ⟨by linarith, ?_, by linarith, by linarith, by linarith⟩
    rw [show K.B₃ * (K₁ * (c₀ + c₀)) = 2 * (K.B₃ * (K₁ * c₀)) by ring]
    linarith
  refine ⟨min (min c₀ c₂) (1 / 2048), by positivity, ?_⟩
  intro C 𝔫 h𝔫 hL n ℓ P 𝒳 h𝒳 h1 hhn Y₁ Y X₁ Y₂ Y₃ hY hY₂ E _ _ s sℝ U F KΛ t τ₀ h ht htc hτ
    hτc R sΛ tΛ z Zr Zr₂ Z hZU hZ₃ hZ₂ c₉ B₈ ρ B₆ C₃ ε A' hε hbox
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  subst hZU
  simp only [le_min_iff] at htc hτc
  -- the settings of the two links
  have heM₁ : K.eM₁ ≤ 𝔫.toBoundaryParams.eMc :=
    (K.eM₁_le_of_mul_le hMc).trans h𝔫.eMc_eq.ge
  have hR₂ : K.R₂ * C.L ^ K.eM₁ ≤ C.L ^ 𝔫.toBoundaryParams.eMc := by
    change _ ≤ C.L ^ 𝔫.cubeTest.eMc
    rw [h𝔫.eMc_eq]
    exact hMc
  have hM₁ : 0 < 𝔫.toBoundaryParams.M₁ := h𝔫.cubeTest_M₁_pos
  have hsup₃ := h𝒳.isSupport_firstSetting hL hM₁ heM₁ hR₂ Y₃
  have hsup₂ := isSupport_outerSetting (isHoleRefinement_secondSetting (h𝒳 := h𝒳) (hL := hL)
    (𝔟 := 𝔫.toBoundaryParams) h1 hhn hY₂.isConn hY₂.subset_of_nonempty_inter) hM₁
      (heM₁.trans 𝔫.eMc_le_eM) hR₂
  have H₃ := hK.minimiserHyp_firstSetting h𝔫 hMc h𝒳 hL Y₃
  have H₂ := hK.minimiserHyp_secondSetting h𝔫 hMc h𝒳 hL h1 hhn hY₂.isConn
    hY₂.subset_of_nonempty_inter
  rw [← hν₀, ← hν₁] at H₃ H₂
  have he : 1 ≤ K.eM₁ := one_le_two.trans K.two_le_eM₁
  have hR : 5 < K.R₂ := by
    have := K.twentyOne_mul_le_R₂
    have := C.L_pos
    omega
  -- the numbers
  have hK₀ : 0 ≤ K₁ := zero_le_one.trans hK₁
  have hsum : K₁ * (t + τ₀) ≤ K₁ * (c₀ + c₀) :=
    mul_le_mul_of_nonneg_left (add_le_add htc.1.1 hτc.1.1) hK₀
  have hτ₁ : K₁ * τ₀ ≤ K₁ * c₀ := mul_le_mul_of_nonneg_left hτc.1.1 hK₀
  have k₁ := hsum.trans h₀₁
  have k₂ := (mul_le_mul_of_nonneg_left hsum hB₃).trans h₀₂
  have k₃ := (hsum.trans h₀₃).trans hν₁.ge
  have k₄ := hτ₁.trans h₀₄
  have k₅ := (mul_le_mul_of_nonneg_left hτ₁ hbd).trans h₀₅
  -- the two families about the given centres
  obtain ⟨g₃, hg₃⟩ := Hg rfl C.two_le_mT hsup₃ he hR H₃ hB₃ hbd h.first.reference ht hτ k₁ k₂ k₃ k₄
    k₅ h.first.gauges hZ₃.isReferenceCentre
  obtain ⟨g₂, hg₂⟩ := Hg rfl C.two_le_mT hsup₂ he hR H₂ hB₃ hbd h.second.reference ht hτ k₁ k₂ k₃ k₄
    k₅ h.second.gauges hZ₂.isReferenceCentre
  refine ⟨g₃, g₂, hg₃, hg₂, fun bᵣ hbᵣ hbᵣ' ↦ ⟨?_, fun b hb x hx ↦ ?_⟩⟩
  · have hplus := (h.first.arguments hbᵣ).2.2
    refine
      { exists_isFirstArgument := ⟨_, _, _, _, Harg rfl rfl ht htc.1.2 hτ hε hδ hZ₃
          (hg₃.isFlowBase bᵣ hbᵣ) hbox hplus
            (h.first.isSmallForm hτc.2 hbᵣ) le_rfl⟩
        isRealSecondBase := ⟨hg₂.isFlowBase bᵣ hbᵣ, hplus, hg₂.mem_carrier bᵣ hbᵣ'⟩
        form_mem := fun d hd ↦ ?_
        gauge_mem := hg₃.mem_carrier bᵣ hbᵣ' }
    have hdY := bondsIn_mono hY.third hd
    refine mem_lie_of_expMul_mem_carrier hG (h.form_mem bᵣ hbᵣ d hdY) ?_ (h.real bᵣ hbᵣ' d hdY)
    have h₁ := h.first.unitNorm_le bᵣ hbᵣ d.2 (mem_bondsIn.1 hd).1
    have h₂ := (mul_norm_le_unitNorm (DomainSeq.spacingAt_pos _ d.2).le d.1).trans h₁
    refine (lt_of_le_of_lt ((mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans h₂) ?_)
    · exact C.spacing_monotone (Nat.zero_le _)
    · linarith [Real.log_two_gt_d9]
  · refine hg₂.anchorBound (hτc.2.trans (by norm_num)) hb hbᵣ ?_
    exact mem_sdiff.2 ⟨hY.subset₁₂ (boundaryLayer_subset hx),
      h𝒳.notMem_chainNbhd_of_forall_notMem (forall_notMem_componentInterior_of_mem_boundaryStrip hL
        hY.unionSites_subset (boundaryLayer_subset_boundaryStrip hx)) (by norm_num)⟩

end Label.AreSmallOld

/-! ### The bound of the boundary field -/

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The boundary field from the transformed one** (Core, `lem:third-exists`,
`eq:third-exists`, where the bound is that of `𝐇'_1 = Ad_{k₂}^{-1}𝐇_1` at the sites within
`6M_c a_n` of the complement of `Y₁`): if `‖Ad_{k(x)}^{±1}‖ ≤ κ` there, and `N(Ad_k^{-1}𝐇₁) ≤ c'/κ`
in the units of the label, for any gauge field `V`, then `a(x)‖𝐇₁(x)‖ ≤ c'` on the boundary layer of
`Y₁`.  This is the bound of `𝐇₁` which
`MinimiserConstants.exists_hasThirdHypothesesOn_at_complexPair` asks for; the Core has `κ = 16` for
`k = k₂`. -/
theorem Label.spacingAt_mul_norm_le_of_unitNorm_AdF1_le {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {𝔟 : BoundaryParams C G} {Y₁ : Finset (Site C.size)} {V : Config N C.size}
    {k : Site C.size → GLN} {H₁ : Form1 N C.size} {κ c' : ℝ} (hκ : 0 < κ)
    (hk : ∀ x ∈ ℓ.boundaryStrip 𝔟 Y₁, AdBound (k x) κ)
    (hH : ∀ x ∈ ℓ.boundaryStrip 𝔟 Y₁,
      unitNorm V (AdF1 (fun x ↦ (k x)⁻¹) H₁) (ℓ.toDomainSeq.spacingAt x) x ≤ c' / κ) :
    ∀ b ∈ bondsIn (ℓ.boundaryLayer 𝔟 Y₁),
      ℓ.toDomainSeq.spacingAt b.2 * ‖H₁ b.1 b.2‖ ≤ c' := by
  intro b hb
  have hx := boundaryLayer_subset_boundaryStrip (mem_bondsIn.1 hb).1
  have ha := (ℓ.toDomainSeq.spacingAt_pos b.2).le
  have h₁ := (mul_norm_le_unitNorm ha b.1).trans (hH b.2 hx)
  have h₂ := (hk b.2 hx (Ad (k b.2)⁻¹ (H₁ b.1 b.2))).1
  have e : Ad (k b.2) (Ad (k b.2)⁻¹ (H₁ b.1 b.2)) = H₁ b.1 b.2 := by
    simp [Ad, mul_assoc]
  rw [e] at h₂
  rw [le_div_iff₀ hκ] at h₁
  calc _ ≤ ℓ.toDomainSeq.spacingAt b.2 * (κ * ‖Ad (k b.2)⁻¹ (H₁ b.1 b.2)‖) := by gcongr
    _ = ℓ.toDomainSeq.spacingAt b.2 * ‖Ad (k b.2)⁻¹ (H₁ b.1 b.2)‖ * κ := by ring
    _ ≤ c' := h₁

end CoreLean.WilsonLoop
