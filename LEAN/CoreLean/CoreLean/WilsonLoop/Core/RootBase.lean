module

public import CoreLean.WilsonLoop.Core.ChainBase
public import CoreLean.WilsonLoop.Core.ChainSecondTrivial
public import CoreLean.WilsonLoop.Core.RootBaseBox
public import CoreLean.WilsonLoop.Core.RootBaseField

/-!
# Minimisers of the first kind as bases for the chain

## Main definitions and statements

* `MinimiserConstants.HasReferenceBases` is Core `lem:reference-field`(ii), uniformly over
  supports and refinements; `MinimiserConstants.exists_hasReferenceBases` proves it.
* `Label.AreSmallOld.forall_setting`: a property of all refinements with supports holds for the
  three settings of the chain.
* `Label.AreSmallOld.root_base` deduces the three clauses and both whole-domain estimates
  of `lem:root-base` from the reference field and box theorems.

## Implementation notes

`C_Q = C_R B₃`. Choose `c_Q` with `B₃ c_Q ≤ c_R` and `C'_Q ≥ max C_Q (2 B₆ C_d)`.
The box constants are chosen in `eventually_exists_rootBoxGauges`. Only the consequence
`L ≤ R_n` of the coupling restriction is needed. As in the existing three settings,
the domains use the grid `π_n`.

## References

Core `def:chain-base`, `lem:root-base`, `lem:reference-field`, `lem:chain-sequences`(i).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedVariational SequenceIndex SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The analytic input of Core `lem:reference-field`(ii) for the chain, which
`MinimiserConstants.exists_hasReferenceBases` proves.
At the mean axial minimiser, the moved field on **one** refinement satisfies `eq:base`
and is a small holomorphic gauge transform of the local minimiser at its averages.
Here we use the range `C'_Q ε ≤ 1/8` of `lem:root-base`, so `HasBaseGauges` includes
the adjoint bound (from `norm_Ad_mul_le_two` with second factor one).
The constants are fixed before the scales, domains, data and rows. -/
def MinimiserConstants.HasReferenceBases {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (Kd : BackgroundFieldNumbers)
    (ν : FlowNumbers) (eMc : ℕ) (cQ CQ' : ℝ) : Prop :=
  0 < cQ ∧ ∀ {S : Scales}, S.L = L → ∀ {eM : ℕ} {heM : eM ≤ S.mT} {hc : eMc ≤ S.mT}
    {𝔖 : LocalisedSetting heM 27 hc 27}, eMc + 2 ≤ eM → ∀ {n : ℕ}, 1 ≤ n → n ≤ S.k →
    ∀ {hg : eM + n ≤ S.mT + S.k} {Y₀ : Finset (Site S.size)},
    𝔖.IsRefinement K.M₁ n (S.grid (eM + n) hg) Y₀ →
    (∃ h, 𝔖.IsSupport K.eM₁ h K.R₂) →
    ∀ {e R : ℕ} [NeZero R] {he : e ≤ S.mT} {D : DomainSeq S e he R},
    eMc ≤ e → 27 ≤ R → ∀ {h} (W : D.Support K.eM₁ h K.R₂), 𝔖.X ⊆ W.sites →
    (∀ i, 𝔖.D.Ω i ∩ 𝔖.X ⊆ D.Ω i) →
    ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ cQ → CQ' * ε ≤ 1 / 8 → Kd.Cd' * ε ≤ K.a₁v →
    ∀ {V : Data G S} {U : GField G S.size}, IsRegularData hr D W.sites V ε →
    restrict W.sites U =
      axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V →
    D.IsSupportBackgroundBase hG W.sites K.a₀v V U (Kd.Cd * ε) Kd.B₆ →
    𝔖.HasBaseGauges hr hG ν (rowPolydiscC G _ (Kd.Cd * ε)) (rowPolydisc G _ (Kd.Cd * ε))
      U (D.backgroundForm hG W.sites V U (Kd.Cd * ε) Kd.B₆) (CQ' * ε)

/-- The constant identity family meets the local conditions of `def:chain-base` on
every setting with the trivial centre of `lem:collar-flow`. -/
theorem LocalisedSetting.IsChainBaseAt.one {S : Scales} {e e' R R' : ℕ} [NeZero R']
    {he : e ≤ S.mT} {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'}
    {hG : G.LieInput} {r : ℝ} {hr : G.IsLogRadius r} {ν : FlowNumbers} {B₃ t τ : ℝ}
    (H : 𝔖.D'.MinimiserHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃)
    (hbase : 𝔖.D'.IsSupportBackgroundBase hG 𝔖.Y ν.a₀v 1 1 ν.radius ν.bound)
    (hρ : 0 ≤ ν.radius) (ht : 0 ≤ t) (hτ : 0 ≤ τ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (s sℝ : Set E) :
    𝔖.IsChainBaseAt hr hG ν s sℝ 1 0 t τ := by
  let Z : MinimiserCentre G S := ⟨1, 1, ν.radius, ν.bound⟩
  refine ⟨isReferenceField_one _ _ ht, ⟨Z, 1, ?_, fun _ _ ↦ analyticOnNhd_const,
    fun _ _ _ _ ↦ one_mem _, fun b _ ↦ ⟨fun x _ ↦ ?_, ?_⟩⟩, fun _ _ _ _ ↦ ?_⟩
  · exact isReferenceCentre_one rfl rfl H.two_mul_L_le H.hasCollar H.minimalOrbit
      H.a₀v_nonneg H.a₁v_nonneg hbase le_rfl rfl
  · simpa using hτ
  · rw [Pi.zero_apply, expMul_zero_left]
    exact (isFlowArgument_one (𝔖 := 𝔖) (Z := Z) rfl rfl H.two_mul_L_le H.hasCollar
      hbase hρ hτ le_rfl).isFlowBase
  · simpa using hτ

omit [CompactSpace G.carrier] in
/-- **Both estimates on the whole of `Y`** in Core `lem:root-base`. They need neither
a local reference theorem nor local minimisers. The sequence on `Y` may be arbitrary
provided its domains there are smaller. -/
theorem DomainSeq.IsSupportBackgroundBase.root_base_bounds {S : Scales}
    {e e' R R' : ℕ} [NeZero R] {he : e ≤ S.mT} {he' : e' ≤ S.mT}
    {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {W Y : Finset (Site S.size)}
    {hG : G.LieInput} {a₀v ε α CQ' : ℝ} {U : GField G S.size} {V : Data G S}
    {Kd : BackgroundFieldNumbers}
    (hbase : D.IsSupportBackgroundBase hG W a₀v V U (Kd.Cd * ε) Kd.B₆)
    (hreg : restrict W U ∈ regularFields D W hG α) (hW : Y ⊆ W)
    (hΩ : ∀ i, D'.Ω i ∩ Y ⊆ D.Ω i) (hε : 0 ≤ ε) (hC : 2 * Kd.B₆ * Kd.Cd ≤ CQ') :
    restrict Y U ∈ regularFields D' Y hG α ∧
    ∀ B ∈ rowPolydiscC G _ (Kd.Cd * ε), ∀ x ∈ Y,
      unitNorm U.toConfig (D.backgroundForm hG W V U (Kd.Cd * ε) Kd.B₆ B)
        (D'.spacingAt x) x ≤ CQ' * ε := by
  refine ⟨restrict_mem_regularFields_of_inter_subset hW hΩ hreg, ?_⟩
  intro B hB x hx
  have hs : D'.spacingAt x ≤ D.spacingAt x :=
    S.spacing_monotone ((D.toDomSeq.mem_iff x _).1
      (hΩ _ (mem_inter.2 ⟨D'.toDomSeq.mem_sc x, hx⟩)))
  refine (hbase.unitNorm_backgroundForm_le hB (D'.spacingAt_pos x) hs).trans ?_
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left hB.2 (by have := Kd.B₆_nonneg; positivity)).trans
    ((mul_assoc _ _ _).symm.trans_le
      (mul_le_mul_of_nonneg_right hC hε))

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳}
  {𝔟 : BoundaryParams C G} {hL : 28 ≤ C.L} {ν : FlowNumbers}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {Y : Finset (Site C.size)}
  {K : MinimiserConstants G 𝔟.r C.L} {Kd : BackgroundFieldNumbers}
  {e R : ℕ} [NeZero R] {he : e ≤ C.mT} {D : DomainSeq C.toScales e he R}
  {hM₁ : K.eM₁ ≤ C.mT + C.k} {W : D.Support K.eM₁ hM₁ K.R₂}
  {U : GField G C.size} {V : Data G C.toScales} {ε cR CR cQ CQ' : ℝ} {B₄ : ℝ → ℝ}

local notation "π" => C.pi n ℓ.ord_le
local notation "newSeq" => chainNewSeq h𝒳 hL
local notation "rootForm" => (D.backgroundForm 𝔟.hG W.sites V U (Kd.Cd * ε) Kd.B₆)

/-- **The three settings of the chain** (Core `sec:chain`, `def:chain-base`(iii)) are refinements of
their given sequences on domains of `π_n`, with supports.  The sets on which their fields are given
lie in `Y`, and the domains of the given sequences in those of the new sequence.  So a property of
all such settings holds for the three. -/
theorem forall_setting (hO : 𝔟.IsOfMinimiser K) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔟 ((π).unionSites Y₁) ((π).unionSites Y₂) ((π).unionSites Y₃) Y)
    {Q : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27 → Prop}
    (h : ∀ {𝔖 : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27} {Y₀}, 𝔖.IsRefinement 𝔟.M₁ n (π) Y₀ →
      (∃ h, 𝔖.IsSupport K.eM₁ h K.R₂) → 𝔖.X ⊆ Y → (∀ i, 𝔖.D.Ω i ⊆ (newSeq).Ω i) → Q 𝔖) :
    Q (h𝒳.firstSetting 𝔟 hL ((π).unionSites Y₃)) ∧
      Q (h𝒳.secondSetting 𝔟 hL ((π).unionSites Y₂)) ∧
      Q (h𝒳.thirdSetting 𝔟 hL ((π).unionSites Y₁)) := by
  have hM₁pos : 0 < 𝔟.M₁ := hO.M₁_eq.symm ▸ K.M₁_pos
  have h₃ := ((π).subset_enlargeSites 1 _).trans hY.third
  refine ⟨?_, ?_, ?_⟩
  · refine h (DomainSeq.isRefinement_localisedSetting
      (CubeGrid.unionSites_mem_domainSites.2 hY₃)) ⟨hO.eM₁_le, ?_⟩ hY.third (fun _ ↦ subset_rfl)
    have hun := CubeGrid.isUnion_unionSites (g := π) Y₃
    refine DomainSeq.isSupport_localisedSetting (heM₁ := hO.eM₁_le) ?_
      (fun _ ↦ 𝔟.isUnion_grid_of_isUnion_pi hun) hM₁pos hO.R₂_mul_M₁_le
    exact hun.of_dvd (Scales.grid_side_dvd _ _ (by have := hO.eM₁_le_eM; omega))
  · have hh := isHoleRefinement_secondSetting (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL)
      h1 hn hY₂.isConn hY₂.subset_of_nonempty_inter
    exact h (hh.isRefinement (by omega) 𝔟.M₁_le ℓ.ord_le (𝔟.twelve_mul_le_pi_side hL ℓ.ord_le))
      ⟨_, isSupport_outerSetting hh hM₁pos hO.eM₁_le_eM hO.R₂_mul_M₁_le⟩
      (hY.second.trans h₃) (fun i ↦ chainOldΩ_subset_chainNewΩ i)
  · have hh := isHoleRefinement_thirdSetting (h𝒳 := h𝒳) (𝔟 := 𝔟) (hL := hL)
      h1 hn hY₁.isConn hY₁.subset_of_nonempty_inter
    exact h (hh.isRefinement (by omega) 𝔟.M₁_le ℓ.ord_le (𝔟.twelve_mul_le_pi_side hL ℓ.ord_le))
      ⟨_, isSupport_outerSetting hh hM₁pos hO.eM₁_le_eM hO.R₂_mul_M₁_le⟩
      (((π).enlargeSites_mono 1 hY.subset₁₂).trans (hY.second.trans h₃))
      (fun i ↦ (h𝒳.Ω_subset_chainOldΩ i).trans (chainOldΩ_subset_chainNewΩ i))

/-- **Core `lem:root-base`** on the standard grid, conditional on the uniform one-setting
input `lem:reference-field`(ii). The torus is included by taking the full support.
The block size exception applies also if the field itself is trivial, as needed for
`lem:layer-base`. Membership in `regularFields` gives exactly the plaquette and interior
current estimates, including at sites outside the three settings. -/
theorem root_base (hO : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG)
    (hS : HasSupportMovedMinimiser K 𝔟.hr 𝔟.hG Kd)
    (hRef : K.IsLocalReferenceConstants 𝔟.hG 𝔟.eMc cR CR) (hCR : 1 ≤ CR)
    (hQ : K.HasReferenceBases 𝔟.hr 𝔟.hG Kd ν 𝔟.eMc cQ CQ')
    (hc : K.B₃ * cQ ≤ cR) (hC : max (CR * K.B₃) (2 * Kd.B₆ * Kd.Cd) ≤ CQ')
    (hbox : K.HasRootBoxGauges 𝔟.hG B₄) (hβ : 0 < (1 + ν.βd) / 2) (hβ' : (1 + ν.βd) / 2 < 1)
    (hR : C.L ≤ C.R n) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hY₁ : ℓ.IsConfigDomain 𝒳 Y₁) (hY₂ : ℓ.IsConfigDomain 𝒳 Y₂) (hY₃ : Cubes.IsConn Y₃)
    (hY : ℓ.HasChainCollars 𝔟 ((π).unionSites Y₁) ((π).unionSites Y₂) ((π).unionSites Y₃) Y)
    (hec : 𝔟.eMc ≤ e) (hsize : C.eM ≤ e ∨ V = 1 ∨ restrict W.sites U = 1) (hsep : 27 ≤ R)
    (hW : Y ⊆ W.sites) (hΩ : ∀ i, (newSeq).Ω i ∩ Y ⊆ D.Ω i)
    (hε : 0 ≤ ε) (hεq : ε ≤ cQ) (hεg : ε ≤ (8 * CQ')⁻¹)
    (hεM : ε ≤ K.a₁v * K.R₂ * K.M₁ / (54 * C.M)) (hεa : Kd.Cd' * ε ≤ K.a₁v)
    (hV : IsRegularData 𝔟.hr D W.sites V ε)
    (hU : restrict W.sites U = axialMinimiser 𝔟.hr D W.sites 𝔟.hG
      (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) K.a₀v K.a₁v V) :
    h𝒳.IsChainBase 𝔟 hL ν Y₁ Y₂ Y₃ Y (rowPolydiscC G _ (Kd.Cd * ε))
        (rowPolydisc G _ (Kd.Cd * ε)) U rootForm (216 * max 1 (B₄ ((1 + ν.βd) / 2) / K.B₃))
        (CR * K.B₃ * ε) (CQ' * ε) ∧
      restrict Y U ∈ regularFields (newSeq) Y 𝔟.hG (K.B₃ * ε) ∧
      ∀ B ∈ rowPolydiscC G _ (Kd.Cd * ε), ∀ x ∈ Y,
        unitNorm U.toConfig (rootForm B) ((newSeq).spacingAt x) x ≤ CQ' * ε := by
  have hfit := K.fits_of_le rfl 𝔟.heMc hO.R₂_mul_M₁_le (by omega) hec D
  have H := hK.minimiserHyp hfit W
  have H' := H.toMinimiserUniquenessHyp
  have hε' := Kd.le_of_Cd'_mul_le hε hεa
  have hreg : restrict W.sites U ∈ regularFields D W.sites 𝔟.hG (K.B₃ * ε) := by
    rw [hU]
    exact H'.axialMinimiser_mem_regularFields _ hε hε' hV
  have hmin : IsMinimal 𝔟.hr D W.sites 𝔟.hG K.a₀v V (restrict W.sites U) := by
    rw [hU]
    exact H'.isMinimal_axialMinimiser _ (hV.mono hε')
  have hbase := hS D hfit hM₁ W
    (hO.L_mul_R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos hec)) hsep
    V _ ε hε hεa hV hmin U rfl
  have hα := mul_nonneg K.B₃_nonneg hε
  have hCQ := (mul_pos (zero_lt_one.trans_le hCR) K.B₃_pos).trans_le ((le_max_left _ _).trans hC)
  have hsmall : CQ' * ε ≤ 1 / 8 := by
    rw [← one_div] at hεg
    linarith [(le_div_iff₀ (by positivity)).1 hεg]
  obtain ⟨hregY, hnorm⟩ := hbase.root_base_bounds hreg hW hΩ hε ((le_max_right _ _).trans hC)
  refine ⟨?_, hregY, hnorm⟩
  have hlink {𝔖 : LocalisedSetting C.eM_le_mT 27 𝔟.heMc 27} {Y₀}
      (href : 𝔖.IsRefinement 𝔟.M₁ n (π) Y₀) (hs : ∃ h, 𝔖.IsSupport K.eM₁ h K.R₂)
      (hX : 𝔖.X ⊆ Y) (hD : ∀ i, 𝔖.D.Ω i ⊆ (newSeq).Ω i) :
      𝔖.IsChainBaseAt 𝔟.hr 𝔟.hG ν (rowPolydiscC G _ (Kd.Cd * ε))
        (rowPolydisc G _ (Kd.Cd * ε)) U rootForm (CR * K.B₃ * ε) (CQ' * ε) := by
    have hsub (i) : 𝔖.D.Ω i ∩ 𝔖.X ⊆ D.Ω i := (inter_subset_inter (hD i) hX).trans (hΩ i)
    rw [hO.M₁_eq] at href
    refine ⟨?_, hQ.2 rfl 𝔟.eMc_add_two_le (by omega) ℓ.ord_le href hs hec hsep W
      (hX.trans hW) hsub hε hεq hsmall hεa hV hU hbase, fun B hB x hx ↦ ?_⟩
    · rw [mul_assoc]
      exact hRef.isReferenceField_restrict rfl 𝔟.eMc_le_eM le_rfl ℓ.ord_le (by omega)
        𝔟.eMc_add_two_le href hs (hX.trans hW) (fun i _ _ ↦ hsub i) hα
        ((mul_le_mul_of_nonneg_left hεq K.B₃_nonneg).trans hc) hreg
    · exact (unitNorm_mono_unit (𝔖.D.spacingAt_pos x).le
        (DomainSeq.spacingAt_le_of_Ω_subset hD x)).trans (hnorm B hB x (hX hx))
  have h₃ := ((π).subset_enlargeSites 1 _).trans hY.third
  obtain ⟨hfirst, hsecond, hthird⟩ :=
    forall_setting (h𝒳 := h𝒳) (hL := hL) hO h1 hn hY₁ hY₂ hY₃ hY hlink
  refine {
    form_mem := fun _ hB c _ ↦ hbase.backgroundForm_mem_lieC hB c.1 c.2
    real := fun _ hB c _ ↦ hbase.isGField_backgroundForm hB c.1 c.2
    axial := ?_
    boxes := ?_
    first := hfirst
    second := hsecond
    third := hthird }
  · have hax := H'.isAxialGaugeOn_axialMinimiser
      (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) (hV.mono hε')
    rw [← hU] at hax
    have hu : D.IsAxialGauge (TransportRule.mean C.toScales 𝔟.hr 𝔟.hG) 𝔟.hr U :=
      (DomainSeq.isAxialGauge_congr W.Ω_one_subset fun _ hb ↦ extend_of_mem _ _ hb).1 hax
    exact fun x hx m hm ↦ hu x m (hm.trans_le ((D.toDomSeq.mem_iff x _).1
      (hΩ _ (mem_inter.2 ⟨(newSeq).toDomSeq.mem_sc x, hx⟩))))
  · intro X hX hXY
    have hXY' := (CubeGrid.unionSites_mono hXY).trans h₃
    have hxW := hXY'.trans hW
    have hsub := subset_inter hxW ((subset_inter
      (h𝒳.unionSites_subset_chainNewSeq_Ω hL hX) hXY').trans (hΩ n))
    have hΛ : 0 ≤ 216 * max 1 (B₄ ((1 + ν.βd) / 2) / K.B₃) * (C.M : ℝ) := by positivity
    rcases hsize with hM | htriv
    · obtain ⟨t, ht, v, A, hf⟩ := hbox rfl hO.eM₁_le_eM hL hR (h𝒳 X hX) hM hsep
        W.Ω_one_subset hsub hε hεM hreg _ hβ hβ'
      refine ⟨t, ht.trans (mul_le_mul_of_nonneg_left ?_ hΛ), v, A, hf⟩
      rw [mul_assoc]
      exact le_mul_of_one_le_left hα hCR
    · have hu : restrict W.sites U = 1 := by
        rcases htriv with rfl | hu
        · exact hU.trans (axialMinimiser_one H.two_mul_L_le H.containsLayerBlocks
            H.containsΩOneBonds H.minimalOrbit H.a₀v_nonneg H.a₁v_nonneg
            (TransportRule.mean_transportsOne _ _))
        exact hu
      have heq := eqOnBondsIn_toConfig_extend_restrict W.sites U 1
      rw [hu, toConfig_extend_one_one] at heq
      refine ⟨0, mul_nonneg hΛ (by rw [mul_assoc]; exact mul_nonneg (by linarith) hα),
        1, 0, (isBoxFrame_one le_rfl _).congr_field ?_⟩
      exact heq.mono ((h𝒳 X hX).treatedBox_subset_unionSites.trans hxW)

end Label.AreSmallOld

end CoreLean.WilsonLoop
