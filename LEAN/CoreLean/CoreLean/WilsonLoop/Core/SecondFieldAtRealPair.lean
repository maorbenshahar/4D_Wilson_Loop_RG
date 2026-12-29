module

public import CoreLean.WilsonLoop.Core.ChainSecondBoundary
public import CoreLean.WilsonLoop.Core.ChainSecondEntry
public import CoreLean.WilsonLoop.Core.PairFrameGauge

/-!
# The arguments of the second link at a real pair

At a real pair the first configuration `c₃` of the chain is on its support a gauge field `F₃`, and
the second field `𝐇₂` can be formed in the frame `(F₃, 0, 0, J(F₃); 1)`.  The hypotheses of
`prop:second-configuration` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`) read it in the frame
of the first configuration, as `𝐇'₂ = Ad_{k₃}⁻¹𝐇₂`.  `lem:boundary-field-second` bounds `𝐇'₂` near
the boundary of `Y₂`, for the field formed in the frame with the transformation `k₃`.  As the field
is a function of the pair, and not of its frame, the bound holds for the field in the first frame.

## Main statements

* `DomainSeq.paramCubeField_mem_lieC`: the fields of the chain have their values in `𝔤ᶜ`.
* `LocalisedSetting.DecaysNearBoundary.unitNormOn_boundarySites_le`: a bound near the boundary of
  `Y₂` in terms of the number of `eq:second-smallness`.
* `Label.AreSmallOld.secondField_ofPairGauge_eq`: `𝐇₂` in the two frames.
* `Label.AreSmallOld.exists_secondField_ofPair_decaysNearBoundary`: `eq:boundary-field-second` for
  the field in the frame `(F₃, 0, 0, J(F₃); 1)`.

## References

* Core, `lem:boundary-field-second`, `eq:boundary-field-second`, `eq:second-smallness`,
  `def:chain-entries`(i), `def:chain-fields`, `prop:parameter-field`(iii).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks CubeGrid Lattices SequenceIndex SupportField Transports WalkLocal

open scoped Label

variable {N : ℕ}

/-! ### The values of the fields -/

section Values

variable [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {C : CubeSystem} {e R n : ℕ}
  {he : e ≤ C.mT} [NeZero R] {D : DomainSeq C.toScales e he R} {hn : n ≤ C.k} {κ : ℝ}
  {ΩD} {E : ParameterFamilies D.toSeqDom hG C.eM n κ ΩD} {A₀ : Finset (C.pi n hn).Idx}
  {s : (C.pi n hn).Idx → ℂ} {F : PairFrame N C.size}
  {𝔟 : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

/-- **The fields of the chain have their values in `𝔤ᶜ`** (Core, `prop:parameter-field`(iii),
`def:chain-fields`), if the adjoint action of the transformation of the frame maps `𝔤ᶜ` to itself on
the cubes of the field. -/
theorem DomainSeq.paramCubeField_mem_lieC
    (hF : ∀ x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s), F.gauge x ∈ G.lieCStabilizer)
    (μ : Fin 4) (x : Site C.size) : D.paramCubeField E A₀ s F 𝔟 μ x ∈ G.lieC := by
  by_cases hx : x ∈ (C.pi n hn).unionSites (CubeSystem.fieldCubes A₀ s)
  swap
  · rw [DomainSeq.paramCubeField_apply_eq_zero hx]
    exact (G.lieCSubmodule hG).zero_mem
  rw [paramCubeField, Form1.cast_apply_eq, ParameterFamilies.framedField, AdF1]
  refine GaugeGroup.Ad_mem_lieC_of_mem_lieCStabilizer ?_ ?_
  · simpa [PairFrame.toGauge] using hF x hx
  · exact (G.lieCSubmodule hG).sub_mem (retainedTripleFineSpace_mem_lie hG _ _ _ _)
      (retainedTripleFineSpace_mem_lie hG _ _ _ _)

end Values

/-! ### The number of the boundary -/

section Boundary

variable {S : Scales} {e₁ e₁' : ℕ} {he₁ : e₁ ≤ S.mT} {he₁' : e₁' ≤ S.mT} {R₁ R₁' : ℕ}
  {𝔖' : LocalisedSetting he₁ R₁ he₁' R₁'} {e₂ e₂' : ℕ} {he₂ : e₂ ≤ S.mT} {he₂' : e₂' ≤ S.mT}
  {R₂ R₂' : ℕ} [NeZero R₂'] {𝔖 : LocalisedSetting he₂ R₂ he₂' R₂'} {n : ℕ}
  {Y₀ : Finset (Site S.size)}

omit [NeZero R₂'] in
/-- The sites of `S_∂` (Core, before `eq:boundary-norm`) are within `7M_c a_n` of the domain and of
its complement. -/
theorem LocalisedSetting.mem_siteNbhd_of_mem_boundarySites {y : Site S.size}
    (hy : y ∈ 𝔖.boundarySites n Y₀) :
    y ∈ siteNbhd Y₀ (7 * (S.L ^ e₂' * S.L ^ n)) ∧
      y ∈ siteNbhd Y₀ᶜ (7 * (S.L ^ e₂' * S.L ^ n)) := by
  obtain ⟨h₁, h₂⟩ := mem_inter.1 hy
  have hL : 0 < S.L ^ e₂' * S.L ^ n := Nat.mul_pos (Nat.pow_pos S.L_pos) (Nat.pow_pos S.L_pos)
  refine ⟨siteNbhd_mono subset_rfl (by omega) (mem_inter.1 h₁).2, siteNbhd_mono subset_rfl ?_ h₂⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_right _ (by norm_num)

/-- **A field which decays near the boundary of its domain has a small number `n^∂`** (Core, the
last statement of `lem:boundary-field-second`: "the number `ς` of `eq:second-smallness` is at most
`2ς₃`"): if `N(H; y) + [H]_β(y) ≤ B 4^{-(n-m(y))}` at the sites within `7M_c a_n` of `Y°` and of its
complement, then `sup_{y ∈ S_∂} e^{-δd'(x, y)} N(H; y) ≤ B`.  The two sequences may differ; they
have the same layers at the sites in question.  The second gauge field `U'` need agree with `U` near
`Y°` only, as the restriction of `U` to `Y°^∼` does. -/
theorem LocalisedSetting.DecaysNearBoundary.unitNormOn_boundarySites_le {β B δ : ℝ}
    {U U' : Config N S.size} {H : Form1 N S.size} {D : Finset (Site S.size)}
    (h : 𝔖'.DecaysNearBoundary β U H Y₀ (7 * (S.L ^ e₂' * S.L ^ n)) n B) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hsc : ∀ y ∈ siteNbhd Y₀ (7 * (S.L ^ e₂' * S.L ^ n)),
      y ∈ siteNbhd Y₀ᶜ (7 * (S.L ^ e₂' * S.L ^ n)) →
        𝔖'.D.toDomSeq.sc y = 𝔖.D.toDomSeq.sc y)
    (hU : EqOnBondsIn D U' U) (hD : siteNbhd Y₀ 2 ⊆ D) (x : Site S.size) :
    𝔖.unitNormOn (𝔖.boundarySites n Y₀) δ U' H x ≤ B := by
  refine (LocalisedSetting.unitNormOn_le_iff hB).2 fun y hy ↦ ?_
  have hy₁ := (mem_inter.1 (mem_inter.1 hy).1).2
  rw [unitNorm_congr hU (hD (siteNbhd_mono subset_rfl (by norm_num) hy₁)) fun μ ↦
    hD (siteNbhd_siteNbhd_subset _ 1 1 (mem_siteNbhd.2 ⟨y, hy₁, dinf_add_unit y μ⟩))]
  obtain ⟨h₁, h₂⟩ := LocalisedSetting.mem_siteNbhd_of_mem_boundarySites hy
  have hs : 𝔖.D.spacingAt y = 𝔖'.D.spacingAt y := by
    rw [DomainSeq.spacingAt, DomainSeq.spacingAt, hsc y h₁ h₂]
  have hN := unitNorm_nonneg (U := U) (c := H) (x := y) (𝔖.D.spacingAt_pos y).le
  calc _ ≤ 1 * unitNorm U H (𝔖.D.spacingAt y) y := by
        gcongr
        refine Real.exp_le_one_iff.2 ?_
        have := 𝔖.D'.siteDist_nonneg x y
        nlinarith
    _ ≤ B * (1 / 4) ^ (n - 𝔖'.D.toDomSeq.sc y) := by
        rw [one_mul, hs]
        exact (le_add_of_nonneg_right LocalisedSetting.unitHolder_nonneg).trans (h y h₁ h₂)
    _ ≤ B := mul_le_of_le_one_right hB (pow_le_one₀ (by norm_num) (by norm_num))

end Boundary

/-! ### The field in the two frames -/

namespace Label.AreSmallOld

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L}

/-- **The field `𝐇₂` is the function at the pair of its frame** (Core, `lem:boundary-field-second`,
`def:chain-entries`(i)), for the pair `(F₃, J)` of a gauge field `F₃`: it is the same form in the
frame `(F₃^{k⁻¹}, 0, 0, Ad_k⁻¹J; k)`, for a transformation `k` with values in `G`, and in the frame
`(F₃, 0, 0, J; 1)`. -/
theorem secondField_ofPairGauge_eq {𝔟 : BoundaryParams C G} {hG : G.LieInput}
    {Y : Finset (C.pi n ℓ.ord_le).Idx} (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) {eW : ℕ}
    {hw : eW ≤ 𝔟.eMc} {κ : ℝ}
    {ΩD} {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hG C.eM n κ ΩD}
    (hE : E.IsPairFunction) {s₂ : (C.pi n ℓ.ord_le).Idx → ℂ} {W₀ : ComplexData N C.toScales}
    {V : Config N C.size} {F₃ : GField G C.size} {J : Form1 N C.size} {k : Site C.size → G.carrier}
    (h : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₂ (.ofPairGauge F₃.toConfig J fun x ↦ k x)
        (Cubes.shrink 1 Y))
    (h' : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₂ (.ofPair F₃.toConfig J) (Cubes.shrink 1 Y))
    (h𝔟 : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₂ (.ofPairGauge F₃.toConfig J fun x ↦ k x) 16
        (h𝒳.secondFieldRows hL 𝔟 hw W₀ V F₃.toConfig))
    (h𝔟' : outerWalkSeq[h𝒳, hL, 𝔟, hw].IsSmallCubeData E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y) s₂ (.ofPair F₃.toConfig J) 1
        (h𝒳.secondFieldRows hL 𝔟 hw W₀ V F₃.toConfig)) :
    h𝒳.secondField hL 𝔟 Y s₂ E W₀ V (.ofPairGauge F₃.toConfig J fun x ↦ k x) =
      h𝒳.secondField hL 𝔟 Y s₂ E W₀ V (.ofPair F₃.toConfig J) := by
  have hF := PairFrame.samePairOn_ofPair (G := G) (a := (C.spacing 0 : ℂ))
    (X := (C.pi n ℓ.ord_le).unionSites Y)
    (F := .ofPairGauge F₃.toConfig J fun x ↦ (k x : (Matrix (Fin N) (Fin N) ℂ)ˣ))
    fun x _ ↦ (k x).2
  rw [PairFrame.pairConfig_ofPairGauge, PairFrame.pairEntry_ofPairGauge] at hF
  exact secondField_eq_of_samePairOn hE hY h h' (fun _ _ ↦ rfl) (fun _ _ _ _ _ ↦ rfl)
    (EqOnBondsIn.refl _ _) hF (fun b _ ↦ G.carrier_le_complexified (F₃ b.1 b.2).2)
      (by rwa [PairFrame.pairConfig_ofPairGauge]) (by rwa [PairFrame.pairConfig_ofPair])

variable {𝔫 : StageNumbers C G}

/-- **`lem:boundary-field-second` for the field at a real first configuration** (Core), formed in
the frame `(F₃, 0, 0, J(F₃); 1)`.  There are `c₀ > 0` and `K_𝔟`, which depend on `L`, `G` and the
number `C_𝔟` of the boxes only, and for the numbers `C₁₉` and `δ₅ = θ/2` of `prop:parameter-field` a
number `C₃₇`, chosen before the block size, the label and the fields, with the following property.

Let `Y₂` and `Y₃` be the domains of `def:chain-pair`, let the frame `(W₃, k₃)` of the first
configuration, `W₃ = e^{ia₀𝔶₃}W₀`, have the properties of `prop:first-configuration`
(`Label.AreSmallOld.IsFirstFrame`) with the constant `K₁`, and let `W₃^{k₃}` be on `Y₃` a gauge
field `F₃`, with `k₃ ∈ G`.  Let `F₃` and the reference data `W₀` of the boxes be near the trivial
configuration in the boxes, with the numbers `C_𝔟Mς₃`, and let `F₃` with its current be admissible
in all its gauges, as a regular field is
(`ArgumentNumbers.Supplies.isCubeFieldDefined_ofPairGauge`).  Let `Mς₃ ≤ c₀` and
`2⁸ e^{112κ₁}K_𝔟Mς₃ ≤ c₁₂`.  Then

* the field `𝐇₂` has its values in `𝔤ᶜ`;
* at the sites within `7M_c a_n` of `Y₂` and of its complement, in the layer `m` of the old
  sequence, the field `𝐇'₂ = Ad_{k₃}⁻¹𝐇₂` satisfies
  `N(𝐇'₂; y) + [𝐇'₂]_β(y) ≤ C₃₇ e^{112κ₁ - δ₅M} Mς₃ 4^{-(n-m)}` (`eq:boundary-field-second`).

The bound `eq:boundary-field-condition` of `𝐇'₂` follows by
`LocalisedSetting.DecaysNearBoundary.isBoundarySmall_of_isAdmissible` from
`eq:boundary-room-second`. -/
theorem exists_secondField_ofPair_decaysNearBoundary (hG : G.LieInput) (L : ℕ) {C𝔟 : ℝ}
    (hC𝔟 : 0 ≤ C𝔟) :
    ∃ c₀ > (0 : ℝ), ∃ K𝔟 ≥ (0 : ℝ), ∀ C₁₉ θ : ℝ, 0 ≤ C₁₉ → ∃ C₃₇ ≥ (0 : ℝ),
      ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers}
        {Y₃ Y₂ Y' : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G} {Wp : Finset (Site C.size)},
      ℓ.AreConfigDomains 𝒳 Wp Y₂ Y₃ →
      ∀ {K₁ τ₀ ς' ς₃ : ℝ} {B : FlowBase N C.toScales} {y₃ : Form1 N C.size}
        {k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
        {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
        {F₃ : GField G C.size} {W₀ : ComplexData N C.toScales} {V : Config N C.size},
      h𝒳.IsFirstFrame hL 𝔫 ν Y₃ Y' Z K₁ τ₀ ς' B h₀ y₃ k₃ → K₁ * (τ₀ + ς') ≤ 1 →
      EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y₃) F₃.toConfig
        ((expMul (C.spacing 0 : ℂ) y₃ B.config).gauge k₃) →
      (∀ x ∈ (C.pi n ℓ.ord_le).unionSites Y₃, k₃ x ∈ G.carrier) →
      0 ≤ ς₃ → C.M * ς₃ ≤ c₀ →
      h𝒳.IsFirstConfigNearBoxes hL 𝔫.toBoundaryParams Y₃ W₀ F₃.toConfig ((9 / 4) ^ 2)
        (C𝔟 * (C.M * ς₃)) (C𝔟 * (C.M * ς₃)) (C𝔟 * (C.M * ς₃)) →
      ∀ {eW : ℕ} {hw : eW ≤ 𝔫.toBoundaryParams.eMc} {κ : ℝ}
        {ΩD}
        {E : ParameterFamilies outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].toSeqDom hG
          C.eM n κ ΩD},
      E.IsPairFunction → E.C₁₉ = C₁₉ → E.θ = θ → E.β ≤ 1 → 2 ≤ θ / 2 * C.M →
      ∀ {s₂ : (C.pi n ℓ.ord_le).Idx → ℂ},
      (∀ k : Site C.size → G.carrier,
        outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].IsCubeFieldDefined E
          (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂
            (.ofPairGauge F₃.toConfig (current (C.spacing 0 : ℂ) hG F₃.toConfig) fun x ↦ k x)
              (Cubes.shrink 1 Y₃)) →
      16 * 16 * Real.exp (112 * κ) * (K𝔟 * (C.M * ς₃)) ≤ E.c₁₂ →
      ∀ {H₂ : Form1 N C.size}, H₂ = h𝒳.secondField hL 𝔫.toBoundaryParams Y₃ s₂ E W₀ V
        (.ofPair F₃.toConfig (current (C.spacing 0 : ℂ) hG F₃.toConfig)) →
      (∀ μ x, H₂ μ x ∈ G.lieC) ∧
      ∀ {e' R' : ℕ} {he' : e' ≤ C.mT}
        (𝔖 : LocalisedSetting (hw.trans 𝔫.toBoundaryParams.heMc)
          (27 * C.L ^ (𝔫.toBoundaryParams.eMc - eW)) he' R'),
      𝔖.D = outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw] →
      𝔖.DecaysNearBoundary E.β Z.base.toConfig (AdF1 k₃⁻¹ H₂) ((C.pi n ℓ.ord_le).unionSites Y₂)
        (7 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) n
          (C₃₇ * Real.exp (112 * κ - θ / 2 * C.M) * C.M * ς₃) := by
  obtain ⟨c₀, hc₀, K𝔟, hK𝔟, H⟩ :=
    exists_secondField_boundary G hG L (K := (9 / 4) ^ 2) (by norm_num) hC𝔟
  refine ⟨c₀, hc₀, K𝔟, hK𝔟, fun C₁₉ θ hC₁₉ ↦ ?_⟩
  obtain ⟨C₃₇, hC₃₇, H⟩ := H C₁₉ θ hC₁₉
  refine ⟨C₃₇, hC₃₇, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL 𝔫 ν Y₃ Y₂ Y' Z Wp hD K₁ τ₀ ς' ς₃ B y₃ k₃ h₀ F₃ W₀ V hframe hmove heq hk
    hς₀ hς hnear eW hw κ ΩD E hE hE₁₉ hEθ hEβ hθM s₂ hdef hc₁₂ H₂ hH₂
  classical
  have hY₃ := hD.first.subset_of_nonempty_inter
  set J := current (C.spacing 0 : ℂ) hG F₃.toConfig
  -- the transformation `k₃`, continued by one
  set k : Site C.size → G.carrier := fun x ↦
    if hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y₃ then ⟨k₃ x, hk x hx⟩ else 1 with hkdef
  have hkk {x} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y₃) :
      (k x : (Matrix (Fin N) (Fin N) ℂ)ˣ) = k₃ x := by simp only [hkdef, dite_eq_left hx]
  have hdef₁ : outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].IsCubeFieldDefined E
      (ℓ.chainFieldCentre P.toOperationParams 𝒳 Y₃) s₂ (.ofPair F₃.toConfig J)
        (Cubes.shrink 1 Y₃) := by
    have h := hdef 1
    rwa [show (fun x ↦ (((1 : Site C.size → G.carrier) x : G.carrier) :
      (Matrix (Fin N) (Fin N) ℂ)ˣ)) = 1 from rfl, PairFrame.ofPairGauge_one] at h
  obtain ⟨hsm, hbd⟩ := H C hCL n ℓ P 𝒳 h𝒳 hL 𝔫.toBoundaryParams Y₂ Y₃
    hD.second.subset_of_nonempty_inter hY₃ eW hw κ E hE₁₉ hEθ hEβ hθM V W₀
      (.ofPairGauge F₃.toConfig J fun x ↦ k x) ς₃ hς₀ hς
        ((PairFrame.pairConfig_ofPairGauge _ _ _).symm ▸ hnear)
          (.of_gauge_mem fun x _ ↦ (k x).2) s₂ (hdef k) 16 (by norm_num) hc₁₂
  have hc₁₂' : 16 * 1 * Real.exp (112 * κ) * (K𝔟 * (C.M * ς₃)) ≤ E.c₁₂ := by
    refine le_trans ?_ hc₁₂
    gcongr
    norm_num
  obtain ⟨hsm₁, -⟩ := H C hCL n ℓ P 𝒳 h𝒳 hL 𝔫.toBoundaryParams Y₂ Y₃
    hD.second.subset_of_nonempty_inter hY₃ eW hw κ E hE₁₉ hEθ hEβ hθM V W₀
      (.ofPair F₃.toConfig J) ς₃ hς₀ hς ((PairFrame.pairConfig_ofPair _ _).symm ▸ hnear)
        (.of_gauge_eq_one _ rfl) s₂ hdef₁ 1 le_rfl hc₁₂'
  have hfield := secondField_ofPairGauge_eq hY₃ hE (W₀ := W₀) (V := V) (hdef k) hdef₁
    (by simpa using hsm) (by simpa using hsm₁)
  have hsub := (unionSites_mono (h𝒳.fieldCubes_subset_shrink hY₃ hdef₁.parameters)).trans
    (unionSites_mono (g := C.pi n ℓ.ord_le) (Cubes.shrink_subset 1 Y₃))
  have hmem : ∀ μ x, H₂ μ x ∈ G.lieC := by
    rw [hH₂]
    exact DomainSeq.paramCubeField_mem_lieC fun _ _ ↦ (G.lieCStabilizer).one_mem
  have hzero : ∀ x ∉ (C.pi n ℓ.ord_le).unionSites Y₃, ∀ μ, H₂ μ x = 0 := by
    rw [hH₂]
    exact fun x hx ↦ DomainSeq.paramCubeField_apply_eq_zero fun h ↦ hx (hsub h)
  refine ⟨hmem, fun {e' R' he'} 𝔖 h𝔖 ↦ ?_⟩
  -- the field vanishes off `Y₃`
  have hAd : AdF1 k₃⁻¹ H₂ = AdF1 (fun x ↦ (k x : (Matrix (Fin N) (Fin N) ℂ)ˣ))⁻¹ H₂ := by
    funext μ x
    by_cases hx : x ∈ (C.pi n ℓ.ord_le).unionSites Y₃
    · simp only [AdF1, Pi.inv_apply, hkk hx]
    · simp [AdF1, Ad, hzero x hx μ]
  obtain ⟨A₃, hA₃⟩ := hframe.exists_isOverOn hw 0
  -- the neighbourhood of `Y₂` lies in `Y₃`, with the next sites
  have hnbhd : siteNbhd (siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)
      (9 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n))) 1 ⊆ (C.pi n ℓ.ord_le).unionSites Y₃ := by
    refine ((siteNbhd_siteNbhd_subset _ _ _).trans (siteNbhd_mono subset_rfl ?_)).trans
      (((C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _).trans hD.enlargeSites_subset)
    have h := C.pow_eMc_le_M hL 𝔫.toBoundaryParams.eMc_add_two_le
    have h₁ : 0 < C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n :=
      Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
    have h₂ := Nat.mul_le_mul_right (C.L ^ n) h
    rw [mul_one, C.pi_side ℓ.ord_le]
    rw [mul_assoc] at h₂
    omega
  have hover : (PairFrame.ofPairGauge F₃.toConfig J fun x ↦
      (k x : (Matrix (Fin N) (Fin N) ℂ)ˣ)).IsOverOn
        outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw] Z.base.toConfig (K₁ * (τ₀ + ς')) A₃
          (siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)
            (9 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n)) ∩
            siteNbhd ((C.pi n ℓ.ord_le).unionSites Y₂)ᶜ
              (9 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ n))) := by
    refine ⟨fun x hx μ ↦ ?_, fun x hx ↦ hA₃.norm_le x (hnbhd ?_),
      fun x hx ↦ hA₃.norm_gradU_le x (hnbhd ?_)⟩
    · have h₁ := hnbhd (subset_siteNbhd _ _ (mem_inter.1 hx).1)
      have h₂ := hnbhd (mem_siteNbhd.2 ⟨x, (mem_inter.1 hx).1, dinf_add_unit x μ⟩)
      rw [← hA₃.config_eq x h₁ μ]
      simp only [PairFrame.ofPairGauge, Config.gauge, Pi.inv_apply, hkk h₁, hkk h₂,
        heq (μ, x) (mem_bondsIn.2 ⟨h₁, h₂⟩), FlowBase.pairFrame_config]
      group
    all_goals exact subset_siteNbhd _ _ (mem_inter.1 hx).1
  rw [hAd, hH₂, ← hfield]
  exact (hbd Z.base _ A₃ hmove hover e' R' he' 𝔖 h𝔖).1

end Label.AreSmallOld

end CoreLean.WilsonLoop
