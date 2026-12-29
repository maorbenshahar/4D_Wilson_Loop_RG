module

public import CoreLean.WilsonLoop.Core.ThirdConfigEvaluation
public import CoreLean.WilsonLoop.Core.ThirdConfigInputsEmpty
public import CoreLean.WilsonLoop.Proof.ThirdConfigRunInputs

/-!
# The two cases of the third configuration

For `prop:third-configuration` the choice between the two constructions
is made on the domain, independently of the evaluation pair. In the
empty case there is no hole in the enlarged domain. Use the regular
centre already selected for the localised sequence by `lem:third-exists`.
The choice of maps and the tests on the sources are shared by both cases.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open RetainedSmallField Blocks CubeGrid LatticeKappa SmallFieldBlocks Transports
open AverageHolo SequenceIndex RetainedGauge RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {Y₁ Y₂ Y₃ : Finset (C.pi n ℓ.ord_le).Idx} {ν : FlowNumbers} {Z : ℓ.ChainCentre G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {K : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
  {𝒬 : ThirdExistsNumbers} {c₉ B₈ ε εs ϑ₁ aᵥ t tΛ τ₀ : ℝ}
  {Zr : MinimiserCentre G C.toScales} {U₀ : GField G C.size}

local notation "D₁" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₁
local notation "D₂" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₂
local notation "D₃" => CubeGrid.unionSites (C.pi n ℓ.ord_le) Y₃
local notation "hr₁" => CubeTestParams.hr
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hG₁" => CubeTestParams.hG
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "mc" => CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫))
local notation "hₛ" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
variable {M₃ M₂ : LinkMaps N C.toScales G}
  {v g₃ g₂ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {A₀ S₀ H₁ H₂ H₃ 𝔄 A' : Form1 N C.size} {θ : Site C.size → ℝ} {ς : ℝ}
  {Y : Finset (Site C.size)} {q : PairOn N Y}
  {B : FlowBase N C.toScales} {A : ℓ.ChainArguments N}

local notation "s₀" => c₉ * ((CubeSystem.M C : ℝ)⁻¹ ^ 10)
local notation "ϑbox" => ThirdExistsNumbers.boxMove 𝒬 * (CubeSystem.M C : ℝ) ^ 7 * ε
local notation "e₃" => 32000 * B₈ * (CubeSystem.M C : ℝ) ^ 7 * ε
local notation "y₃" => LinkMaps.firstField M₃ ℓ P 𝒳 𝔫 R s₀ (BodyCentre.box 𝒵) B 𝔄 H₃
local notation "k₃" => LinkMaps.firstGauge M₃ h𝒳 hL 𝔫 R s₀ Y₃ (BodyCentre.box 𝒵) B 𝔄 H₃
local notation "J₂" => secondPairArgument ℓ P 𝒳 𝔫 R s₀ (BodyCentre.box 𝒵) Y₂ v A₀ θ B g₂ A y₃ k₃
local notation "h₂" => secondPairTransform ℓ P 𝒳 𝔫 R s₀ (BodyCentre.box 𝒵) v A k₃
local notation "k₂" => secondGauge h𝒳 hL 𝔫 Y₂ (LinkMaps.move M₂) (LinkMaps.exponent M₂)
  (LinkMaps.factor M₂) (LinkMaps.gauge M₂) J₂ h₂
local notation "c₁" => thirdConfig h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL (Label.supportPlus ℓ)
  D₁ D₂ D₃ Z A
local notation "supp" => D₁ ⊓ Label.chainNewSupport ℓ 𝒳
local notation "cr" => GField.toConfig (SupportField.extend 1
  (SupportField.restrict supp (ChainCentre.field₁ Z)))
local notation "ratio" => C.spacing hₛ / C.spacing n

variable {Q : ComparisonConstants} {c Kh a ρi C₁ C₂ C₃ cR CR κ : ℝ} {m : ℕ}

local notation "distₕ" => (C.L : ℝ) * C.M * C.R (hₛ + 1)
local notation "ω" => Real.exp (-(ComparisonConstants.δ₂ Q * distₕ / 32)) * εs
local notation "cost" => κ * (ς * ratio + ω + ROperationParams.δ' P n)

variable {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)}
  {sh m₂ qE σ₂ ϑ₂ ϑ₅ K₀ K' KE : ℝ}
  {D : ThirdPairData N C.toScales}
local notation "𝔖₁" => thirdSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₁
local notation "𝔖₂" => secondSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₂
local notation "U₁" => SupportField.restrict (LocalisedSetting.X 𝔖₁) (ChainCentre.base Z)
local notation "e" => 6400 * B₈ * (CubeSystem.M C : ℝ) ^ 7 * ε
local notation "fl" => ThirdExistsNumbers.flowConst 𝒬
local notation "cl" => ThirdExistsNumbers.linkConst 𝒬
local notation "cg" => ThirdExistsNumbers.diffConst 𝒬
local notation "Cβ" => ThirdExistsNumbers.holderConst 𝒬
local notation "C₂₈" => ThirdExistsNumbers.mapConst 𝒬
local notation "ϑcol" => ThirdExistsNumbers.flowSmall 𝒬
local notation "ϑf" => ThirdExistsNumbers.linkFlowSmall 𝒬
local notation "ϑ" => ThirdExistsNumbers.linkSmall 𝒬
local notation "𝒜" => LinkMaps.move M₂ J₂
local notation "E₂" => LinkMaps.exponent M₂ J₂
local notation "F₂" => FlowArgument.mk (LinkArgument.toFlowBase J₂) 𝒜 E₂
local notation "y₂" => LinkMaps.field M₂ F₂
local notation "β" => FlowNumbers.βd ν
local notation "V₁" => GField.toConfig (SupportField.extend 1 U₁)
local notation "𝔪₂" => secondBound h𝒳 hL 𝔫 ν Y₂ Y₃ Z fl cl e 𝔄 (ChainArguments.form₃ A) J₂
local notation "Zc" => MinimiserCentre.mk (Data.averages hr₁ (ChainCentre.field₁ Z))
  (ChainCentre.field₁ Z) (BackgroundFieldNumbers.Cd Kd * εs) (BackgroundFieldNumbers.B₆ Kd)

local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "ref₂" => secondReference h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL D₃ h₀ v
local notation "ref₁" => thirdReference h𝒳 hL ref₂ v

local notation "δn" => ROperationParams.δ' P n
local notation "r'" => ς * ratio + sh + ω + δn
local notation "continued" => fun x ↦ ite (x ∈ LocalisedSetting.Y 𝔖₂) (k₂ x) 1
local notation "linkCentre" => LocalisedSetting.IsLinkCentre 𝔖₁ hr₁ hG₁ ν ϑf U₁ ref₁ Zc

local notation "evaluation" => IsThirdEvaluation h𝒳 hL 𝔫 Y₁ Y₂ Y₃ ν Z R 𝒵 f K Kd 𝒬 c₉ B₈ ε εs ϑ₁
  aᵥ t tΛ τ₀ Zr U₀ M₃ M₂ v g₃ g₂ A₀ S₀ H₁ H₂ H₃ 𝔄 A' θ
  ς q B A Q c Kh a ρi C₁ C₂ C₃ cR CR κ m h₀ sh m₂ qE σ₂ ϑ₂ ϑ₅ K₀ K' KE D

variable {aX : Finset (C.pi n ℓ.ord_le).Idx → Form1 N C.size}
  {kX eX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {δmax : ℝ} {tail : Finset (C.pi n ℓ.ord_le).Idx → ℝ}
  {DX : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℝ}
  {dj : Finset (C.pi n ℓ.ord_le).Idx → Site C.size → ℕ → ℝ}
  {T : Type*} {U Uℝ : Set T} {u : T} {W : T → Config N C.size}
  {Xc : Finset (C.pi n ℓ.ord_le).Idx → T → Config N C.size}
  {Xa : Finset (C.pi n ℓ.ord_le).Idx → T → Form1 N C.size}
  {Xk : Finset (C.pi n ℓ.ord_le).Idx → T → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "Vn" => Data.averages hr₁ (ChainCentre.base Z) n
local notation "stages" => ThirdStageInputs
  (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₁ := Y₁) (ν := ν) (Z := Z) (B := B) («y₂» := y₂)
  («k₂» := continued) (aX := aX) (R := R) (s := s₀) (kX := kX) (KE := KE) («ϑbox» := ϑbox)
  («δn» := δn) (δmax := δmax) (qE := qE) (δ' := ROperationParams.δ' P) («ω» := tail)
  (DX := DX) (dj := dj) (eX := eX) (𝒵 := 𝒵) (f := f) (U := PairOn.toConfig q)
  (eMc := mc) (Km := K) (Kd := Kd) (hr := hr₁) (hG := hG₁) (c₉ := c₉) (B₈ := B₈)
  (ε₀ := ε) (Wn := Vn) (Q := U) (Qℝ := Uℝ) (u := u) (W := W) (c := Xc) (a := Xa) (k := Xk)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "χ" => thirdStageCutoffs ℓ P 𝒳 Y₁ hL
local notation "near₉" => siteNbhd hole (9 * C.L ^ mc * C.L ^ hₛ)
local notation "K₂" => Label.thirdSurface ℓ P 𝒳 Y₁
local notation "strip" => Label.chainStrip ℓ (ROperationParams.toOperationParams P) 𝒳
  (6 * C.L ^ mc * C.L ^ hₛ)

variable {M : LinkMaps N C.toScales G} {g₁ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "d₂" => movedForm (C.spacing 0) y₂ (-𝒜)
local notation "a₂" => secondForm ℓ P 𝒳 Y₂ v y₃ (FlowBase.form B) A₀
local notation "surfaceOf" F:arg => ThirdPairData.surfaceFields (ThirdPairData.withInside D F)
  (ThirdInsideFields.innerForm F) (ThirdInsideFields.realForm F) a₂ θ v
local notation "W₂" => expMul (C.spacing 0 : ℂ) y₂ (FlowBase.config B)
local notation "rows₁" => Scales.complexAverages (CubeSystem.toScales C) c₁
local notation "B₁" => FlowBase.mk (FlowBase.config B) (FlowBase.form B) g₁
local notation "frame" F:arg => thirdTransformOn ℓ P 𝒳 mc
  (ThirdSurfaceFields.gauge (surfaceOf F)) v (thirdCellSites ℓ χ) kX continued
local notation "J₁" F:arg => thirdData h𝒳 hL 𝔫 (surfaceOf F) K₂ d₂ χ aX (frame F)
  rows₁ B₁ y₂ (ChainArguments.form₁ A) continued
local notation "size₁" => (1 + 3 * (68 * K')) * ϑ₅
local notation "outer₁" => AdF1 (fun x ↦ ((continued) x)⁻¹) H₁

local notation "J₀" => thirdLinkArgument B₁ y₂ continued (ChainArguments.form₁ A)
local notation "av" z:arg => Data.toComplex (Data.averages hr₁ z)
local notation "empty" => ℓ.componentsIn 𝒳 D₁ = ∅

local notation "avg" => exists_fieldAverage_extend_eq_complexAverage hr₁
  (Scales.L (CubeSystem.toScales C))
local notation "labSize" => IsSmallOld.exists_pairLabelData_eq K hr₁ hG₁
local notation "baseSize" => exists_firstConfig_secondConfig_base hr₁
  (Scales.L (CubeSystem.toScales C))
local notation "moves" => DomainSeq.exists_complexAverage_eq_of_two_moves hr₁ hG₁
  (Scales.L (CubeSystem.toScales C))
local notation "budget" => (1 + fl * σ₂) * τ₀ + fl * σ₂ + 68 * K' * ϑ₅
local notation "realArgs" => pairArguments h𝒳 hL 𝔫 R s₀ 𝒵
  (GField.toConfig (ChainCentre.base Z)) f 0 0 0


omit [NeZero N] in
private theorem move_outer_of_prelink {d : ℝ} {W : Config N C.size} {k : Site C.size → Matˣ}
    (hc : (𝔖₁).D'.HasCollar (𝔖₁).Y)
    (hd : 0 ≤ d) (hsup : 64 * d ≤ G.exists_isMoveOn_of_mem_sup.choose) (hf : 128 * d ≤ ϑf)
    (hmove : ∀ i hi, G.IsMoveOn ((𝔖₁).D'.layerBonds i hi ∩ C.bondsWithin i hi (𝔖₁).Y)
      ((av Z.base) i) d (C.complexAverages W i))
    (hW : EqOnBondsIn (𝔖₁).Y Z.field₂.toConfig (W.gauge k))
    (hk : ∀ x ∈ (𝔖₁).Y, ‖(k x : Mat) - 1‖ ≤ d)
    (hav : ∀ i hi, ∀ b ∈ (𝔖₁).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖₁).Y →
      b ∉ ℓ.toDomainSeq.layerBonds i hi → C.complexAverage i hi Z.field₂.toConfig b.1 b.2 =
        (fieldAverage C.toScales hr₁ i hi Z.field₂ b.1 b.2 : Matˣ)) :
    ∀ i hi, G.IsMoveOn (((𝔖₁).D'.layerBonds i hi \ ℓ.toDomainSeq.layerBonds i hi) ∩
      C.bondsWithin i hi (𝔖₁).Y) ((av Z.base) i) ϑf ((av Z.field₂) i) := by
  intro i hi
  have hs := hsup.trans G.exists_isMoveOn_of_mem_sup.choose_spec.2.1
  refine (G.exists_isMoveOn_of_mem_sup.choose_spec.2.2 (by positivity) hsup ?_ ?_).mono
    subset_rfl (by linarith only [hf])
  · intro b _
    exact Subgroup.mem_sup_right (mul_mem (Subtype.prop _) (inv_mem (Subtype.prop _)))
  intro b hb
  obtain ⟨h, hy⟩ := mem_inter.1 hb
  obtain ⟨hl, hn⟩ := mem_sdiff.1 h
  have hcell := third_cells hc hl hy
  obtain ⟨hx, hy'⟩ := Scales.mem_bondsWithin.1 hy
  have hw := (hmove i hi).norm_mul_inv_sub_one_le (by linarith only [hs]) (mem_inter.2 ⟨hl, hy⟩)
  rw [Scales.complexAverages_of_le _ hi] at hw
  let u : Matˣ := (av Z.base) i b.1 b.2
  let y := (C.cells i hi).centre (b.2 + unit _ b.1)
  have hu : u ∈ G.carrier := Subtype.prop _
  have hr : ‖((u * k y * u⁻¹ : Matˣ) : Mat) - 1‖ ≤ 2 * d :=
    (LatticePaths.norm_conj_sub_one' (G.unitary _ hu)).trans_le
      ((hk _ hy').trans (by linarith only [hd]))
  have hh := norm_mul_mul_inv_sub_one_le (by linarith only [hs] : 2 * d ≤ 1 / 16)
    ((hk _ hx).trans (by linarith only [hd])) hw hr
  rw [Data.toComplex_apply, Data.averages_apply_of_le _ _ hi, ← hav i hi b hl hy hn,
    Scales.complexAverage_congr (hW.mono hcell), Scales.complexAverage_gauge, Config.gauge]
  refine le_trans (le_of_eq ?_) (hh.trans (by linarith only [hd]))
  dsimp only [u, y]
  congr 3
  exact (show ∀ a b c u : Matˣ, a * b * c⁻¹ * u⁻¹ =
    a * (b * u⁻¹) * (u * c * u⁻¹)⁻¹ by intros; group) _ _ _ _

/-- The real comparison for the empty case of `prop:third-configuration`.
At the reference pair, compare the averages of the second field with
those of the base only on the extra layer bonds of the refinement. -/
theorem IsThirdEvaluation.empty_outer_move (p : evaluation)
    (h₀' : empty) (hq : q.toConfig = Z.base.toConfig)
    (hz₁ : H₁ = 0) (hz₂ : H₂ = 0) (hz₃ : H₃ = 0)
    {Y₄ : Finset (Site C.size)} (hchain : ℓ.IsChainDomains 𝔫.toBoundaryParams 𝒳 D₁ D₂ D₃ Y₄)
    (hν : ν.a₁v = K.a₁v) (ht : t ≤ (baseSize).choose) (hav : aᵥ ≤ (baseSize).choose)
    (haavg : aᵥ ≤ (avg).choose) (hs : C.M * ς + m₂ ≤ ϑ₅)
    {d : ℝ} (hd₁ : 68 * K' * ϑ₅ ≤ d) (hsup : 64 * d ≤ G.exists_isMoveOn_of_mem_sup.choose)
    (hf : 128 * d ≤ ϑf) (ht' : t ≤ (moves).choose) (hcost : budget ≤ (moves).choose)
    (hmov : (moves).choose_spec.2.choose * budget ≤ d) :
    ∀ i hi, G.IsMoveOn (((𝔖₁).D'.layerBonds i hi \ ℓ.toDomainSeq.layerBonds i hi) ∩
      C.bondsWithin i hi (𝔖₁).Y) ((av Z.base) i) ϑf ((av Z.field₂) i) := by
  have hZ := p.centreAt
  have hz := hZ.isFirstCentre
  have hY := p.domains.first.isConn.nonempty
  have ht₀ := hz.nonneg hY
  have hτ := p.first.nonneg hY
  have he := P.aStar_pos.le.trans p.realData
  have hw := zero_le_one.trans p.constants.one_le_boxMove
  have he₃ : 0 ≤ e₃ := by have := p.box; have := p.size; positivity
  have hθ : 0 ≤ ϑbox := by have := p.size; positivity
  have hsz := p.second.sizes_le hY ht₀ he₃
  have ht₂ : τ₀ ≤ ς := by linarith only [hsz, hZ.tΛ_nonneg, hθ]
  have hς := hτ.trans ht₂
  have hg (y) (hy : y ∈ (𝔖₁).Y) : ‖(g₂ y : Mat) - 1‖ ≤ ς := by
    have hsub := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans p.enlarge
    exact (p.gauge y (sdiff_subset_sdiff hsub Subset.rfl hy)).trans ht₂
  obtain ⟨g, out, -, hk⟩ := p.continuation
  have hD := p.domains
  have h₂₃ := hD.enlargeSites_subset
  have h₁₂ := p.enlarge
  have h₃ := (unionSites_mono hD.second_subset_first).trans hD.subset_union_treatedRegion
  have hsub := (Label.AreConfigDomains.mk p.domain hD.second h₁₂ h₃).second_subset_first
  have hC : 1 ≤ fl := (Real.one_le_exp_iff.2 (by have := p.rate; positivity)).trans p.flow
  have hc := zero_le_one.trans hC
  have h₂₈ := zero_le_one.trans p.constants.one_le_mapConst
  have hcl := p.constants.isChainLinkConstants.nonneg
  have he' : 0 ≤ e := by have := p.box; have := p.size; positivity
  have hA : A = realArgs := by rw [p.argument, hq, hz₁, hz₂, hz₃]
  have hbase : h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.supportPlus D₂ D₃ Z A =
      Z.field₂.toConfig := by
    rw [hA]
    have hmin := p.minimal.minimiserHyp_firstSetting p.numbers.toUsesMinimiserConstants
      p.boundary.R₂_mul_M₁_le h𝒳 hL Y₃
    rw [← p.a₀_eq, ← hν] at hmin
    have reg := Set.mem_of_eq_of_mem hz.isRegularCentre.restrict_field
      (hmin.toMinimiserUniquenessHyp.isMinimal_axialMinimiser
        (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG)
          hz.isRegularCentre.isRegularData).1.1
    have hsub := (unionSites_mono p.domains.second_subset_first).trans
      p.domains.subset_union_treatedRegion
    exact ((baseSize).choose_spec.2 (𝒵 := 𝒵) (f := f) rfl rfl p.domains ht₀ ht hz 0).2
      hZ.isSecondCentre (h𝒳.sdiff_chainNbhd_subset_supportPlus hsub) (p.a₀_eq ▸ K.a₀v_pos.le)
      (hZ.hasSmallNumbers.a₀v_le.trans hav) reg
  have hd := h𝒳.disjoint_chainNbhd_enlargeSites p.domain h₀'
  have hdom : (𝔖₁).Y = D₁ :=
    sdiff_eq_self_of_disjoint (hd.symm.mono_left ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _))
  have heq := thirdSetting_D'_eq_labelSeqOn (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) hd
  obtain ⟨-, hmin⟩ := hZ.isThirdCentreAt.third_minimiserHyp p.minimal p.boundary p.support
    p.subset he hZ.star_le
  have hcol : (𝔖₁).D'.HasCollar (𝔖₁).Y := by
    rw [heq, hdom]
    exact hmin.hasCollar
  have hc₂ := (p.minimal.minimiserHyp_secondSetting p.numbers.toUsesMinimiserConstants
    p.boundary.R₂_mul_M₁_le h𝒳 hL p.lower p.upper hD.second.isConn
    hD.second.subset_of_nonempty_inter).hasCollar
  have hbd (x) (hx : x ∈ (𝔖₁).Y) := p.field x ((𝔖₁).Y_subset_plusSites hx)
  have hsite := out.gauge_empty_of_smallness p.config p.domain h₀' hsub h₁₂ h₂₃ p.rate hC hcl
    he' p.holder h₂₈ p.m_nonneg hς hs hbd rfl hk hg p.secondMaps.isSecondBoxes.gauge_mem
    p.complex hc₂
  have hle : ς + m₂ ≤ ϑ₅ := (add_le_add_left (le_mul_of_one_le_left hς C.one_le_cast_M) _).trans hs
  have hk' : 0 ≤ 68 * K' := by linarith only [p.config.scale]
  have herr := (mul_le_mul_of_nonneg_left hle hk').trans hd₁
  have hd₀ := (mul_nonneg hk' (add_nonneg hς p.m_nonneg)).trans herr
  refine move_outer_of_prelink (W := W₂) (k := continued) hcol hd₀ hsup hf ?_ ?_
    (fun x hx ↦ (hsite x hx).2.trans herr) ?_
  · obtain ⟨A', hW, hA'⟩ := third_prelink_move (Y₁ := Y₁) hsub out.collarFlow
      (fun x hx ↦ (LocalisedSetting.weightedUnitNorm_add_dataNorm_le_linkSource p.rate).trans
        (p.source x hx))
    have ht₅ := mul_nonneg hk' ((add_nonneg hς p.m_nonneg).trans hle)
    have hm := third_centre_move (I := 0) hcol p.reference ht₀ ht'
      (by have := p.source_nonneg; positivity) ht₅ hcost hmov hW hA'
      (fun _ _ ↦ ⟨(G.lieCSubmodule hG₁).zero_mem, by simpa using ht₅⟩)
    rw [expMul_zero_left] at hm
    exact hm
  · have hy : (𝔖₁).Y ⊆ (𝔖₂).Y := sdiff_subset_sdiff (unionSites_mono hsub) Subset.rfl
    rw [← hbase]
    exact out.secondConfig.eq_gauge.mono hy
  intro i hi b hb hy hn
  rw [heq] at hb
  rw [hdom] at hy
  exact hZ.third_second_average p.minimal p.boundary p.numbers p.lower p.upper p.a₀_eq hν
    p.domains hchain hmin.hasCollar haavg hb hy hn

variable (h𝒳 hL 𝔫 Y₁ Y₃ ν Z 𝒬 Kd εs h₀ v) in
/-- The two centre tests for the link in `prop:third-configuration`.
These refer only to the fixed data. In particular the argument of
the evaluation pair does not occur. -/
def ThirdReferenceTests : Prop :=
  (empty → ∀ i hi, G.IsMoveOn (((𝔖₁).D'.layerBonds i hi \ ℓ.toDomainSeq.layerBonds i hi) ∩
    C.bondsWithin i hi (𝔖₁).Y) ((av Z.base) i) ϑf ((av Z.field₂) i)) ∧
  ((ℓ.componentsIn 𝒳 D₁).Nonempty → linkCentre)

local notation "tests" => ThirdReferenceTests (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₁ := Y₁)
  (Y₃ := Y₃) (ν := ν) (Z := Z) (𝒬 := 𝒬) (Kd := Kd) (εs := εs) (h₀ := h₀) (v := v)

/-- Verify both reference tests at the real evaluation of the term.
The component fields are those of `lem:third-exists`. The gauge test
on the term bounds all their star forms simultaneously. The frame
of `lem:stage-frame` is needed only in the nonempty case. -/
theorem IsThirdEvaluation.reference_tests_of_term (p : evaluation)
    (hq : q.toConfig = Z.base.toConfig) (hz₁ : H₁ = 0) (hz₂ : H₂ = 0) (hz₃ : H₃ = 0)
    {Y₄ : Finset (Site C.size)} (hchain : ℓ.IsChainDomains 𝔫.toBoundaryParams 𝒳 D₁ D₂ D₃ Y₄)
    (hν : ν.a₁v = K.a₁v) (ht : t ≤ (baseSize).choose) (hav : aᵥ ≤ (baseSize).choose)
    (htavg : ϑ₁ ≤ (avg).choose) (haavg : aᵥ ≤ (avg).choose)
    (hstar : Kd.Cd' * (2 * P.aStar) ≤ K.a₁v) (hsize : 2 * P.aStar ≤ (labSize).choose)
    {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
    {B₃ s θ' εp εb α a' ε₁ α₀ : ℝ} {Vt : GField G (C.cellNum n)}
    {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    {V W₀ : Data G C.toScales} {v' : Site C.size → G.carrier}
    {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)}
    (hterm : RChoice.IsChainRegularTerm 𝔫 R s hρ hL B₃ θ' εp εb α a' z Vt V K Kd ε₁ α₀ Θ v' W₀)
    (htr : 𝒳 = ρ.treated) {c' : ℝ} (hO : K.IsStageNumbers hr₁ hG₁ mc c' 𝔫 P n)
    (hδ : ∀ j, P.δ' j ≤ (labSize).choose)
    (hfields : ∀ X (hX : X ∈ ℓ.componentsIn ρ.treated D₁),
      f X = (hρ X (mem_componentsIn.1 hX).1).newBackgroundFields hL 𝔫 (R X) s₀
        (z X) (V.gauge v') U₀)
    (hsmall : K.B₃ * εs ≤
      (DomainSeq.exists_averagesAgree_of_restrict_eq_axialMinimiser hr₁ C.L).choose)
    (hs : C.M * ς + m₂ + (if empty then 0 else r' + qE) ≤ ϑ₅)
    {d : ℝ} (hd : 68 * K' * ϑ₅ ≤ d) (hsup : 64 * d ≤ G.exists_isMoveOn_of_mem_sup.choose)
    (hf : 128 * d ≤ ϑf) (ht' : t ≤ (moves).choose) (hcost : budget ≤ (moves).choose)
    (hmov : (moves).choose_spec.2.choose * budget ≤ d)
    (j : (ℓ.componentsIn 𝒳 D₁).Nonempty → stages) : tests := by
  constructor
  · intro hem
    rw [ite_eq_left hem, add_zero] at hs
    exact p.empty_outer_move hem hq hz₁ hz₂ hz₃ hchain hν ht hav haavg hs hd hsup hf ht' hcost hmov
  intro hne
  rw [ite_eq_right hne.ne_empty, ← add_assoc] at hs
  have hB := hterm.starForms_le_of_chainRegularTerm hO hδ hfields
  rw [← htr] at hB
  exact p.link_centre hne hq hz₁ hz₂ hz₃ hchain hν ht hav htavg haavg hstar hsize hB hsmall hs
    hd hsup hf ht' hcost hmov (j hne)

/-- The empty case of `prop:third-configuration` on the selected pair.
On this refinement the regular centre is the original third centre.
Only the outer comparison of the two real averages is needed. -/
theorem IsThirdEvaluation.third_configuration_empty (p : evaluation)
    (h₀' : empty) (hν : ν.a₁v = K.a₁v)
    {Hmax : ℝ} (hH : 0 ≤ Hmax) (hs : C.M * ς + m₂ + Hmax ≤ ϑ₅)
    (hB : (𝔖₁).IsFlowBase hG₁ ν U₁ M.centre τ₀ B₁)
    (hboundary : ∀ x ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      V₁ outer₁ x ≤ Hmax)
    (hHs : C.toScales.IsSmallForm ((𝔖₁).collarBonds n D₁) (1 / 2048) outer₁)
    (hm : (𝔖₁).AreLinkMaps n D₁ hr₁ hG₁ ν ϑcol ϑf ϑ cl fl cg Cβ U₁ M)
    (ho : ∀ i hi, G.IsMoveOn (((𝔖₁).D'.layerBonds i hi \ ℓ.toDomainSeq.layerBonds i hi) ∩
      C.bondsWithin i hi (𝔖₁).Y) ((av Z.base) i) ϑf ((av Z.field₂) i)) :
    (𝔖₁).IsLinkArgument n D₁ hG₁ ν U₁ M.centre τ₀ (m₂ + Hmax) J₀ ∧
    (∀ X ∈ 𝒳, χ X = 0) ∧ (J₀).inner = 0 ∧ (∀ i μ x, (J₀).exponent i μ x = 0) ∧
    (∀ x ∈ D₁, (ref₁) x = 1) ∧
    (∀ y ∈ (𝔖₁).Y, (continued) y ∈ G.complexified ∧
      ‖((continued) y : Mat) - 1‖ ≤ 68 * K' * (ς + m₂)) ∧
    IsFrame G (C.spacing 0 : ℂ) D₁ B.config c₁
      (expMul (C.spacing 0 : ℂ) (M.eval τ₀ (m₂ + Hmax) J₀).field B.config)
      (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge J₀ continued) ∧
    ∀ x ∈ D₁, unitNorm V₁ (M.eval τ₀ (m₂ + Hmax) J₀).field ((𝔖₁).D.spacingAt x) x ≤
      2 * fl * (𝔪₂ x + cl * (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate V₁
        (J₀).outer x) := by
  have hZ := p.centreAt
  have hz := hZ.isFirstCentre
  have hY := p.domains.first.isConn.nonempty
  have ht₀ := hz.nonneg hY
  have hτ := p.first.nonneg hY
  have he := P.aStar_pos.le.trans p.realData
  have hw := zero_le_one.trans p.constants.one_le_boxMove
  have he₃ : 0 ≤ e₃ := by have := p.box; have := p.size; positivity
  have hθ : 0 ≤ ϑbox := by have := p.size; positivity
  have hsz := p.second.sizes_le hY ht₀ he₃
  have ht : τ₀ ≤ ς := by linarith only [hsz, hZ.tΛ_nonneg, hθ]
  have hς := hτ.trans ht
  have hς₅ : ς ≤ ϑ₅ := by
    linarith only [hs, le_mul_of_one_le_left hς C.one_le_cast_M, p.m_nonneg, hH]
  have hg (y) (hy : y ∈ (𝔖₁).Y) : ‖(g₂ y : Mat) - 1‖ ≤ ς := by
    have hsub := ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans p.enlarge
    exact (p.gauge y (sdiff_subset_sdiff hsub Subset.rfl hy)).trans ht
  obtain ⟨g, out, -, hk⟩ := p.continuation
  have hD := p.domains
  have h₂₃ := hD.enlargeSites_subset
  have h₁₂ := p.enlarge
  have h₃ := (unionSites_mono hD.second_subset_first).trans hD.subset_union_treatedRegion
  have hsub := (Label.AreConfigDomains.mk p.domain hD.second h₁₂ h₃).second_subset_first
  have hC : 1 ≤ fl := (Real.one_le_exp_iff.2 (by have := p.rate; positivity)).trans p.flow
  have hc := zero_le_one.trans hC
  have h₂₈ := zero_le_one.trans p.constants.one_le_mapConst
  have hcl := p.constants.isChainLinkConstants.nonneg
  have he' : 0 ≤ e := by have := p.box; have := p.size; positivity
  have hf : A.form₁ = H₁ := by rw [p.argument]; rfl
  rw [← hf] at hboundary hHs
  have hmem (b) (_ : b ∈ bondsIn (𝔖₁).X) : A.form₁ b.1 b.2 ∈ G.lieC := by
    rw [hf]
    exact p.outer _ _
  have hbd (x) (hx : x ∈ (𝔖₁).Y) := p.field x ((𝔖₁).Y_subset_plusSites hx)
  have hsm := out.isSmallLinkArgument_of_sizes (g₁ := g₁) hD.second.subset_of_nonempty_inter
    hD.second_subset_first h₁₂ p.secondMaps.isBoundaryCutoff₂ p.second p.rate hc p.holder h₂₈
    p.config.flow p.config.localSize hς hς₅ ht₀ hτ ht p.source_nonneg p.source p.sourceSize
    (p.config.boundary.trans (min_le_right _ _)) hHs
  have hd := h𝒳.disjoint_chainNbhd_enlargeSites p.domain h₀'
  have hdom : (𝔖₁).Y = D₁ :=
    sdiff_eq_self_of_disjoint (hd.symm.mono_left ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _))
  have heq := thirdSetting_D'_eq_labelSeqOn (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) hd
  obtain ⟨hreg, hmin⟩ := hZ.isThirdCentreAt.third_minimiserHyp p.minimal p.boundary p.support
    p.subset he hZ.star_le
  have hcol : (𝔖₁).D'.HasCollar (𝔖₁).Y := by
    rw [heq, hdom]
    exact hmin.hasCollar
  have hc₂ := (p.minimal.minimiserHyp_secondSetting p.numbers.toUsesMinimiserConstants
    p.boundary.R₂_mul_M₁_le h𝒳 hL p.lower p.upper hD.second.isConn
    hD.second.subset_of_nonempty_inter).hasCollar
  have hz' : 0 ≤ Z.bound := Kd.B₆_nonneg.trans_eq hZ.isThirdCentreAt.isCentreAt.bound_eq.symm
  have hK : 1 ≤ K₀ := by linarith only [p.config.flow, hc, p.holder, h₂₈]
  have hC₂₈ : C₂₈ ≤ K₀ := by linarith only [p.config.flow, hc, p.holder, h₂₈]
  obtain ⟨hs₁, hs₂, hs₃, hs₄⟩ := third_boundary_sizes hK p.config.gauge hC₂₈ hς p.m_nonneg
    hH (le_refl 0) (le_refl 0) (by simpa only [add_zero] using hs)
    (p.config.localSize.trans (by norm_num))
  have hAd := out.third_norm_Ad h₁₂ h₂₃ p.rate hC hcl he' p.diff p.m_nonneg hbd hk hg
    hs₁ (hs₂.trans (by norm_num)) hs₃
  have hσ : σ₂ ≤ ϑ₂ := by linarith only [p.sourceSize, ht₀, hτ]
  have hb₁ := mul_le_mul_of_nonneg_left hσ hc
  have hb₂ := mul_nonneg hc p.source_nonneg
  have hb₃ := mul_le_of_le_one_right hb₂ (show τ₀ ≤ 1 by
    linarith only [p.sourceSize, ht₀, p.source_nonneg, p.config.source])
  have hcost : (1 + fl * σ₂) * τ₀ + fl * σ₂ ≤ (1 + 2 * fl) * ϑ₂ := by
    linarith only [hb₁, hb₃, p.sourceSize, ht₀, p.source_nonneg]
  have hlim : ϑ₂ ≤ (1 + 2 * fl) * ϑ₂ :=
    le_mul_of_one_le_left (p.source_nonneg.trans hσ) (by linarith only [hC])
  have hdisc := (le_min_iff.mp p.config.boundary).1
  refine ⟨out.secondConfig.isLinkArgument_third (B := B₁) p.domain h₀' h₁₂
    (((C.pi n ℓ.ord_le).subset_enlargeSites 1 _).trans h₂₃) p.rate hc hcl he' hB hmem
    (fun x hx ↦ add_le_add (hbd x hx) (hboundary x hx)) hsm, ?_⟩
  have harg := out.third_configuration_empty p.config p.domain h₀' hsub h₁₂ h₂₃
    ((unionSites_mono hsub).trans h₃) p.rate hC hcl he' p.holder h₂₈ hB hmem p.m_nonneg
    hH hς ht hs hbd hboundary hsm rfl hk hg p.secondMaps.isSecondBoxes.gauge_mem p.complex hm
    (by rw [heq, hdom, p.a₀_eq, hν]; exact hreg) hcol hz.radius_le hz.bound_eq
    p.constants.isChainLinkConstants.pos_f.le ho (h𝒳.sdiff_chainNbhd_subset_supportPlus h₃)
    hc₂ (p.a₀_eq ▸ K.a₀v_pos.le) hz' (hZ.hasSmallNumbers.toHasSmallPolydisc.mono p.average)
  refine harg ?_ (fun x hx X ↦ (hAd x (hdom.symm ▸ hx) X).1)
  intro i hi b hb hy x hx
  have hy' : b ∈ C.bondsWithin i hi (𝔖₁).Y := by rw [hdom]; exact hy
  exact third_boundary_chart p.domain p.lower p.upper hcol hsub p.reference out.collarFlow
    (fun z hz ↦ (LocalisedSetting.weightedUnitNorm_add_dataNorm_le_linkSource p.rate).trans
      (p.source z hz)) hboundary
    ((show t ≤ ϑ₂ by linarith only [p.sourceSize, hτ, p.source_nonneg]).trans (hlim.trans hdisc))
    (hcost.trans hdisc) (hs₄.trans p.config.boundaryRadius) hb hy' hx

/-- The gauge identity, the weighted bound of `eq:third-configuration`
and (i)–(iv) of `prop:third-configuration` on either domain.
In the empty case both interior sources vanish and the reference is
the identity on the domain. Only in the other case do we require the
stage inputs and the centre at the real pair. -/
theorem IsThirdEvaluation.third_configuration_cases (p : evaluation)
    (hν : ν.a₁v = K.a₁v) {Hmax : ℝ} (hH : 0 ≤ Hmax)
    (hs : C.M * ς + m₂ + Hmax + (if empty then 0 else r' + qE) ≤ ϑ₅)
    (hB : (𝔖₁).IsFlowBase hG₁ ν U₁ M.centre τ₀ B₁)
    (hboundary : ∀ x ∈ (𝔖₁).Y, (𝔖₁).unitNormOn ((𝔖₁).boundarySites n D₁) ν.rate
      V₁ outer₁ x ≤ Hmax)
    (hHs : C.toScales.IsSmallForm ((𝔖₁).collarBonds n D₁) (1 / 2048) outer₁)
    (hm : (𝔖₁).AreLinkMaps n D₁ hr₁ hG₁ ν ϑcol ϑf ϑ cl fl cg Cβ U₁ M)
    (hreal : tests) (hstage : (ℓ.componentsIn 𝒳 D₁).Nonempty → stages) :
    1 ≤ 68 * K' ∧
    ∃ (w : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (J : LinkArgument N C.toScales)
      (surface : ThirdSurfaceFields N C),
      ThirdConfigurationBounds (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) (Y₁ := Y₁) (Y₂ := Y₂)
        (Y₃ := Y₃) (ν := ν) (Z := Z) (𝒬 := 𝒬) (ε := ε) (εs := εs) (Q := Q) (ς := ς)
        (sh := sh) (m₂ := m₂) (qE := qE) (KE := KE) (δmax := δmax) (tail := tail)
        (DX := DX) (dj := dj) (aX := aX) (B := B) (A := A) (h₀ := h₀) (v := v)
        (68 * K') 𝔪₂ W₂ surface J w
        (M.eval τ₀ (if empty then m₂ + Hmax else size₁) J).field
        (h𝒳.thirdGauge hL 𝔫 Y₁ M.move M.exponent M.factor M.gauge J w) ∧
      (empty → w = continued ∧ J = J₀ ∧ J.inner = 0 ∧ (∀ i μ x, J.exponent i μ x = 0) ∧
        (∀ x ∈ D₁, (ref₁) x = 1) ∧ ∀ x ∈ D₁, ‖(w x : Mat) - 1‖ ≤ 68 * K' * (ς + m₂)) ∧
      ((ℓ.componentsIn 𝒳 D₁).Nonempty → ∃ F : ThirdInsideFields G C.toScales,
        ℓ.IsThirdPairInside P 𝒳 Y₁ G β cost cr F.innerForm F.realForm (D.withInside F) ∧
        w = frame F ∧ J = J₁ F ∧ surface = surfaceOf F) := by
  have hk : 1 ≤ 68 * K' := by linarith only [p.config.scale]
  refine ⟨hk, ?_⟩
  rcases eq_empty_or_nonempty (ℓ.componentsIn 𝒳 D₁) with hem | hne
  case inr =>
    rw [ite_eq_right hne.ne_empty, ← add_assoc] at hs
    have hc := hreal.2 hne
    have j := hstage hne
    obtain ⟨-, F, hi, w, J, hw, hj, H⟩ := p.third_configuration hne hH hs hB hboundary hHs hm hc j
    exact ⟨w, J, surfaceOf F, H, fun h ↦ (hne.ne_empty h).elim, fun _ ↦ ⟨F, hi, hw, hj, rfl⟩⟩
  rw [ite_eq_left hem, add_zero] at hs
  obtain ⟨-, hχ, hinner, hexp, href, hw, hframe, hnorm⟩ :=
    p.third_configuration_empty hem hν hH hs hB hboundary hHs hm (hreal.1 hem)
  have hd := h𝒳.disjoint_chainNbhd_enlargeSites p.domain hem
  have hdom : (𝔖₁).Y = D₁ :=
    sdiff_eq_self_of_disjoint (hd.symm.mono_left ((C.pi n ℓ.ord_le).subset_enlargeSites 1 _))
  have hn {x} (hx : x ∈ D₁) := notMem_treatedRegion_of_componentsIn_eq_empty p.domain hem hx
  have hfar {x} (hx : x ∈ D₁) (hy : x ∈ near₉) : False := by
    obtain ⟨w, hw, hd⟩ := mem_siteNbhd.1 hy
    rw [dinf_comm] at hd
    exact (h𝒳.lt_dinf_chainNbhd_of_notMem_treatedRegion
      𝔫.toBoundaryParams.eMc_add_two_le (hn hx) hw).not_ge hd
  have hsurf {x} (hx : x ∈ K₂) : False := by
    have ht := thirdBoxInner_subset_thirdBox
      (thirdSurface_subset_thirdBoxInner h𝒳 p.domain.subset_of_nonempty_inter hx)
    exact hn (mem_inter.1 hx).1 (h𝒳.treatedBoxRegion_subset_treatedRegion
      (h𝒳.chainReducedRegion_subset_treatedBoxRegion
        (h𝒳.chainNbhd_three_subset_chainReducedRegion (mem_inter.1 ht).2)))
  have hχ' (X) (hX : X ∈ 𝒳) (x) : χ X x = 0 := by rw [hχ X hX]; rfl
  have hY := p.domains.first.isConn.nonempty
  have hw₀ := zero_le_one.trans p.constants.one_le_boxMove
  have he₃ : 0 ≤ e₃ := by have := p.box; have := p.size; positivity
  have hθ : 0 ≤ ϑbox := by have := p.size; positivity
  have hsz := p.second.sizes_le hY (p.centreAt.isFirstCentre.nonneg hY) he₃
  have hς : 0 ≤ ς := by linarith only [hsz, p.centreAt.tΛ_nonneg, hθ, p.first.nonneg hY]
  have hδ := (P.δ'_pos n).le
  have hr : 0 ≤ r' := add_nonneg (add_nonneg
    (add_nonneg (mul_nonneg hς (div_pos (C.spacing_pos hₛ) (C.spacing_pos n)).le) p.sh_nonneg)
    (mul_nonneg (Real.exp_pos _).le (P.aStar_pos.le.trans p.realData))) hδ
  have hK := zero_le_one.trans hk
  have hv := p.secondMaps.isSecondBoxes.gauge_mem
  have hc : (𝔖₁).D'.HasCollar (𝔖₁).Y := by
    rw [thirdSetting_D'_eq_labelSeqOn (h𝒳 := h𝒳) (hL := hL) (𝔫 := 𝔫) hd, hdom]
    exact (p.centreAt.isThirdCentreAt.third_minimiserHyp p.minimal p.boundary p.support
      p.subset (P.aStar_pos.le.trans p.realData) p.centreAt.star_le).2.hasCollar
  refine ⟨continued, J₀, ⟨0, 0, 1, 0, 0, 0, 1, 1, 1⟩, ?_,
    fun _ ↦ ⟨rfl, rfl, hinner, hexp, href, fun x hx ↦ (hw x (hdom.symm ▸ hx)).2⟩,
    fun h ↦ (h.ne_empty hem).elim⟩
  refine ⟨fun b hb ↦ hframe.eq_gauge b (bondsIn_mono sdiff_subset hb), ?_,
    fun _ _ _ _ ↦ rfl, fun _ hx hy ↦ (hfar (mem_sdiff.1 hx).1 hy).elim,
    fun X hX x _ h ↦ (h (hχ' X hX x)).elim, fun _ _ _ _ ↦ rfl, ?_, ?_, ?_, ?_,
    fun _ hb ↦ (hsurf (mem_bondsIn.1 hb).1).elim, fun _ hx ↦ (hsurf hx).elim, ?_⟩
  · intro x hx
    simpa only [ite_eq_left hem, thirdLinkArgument, ← LocalisedSetting.unitNormOn_plusSites,
      LocalisedSetting.unitNormOn_zero, LocalisedSetting.dataNorm_zero, add_zero] using
      hnorm x (mem_sdiff.1 hx).1
  · intro i hi b _ _ _ _
    rw [hexp, norm_zero]
    refine mul_nonneg hK ?_
    split
    · exact hr
    exact add_nonneg (div_nonneg (mul_nonneg hς (C.spacing_pos i).le) (C.spacing_pos n).le) hδ
  · rintro i hi b _ _ _ X hX ⟨z, -, hz⟩
    exact (hz (hχ' X hX z)).elim
  · intro x
    unfold thirdReference
    split
    · exact hv _
    exact secondReference_mem hv _
  · intro x hx
    have hb := (𝔖₁).D'.bc_mem_of_Ω_one_subset hc.Ω_one_subset hx
    rw [Pi.mul_apply, Pi.inv_apply, href _ (mem_sdiff.1 hb).1, inv_one, mul_one]
    exact ⟨(hw _ hb).1, (hw _ hb).2.trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hr) hK).trans
        (le_add_of_nonneg_right p.q_nonneg))⟩
  intro b hb
  obtain ⟨hx, hy⟩ := mem_inter.1 (mem_bondsIn.1 hb).1
  obtain ⟨y, hy, hxy⟩ := (mem_chainStrip.1 hy).1
  exact (hfar hx (mem_siteNbhd.2
    ⟨y, hy, hxy.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))⟩)).elim

end CoreLean.WilsonLoop.Label.AreSmallOld
