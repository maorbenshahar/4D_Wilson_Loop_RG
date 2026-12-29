module

public import CoreLean.WilsonLoop.Core.StageFrameFamilyBox
public import CoreLean.WilsonLoop.Core.StageFrameFamilyRows
public import CoreLean.WilsonLoop.Core.StageFrameGauges

/-!
# Downward induction for the analytic family of the stage frame

## Main statements

`StageFrameCharges.run_of_box` uses the free field to supply the real centre.
The general theorem `StageFrameCharges.run` starts with the ready state and analytic gauge at
depth. At every ordinary step it propagates the frame on the hole, the fine
bond bounds and the restriction to the refinement. The real centre and the
size of the change of gauge are tested on the determining points.

## References

Core `lem:stage-frame` (a)–(d), `lem:minimiser-function` (ii), (iv),
`lem:chain-link`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.StageFrameCharges

open Label Label.IsSmallOld Label.AreSmallOld Blocks LocalisedSetting SmallFieldBlocks
  StageFrameData SupportField RetainedVariational SequenceIndex AverageHolo DomainSeq RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {C : CubeSystem} {n : ℕ} {ν : FlowNumbers} {Cl Cfl cg d ρ : ℝ} {Kd : BackgroundFieldNumbers}
  {M : ℕ → StageLinkPlan G C.toScales} {D : StageFrameData G C.toScales E}
  {s b δ : ℕ → ℝ} {Q Qℝ : Set E} {Cβ : ℝ → ℝ} {U : GField G C.size} {σ : ℝ}
  {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
  {W : E → ComplexData N C.toScales} {A : E → Label.StageForms N C n P.toOperationParams}
  {θ : Site C.size → ℝ} {m : ℕ}

local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "charges" => StageFrameCharges 𝔫.cubeTest.hr 𝔫.cubeTest.hG Kd ord
  (OperationParams.depth (ROperationParams.toOperationParams P)) n M D s b (fun i ↦ δ i + ρ)
  ν Cl Cfl cg d
local notation "budget" => stageBudget P.depth s (StageFrameData.τ D)
local notation "T" => stageFrameFamily h𝒳 hX hL 𝔫 Z W A θ M s (StageFrameData.τ D) D
local notation "flowAt" => fun i ↦ stageFlowSize Cl
  (StageFrameData.a (T i) + StageFrameData.b (T i))
local notation "δ₂" => BackgroundFieldNumbers.δ₂ Kd
local notation "err" => fun i ↦ b i * Real.exp (-(δ₂ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ))
local notation "out" => fun i ↦ b i * Real.exp (-(δ₂ / 4) * (C.M * C.R n : ℝ))

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "sites" => CubeGrid.unionSites (C.pi n ℓ.ord_le) X
local notation "seq" => IsSmallOld.stageLocalSeq (h𝒳 X hX) hL 𝔫
local notation "cfg" => fun i q ↦ pairLabelConfig (h𝒳 X hX) hL 𝔫 Z (W q) (A q) i
local notation "full" => stagePairForm h𝒳 hX hL 𝔫 Z W A
local notation "omitAt" => fun i ↦ stagePairForm h𝒳 hX hL 𝔫 Z W (fun q ↦ omitStage (A q) i) i
local notation "f" => fun i q ↦ DomainSeq.linkDifferenceForm (seq i)
  (GField.toConfig (RealCentre.field Z i)) (full i q) (omitAt i q)
local notation "z" => fun i q ↦ DomainSeq.linkGauge (seq i)
  (GField.toConfig (RealCentre.field Z i)) (full i q) (omitAt i q)
local notation "κ" => fun i q ↦ StageFrameData.gauge (T i) (Rₘ i) q
local notation "width" => 6 * C.L ^ 𝔫.cubeTest.eMc * C.L ^ n
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "paste" => fun i p ↦ stageCutoffGauge h𝒳 hX hL 𝔫 i
  (StageFrameData.base (T i) p) (f i p) (z i p) (κ (i + 1) p)
local notation "src" => fun i p h ↦ Label.stageFrameExponent ℓ P.toOperationParams X
  𝔫.cubeTest.r (ord + i) h (cfg (i + 1) p) (A p i h) (κ (i + 1) p)
local notation "ready" => fun i (L : StageFrameData G C.toScales E) ↦
  StageFrameData.Ready (Rₘ i) L 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ i) Q Qℝ Cl Cfl cg Cβ (cfg i)
local notation "keeps" => fun i p ↦ StageHoleFrame h𝒳 hL 𝔫 hX i U
  (cfg i p) (κ i p) (budget i) (6 * budget i)
local notation "strip" => fun i p y j ↦
  unitNorm (cfg (i + 1) p) (f i p) (DomainSeq.spacingAt (seq i) y) y +
  ChainFar.gaugeError (z i p y) ≤ b i * Real.exp (-(δ₂ / 4) * j)

variable {ϑ ε a r : ℝ} {l eMc : ℕ} {K : MinimiserConstants G r l}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {W₂ : E → Config N C.size}

local notation "bonds" => fun i p ↦ StageBondBounds h𝒳 hX hL 𝔫 i (T i) p (budget i)
local notation "res" => fun i p u v ↦ LocalisedSetting.HasStageRestriction (Rₘ i) n (Yₘ i)
  𝔫.cubeTest.hr 𝔫.cubeTest.hG ν u v (StageFrameData.a (T i) + StageFrameData.b (T i))
  U (StageFrameData.argument (T i) p) (cfg i p) (StageFrameData.transform (T i) p)
local notation "nextRes" => fun i p u ↦ LocalisedSetting.HasStageRestriction (Rₘ i) n (Yₘ i)
  𝔫.cubeTest.hr 𝔫.cubeTest.hG ν u ϑ d U (StageFrameData.argument (T i) p)
    (cfg i p) (StageFrameData.transform (T i) p)
local notation "edge" => fun i ↦ Real.exp (ν.rate * (4 * C.L)) * (flowAt i)
local notation "step" => Ready.exists_ready_step 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L

/-- Propagate the three estimates needed by the next ordinary step. At
starts missing from the parent support use its zero rows at scale zero. -/
private theorem ready_of_parent (H : charges) (hm : m < P.depth)
    (h : ready (m + 1) (T (m + 1)))
    (hh : ∀ p ∈ Q, keeps (m + 1) p)
    (hb : ∀ p ∈ Q, bonds (m + 1) p)
    (hp : ∀ p ∈ Q, ∃ u v : ℝ, v ≤ 1 / 16 ∧ res (m + 1) p u v)
    (hl : 0 ≤ Cl) (hfl : 0 ≤ Cfl) (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1 / 16)
    (hd : d = (step hl hfl hϑ).choose) (hβ : 0 ≤ ν.βd)
    (hχ : (Rₘ (m + 1)).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n (Yₘ (m + 1))
      (T (m + 1)).maps.cutoff)
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (hcol : (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (href : IsReferenceField (Rₘ m) 𝔫.cubeTest.hG (T m).maps.refConst (restrict (Rₘ m).X U))
    (hbase : ∀ p ∈ Q, (Rₘ m).IsFlowBase 𝔫.cubeTest.hG ν
      (restrict (Rₘ m).X U) (T m).maps.centre (T m).τ ((T m).base p))
    (hgauge : ∀ p ∈ Q, ∀ x ∈ (Rₘ m).Y, ‖(((T m).base p).gauge x : Mat) - 1‖ ≤ (T m).γ)
    (hreal : ∀ p ∈ Qℝ, ∀ x ∈ (Rₘ m).Y, ((T m).base p).gauge x ∈ G.carrier)
    (hcentre : 0 ≤ (T m).maps.centre.bound ∧
      (T m).maps.centre.radius ≤ stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L ∧
      (T m).maps.centre.bound * (T m).maps.centre.radius ≤
        stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
    (hγ : (T m).γ ≤ 1)
    (hmove : ∀ p ∈ Q, EqOnBondsIn sites (cfg m p)
      ((expMul (C.spacing 0 : ℂ) (f m p) (cfg (m + 1) p)).gauge (z m p)))
    (hw : ∀ p ∈ Q, ∀ y ∈ siteNbhd (Yₘ m) width, ∀ j,
      StageStrip ℓ P.toOperationParams X m y j → strip m p y j)
    (hf : ∀ p ∈ Q, ∀ y ∈ siteNbhd (Yₘ m) 1, ∀ j,
      StageStrip ℓ P.toOperationParams X m y j → strip m p y j)
    (hana : ∀ c ∈ bondsIn (Rₘ m).X,
      AnalyticOnNhd ℂ (fun p ↦ (κ (m + 1) p c.2 : Mat)) Q ∧
      AnalyticOnNhd ℂ (fun p ↦ f m p c.1 c.2) Q ∧
      ∀ p ∈ Qℝ, κ (m + 1) p c.2 ∈ G.carrier ∧ f m p c.1 c.2 ∈ G.lie)
    (hanRows : ∀ i hi, ∀ c ∈ (Rₘ m).D'.layerBonds i hi, c ∈ C.bondsWithin i hi (Rₘ m).Y →
      AnalyticOnNhd ℂ (fun p ↦ (T m).exponent p i c.1 c.2) Q ∧
      ∀ p ∈ Qℝ, (T m).exponent p i c.1 c.2 ∈ G.lie)
    (hexp : ∀ p ∈ Q, (Rₘ m).IsLinkExponent G ((T m).exponent p) (T m).b)
    {ϑcol ϑf : ℝ} (hmaps : (Rₘ m).AreLinkMaps n (Yₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν
      ϑcol ϑf ϑ Cl Cfl cg Cβ (restrict (Rₘ m).X U) (T m).maps)
    (hres : ∀ p ∈ Q, nextRes m p ϑf) :
    ready m (T m) ∧ (∀ p ∈ Q, keeps m p) ∧ (∀ p ∈ Q, bonds m p) ∧
      ∀ p ∈ Q, ∃ u v : ℝ, v ≤ 1 / 16 ∧ res m p u v := by
  have hj := stage_order_lt hm (h𝒳 X hX)
  have hn := h𝒳.isNested_stageFrameParent 𝔫.toBoundaryParams hL hX ∅ hm.le
    (fun he ↦ (hm.ne he).elim)
  rw [stageFrameParent_of_lt _ _ _ _ _ hm] at hn
  have hs (i) (hi : i ≤ P.depth) := (H.size i hi).1.trans (H.size i hi).2.1
  have hnum {i} (hi : i ≤ P.depth) := H.link (h𝒳 := h𝒳) (hX := hX) (hL := hL)
    (Z := Z) (W := W) (A := A) (θ := θ) hl hi
  obtain ⟨ht, hz, _, _, hbm, _⟩ := hnum hm.le
  obtain ⟨ht', _, hpay, hflow, hbud, hnext⟩ := hnum (show m + 1 ≤ P.depth from hm)
  obtain ⟨hb₀, he, ha, hpos, hmap, hr⟩ := H.ordinary (h𝒳 := h𝒳) (hX := hX) (hL := hL)
    (Z := Z) (W := W) (A := A) (θ := θ) hm
  have ht₀ : 0 ≤ budget (m + 1) := by
    rw [stageBudget_step hm, ← ht']
    exact add_nonneg (mul_nonneg (add_nonneg zero_le_one (hs _ hm)) h.base_nonneg) (hs _ hm)
  have hlim := (stageBudget_le H.initial hs H.sum (m + 1)).2.trans (H.total.trans (min_le_left ..))
  have hs' := (le_add_of_nonneg_left (mul_nonneg (add_nonneg zero_le_one (hs _ hm.le)) ht₀)).trans
    ((stageBudget_step hm.le s D.τ).symm.le.trans hbm)
  have hnew (p) (hq : p ∈ Q) := H.bonds hm h hq (hp p hq).choose_spec.choose_spec.2
    (hp p hq).choose_spec.choose_spec.1 (hb p hq) hβ hχ hθ hcol (hw p hq)
  have hforms (p) (hq : p ∈ Q) :=
    stageForms_of_parent hj H.clearance h hq rfl (hp p hq).choose_spec.choose_spec.2
      (hp p hq).choose_spec.choose_spec.1 (hflow.trans (by norm_num))
      (hnext.trans (hbud.trans (by norm_num))) hb₀ hθ (hf p hq)
      ((hh p hq).tests hj (hbud.trans (by norm_num)) (by linarith only [hbud])).1
      ((hh p hq).tests hj (hbud.trans (by norm_num)) (by linarith only [hbud])).2
  have han (c) (hc : c ∈ bondsIn (Rₘ m).X) := stageForms_analytic_real h.inputs.toHasRealPoints
    𝔫.cubeTest.hG θ (hana c hc).1 (hana c hc).2.1 (hana c hc).2.2
  have hfields (p) : (T m).inner p = stageInnerForm θ (κ (m + 1) p) (f m p) ∧
      (T m).outer p = stageOuterForm (κ (m + 1) p) (f m p) := by
    rw [stageFrameFamily_step hm]
    exact ⟨rfl, rfl⟩
  have hrdy : ready m (T m) := by
    obtain ⟨_, _, Hstep⟩ := (step hl hfl hϑ).choose_spec
    rw [← hd] at Hstep
    have hx := hr.strips.2.1
    have hy := hr.strips.2.2.1
    refine Hstep rfl h hn ?_ hbase (fun p hq x _ hx ↦
      ((hnew p hq).1 x hx).trans (hnext.trans ht.ge)) ?_ (fun x _ _ ↦ stageFrame_unit_le x)
      hgauge hreal ?_ ?_ (fun p hq ↦ (hnew p hq).2.2) hexp hpos
      (mul_nonneg (by norm_num) hx) (mul_nonneg (by norm_num) hy) ha ?_ ?_ ?_ hanRows hmaps hres
      (ht₀.trans ht.ge) (ht.le.trans hlim) (hz.trans (H.size m hm.le).2.2) hγ hcol href
      (hmap.symm ▸ hr.size.1) (hmap.symm ▸ H.ref m hm)
      hcentre.1 hcentre.2.1 hcentre.2.2
    · intro p
      rw [stageFrameFamily_step hm]
      rfl
    · intro p hq x hx ho
      have hp₀ : 0 ≤ edge (m + 1) := mul_nonneg (Real.exp_pos _).le (mul_nonneg
        (by positivity : 0 ≤ 2 + 2 * Cl) h.size_nonneg)
      have hp₁ : 192 * edge (m + 1) ≤ 1 / 2048 := hpay.2.trans ((le_add_of_nonneg_left
        (mul_nonneg (add_nonneg zero_le_one (hs _ hm)) h.base_nonneg)).trans (by
          rw [ht', ← stageBudget_step hm]
          exact hbud))
      have hf₀ := h.base_at_hole hq hn hx ho (holeStar_of_ready hm hx ho h hq)
        (stageFrame_unit_le x) (ht'.le.trans ((stageBudget_le H.initial hs H.sum _).2.trans
          (H.total.trans ((min_le_right ..).trans (by norm_num)))))
        (by linarith only [hp₁])
      rw [stageFrameFamily_step hm]
      refine hf₀.trans ?_
      change _ ≤ budget (m + 1)
      rw [stageBudget_step hm, ← ht']
      exact add_le_add (mul_le_mul_of_nonneg_right (add_le_add_right hpay.2 _) h.base_nonneg)
        (by linarith only [hp₀, hpay.2])
    · intro p hq c hc
      rw [(hfields p).1, (hfields p).2]
      exact (han c hc).2.2 p hq
    · intro p _ c _ hc
      rw [(hfields p).1]
      exact stageInnerForm_eq_zero_of_boundary hj H.clearance hθ hc
    · intro p hq
      rw [(hfields p).1]
      exact (hforms p hq).2
    · intro p hq y hy
      rw [(hfields p).2, unitNorm_congr (eqOnBondsIn_toConfig_extend_restrict _ U 1)
        (mem_inter.1 (mem_inter.1 hy).1).1]
      · exact (hforms p hq).1 y hy
      intro μ
      have hM : C.L ≤ C.M := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
      refine (C.pi n ℓ.ord_le).siteNbhd_subset_enlargeSites 1 _
        (siteNbhd_mono Subset.rfl ?_ (siteNbhd_siteNbhd_subset _ 1 1
          (mem_siteNbhd.2 ⟨y, (mem_inter.1 (mem_inter.1 hy).1).2, dinf_add_unit y μ⟩)))
      rw [mul_one, CubeSystem.pi_side]
      exact (show 2 ≤ C.M by omega).trans (Nat.le_mul_of_pos_right _ (pow_pos C.L_pos _))
    intro c hc
    simp_rw [fun p ↦ (hfields p).1, fun p ↦ (hfields p).2]
    exact ⟨(han c hc).1, (han c hc).2.1⟩
  refine ⟨hrdy, ?_, fun p hq ↦ (hnew p hq).2.1, ?_⟩
  · intro p hq
    have hhole := (hh p hq).step hj (hbud.trans (by norm_num)) (by linarith only [hbud])
      (by linarith only [hs'] : 2 * s m ≤ 1 / 8) (hmove p hq) (hf p hq) he (u := κ m p) (by
        intro y hy
        by_cases hx : y ∈ (Rₘ m).Y
        · exact gauge_eq_of_near_hole hj H.clearance hrdy hq (fun _ hz ↦
            stageFrameFamily_transform hm p hz) hx hy
        exact stageFrameFamily_gauge hm hcol p hx)
    constructor
    · rw [stageBudget_step hm.le]
      exact hhole.near
    intro y hy μ hw
    obtain ⟨A', hA', hd'⟩ := hhole.bond y hy μ hw
    refine ⟨A', hA', hd'.trans ?_⟩
    rw [stageBudget_step hm.le]
    linarith only [mul_nonneg (hs _ hm.le) ht₀]
  intro p hq
  obtain ⟨Z', g, w, V, η, hk, hc, hw, hη, hsmall, hdata, hmin⟩ := (hres p hq).exists_centre
  exact ⟨ϑf, ϑ, hϑ', ⟨Z', g, w, V, η, hk, hc, hw, hη,
    (add_le_add_left (hz.trans (H.size m hm.le).2.2) η).trans hsmall, hdata, hmin⟩⟩

local notation "restriction" => HasSupportMovedMinimiser.exists_stageFrameRestriction
local notation "centre" => fun i ↦ MinimiserCentre.restrictedCentre
  (stageCentre (h𝒳 X hX) hL 𝔫 Z i) 𝔫.cubeTest.hr sites Kd ε
local notation "avgRadius" => Exists.choose
  (DomainSeq.exists_complexAverages_complexAxialMinimiser_eq 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
local notation "chart" => IsSupportBackgroundBase.exists_analyticAt_linkDifferenceForm
  𝔫.cubeTest.hG C.L

/-- The induction below the last link of `lem:stage-frame`. The base and its
normalised gauge are tested on the actual recursively defined child. The
centre in the link test can be supplied by `isLinkCentre_of_stageBox`.
The initial gauge is needed on the whole lattice for the continuation. -/
theorem run (H : charges)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : l * K.R₂ * K.M₁ ≤ l ^ eMc) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (htp : 𝔫.UsesMeanTransports)
    (ha : 0 ≤ a) (hac : a ≤ (restriction hS hK hMc).choose) (haK : a ≤ K.a₁v)
    (hσ : 0 ≤ σ) (hσc : σ ≤ (restriction hS hK hMc).choose) (hσr : σ ≤ Z.radius)
    (haε : (restriction hS hK hMc).choose_spec.choose * a ≤ ε)
    (hσε : (restriction hS hK hMc).choose_spec.choose * σ ≤ Kd.Cd * ε)
    (hε : Kd.Cd' * ε ≤ K.a₁v) (hZ : (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd a Z)
    (hpair : ∀ m < P.depth, ∀ p ∈ Q, (h𝒳 X hX).IsStageFramePair hL 𝔫 Z (W p) (A p) m σ)
    (ha₀ : 0 ≤ 𝔫.cubeTest.a₀v) (ha₀' : 𝔫.cubeTest.a₀v ≤ avgRadius)
    (hB : 0 ≤ Z.bound) (hr₀ : Z.radius ≤ avgRadius) (hBρ : Z.bound * Z.radius ≤ avgRadius)
    (hσ' : σ ≤ 1 / 9)
    (hpl : K.B₃ * a ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1)
    (hsize : Z.bound * Z.radius ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 / 4)
    (hsm : 2 * (Z.bound * Z.radius) ≤ 1 / 256)
    (hR₁ : summationR1 C.L (1 / 2) δ₂ ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hdecay : HasSupportFieldDifferenceDecay K hr hG Kd Kd.B₆)
    (hp : K.B₃ * a ≤ (chart).choose) (hb : Z.bound * Z.radius ≤ (chart).choose)
    (hδ : ∀ m < P.depth, ∀ j : ord + m < n, ‖Z.coord.toForms m j‖ ≤ δ m)
    (hρ : ∀ m < P.depth, ∀ p ∈ Q, ∀ j : ord + m < n, ‖A p m j - Z.coord.toForms m j‖ ≤ ρ)
    (hrows : ∀ m < P.depth, ∀ p ∈ Qℝ,
      ∀ F ∈ ({A p, omitStage (A p) m} : Set (StageForms N C n P.toOperationParams)),
        (h𝒳 X hX).stageRows hL 𝔫 Z m ((h𝒳 X hX).pairLabelData hL 𝔫 Z (W p) F m) ∈
          rowPolydisc G _ Z.radius)
    (hW : ∀ i hi, ∀ d ∈ (seq P.depth).layerBonds i hi,
      AnalyticOnNhd ℂ (fun p ↦ (W p i d.1 d.2 : Mat)) Q)
    (hA : ∀ j hj, AnalyticOnNhd ℂ (fun p ↦ A p j hj) Q)
    (hl : 0 ≤ Cl) (hfl : 0 ≤ Cfl) (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1 / 16)
    (hd : d = (step hl hfl hϑ).choose) (hβ : 0 ≤ ν.βd)
    (hN : ready P.depth D) (hinit : ∀ p ∈ Q, h𝒳.StageHoleFrame hL 𝔫 hX P.depth U
      (cfg P.depth p) (D.gauge (Rₘ P.depth) p) (budget P.depth) (6 * budget P.depth))
    (hlast : ∀ p ∈ Q, (D.base p).config = W₂ p)
    (hresN : ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
      (Rₘ P.depth).HasStageRestriction n (Yₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
        (D.a + D.b) U (D.argument p)
        (cfg P.depth p) (D.transform p))
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (hbN : ∀ p ∈ Q, h𝒳.StageBondBounds hX hL 𝔫 P.depth D p (budget P.depth))
    (hκ : ∀ x, AnalyticOnNhd ℂ (fun p ↦ (D.gauge (Rₘ P.depth) p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, D.gauge (Rₘ P.depth) p x ∈ G.carrier)
    (hχ : ∀ i ≤ P.depth, (Rₘ i).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n (Yₘ i) (T i).maps.cutoff)
    (hbase : ∀ m < P.depth, ∀ p ∈ Q, (Rₘ m).IsFlowBase 𝔫.cubeTest.hG ν
      (restrict (Rₘ m).X U) (T m).maps.centre (T m).τ ((T m).base p))
    (hgauge : ∀ m < P.depth, ∀ p ∈ Q, ∀ x ∈ (Rₘ m).Y,
      ‖(((T m).base p).gauge x : Mat) - 1‖ ≤ (T m).γ)
    (hcol : ∀ m < P.depth, (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (href : ∀ m < P.depth, IsReferenceField (Rₘ m) 𝔫.cubeTest.hG
      (T m).maps.refConst (restrict (Rₘ m).X U))
    (hcentre : ∀ m < P.depth, 0 ≤ (T m).maps.centre.bound ∧
      (T m).maps.centre.radius ≤ stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L ∧
      (T m).maps.centre.bound * (T m).maps.centre.radius ≤
        stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
    (hlink : ∀ m < P.depth, ∃ ϑcol ϑf, (Rₘ m).AreLinkMaps n (Yₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν
        ϑcol ϑf ϑ Cl Cfl cg Cβ (restrict (Rₘ m).X U) (T m).maps ∧
        ∀ p ∈ Q, ∃ (g : Site C.size → GLN) (η : ℝ),
          (Rₘ m).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf (restrict (Rₘ m).X U) g (centre m) ∧
          (∀ x ∈ (Rₘ m).Y, (paste m p * g⁻¹) (bc (Rₘ m).D'.toDomSeq x) ∈ G.complexified ∧
            ‖((paste m p * g⁻¹) (bc (Rₘ m).D'.toDomSeq x) : Mat) - 1‖ ≤ η) ∧
          0 ≤ η ∧ d + η ≤ ϑ) :
    h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ cfg W₂ T ∧
      (∀ m ≤ P.depth, ready m (T m) ∧ (∀ p ∈ Q, keeps m p) ∧
        ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
          (Rₘ m).HasStageRestriction n (Yₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
            ((T m).a + (T m).b) U ((T m).argument p) (cfg m p) ((T m).transform p)) ∧
      ∀ m, (∏ i ∈ Ico m (P.depth + 1), (1 + s i)) ≤ Real.exp 1 := by
  have hre (i) (hi : i < P.depth) (h : ready (i + 1) (T (i + 1))) (p) (hq : p ∈ Qℝ)
      (x) (hx : x ∈ (Rₘ i).Y) : ((T i).base p).gauge x ∈ G.carrier := by
    obtain ⟨_, hF⟩ := h.state.family
    have hy := (Rₘ i).D'.bc_mem_of_Ω_one_subset (hcol i hi).Ω_one_subset hx
    have hsub : (Rₘ i).Y ⊆ (Rₘ (i + 1)).Y := stageFrameSupport_mono (Nat.le_succ i)
    rw [stageFrameFamily_step hi]
    exact mul_mem (inv_mem (inv_mem (hF.gauge_mem_carrier p hq x (hsub hx))))
      (inv_mem (hF.gauge_mem_carrier p hq _ (hsub hy)))
  have hmoment := stageFrameFamily_linkMomentBound hS hK hMc h𝔫 ha haε hε hZ hdecay
  have hs (i) (hi : i ≤ P.depth) := (H.size i hi).1.trans (H.size i hi).2.1
  have hnum (i) (hi : i ≤ P.depth) := H.link (h𝒳 := h𝒳) (hX := hX) (hL := hL)
    (Z := Z) (W := W) (A := A) (θ := θ) hl hi
  have hord (i) (hi : i < P.depth) := H.ordinary (h𝒳 := h𝒳) (hX := hX) (hL := hL)
    (Z := Z) (W := W) (A := A) (θ := θ) hi
  have hflow (i) (hi : i ≤ P.depth) := (hnum i hi).2.2.2.1.trans
    (by norm_num : (1 : ℝ) / 32 ≤ 1 / 16)
  have hγ (i) (hi : i < P.depth) : (T i).γ ≤ 1 := by
    have hpos : 0 ≤ stageFlowSize Cl (stageFamilySize M D P.depth i) := by
      have := (H.size i hi.le).1
      unfold stageFlowSize
      positivity
    have he := H.flow i hi.le
    rw [ite_eq_left hi] at he
    rw [stageFrameFamily_step hi]
    change (M i).γ ≤ 1
    linarith only [he, mul_nonneg (abs_nonneg cg) hpos]
  have hstrip (i) (hi : i < P.depth) (p) (hq : p ∈ Q) := H.strips hi h𝔫 hZ ha haK hpl hsize
    (hpair i hi p hq) hσ' (fun j ↦ by
      have he := norm_sub_le (Z.coord.toForms i j) (Z.coord.toForms i j - A p i j)
      rw [sub_sub_cancel, norm_sub_rev (Z.coord.toForms i j)] at he
      exact he.trans (add_le_add (hδ i hi j) (hρ i hi p hq j))) (hmoment i hi) hR₁ hsm
  have hf (i) (hi : i < P.depth) (p) (hq : p ∈ Q) := (hstrip i hi p hq).2.2
  have hmove (i) (hi : i < P.depth) (p) (hq : p ∈ Q) :
      EqOnBondsIn sites (cfg i p)
        ((expMul (C.spacing 0 : ℂ) (f i p) (cfg (i + 1) p)).gauge (z i p)) := by
    have ho := stage_order_lt hi (h𝒳 X hX)
    obtain ⟨_, h₁, h₂, _⟩ := (hstrip i hi p hq).1 ho
    exact ((hpair i hi p hq).relative_move_on_collar_of_linkMomentBound hL hZ h𝔫
      ha haK hpl hsize ho hσ' h₁ h₂ (hmoment i hi) hR₁ hsm).1
  have hcentre' (i) (hi : i < P.depth) (p) (hq : p ∈ Q) :
      ∃ g F t, (Rₘ i).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν t (restrict (Rₘ i).X U) g F ∧
        ∀ x ∈ (Rₘ i).Y, (paste i p * g⁻¹) (bc (Rₘ i).D'.toDomSeq x) ∈ G.complexified := by
    obtain ⟨_, _, _, hg⟩ := hlink i hi
    obtain ⟨g, _, hc, hw, _⟩ := hg p hq
    exact ⟨g, _, _, hc, fun x hx ↦ (hw x hx).1⟩
  let J : ℕ → Prop := fun i ↦ (∀ p ∈ Q, keeps i p) ∧ (∀ p ∈ Q, bonds i p) ∧
    ∀ p ∈ Q, ∃ u v : ℝ, v ≤ 1 / 16 ∧ res i p u v
  have hJ : J P.depth := by
    dsimp only [J]
    rw [stageFrameFamily_depth]
    exact ⟨hinit, hbN, hresN⟩
  have hinds := stageFrameFamily_analytic_inputs (b := b) («δ» := δ₂) (τ := D.τ) h𝔫 hZ ha haK
    hp hb hsm hpair hrows hW hA H.clearance hf (fun i hi ↦ (H.rows i hi).outer) href
    (fun i hi ↦ by
      obtain ⟨_, _, _, _, he, hrow⟩ := hord i hi
      rw [he]
      exact hrow.size) hbase hflow J (fun _ _ h ↦ h.2.2) hN hJ hκ (by
      intro i hi h hj hk han hg
      obtain ⟨hh, hb', hp'⟩ := hj
      have ho := stage_order_lt hi (h𝒳 X hX)
      obtain ⟨hsource, _, hanRows, hcells⟩ := H.rows_of_parent hi h hh hp'
        (hpair i hi) (hrows i hi) hW hA (hδ i hi) (hρ i hi) hθ (hcol i hi) (href i hi)
        (hbase i hi) (hcentre' i hi) (hf i hi) hk han hg
      obtain ⟨u, v, hmaps, hc⟩ := hlink i hi
      refine H.ready_of_parent hi h hh hb' hp' hl hfl hϑ hϑ' hd hβ (hχ _ hi) hθ (hcol i hi)
        (href i hi) (hbase i hi) (hgauge i hi) (hre i hi h) (hcentre i hi) (hγ i hi) (hmove i hi)
        (fun p hq ↦ (hstrip i hi p hq).2.1) (hf i hi) han hanRows ?_ hmaps ?_
      · intro p hq
        have hb'' : (T i).b = max (M i).source (68 * (M i).correction) := by
          rw [stageFrameFamily_step hi]
          rfl
        rw [hb'']
        exact (hcells p hq ho).isLinkExponent (hsource p hq ho)
      intro p hq
      obtain ⟨g, η, hc', hw, hη, hsmall⟩ := hc p hq
      obtain ⟨_, rfl, _, _, hmin⟩ := (restriction hS hK hMc).choose_spec.choose_spec.2.2
        h𝔫 htp h𝒳 hX ho ha hac hσ hσc hσr haε hσε hε hZ (hpair i hi p hq)
      refine ⟨_, g, (T i).transform p * g⁻¹, C.complexAverages (cfg i p), η, ?_,
        hc', ?_, hη, hsmall, ?_, hmin⟩
      · funext x
        simp only [Pi.mul_apply, Pi.inv_apply, inv_mul_cancel_right]
      · intro x hx
        have he := stageFrameFamily_transform hi p ((Rₘ i).D'.bc_mem_of_Ω_one_subset
          (hcol i hi).Ω_one_subset hx) (Z := Z) (W := W) (A := A) (θ := θ)
          (M := M) (s := s) (τ := D.τ) (L := D)
        simpa only [Pi.mul_apply, he] using hw x hx
      have hparent : ((T i).base p).config = (T (i + 1)).config p := by
        rw [stageFrameFamily_step hi]
        rfl
      have hframe := h.state.config p hq
      rw [← hparent] at hframe
      have he := (hcells p hq ho).isStageLinkData (Z := Z) (W := W p) (A := A p) (hm := ho)
        H.clearance hθ (fun j hj _ _ _ hl ↦ (hpair i hi p hq).current.stage_average h𝔫 ha₀ ha₀'
          hB hr₀ hBρ (by simp only [mem_insert, mem_singleton] at hj; omega : ord + j ≤ n) hl)
        (hmove i hi p hq) (hframe.mono (stageFrameSupport_mono (Nat.le_succ i)))
        ((hcol i hi).containsLayerBlocks 𝔫.two_mul_L_le_mul_pow_eMc)
      have hfields : (T i).inner p = stageInnerForm θ (κ (i + 1) p) (f i p) ∧
          (T i).outer p = stageOuterForm (κ (i + 1) p) (f i p) := by
        rw [stageFrameFamily_step hi]
        exact ⟨rfl, rfl⟩
      unfold argument
      rw [hfields.1, hfields.2]
      intro j hj c hd' hy
      obtain ⟨hx, hy'⟩ := Scales.mem_bondsWithin.1 hy
      rw [stageFrameFamily_transform hi p hx, stageFrameFamily_transform hi p hy']
      exact he _ _ _ hd' hy)
  have hparent (i) (hi : i < P.depth) := hinds.1 (i + 1) hi
  have hrow (i) (hi : i < P.depth) := H.rows_of_parent hi (hparent i hi).1
    (hparent i hi).2.1.1 (hparent i hi).2.1.2.2 (hpair i hi) (hrows i hi) hW hA
    (hδ i hi) (hρ i hi) hθ (hcol i hi) (href i hi) (hbase i hi) (hcentre' i hi)
    (hf i hi) (hparent i hi).2.2 (hinds.2 i hi).1 (hinds.2 i hi).2
  refine stageFrameFamily_run_of_linkMomentBound (b := b) (τ := D.τ) hS hK hMc h𝔫 htp
    ha hac haK hσ hσc hσr haε hσε hε hZ hpair ha₀ ha₀' hB hr₀ hBρ hσ' hpl hsize hsm hR₁
    hmoment (fun i hi p hq ↦ (hstrip i hi p hq).1) hl hfl hϑ hϑ' H.clearance hN hinit hlast
    hresN hθ H.initial hs H.sum (stageBudget_start _ _ _).symm
    (fun i hi ↦ (hnum i hi).2.2.1) hflow ?_ (.inr ⟨hbN, H.total.trans (min_le_right ..), hχ⟩)
    (fun i hi ↦ (hinds.2 i hi).1) (fun i hi ↦ (hrow i hi).1) ?_ ?_
    (fun i hi ↦ (hrow i hi).2.1) (fun i hi ↦ (hrow i hi).2.2.1)
    hbase ?_ hgauge (fun i hi ↦ hre i hi (hparent i hi).1) hcol href hcentre hd
    (H.total.trans (min_le_min le_rfl (by norm_num))) ?_ hlink
  · intro i hi
    obtain ⟨hx, hy, hz, _⟩ := hord i hi
    exact ⟨hx, hy, hz⟩
  · intro i hi
    obtain ⟨_, _, _, _, he, hr⟩ := hord i hi
    rw [he]
    obtain ⟨_, hx, _, hy, hz, hw, _⟩ := hr.cost
    exact ⟨hx, hy, hz, hw⟩
  · intro i hi p hq
    obtain ⟨_, _, hw, hrp⟩ := (hparent i hi).2.1.2.2 p hq
    obtain ⟨t, ht, ht', _, hc, hu⟩ := H.inner hi (hparent i hi).1 hq hrp hw
      ((hparent i hi).2.1.1 p hq) hθ (hf i hi p hq)
    exact ⟨t, ht, ht', hc, hu⟩
  · intro i hi p hq
    obtain ⟨_, _, hw, hrp⟩ := (hparent i hi).2.1.2.2 p hq
    exact (H.bonds hi (hparent i hi).1 hq hrp hw ((hparent i hi).2.1.2.1 p hq)
      hβ (hχ _ hi) hθ (hcol i hi) (hstrip i hi p hq).2.1).1
  intro i hi
  obtain ⟨_, _, _, hpos, he, hr⟩ := hord i hi
  rw [he]
  exact ⟨(hnum i hi.le).2.1.trans (H.size i hi.le).2.2, hγ i hi, hpos, hr.size.1, H.ref i hi⟩

variable {B : GField G C.size} {u v : Site C.size → G.carrier} {V : Data G C.toScales}
  {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
  {Cs cs α Δ ϑ₀ η ξ ζ t tΛ ϱ : ℝ}

local notation "Λ" => Label.treatedBox ℓ (ROperationParams.toOperationParams P) X
local notation "free" => CubeTestParams.freeSeq 𝔫.cubeTest n ℓ.ord_le sites
local notation "avg" => fieldAverage C.toScales 𝔫.cubeTest.hr
local notation "𝔱" => TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG
local notation "nested" => exists_bondDeviation_averages_minimisers_le hr hG l
local notation "Cn" => Exists.choose (Exists.choose_spec nested)
local notation "E₀" => Cs * (K.B₃ * a) + Δ + 2 * ϑ₀ + (η + η)
local notation "axial" => exists_bondDeviation_fieldAverage_straightExt_le_of_eq
  𝔫.cubeTest.hr 𝔫.cubeTest.hG
local notation "Ks" => Exists.choose axial
local notation "ks" => Exists.choose (And.right (Exists.choose_spec axial))
local notation "grid" => Scales.cells C.toScales n ℓ.ord_le
local notation "q" => CubeGrid.blockConst grid (v ∘ CubeGrid.centre grid)
local notation "steps" => exists_bondDeviation_averages_realLabelConfig_le hr hG l
local notation "A₁" => Exists.choose (Exists.choose_spec steps)
local notation "eBox" => Cn * ((1 + Kd.B₆) * (E₀)) +
  (Ks * (K.B₃ * a) + ξ + Ks * t + (ζ + ζ))
local notation "boxAvg" => exists_stageBoxAverage 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L
local notation "K₀" => Exists.choose (And.right (Exists.choose_spec boxAvg))
local notation "rows" => exists_stageRealData_le 𝔫.cubeTest.hr 𝔫.cubeTest.hG
local notation "rad" => Exists.choose (And.right (Exists.choose_spec rows))
local notation "boxGauge" => fun i x ↦ ((v ∘ bc (DomainSeq.toDomSeq (seq i))) x : GLN)

/-- The family of `lem:stage-frame` (i) with the real row tests supplied by the
box. The remaining gauge comparison is at the determining points of the
refinement. The top matching includes bonds crossing the boundary of the box. -/
theorem run_of_box (H : charges)
    (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : l * K.R₂ * K.M₁ ≤ l ^ eMc) (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc)
    (htp : 𝔫.UsesMeanTransports)
    (ha : 0 ≤ a) (hac : a ≤ (restriction hS h𝔫.isMinimalOrbit hMc).choose) (haK : a ≤ K.a₁v)
    (hσ : 0 ≤ σ) (hσc : σ ≤ (restriction hS h𝔫.isMinimalOrbit hMc).choose) (hσr : σ ≤ Z.radius)
    (haε : (restriction hS h𝔫.isMinimalOrbit hMc).choose_spec.choose * a ≤ ε)
    (hσε : (restriction hS h𝔫.isMinimalOrbit hMc).choose_spec.choose * σ ≤ Kd.Cd * ε)
    (hε : Kd.Cd' * ε ≤ K.a₁v) (hZ : (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd a Z)
    (hpair : ∀ m < P.depth, ∀ p ∈ Q, (h𝒳 X hX).IsStageFramePair hL 𝔫 Z (W p) (A p) m σ)
    (ha₀ : 0 ≤ 𝔫.cubeTest.a₀v) (ha₀' : 𝔫.cubeTest.a₀v ≤ avgRadius)
    (hB : 0 ≤ Z.bound) (hr₀ : Z.radius ≤ avgRadius) (hBρ : Z.bound * Z.radius ≤ avgRadius)
    (hσ' : σ ≤ 1 / 9)
    (hpl : K.B₃ * a ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1)
    (hsize : Z.bound * Z.radius ≤ (stageGaugeConstants 𝔫.cubeTest.hG C.L).1 / 4)
    (hsm : 2 * (Z.bound * Z.radius) ≤ 1 / 256)
    (hR₁ : summationR1 C.L (1 / 2) δ₂ ≤ ((27 * C.L ^ 𝔫.cubeTest.eMc : ℕ) : ℝ))
    (hdecay : HasSupportFieldDifferenceDecay K hr hG Kd Kd.B₆)
    (hp : K.B₃ * a ≤ (chart).choose) (hb : Z.bound * Z.radius ≤ (chart).choose)
    (hδ : ∀ m < P.depth, ∀ j : ord + m < n, ‖Z.coord.toForms m j‖ ≤ δ m)
    (hρ : ∀ m < P.depth, ∀ p ∈ Q, ∀ j : ord + m < n, ‖A p m j - Z.coord.toForms m j‖ ≤ ρ)
    (hrows : ∀ m < P.depth, ∀ p ∈ Qℝ,
      ∀ F ∈ ({A p, omitStage (A p) m} : Set (StageForms N C n P.toOperationParams)),
        (h𝒳 X hX).stageRows hL 𝔫 Z m ((h𝒳 X hX).pairLabelData hL 𝔫 Z (W p) F m) ∈
          rowPolydisc G _ Z.radius)
    (hW : ∀ i hi, ∀ d ∈ (seq P.depth).layerBonds i hi,
      AnalyticOnNhd ℂ (fun p ↦ (W p i d.1 d.2 : Mat)) Q)
    (hA : ∀ j hj, AnalyticOnNhd ℂ (fun p ↦ A p j hj) Q)
    (hl : 0 ≤ Cl) (hfl : 0 ≤ Cfl) (hϑ : 0 < ϑ) (hϑ' : ϑ ≤ 1 / 16)
    (hd : d = (step hl hfl hϑ).choose) (hβ : 0 ≤ ν.βd)
    (hN : ready P.depth D) (hinit : ∀ p ∈ Q, h𝒳.StageHoleFrame hL 𝔫 hX P.depth U
      (cfg P.depth p) (D.gauge (Rₘ P.depth) p) (budget P.depth) (6 * budget P.depth))
    (hlast : ∀ p ∈ Q, (D.base p).config = W₂ p)
    (hresN : ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
      (Rₘ P.depth).HasStageRestriction n (Yₘ P.depth) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
        (D.a + D.b) U (D.argument p)
        (cfg P.depth p) (D.transform p))
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (hbN : ∀ p ∈ Q, h𝒳.StageBondBounds hX hL 𝔫 P.depth D p (budget P.depth))
    (hκ : ∀ x, AnalyticOnNhd ℂ (fun p ↦ (D.gauge (Rₘ P.depth) p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, D.gauge (Rₘ P.depth) p x ∈ G.carrier)
    (hχ : ∀ i ≤ P.depth, (Rₘ i).IsBoundaryCutoff 𝔫.toBoundaryParams.M₁ n (Yₘ i) (T i).maps.cutoff)
    (hbase : ∀ m < P.depth, ∀ p ∈ Q, (Rₘ m).IsFlowBase 𝔫.cubeTest.hG ν
      (restrict (Rₘ m).X U) (T m).maps.centre (T m).τ ((T m).base p))
    (hgauge : ∀ m < P.depth, ∀ p ∈ Q, ∀ x ∈ (Rₘ m).Y,
      ‖(((T m).base p).gauge x : Mat) - 1‖ ≤ (T m).γ)
    (hcol : ∀ m < P.depth, (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (href : ∀ m < P.depth, IsReferenceField (Rₘ m) 𝔫.cubeTest.hG
      (T m).maps.refConst (restrict (Rₘ m).X U))
    (hcentre : ∀ m < P.depth, 0 ≤ (T m).maps.centre.bound ∧
      (T m).maps.centre.radius ≤ stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L ∧
      (T m).maps.centre.bound * (T m).maps.centre.radius ≤
        stageLinkRadius 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
    (hBa : K.B₃ * K.a₁v ≤ min (nested).choose (steps).choose)
    (hs : IsAxialStraightConstants hr hG Cs cs) (hacs : K.B₃ * a ≤ min cs ks)
    (hfields : (h𝒳 X hX).LastStageFields hL 𝔫 α Δ ϑ₀ B' Z.data (B.gauge u))
    (hV : IsRegularData 𝔫.cubeTest.hr free sites V a)
    (hfree : restrict sites B =
      axialMinimiser 𝔫.cubeTest.hr free sites 𝔫.cubeTest.hG 𝔱 K.a₀v K.a₁v V)
    (hη : 0 ≤ η) (hub : ∀ x ∈ sites, ‖((u x : GLN) : Mat) - 1‖ ≤ η)
    (hnest : Kd.Cd' * (Cn * (K.B₃ * a + (1 + Kd.B₆) * (E₀))) ≤ K.a₁v)
    (htop : ∀ c ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 P.depth n ℓ.ord_le,
      c ∈ C.bondsWithin n ℓ.ord_le (sites \ Λ) → Z.data n c.1 c.2 = avg n ℓ.ord_le U c.1 c.2)
    (hu : ∀ x ∈ sites, x ∉ Λ → u x = 1) (hv : ∀ x ∈ sites, x ∉ Λ → v x = 1)
    (hmatch : ∀ c ∈ C.bondsMeeting n ℓ.ord_le Λ, c ∈ C.bondsWithin n ℓ.ord_le sites →
      bondDeviation (avg n ℓ.ord_le B) (avg n ℓ.ord_le (U.gauge v)) c ≤ ENNReal.ofReal ξ)
    (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ) (hvary : ∀ x ∈ sites, ‖(((v * (q)⁻¹) x : GLN) : Mat) - 1‖ ≤ ζ)
    (hreg : restrict sites U ∈ regularFields (h𝒳.chainNewSeq hL) sites 𝔫.cubeTest.hG t)
    (hax : (h𝒳.chainNewSeq hL).IsAxialGauge 𝔱 𝔫.cubeTest.hr U)
    (ht : 0 ≤ t) (ht' : t ≤ ks)
    (hsmall : ∀ j < P.depth, Kd.Cd' * (A₁ * (K.B₃ * a + (1 + Kd.B₆) * δ j)) ≤ K.a₁v)
    (h₀ : ν.a₀v = K.a₀v) (h₁ : ν.a₁v = K.a₁v)
    (hradius : ν.radius ≤ Kd.Cd * ε) (hbound : Kd.B₆ = ν.bound)
    (hα : K.B₃ * a ≤ rad)
    (hβ' : ∀ m < P.depth, (M m).maps.refConst ≤ min rad (boxAvg).choose)
    {AΛ : Form1 N C.size} (hmem : ∀ μ x, AΛ μ x ∈ G.lieC) (htΛ : 0 ≤ tΛ)
    (htΛ' : tΛ ≤ (boxAvg).choose)
    (hnorm : ∀ μ, ∀ x ∈ ℓ.oldNbhd X ord 3, C.spacing n * ‖AΛ μ x‖ ≤ tΛ)
    (heq : EqOnBondsIn Λ (U.gauge v).toConfig (moveC 1 ((C.spacing 0 : ℂ) • AΛ)))
    (hcharge : A₁ * ((1 + Kd.B₆) * ∑ j ∈ range P.depth, δ j) +
      max (eBox) (Ks * (K.B₃ * a + t)) ≤ ϱ)
    (hboundary : ∀ m < P.depth, (rows).choose * (K.B₃ * a + (M m).maps.refConst) +
      (Δ + ϑ₀ + K₀ * tΛ * (C.spacing ord / C.spacing n)) ≤ ϱ)
    (hϱ : ϱ ≤ G.exists_isMoveOn_of_mem_sup.choose)
    (hmaps : ∀ m < P.depth, ∃ ϑcol ϑf, (Rₘ m).AreLinkMaps n (Yₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν
      ϑcol ϑf ϑ Cl Cfl cg Cβ (restrict (Rₘ m).X U) (T m).maps ∧ 2 * ϱ ≤ ϑf)
    (hpaste : ∀ m < P.depth, ∀ p ∈ Q, ∃ w ≥ (0 : ℝ), d + w ≤ ϑ ∧ ∀ x ∈ (Rₘ m).Y,
      (paste m p * (boxGauge m)⁻¹) (bc (Rₘ m).D'.toDomSeq x) ∈ G.complexified ∧
        ‖((paste m p * (boxGauge m)⁻¹) (bc (Rₘ m).D'.toDomSeq x) : Mat) - 1‖ ≤ w) :
    h𝒳.IsStageFrameRun hL 𝔫 hX ν Cl Cfl cg Cβ U Q Qℝ cfg W₂ T ∧
      (∀ m ≤ P.depth, ready m (T m) ∧ (∀ p ∈ Q, keeps m p) ∧
        ∀ p ∈ Q, ∃ a d : ℝ, d ≤ 1 / 16 ∧
          (Rₘ m).HasStageRestriction n (Yₘ m) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν a d
            ((T m).a + (T m).b) U ((T m).argument p) (cfg m p) ((T m).transform p)) ∧
      ∀ m, (∏ i ∈ Ico m (P.depth + 1), (1 + s i)) ≤ Real.exp 1 := by
  refine H.run hS h𝔫.isMinimalOrbit hMc h𝔫 htp ha hac haK hσ hσc hσr haε hσε hε hZ hpair
    ha₀ ha₀' hB hr₀ hBρ hσ' hpl hsize hsm hR₁ hdecay hp hb hδ hρ hrows hW hA hl hfl hϑ hϑ'
    hd hβ hN hinit hlast hresN hθ hbN hκ hχ hbase hgauge hcol href hcentre ?_
  intro i hi
  obtain ⟨c, f', hmap, hf⟩ := hmaps i hi
  refine ⟨c, f', hmap, ?_⟩
  intro p hq
  obtain ⟨w, hw, hlim, htest⟩ := hpaste i hi p hq
  refine ⟨boxGauge i, w, ?_, htest, hw, hlim⟩
  have href' := href i hi
  rw [stageFrameFamily_step hi] at href'
  have hα₀ := mul_nonneg K.B₃_nonneg ha
  have hplaq : ∀ p ∈ plaquettesIn (Yₘ i \ Λ),
      (plaqDev (Z.field P.depth) p : ℝ) ≤ K.B₃ * a * (C.spacing 0 / C.spacing n) ^ 2 := by
    have htN : ord + P.depth = n := Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le
    have hF := (localMinimiser_mem_regularFields_inter_fieldsWithData h𝔫 (h𝒳 X hX) hL ha haK
      (hZ.isRegularData P.depth htN.le)).1
    have hfield := hZ.restrict_field P.depth htN.le
    rw [realLabelConfig] at hfield
    rw [← hfield] at hF
    have hΩ := stageFrame_offBox_subset (h𝒳 := h𝒳) (hX := hX) (hL := hL) (𝔫 := 𝔫)
      (show i ≤ P.depth + 1 by omega)
    intro p hp
    have hc := (mem_plaquettesIn.1 hp).2
    have h := plaqDev_extend_le_of_mem_regularFields (seq P.depth) 𝔫.cubeTest.hG hα₀ hF
      (Z.field P.depth) ℓ.ord_le (hc.trans (subset_inter (sdiff_subset.trans
        stageFrameDomain_subset) (hΩ.trans inter_subset_left)))
    rwa [extend_restrict] at h
  refine isLinkCentre_of_stageBox (δj := δ) hi h𝔫 htp hS hMc hBa hs ha haK hacs hac
    hσ hσc hσr haε hσε hε hZ (hpair i hi p hq) hfields hV hfree hη hub hnest htop hu hv
    (fun c hc hy ↦ hmatch c hc (Scales.bondsWithin_mono stageFrameDomain_subset hy))
    hξ hζ (fun x hx ↦ hvary x (stageFrameDomain_subset hx)) hplaq hreg hax ht ht' hα₀
    (le_min_iff.mp hacs).2
    (fun j hj _ hj' ↦ hδ j hj' hj) (fun j _ ↦ hsmall j) (hcol i hi) h₀ h₁ hradius hbound
    H.clearance hα (H.rows i hi).size.1 (hβ' i hi) href' (subset_univ _) ?_ hmem htΛ htΛ'
    hnorm heq ?_ (hboundary i hi) hϱ hf
  · intro x _ j hj
    rw [extend_restrict_univ]
    exact hax x j hj
  have hsum : ∑ j ∈ Ico i P.depth, δ j ≤ ∑ j ∈ range P.depth, δ j :=
    sum_le_sum_of_subset_of_nonneg (fun _ hj ↦ mem_range.2 (mem_Ico.1 hj).2)
      (fun j hj _ ↦ (norm_nonneg _).trans
        (hδ j (mem_range.1 hj) (stage_order_lt (mem_range.1 hj) (h𝒳 X hX))))
  have hA₁ := zero_le_one.trans (steps).choose_spec.choose_spec.2.1
  exact (add_le_add_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hsum (add_nonneg zero_le_one Kd.B₆_nonneg)) hA₁) _).trans hcharge

end CoreLean.WilsonLoop.StageFrameCharges
