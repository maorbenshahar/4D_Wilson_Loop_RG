module

public import CoreLean.WilsonLoop.Core.AxialStraightData
public import CoreLean.WilsonLoop.Core.DataGauge
public import CoreLean.WilsonLoop.Core.StageFrameLinksFields
public import CoreLean.WilsonLoop.Core.StageFrameReadyBlocks
public import CoreLean.WilsonLoop.Core.StageFrameReadyStep

/-!
# Averages and changes of gauge at consecutive stages

## Main statements

* `exists_stageRealData_le` compares the real data after undoing the box gauge.
* `Ready.gauge_at_nested_centres` estimates the predecessor's gauge on the
  determining set of the smaller problem.

## References

Core `lem:stage-frame` (b)–(d), `cor:axial-straight`, `eq:link-data`, `eq:link-bounds`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo LocalisedSetting SupportField SmallFieldBlocks SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R] [NeZero R'] {𝔖 𝔗 : LocalisedSetting he R he' R'}
  {n : ℕ} {Y : Finset (Site S.size)} {ν : FlowNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- A common straight value at the two ends of a row of the refinement.
The two fields need only have the specified coarser data locally. -/
def HasStraightRow (hr : G.IsLogRadius r) (hG : G.LieInput)
    (U : GField G S.size) (α : ℝ) (i : ℕ) (hi : i ≤ S.k)
    (b : Fin 4 × Site (S.cellNum i)) (v : G.carrier) : Prop :=
  ∃ (j : ℕ) (hj : j ≤ S.k) (Z : Finset (Site S.size))
    (t : RetainedGauge.TransportRule) (A : GField G (S.cellNum j)),
    i ≤ j ∧ (S.cells j hj).IsUnion Z ∧
    (S.cells i hi).centre b.2 ∈ Z ∧ (S.cells i hi).centre (b.2 + unit _ b.1) ∈ Z ∧
    (∀ x μ ρ, plaqCorners x μ ρ ⊆ Z →
      (plaqDev U (x, μ, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) ∧
    (∀ x ∈ Z, ∀ l < j, (TransportRule.ofRetained S hr hG t).chainStep hr U l x = 1) ∧
    EqOnBondsIn ((S.cells j hj).pointsIn Z) (fieldAverage S hr j hj U) A ∧
    fieldAverage S hr i hi (straightExt S j hj A) b.1 b.2 = v

/-- The real comparison of `lem:stage-frame` (b) on a refined row. The two
straight extensions may use different orders. The error `d` allows the
prescribed straight values to differ, for instance on the boxes. -/
theorem exists_stageRealData_le (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ K ≥ (1 : ℝ), ∃ ε > (0 : ℝ), ∀ {S : Scales} {T : MinimiserCentre G S}
      {g : Site S.size → G.carrier} {U : GField G S.size} {i : ℕ} {hi : i ≤ S.k}
      {b : Fin 4 × Site (S.cellNum i)} {α β d : ℝ},
      T.data = Data.averages hr T.field → 0 ≤ α → α ≤ ε → 0 ≤ β → β ≤ ε →
      (∃ v w : G.carrier, HasStraightRow hr hG (T.field.gauge g⁻¹) α i hi b v ∧
        HasStraightRow hr hG U β i hi b w ∧ ‖((v : GLN) : Mat) - ((w : GLN) : Mat)‖ ≤ d) →
      ‖(((stageRealData T g i b.1 b.2 : GLN) *
          (Data.averages hr U i b.1 b.2 : GLN)⁻¹ : GLN) : Mat) - 1‖ ≤ K * (α + β) + d := by
  obtain ⟨K, hK, ε, hε, H⟩ := exists_bondDeviation_fieldAverage_straightExt_le_of_eq hr hG
  refine ⟨K, hK, ε, hε, ?_⟩
  intro S T g U i hi b α β d hT hα hα' hβ hβ' h
  obtain ⟨v, w, hv, hw, hd⟩ := h
  have close {V : GField G S.size} {a : ℝ} {u : G.carrier}
      (ha : 0 ≤ a) (ha' : a ≤ ε) (hu : HasStraightRow hr hG V a i hi b u) :
      ‖((fieldAverage S hr i hi V b.1 b.2 : GLN) : Mat) - ((u : GLN) : Mat)‖ ≤ K * a := by
    obtain ⟨j, hj, Z, t, A, hij, hZ, hx, hy, hp, hc, he, rfl⟩ := hu
    exact (bondDeviation_le_ofReal_iff_norm_sub_le (mul_nonneg (zero_le_one.trans hK) ha)).1
      (H t hj hZ V A ha ha' hp hc he hij b hx hy)
  have he : stageRealData T g i b.1 b.2 = fieldAverage S hr i hi (T.field.gauge g⁻¹) b.1 b.2 := by
    rw [stageRealData, dite_eq_left hi, hT, ← Data.averages_apply_of_le hr _ hi,
      Data.averages_gauge, Data.gauge_apply_of_le _ _ hi, GField.gauge]
    simp only [Pi.inv_apply, inv_inv]
    rfl
  rw [he, Data.averages_apply_of_le hr _ hi,
    LatticeKappa.norm_mul_inv_sub_one'' (G.unitary _ (Subtype.prop _))]
  have h₁ := close hα hα' hv
  have h₂ := close hβ hβ' hw
  rw [norm_sub_rev] at h₂
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((v : GLN) : Mat) _).trans ?_
  refine (add_le_add h₁ ((norm_sub_le_norm_sub_add_norm_sub _ ((w : GLN) : Mat) _).trans
    (add_le_add hd h₂))).trans ?_
  exact le_of_eq (by ring)

namespace StageFrameData

variable {U : GField G S.size} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {P Pℝ : Set E} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ} {c : E → Config N S.size}
  {D : StageFrameData G S E} {p : E} {m d : ℝ}

/-- `eq:link-bounds` and `eq:flow` at the child centres. The estimate for the
boundary correction is tested on the entire block containing the parent
centre, the estimate for the flow on the child centre itself. -/
theorem Ready.gauge_at_nested_centres (h : D.Ready 𝔖 hr hG ν U n Y P Pℝ Cl Cfl cg Cβ c)
    (hn : 𝔗.IsNested 𝔖) (hp : p ∈ P)
    (hd : 2 * (|cg| * stageFlowSize Cl (D.a + D.b)) + D.γ ≤ d) (hd' : d ≤ 1 / 2)
    (hm : ∀ x ∈ 𝔗.Y, ∀ y ∈ 𝔖.X,
      bc 𝔖.D.toDomSeq y = bc 𝔖.D.toDomSeq (bc 𝔖.D'.toDomSeq x) →
      unitNorm ((restrict 𝔖.X U).extend 1).toConfig (D.outer p) (𝔖.D.spacingAt y) y +
        unitNorm ((restrict 𝔖.X U).extend 1).toConfig (D.base p).form (𝔖.D.spacingAt y) y ≤ m) :
    ∃ (g : Site S.size → G.carrier) (η : ℝ), 0 ≤ η ∧
      ∀ x ∈ 𝔗.Y, ∃ w ∈ G.complexified,
        ‖(w : Mat) - 1‖ ≤ (1 + η) * (1 + Cl * m) * (1 + 2 * d) - 1 ∧
        D.gauge 𝔖 p (bc 𝔗.D'.toDomSeq x) = w * g (bc 𝔗.D'.toDomSeq x) := by
  classical
  obtain ⟨_, _, _, hM, hτ, hs, hres⟩ := h.link
  obtain ⟨_, g, z, _, η, he, hcen, hz, hη, -⟩ := (hres p hp).exists_centre
  obtain ⟨_, hF⟩ := h.state.family
  have hlink := (hM.eval hτ hs ((h.inputs.isChainLinkFamily le_rfl).isLinkArgument p hp)).1
  refine ⟨fun x ↦ if hg : g (bc 𝔖.D'.toDomSeq x) ∈ G.carrier then ⟨_, hg⟩ else 1,
    η, hη, fun x hx ↦ ?_⟩
  have hx' := hn.Y_subset hx
  have hy : bc 𝔗.D'.toDomSeq x ∈ 𝔖.Y :=
    𝔗.D'.bc_mem_of_Ω_one_subset ((hn.Ω_subset 1).trans h.collar.Ω_one_subset) hx'
  have hbc : bc 𝔖.D'.toDomSeq (bc 𝔗.D'.toDomSeq x) = bc 𝔖.D'.toDomSeq x := by
    rw [𝔗.D'.bc_toDomSeq_eq_centre_cubeOf]
    exact 𝔖.D'.bc_centre_cubeOf (hn.sc_le x)
  have hg := hcen.gauge_mem x hx'
  have hυ := hlink.factor_mem x hx'
  have hυ' := hlink.norm_factor_sub_one_le x hx' m (by
    intro y hy hby
    simpa [argument, stageLinkArgument, unitNorm_zero] using hm x hx y hy hby)
  have hf := hF.gauge_mem p hp _ hy
  have hf' := Units.norm_inv_sub_one_le_two_mul _ ((hF.norm_gauge_sub_one_le p hp _ hy).trans hd)
    (by linarith)
  obtain ⟨hz₁, hz₂⟩ := hz x hx'
  refine ⟨_, mul_mem (mul_mem hz₁ (GaugeGroup.conj_mem_complexified hg hυ))
    (GaugeGroup.conj_mem_complexified hg (inv_mem hf)), ?_, ?_⟩
  · rw [Units.val_mul, Units.val_mul]
    exact norm_mul_mul_sub_one_le hz₂
      ((LatticePaths.norm_conj_sub_one' (G.unitary _ hg)).trans_le hυ')
      ((LatticePaths.norm_conj_sub_one' (G.unitary _ hg)).trans_le hf')
  · simp only [gauge, linkGauge, he, hbc, dite_eq_left hg, LinkMaps.eval, argument]
    group

end StageFrameData

namespace Label.AreSmallOld

open IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {m : ℕ}
  {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} {W : ComplexData N C.toScales}
  {A : StageForms N C n P} {B : FlowBase N C.toScales}
  {θ : Site C.size → ℝ} {f : Form1 N C.size} {z k g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

local notation "ord" => OperationParams.oldOrder P n + m
local notation "setting" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX m
local notation "domain" => Label.stageFrameDomain ℓ P X m
local notation "current" => IsSmallOld.pairLabelConfig (h𝒳 X hX) hL 𝔫 Z W A m
local notation "nextCfg" => IsSmallOld.pairLabelConfig (h𝒳 X hX) hL 𝔫 Z W A (m + 1)
local notation "src" => fun proof ↦ Label.stageFrameExponent ℓ P X 𝔫.cubeTest.r ord proof
  nextCfg (A m proof) k
local notation "innerMove" => expMul (C.spacing 0 : ℂ) (stageInnerForm θ k f) B.config
local notation "fullMove" => expMul (C.spacing 0 : ℂ) (stageOuterForm k f) B.config

/-- The stage frame avoids the second neighbourhood, hence lies in the support of
the component (Core, `lem:stage-frame`, convention after `def:successive-sequences`). -/
theorem stageFrameSupport_subset_componentSupport (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳) :
    ℓ.stageFrameSupport P 𝒳 X m ⊆ ℓ.componentSupport X := by
  intro x hx
  obtain ⟨hx, hn⟩ := mem_sdiff.1 hx
  exact (h𝒳 X hX).mem_componentSupport_of_notMem_oldNbhd (stageFrameDomain_subset hx)
    (k := 2) fun h ↦ hn (mem_chainNbhd.2 ⟨X, hX, h⟩)

/-- The common row of `lem:stage-frame` (b), with the actual exponent on the
fine bonds. There is no smallness test in this algebraic identity. -/
theorem stageCommonRow (hm : ord < n) {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ ((h𝒳 X hX).stageSeq hL m).layerBonds i hi)
    (hr : b ∈ (setting).D'.layerBonds i hi)
    (hy : b ∈ C.bondsWithin i hi (setting).Y)
    (hk : EqOnBondsIn (C.bondCells hi b) nextCfg (B.config.gauge k))
    (ha : ∀ l ∈ ({m, m + 1} : Finset ℕ), b ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 l i hi →
      (h𝒳 X hX).pairLabelData hL 𝔫 Z W A l i b.1 b.2 =
        C.complexAverage i hi ((h𝒳 X hX).pairLabelConfig hL 𝔫 Z W A l) b.1 b.2) :
    C.complexAverage i hi current b.1 b.2 =
      k ((C.cells i hi).centre b.2) *
        (expU (Complex.I • src hm i b.1 b.2) * C.complexAverage i hi B.config b.1 b.2) *
        (k ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
  have hm' : m ≤ P.depth + 1 := by unfold OperationParams.oldOrder at hm; omega
  have hd := h𝒳.mem_stageDataBonds_of_stageFrame hX hL 𝔫 hm' hb hr hy
  rw [← ha m (by simp) hd]
  by_cases h : ∀ e : i = ord, (b.1, b.2.cast (congrArg C.cellNum e)) ∉
      ℓ.stageFineBonds P X ord hm
  · obtain ⟨hb', he⟩ := (h𝒳 X hX).pairLabelData_apply_of_notMem hL Z W A hm
      (mem_inter.1 hd).1 h
    have hz : src hm i b.1 b.2 = 0 := by
      by_contra hn
      obtain ⟨_, rfl, hf⟩ := stageFrameExponent_support (b := b) hn
      exact h rfl hf
    rw [he, ha (m + 1) (by simp) (mem_inter.2 ⟨hb', (mem_inter.1 hd).2⟩), hz,
      smul_zero, expU_zero, one_mul, Scales.complexAverage_congr hk,
      Scales.complexAverage_gauge, Config.gauge]
    rfl
  push Not at h
  obtain ⟨rfl, hf⟩ := h
  dsimp only
  rw [pairLabelData_eq_stageFineExponent (b := b) hm hf, stageFrameExponent_of_mem (b := b) hf]
  exact stageAverage_move hk _

variable (h𝒳 hX hL 𝔫 Z W A B θ f z k g m) in
/-- Local tests for the change of frame. On a common row test the old gauge
at both centres. On a strip test the relative gauge there. The last test on
the hole strip concerns only cells where the cutoff changes the field. -/
def StageCells (hm : P.oldOrder n + m < n) : Prop :=
  ∀ i hi, ∀ b ∈ (setting).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (setting).Y →
    (b ∈ (setting).boundaryBonds n domain i hi →
      ∀ x ∈ ({(C.cells i hi).centre b.2, (C.cells i hi).centre (b.2 + unit _ b.1)} :
        Finset (Site C.size)), g x * (setting).D.moveGauge (stageOuterForm k f) B.config x =
          z x * k x) ∧
    (b ∉ (setting).boundaryBonds n domain i hi →
      (b ∈ ((h𝒳 X hX).stageSeq hL m).layerBonds i hi ∧
        (∀ d ∈ bondsIn (C.bondCells hi b), stageInnerForm θ k f d.1 d.2 = 0) ∧
        ∀ x ∈ ({(C.cells i hi).centre b.2, (C.cells i hi).centre (b.2 + unit _ b.1)} :
          Finset (Site C.size)), g x = k x) ∨
      (src hm i b.1 b.2 = 0 ∧
        (∀ x ∈ ({(C.cells i hi).centre b.2, (C.cells i hi).centre (b.2 + unit _ b.1)} :
          Finset (Site C.size)), g x = z x * k x) ∧
        ((∃ d ∈ bondsIn (C.bondCells hi b),
            stageInnerForm θ k f d.1 d.2 ≠ stageOuterForm k f d.1 d.2) →
          C.complexAverage i hi fullMove b.1 b.2 = C.complexAverage i hi innerMove b.1 b.2)))

/-- Recover `eq:link-data` from the original label data, the relative move and
the cell tests of `lem:stage-frame` (b),(c). -/
theorem StageCells.isStageLinkData {hm : ord < n}
    (h : h𝒳.StageCells hX hL 𝔫 m Z W A B θ f z k g hm)
    (ha : ∀ l ∈ ({m, m + 1} : Finset ℕ), ∀ i hi, ∀ b ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 l i hi,
      (h𝒳 X hX).pairLabelData hL 𝔫 Z W A l i b.1 b.2 =
        C.complexAverage i hi ((h𝒳 X hX).pairLabelConfig hL 𝔫 Z W A l) b.1 b.2)
    (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) current
      ((expMul (C.spacing 0 : ℂ) f nextCfg).gauge z))
    (hframe : EqOnBondsIn (setting).Y nextCfg (B.config.gauge k))
    (hblocks : (setting).D'.ContainsLayerBlocks (setting).Y) :
    (setting).IsStageLinkData n domain (stageLinkArgument B (stageInnerForm θ k f)
      (stageOuterForm k f) (src hm)) g (C.complexAverages current) := by
  intro i hi b hb hy
  obtain ⟨hout, hin⟩ := h i hi b hb hy
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hy
  have hsub := hblocks i hi b hb h₁ h₂
  have hk : EqOnBondsIn (C.bondCells hi b) nextCfg (B.config.gauge k) :=
    fun d hd ↦ hframe d (bondsIn_mono hsub hd)
  have hrel : EqOnBondsIn (C.bondCells hi b) current
      ((expMul (C.spacing 0 : ℂ) f nextCfg).gauge z) :=
    fun d hd ↦ hc d (bondsIn_mono (hsub.trans (sdiff_subset.trans stageFrameDomain_subset)) hd)
  rw [Scales.complexAverages_of_le _ hi]
  simp only [stageLinkArgument]
  split_ifs with ht
  · rw [stageFrame_boundary_average (setting).D hrel hk (hout ht),
      Scales.complexAverage_gauge, Config.gauge]
    rfl
  rcases hin ht with ⟨hb', hz, hg⟩ | ⟨hz, hg, hcut⟩
  · have he : EqOnBondsIn (C.bondCells hi b) innerMove B.config := fun d hd ↦ by
      rw [expMul, hz d hd, smul_zero, expU_zero, one_mul]
    rw [Scales.complexAverage_congr he, hg _ (mem_insert_self ..),
      hg _ (mem_insert_of_mem (mem_singleton_self _))]
    exact stageCommonRow hm hb' hb hy hk (fun l hl ↦ ha l hl i hi b)
  dsimp only at hz
  rw [hz, smul_zero, expU_zero, one_mul]
  by_cases hfull : ∀ d ∈ bondsIn (C.bondCells hi b),
      stageInnerForm θ k f d.1 d.2 = stageOuterForm k f d.1 d.2
  · rw [stageFrame_hole_average hrel hk hfull hg, Scales.complexAverage_gauge, Config.gauge]
    rfl
  push Not at hfull
  rw [← hcut hfull, stageFrame_hole_average (A := stageOuterForm k f) hrel hk
    (fun _ _ ↦ rfl) hg, Scales.complexAverage_gauge, Config.gauge]
  rfl

local notation "parent" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX (m + 1)
local notation "Kax" => Exists.choose (exists_stageRealData_le 𝔫.cubeTest.hr 𝔫.cubeTest.hG)
local notation "cax" => Exists.choose (And.right (Exists.choose_spec
  (exists_stageRealData_le 𝔫.cubeTest.hr 𝔫.cubeTest.hG)))

/-- The ordinary restriction of `lem:stage-frame` (d). The two real fields
are compared to straight values before applying the small-move test.
The frame on the cells is obtained by restriction from the successor. -/
theorem StageCells.hasStageRestriction {hm : ord < n} {z' u : Site C.size → GLN}
    {T : MinimiserCentre G C.toScales} {U : GField G C.size}
    {g₀ : Site C.size → G.carrier} {α β a b d t ϑf ϑ s : ℝ}
    (h : h𝒳.StageCells hX hL 𝔫 m Z W A B θ f z k (fun y ↦ z' y * u y * k y) hm)
    (ha : ∀ l ∈ ({m, m + 1} : Finset ℕ), ∀ i hi, ∀ l' ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 l i hi,
      (h𝒳 X hX).pairLabelData hL 𝔫 Z W A l i l'.1 l'.2 =
        C.complexAverage i hi ((h𝒳 X hX).pairLabelConfig hL 𝔫 Z W A l) l'.1 l'.2)
    (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) current
      ((expMul (C.spacing 0 : ℂ) f nextCfg).gauge z))
    (hframe : EqOnBondsIn (parent).Y nextCfg (B.config.gauge k))
    (hcol : (setting).D'.HasCollar (setting).Y)
    (hwidth : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc)
    (hT : (setting).D'.IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG (setting).Y ν.a₀v ν.a₁v T)
    (hdata : T.data = Data.averages 𝔫.cubeTest.hr T.field)
    (hradius : ν.radius ≤ T.radius) (hbound : T.bound = ν.bound)
    (hα : 0 ≤ α) (hα' : α ≤ cax) (hβ : 0 ≤ β) (hβ' : β ≤ cax)
    (hstraight : ∀ i hi, ∀ l ∈ (setting).D'.layerBonds i hi,
      l ∈ C.bondsWithin i hi (setting).Y → ∃ v w : G.carrier,
        HasStraightRow 𝔫.cubeTest.hr 𝔫.cubeTest.hG (T.field.gauge g₀⁻¹) α i hi l v ∧
        HasStraightRow 𝔫.cubeTest.hr 𝔫.cubeTest.hG ((restrict (setting).X U).extend 1)
          β i hi l w ∧ ‖((v : GLN) : Mat) - ((w : GLN) : Mat)‖ ≤ t)
    (ht : 0 ≤ t) (hδ : Kax * (α + β) + t ≤ (exists_hasStageRestriction G).choose)
    (hf : 2 * (Kax * (α + β) + t) ≤ ϑf)
    (hz : ∀ x ∈ (setting).Y, z' (bc (setting).D'.toDomSeq x) ∈ G.complexified ∧
      ‖(z' (bc (setting).D'.toDomSeq x) : Mat) - 1‖ ≤ a)
    (hu : ∀ x ∈ (setting).Y, u (bc (setting).D'.toDomSeq x) ∈ G.complexified ∧
      ‖(u (bc (setting).D'.toDomSeq x) : Mat) - 1‖ ≤ b)
    (hk : ∀ x ∈ (setting).Y, ∃ w ∈ G.complexified, ‖(w : Mat) - 1‖ ≤ d ∧
      k (bc (setting).D'.toDomSeq x) = w * g₀ (bc (setting).D'.toDomSeq x))
    (ha₀ : 0 ≤ a) (hb₀ : 0 ≤ b) (hd₀ : 0 ≤ d)
    (hs : s + ((1 + a) * (1 + b) * (1 + d) - 1) ≤ ϑ)
    (hmin : EqOnBondsIn (setting).Y current ((setting).D'.minimiserAt 𝔫.cubeTest.hG
      (setting).Y T (C.complexAverages current))) :
    (setting).HasStageRestriction n domain 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑf ϑ s U
      (stageLinkArgument B (stageInnerForm θ k f) (stageOuterForm k f) (src hm))
      current (fun y ↦ z' y * u y * k y) := by
  have h₁ : (setting).Y ⊆ (parent).Y := stageFrameSupport_mono (Nat.le_succ m)
  have hrows := h.isStageLinkData ha hc (fun l hl ↦ hframe l (bondsIn_mono h₁ hl))
    (hcol.containsLayerBlocks hwidth)
  have hK := (exists_stageRealData_le 𝔫.cubeTest.hr 𝔫.cubeTest.hG).choose_spec.1
  exact (exists_hasStageRestriction G).choose_spec.2 hT hradius hbound
    (add_nonneg (mul_nonneg (zero_le_one.trans hK) (add_nonneg hα hβ)) ht)
    hδ hf (fun i hi l hl hy ↦
      (exists_stageRealData_le 𝔫.cubeTest.hr 𝔫.cubeTest.hG).choose_spec.2.choose_spec.2
        hdata hα hα' hβ hβ' (hstraight i hi l hl hy))
    hz hu hk ha₀ hb₀ hd₀ hs hrows hmin


end Label.AreSmallOld

end CoreLean.WilsonLoop
