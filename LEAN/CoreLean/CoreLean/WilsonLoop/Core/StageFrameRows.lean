module

public import CoreLean.WilsonLoop.Core.StageFrameGauges
public import CoreLean.WilsonLoop.Core.StageFrameTestsEnds
public import CoreLean.WilsonLoop.Core.ComplexAverageUnitary

/-!
# Holomorphy of the corrected stage rows

## Main statements

* `IsBaseRep.stage_averages_defined` places both averages in their charts.
* `stageSharedExponent_analytic_real` treats the correction at the two ends.
* `stageFrameFamily_source` bounds the ordinary source and proves its holomorphy.
* `stageFrameFamily_rows` gives the row test for the recursive family.

## Implementation notes

Use the exponential recovery and norm in `StageSharedCells` to test the logarithm.
On real inputs, unitarity of the two averages and membership of the logarithm
in the complexified Lie algebra suffice. All tests are on the two cells.

## References

Core `lem:stage-frame` (b)–(d), `lem:chain-link`, `lem:logarithm`,
`prop:relative-average-order` (vi), `prop:third-configuration` (ii), case (4).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LocalisedSetting SupportField DomainSeq SmallFieldBlocks AverageHolo

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {Q Qℝ : Set E}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

section Cells

variable [CompactSpace G.carrier] {S : Scales} {e e' R R' : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} {𝔖 : LocalisedSetting he R he' R'}
  {r α β τ t : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {U : GField G S.size} {A I : Form1 N S.size} {W : Config N S.size}

local notation "disc" => exists_complexAverage_eq_of_two_moves hr hG S.L

/-- The two averages on a common row of `lem:stage-frame` (b),(c).
The base and the cutoff share one radius on the two cells of the row. -/
theorem IsBaseRep.stage_averages_defined
    (hB : IsBaseRep 𝔖 hG β τ U.toConfig A W) (hm : 2 ≤ S.mT) (hR : 2 * S.L ≤ R * S.L ^ e)
    (hU : SupportField.restrict 𝔖.X U ∈ regularFields 𝔖.D 𝔖.X hG α)
    (ha : 0 ≤ α) (ha' : α ≤ (disc).choose)
    (hτ : 0 ≤ τ) (ht : 0 ≤ t) (hs : τ + t ≤ (disc).choose)
    (hI : ∀ d ∈ bondsIn 𝔖.Y, I d.1 d.2 ∈ G.lieC)
    (hi' : ∀ x ∈ 𝔖.Y, unitNorm U.toConfig I (𝔖.D.spacingAt x) x ≤ t)
    {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
    (hd : b ∈ 𝔖.D.layerBonds i hi) (hc : S.bondCells hi b ⊆ 𝔖.Y) :
    S.IsAverageDefined i hi W b ∧
      S.IsAverageDefined i hi (expMul (S.spacing 0 : ℂ) I W) b := by
  have h (J : Form1 N S.size) (hj : ∀ d ∈ bondsIn 𝔖.Y, J d.1 d.2 ∈ G.lieC ∧
      𝔖.D.spacingAt d.2 * ‖J d.1 d.2‖ ≤ t) :
      S.IsAverageDefined i hi (expMul (S.spacing 0 : ℂ) J W) b := by
    refine ((disc).choose_spec.2.choose_spec.2 rfl hm 𝔖.D hR ha ha' hU hτ ht hs
      (A := A) ?_ hj ((hB.eq.mono 𝔖.Y_subset_X).expMul _ _) hi
      (Scales.mem_bondsMeeting.2 (𝔖.D.mem_layerBonds.1 hd).1)
      (hc.trans 𝔖.Y_subset_X) hc).1
    exact fun d hd ↦ ⟨hB.form_mem _ (bondsIn_mono 𝔖.Y_subset_X hd),
      (mul_norm_le_unitNorm (𝔖.D.spacingAt_pos _).le d.1).trans
        (hB.unitNorm_le _ (mem_bondsIn.1 hd).1)⟩
  constructor
  · simpa only [expMul_zero_left] using h 0 (fun _ _ ↦
      ⟨G.lie_subset_lieC G.zero_mem_lie, by simpa using ht⟩)
  exact h I fun d hd ↦ ⟨hI d hd, (mul_norm_le_unitNorm (𝔖.D.spacingAt_pos _).le d.1).trans
    (hi' _ (mem_bondsIn.1 hd).1)⟩

end Cells

namespace Label.AreSmallOld

open Blocks IsSmallOld StageFrameData RetainedGauge RetainedVariational SequenceIndex

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
  {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {m : ℕ}
  {U : GField G C.size}

local notation "Rₘ" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX
local notation "Yₘ" => Label.stageFrameDomain ℓ (ROperationParams.toOperationParams P) X
local notation "ord" => OperationParams.oldOrder (ROperationParams.toOperationParams P) n
local notation "seq" => IsSmallOld.stageLocalSeq (h𝒳 X hX) hL 𝔫

section Common

variable {B : E → FlowBase N C.toScales}
  {k g : E → Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {F : E → Form1 N C.size} {θ : Site C.size → ℝ}
  {D : E → LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales}
  {i : ℕ} {hi : i ≤ C.k} {d : Fin 4 × Site (C.cellNum i)} {η : ℝ}

local notation "R" => Rₘ m
local notation "inner" => fun p ↦ stageInnerForm θ (k p) (F p)
local notation "M" => fun p ↦ Scales.complexAverage C.toScales i hi (FlowBase.config (B p))
local notation "P₀" => fun p (y : Site (C.cellNum i)) ↦ (g p (CubeGrid.centre (C.cells i hi) y))⁻¹ *
  k p (CubeGrid.centre (C.cells i hi) y)
local notation "V" => fun p ↦ Config.gauge (M p) (P₀ p)
local notation "W" => fun p ↦ Scales.complexAverage C.toScales i hi
  (expMul (C.spacing 0 : ℂ) (inner p) (FlowBase.config (B p)))
local notation "corr" => fun p ↦ stageSharedExponent h𝒳 hX hL 𝔫 m (B p) θ (F p)
  (k p) (g p) (D p)

omit [NeZero N] [NormedAddCommGroup E] [NormedSpace ℂ E] in
private theorem correction_chart {p : E}
    (h : h𝒳.StageSharedCells hX hL 𝔫 m (B p) θ (F p) (k p) (g p) (D p) (corr p) η)
    (hs : η < Real.log 2) (hb : d ∈ (R).D'.layerBonds i hi)
    (hy : d ∈ C.bondsWithin i hi (R).Y) (hd : d ∈ (R).D.layerBonds i hi) :
    bondRows (V p) (W p) d ∈ G.lieC ∧
      ‖(((V p d.1 d.2 * (W p d.1 d.2)⁻¹ : GLN) : Mat)) - 1‖ < 1 := by
  have hx := h i hi d hb hy
  rw [ite_eq_left hd] at hx
  rcases hx with ⟨he, hg, hz⟩ | ⟨_, ht⟩
  · have heq : V p d.1 d.2 = W p d.1 d.2 := by
      dsimp only [Config.gauge]
      erw [hg _ (mem_insert_self ..), hg _ (mem_insert_of_mem (mem_singleton_self _)),
        inv_mul_cancel, inv_mul_cancel, inv_one, one_mul, mul_one]
      exact Scales.complexAverage_congr fun b h ↦ by
        rw [expMul, hz b h, smul_zero, expU_zero, one_mul]
    simp only [stageSharedExponent, dite_eq_left hi, ite_eq_left hd, add_eq_left] at he
    erw [he, heq, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
    exact ⟨G.lie_subset_lieC G.zero_mem_lie, one_pos⟩
  refine ⟨ht.log_eq ▸ ht.mem, ?_⟩
  have heq : V p d.1 d.2 = expU (Complex.I • corr p i d.1 d.2) * W p d.1 d.2 :=
    ht.recover.symm
  rw [heq, mul_inv_cancel_right]
  refine (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ _).trans_lt ?_
  rw [norm_I_smul']
  linarith only [(Real.lt_log_iff_exp_lt two_pos).1 (ht.norm_le.trans_lt hs)]

omit [NeZero N] in
/-- The corrected exponent of `eq:link-data` on an internal refinement row.
An added row has zero exponent. On a common row the logarithm is analytic
in the base, the cutoff move and both endpoint changes of gauge. -/
theorem stageSharedExponent_analytic_real
    (hQ : Qℝ ⊆ Q) (hb : d ∈ (R).D'.layerBonds i hi) (hy : d ∈ C.bondsWithin i hi (R).Y)
    (hh : ∀ p ∈ Q, h𝒳.StageSharedCells hX hL 𝔫 m (B p) θ (F p) (k p) (g p) (D p) (corr p) η)
    (hs : η < Real.log 2)
    (hD : AnalyticOnNhd ℂ (fun p ↦ D p i d.1 d.2) Q ∧ ∀ p ∈ Qℝ, D p i d.1 d.2 ∈ G.lie)
    (hbase : ∀ b ∈ bondsIn (R).Y, AnalyticOnNhd ℂ (fun p ↦ ((B p).config b.1 b.2 : Mat)) Q ∧
      ∀ p ∈ Qℝ, (B p).config b.1 b.2 ∈ G.carrier)
    (hinner : ∀ b ∈ bondsIn (R).Y, AnalyticOnNhd ℂ (fun p ↦ inner p b.1 b.2) Q ∧
      ∀ p ∈ Qℝ, inner p b.1 b.2 ∈ G.lie)
    (hk : ∀ x ∈ (R).Y, AnalyticOnNhd ℂ (fun p ↦ (k p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, k p x ∈ G.carrier)
    (hg : ∀ x ∈ (R).Y, AnalyticOnNhd ℂ (fun p ↦ (g p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, g p x ∈ G.carrier)
    (hcell : C.bondCells hi d ⊆ (R).Y)
    (hdef : d ∈ (R).D.layerBonds i hi → ∀ p ∈ Q,
      C.IsAverageDefined i hi (B p).config d ∧
      C.IsAverageDefined i hi (expMul (C.spacing 0 : ℂ) (inner p) (B p).config) d) :
    AnalyticOnNhd ℂ (fun p ↦ corr p i d.1 d.2) Q ∧ ∀ p ∈ Qℝ, corr p i d.1 d.2 ∈ G.lie := by
  by_cases hd : d ∈ (R).D.layerBonds i hi
  swap
  · simp only [stageSharedExponent, dite_eq_left hi, ite_eq_right hd]
    exact ⟨analyticOnNhd_const, fun _ _ ↦ G.zero_mem_lie⟩
  have hc (p) (hp : p ∈ Q) := correction_chart (B := B) (F := F) (k := k) (g := g)
    (D := D) (hh p hp) hs hb hy hd
  obtain ⟨hx, hy'⟩ := Scales.mem_bondsWithin.1 hy
  have he (p) : corr p i d.1 d.2 = D p i d.1 d.2 + bondRows (V p) (W p) d := by
    simp only [stageSharedExponent, dite_eq_left hi, ite_eq_left hd]
  simp_rw [he]
  constructor
  · intro p hp
    obtain ⟨hM, hW⟩ := hdef hd p hp
    have ha (y) (hy : (C.cells i hi).centre y ∈ (R).Y) :
        AnalyticAt ℂ (fun q ↦ (P₀ q y : Mat)) p :=
      ((hg _ hy).1 p hp).val_units_inv.fun_mul ((hk _ hy).1 p hp)
    have hV := hM.analyticAt (U := fun q ↦ (B q).config)
      fun b h ↦ (hbase _ (bondsIn_mono hcell h)).1 p hp
    refine (hD.1 p hp).add (analyticAt_bondRows («V» := V) (V₀ := W) (b := d)
      (((ha _ hx).fun_mul hV).fun_mul (ha _ hy').val_units_inv) ?_ (hc p hp).2)
    exact hW.analyticAt (U := fun q ↦ expMul (C.spacing 0 : ℂ) (inner q) (B q).config)
      fun b h ↦ analyticAt_expMul (A := inner) (U := fun q ↦ (B q).config)
      ((hinner _ (bondsIn_mono hcell h)).1 p hp) ((hbase _ (bondsIn_mono hcell h)).1 p hp)
  intro p hp
  obtain ⟨hm, hw⟩ := hdef hd p (hQ hp)
  obtain ⟨hmem, hnorm⟩ := hc p (hQ hp)
  have hu (y) (hy : (C.cells i hi).centre y ∈ (R).Y) : P₀ p y ∈ G.carrier :=
    mul_mem (inv_mem ((hg _ hy).2 p hp)) ((hk _ hy).2 p hp)
  have hreal (b) (h : b ∈ bondsIn (C.bondCells hi d)) :=
    (hbase _ (bondsIn_mono hcell h)).2 p hp
  refine (G.lieSubmodule 𝔫.cubeTest.hG).add_mem (hD.2 p hp) (bondRows_mem_lie hmem hnorm ?_ ?_)
  · refine Unitary.mem_range_toUnits_iff.1 (mul_mem (mul_mem
      (Unitary.mem_range_toUnits_iff.2 (G.unitary _ (hu _ hx))) ?_)
      (inv_mem (Unitary.mem_range_toUnits_iff.2 (G.unitary _ (hu _ hy')))))
    exact Unitary.mem_range_toUnits_iff.2 (hm.mem_unitaryGroup fun b h ↦ G.unitary _ (hreal b h))
  exact hw.mem_unitaryGroup fun b h ↦ G.unitary _ (expMul_apply_mem_carrier _
    ((hinner _ (bondsIn_mono hcell h)).2 p hp) (hreal b h))

end Common

variable [CompactSpace G.carrier] {ν : FlowNumbers} {Cl Cfl cg : ℝ} {Cβ : ℝ → ℝ}
variable {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}
  {W : E → ComplexData N C.toScales} {A : E → StageForms N C n P.toOperationParams}
  {θ : Site C.size → ℝ} {M : ℕ → StageLinkPlan G C.toScales}
  {s : ℕ → ℝ} {τ : ℝ} {L : StageFrameData G C.toScales E}

local notation "full" => stagePairForm h𝒳 hX hL 𝔫 Z W A
local notation "omitAt" => fun i ↦ stagePairForm h𝒳 hX hL 𝔫 Z W (fun p ↦ omitStage (A p) i) i
local notation "f" => fun i p ↦ DomainSeq.linkDifferenceForm (seq i)
  (GField.toConfig (RealCentre.field Z i)) (full i p) (omitAt i p)
local notation "z" => fun i p ↦ DomainSeq.linkGauge (seq i)
  (GField.toConfig (RealCentre.field Z i)) (full i p) (omitAt i p)
local notation "T" => stageFrameFamily h𝒳 hX hL 𝔫 Z W A θ M s τ L
local notation "κ" => fun i p ↦ StageFrameData.gauge (T i) (Rₘ i) p
local notation "paste" => fun i p ↦ stageCutoffGauge h𝒳 hX hL 𝔫 i
  (StageFrameData.base (T i) p) (f i p) (z i p) (κ (i + 1) p)

local notation "cfg" => fun i p ↦ pairLabelConfig (h𝒳 X hX) hL 𝔫 Z (W p) (A p) i
local notation "ready" => fun i (D : StageFrameData G C.toScales E) ↦
  D.Ready (Rₘ i) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν U n (Yₘ i) Q Qℝ Cl Cfl cg Cβ (cfg i)
local notation "src" => fun p h k ↦ Label.stageFrameExponent ℓ P.toOperationParams X
  𝔫.cubeTest.r (ord + m) h (cfg (m + 1) p) (A p m h) k
local notation "j" => ord + m
local notation "rows" => fun p F ↦ pairLabelData (h𝒳 X hX) hL 𝔫 Z (W p) F m
local notation "k" => κ (m + 1)

/-- The source of `lem:stage-frame` (b) in the parent frame. Test the
parent only on the surviving support. A temporary identity extension lets
us use the all-bond source estimate even at fine bonds outside the support.
The output concerns the original gauge on every internal refinement row. -/
theorem stageFrameFamily_source {σ δ ρ : ℝ} (hm : j < n) (h : ready (m + 1) (T (m + 1)))
    (hpair : ∀ p ∈ Q, (h𝒳 X hX).IsStageFramePair hL 𝔫 Z (W p) (A p) m σ)
    (hrows : ∀ p ∈ Qℝ,
      ∀ F ∈ ({A p, omitStage (A p) m} : Set (StageForms N C n P.toOperationParams)),
        (h𝒳 X hX).stageRows hL 𝔫 Z m (rows p F) ∈ rowPolydisc G _ Z.radius)
    (hW : ∀ i hi, ∀ d ∈ (seq P.depth).layerBonds i hi,
      AnalyticOnNhd ℂ (fun p ↦ (W p i d.1 d.2 : Mat)) Q)
    (hA : ∀ l hl, AnalyticOnNhd ℂ (fun p ↦ A p l hl) Q)
    (hδ : ‖Z.coord.toForms m hm‖ ≤ δ)
    (hρ : ∀ p ∈ Q, ‖A p m hm - Z.coord.toForms m hm‖ ≤ ρ)
    (hsmall : Real.exp (2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) *
      (δ + ρ)) - 1 ≤ 𝔫.cubeTest.r)
    (hcost : 4 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * (δ + ρ) ≤ (M m).source)
    (hres : ∀ p ∈ Q, ∃ u v : ℝ, v ≤ 1 / 16 ∧
      (Rₘ (m + 1)).HasStageRestriction n (Yₘ (m + 1)) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν u v
        ((T (m + 1)).a + (T (m + 1)).b) U ((T (m + 1)).argument p) (cfg (m + 1) p)
          ((T (m + 1)).transform p))
    (hflow : 2 * (|cg| * stageFlowSize Cl ((T (m + 1)).a + (T (m + 1)).b)) +
      (T (m + 1)).γ ≤ 1 / 16)
    (hk : ∀ x ∈ (Rₘ m).Y, AnalyticOnNhd ℂ (fun p ↦ (k p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, k p x ∈ G.carrier) :
    (∀ p ∈ Q, (Rₘ m).IsLinkExponent G (src p hm (k p)) (M m).source) ∧
    ∀ i hi, ∀ d ∈ (Rₘ m).D'.layerBonds i hi, d ∈ C.bondsWithin i hi (Rₘ m).Y →
      AnalyticOnNhd ℂ (fun p ↦ src p hm (k p) i d.1 d.2) Q ∧
      ∀ p ∈ Qℝ, src p hm (k p) i d.1 d.2 ∈ G.lie := by
  let u := fun (p : E) x ↦ if x ∈ (Rₘ m).Y then k p x else 1
  have hQ := h.inputs.toHasRealPoints
  have hr (b) (hb : b ∈ ℓ.stageFineBonds P.toOperationParams X j hm) (p) (hp : p ∈ Qℝ) :
      rows p (A p) j b.1 b.2 ∈ G.carrier ∧
      rows p (omitStage (A p) m) j b.1 b.2 ∈ G.carrier := by
    have hl := (h𝒳 X hX).mem_stageLocalSeq_layerBonds_of_fine hL 𝔫 hm hb
    have hf (F) (hd : (h𝒳 X hX).IsLabelDataDefined hL 𝔫 Z (W p) F)
        (hF : F ∈ ({A p, omitStage (A p) m} : Set (StageForms N C n P.toOperationParams))) :
        rows p F j b.1 b.2 ∈ G.carrier := by
      let c := (seq m).toLBond _ b hl
      rw [← ComplexData.toLayer_toLBond (rows p F) _ b hl,
        ← expU_I_smul_layerRows_mul ((hd.config m hm.le).norm_mul_inv_sub_one_lt c)]
      exact mul_mem (G.expU_I_smul_mem ((hrows p hp F hF).1 c)) (Data.toLayer_mem _ _ c)
    have H := hpair p (hQ.real_subset hp)
    exact ⟨hf _ H.current (by simp), hf _ H.omitted (by simp)⟩
  obtain ⟨he, ha⟩ := stageFrameExponent_inputs h𝒳 hX hm hQ hpair hW hA hr hδ hρ hsmall
    («k» := u) (F := fun p ↦ src p hm (u p)) (by
      intro b _
      let x := (C.cells j (hm.trans_le ℓ.ord_le).le).centre b.2
      by_cases hx : x ∈ (Rₘ m).Y
      · have hu (p) : u p x = k p x := ite_eq_left hx
        simp_rw [show ∀ p, u p ((C.cells j (hm.trans_le ℓ.ord_le).le).centre b.2) = k p x from hu]
        refine ⟨(hk x hx).1, (hk x hx).2, fun p hp ↦ ?_⟩
        obtain ⟨_, _, ht, hres⟩ := hres p hp
        exact stageStar_gauge hm h hp hres ht hflow (subset_siteNbhd _ _ (mem_sdiff.1 hx).1)
          (stageFrameSupport_mono (Nat.le_succ m) hx)
      have hu (p) : u p ((C.cells j (hm.trans_le ℓ.ord_le).le).centre b.2) = 1 := ite_eq_right hx
      simp_rw [hu]
      exact ⟨analyticOnNhd_const, fun _ _ ↦ one_mem _, fun _ _ ↦
        ⟨1, 1, by simp, by simp, one_mem _⟩⟩) (fun _ ↦ rfl)
  have heq (i) (hi : i ≤ C.k) (d) (hy : d ∈ C.bondsWithin i hi (Rₘ m).Y) (p) :
      src p hm (k p) i d.1 d.2 = src p hm (u p) i d.1 d.2 := by
    by_cases h : i = j
    · subst i
      simp [stageFrameExponent, u, -stageFrameSetting_Y, (Scales.mem_bondsWithin.1 hy).1]
    simp [stageFrameExponent, h]
  constructor
  · intro p hp
    refine ⟨fun i hi d hd hy ↦ ?_, fun i hi d hd hy h ↦ ?_, fun i hi d hd hy ↦ ?_⟩
    all_goals rw [heq i hi d hy p]
    · exact (he p hp).mem i hi d hd hy
    · exact (he p hp).eq_zero i hi d hd hy h
    exact ((he p hp).norm_le i hi d hd hy).trans hcost
  intro i hi d _ hy
  simp_rw [heq i hi d hy]
  exact ha i d.1 d.2

local notation "hole" => Label.chainNbhd ℓ (ROperationParams.toOperationParams P) 𝒳 2
local notation "chart" => IsThirdRowComparison.exists_stage_average 𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L
local notation "cut" => Exists.choose chart
local notation "rowConst" => Exists.choose (And.right (Exists.choose_spec chart))
local notation "rad" => Exists.choose (exists_complexAverage_eq_of_two_moves
  𝔫.cubeTest.hr 𝔫.cubeTest.hG C.L)
local notation "anchor" => exists_anchorBound_relativeGauge G C.L
local notation "K₁" => Exists.choose (Exists.choose_spec anchor)

/-- The endpoint and row tests of `lem:stage-frame` (b)–(d) for an ordinary
step of the recursion. For the logarithm use the strip bounds at the two
surfaces. Only the parent needs to be ready at this point. -/
theorem stageFrameFamily_rows {a δ d : ℝ}
    (hm : m < P.depth) (h : ready (m + 1) (T (m + 1)))
    (hR : P.depth + 2 ≤ C.R n)
    (hθ : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord hole θ)
    (hcol : (Rₘ m).D'.HasCollar (Rₘ m).Y)
    (href : IsReferenceField (Rₘ m) 𝔫.cubeTest.hG (T m).maps.refConst (restrict (Rₘ m).X U))
    (hbase : ∀ p ∈ Q, (Rₘ m).IsFlowBase 𝔫.cubeTest.hG ν
      (restrict (Rₘ m).X U) (T m).maps.centre (T m).τ ((T m).base p))
    (hcost : 0 ≤ (T m).maps.refConst ∧ (T m).maps.refConst ≤ cut ∧
      (T m).maps.refConst ≤ rad ∧ (T m).τ ≤ cut ∧ (M m).correction ≤ 1 / 32 ∧
      34 * (M m).correction ≤ (exists_bondRows_mem_lieC G).choose ∧
      68 * (M m).correction < Real.log 2)
    (hinner : ∀ p ∈ Q, ∃ t, 0 ≤ t ∧ t ≤ cut ∧ (T m).τ + t ≤ rad ∧
      rowConst * t ≤ (M m).correction ∧ ∀ x ∈ (Rₘ m).Y,
        unitNorm U.toConfig (stageInnerForm θ (k p) (f m p)) ((Rₘ m).D.spacingAt x) x ≤ t)
    (hres : ∀ p ∈ Q, ∃ u v : ℝ, v ≤ 1 / 16 ∧
      (Rₘ (m + 1)).HasStageRestriction n (Yₘ (m + 1)) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν u v
        ((T (m + 1)).a + (T (m + 1)).b) U ((T (m + 1)).argument p) (cfg (m + 1) p)
          ((T (m + 1)).transform p))
    (hflow : 2 * (|cg| * stageFlowSize Cl ((T (m + 1)).a + (T (m + 1)).b)) +
      (T (m + 1)).γ ≤ 1 / 16)
    (hlink : ∀ p ∈ Q, ∃ g F ϑ, (Rₘ m).IsLinkCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑ
      (restrict (Rₘ m).X U) g F ∧
        ∀ x ∈ (Rₘ m).Y, (paste m p * g⁻¹) (bc (Rₘ m).D'.toDomSeq x) ∈ G.complexified)
    (hstrip : ∀ p ∈ Q, ∀ y ∈ siteNbhd (Yₘ m) 1, ∀ l, StageStrip ℓ P.toOperationParams X m y l →
      unitNorm (cfg (m + 1) p) (f m p) ((seq m).spacingAt y) y +
        ChainFar.gaugeError (z m p y) ≤ a * Real.exp (-(δ / 4) * l))
    (ho : a * Real.exp (-(δ / 4) * (C.M * C.R n : ℝ)) ≤ d)
    (hi : a * Real.exp (-(δ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ)) ≤ d)
    (hα : (T m).maps.refConst ≤ (anchor).choose) (hτ : (T m).τ ≤ (anchor).choose)
    (hd : 2 * d ≤ (anchor).choose) (hη : 2 * (K₁ * (2 * d) + 2 * d) ≤ (M m).correction)
    (hk : ∀ x ∈ (Rₘ m).Y, AnalyticOnNhd ℂ (fun p ↦ (k p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, k p x ∈ G.carrier)
    (hana : ∀ b ∈ bondsIn (Rₘ m).X, AnalyticOnNhd ℂ (fun p ↦ (k p b.2 : Mat)) Q ∧
      AnalyticOnNhd ℂ (fun p ↦ f m p b.1 b.2) Q ∧
      ∀ p ∈ Qℝ, k p b.2 ∈ G.carrier ∧ f m p b.1 b.2 ∈ G.lie)
    (hpaste : ∀ x ∈ (Rₘ m).Y, AnalyticOnNhd ℂ (fun p ↦ (paste m p x : Mat)) Q ∧
      ∀ p ∈ Qℝ, paste m p x ∈ G.carrier)
    (hsrc : ∀ i hi, ∀ b ∈ (Rₘ m).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (Rₘ m).Y →
      AnalyticOnNhd ℂ (fun p ↦ src p (stage_order_lt hm (h𝒳 X hX)) (k p) i b.1 b.2) Q ∧
      ∀ p ∈ Qℝ, src p (stage_order_lt hm (h𝒳 X hX)) (k p) i b.1 b.2 ∈ G.lie) :
    (∀ p ∈ Q, ∀ x, h𝒳.IsAddedStageEnd hX hL 𝔫 m x →
      IsThirdRowFactor G (M m).correction ((paste m p x)⁻¹ * k p x)) ∧
    ∀ i hi, ∀ b ∈ (Rₘ m).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (Rₘ m).Y →
      AnalyticOnNhd ℂ (fun p ↦ (T m).exponent p i b.1 b.2) Q ∧
      ∀ p ∈ Qℝ, (T m).exponent p i b.1 b.2 ∈ G.lie := by
  have hj := stage_order_lt hm (h𝒳 X hX)
  obtain ⟨ha, ha', har, ht', hs, hl, hlog⟩ := hcost
  have hadded (p) (hp : p ∈ Q) (x) (hx : h𝒳.IsAddedStageEnd hX hL 𝔫 m x) :
      IsThirdRowFactor G (M m).correction ((paste m p x)⁻¹ * k p x) := by
    obtain ⟨_, _, hv, hrp⟩ := hres p hp
    obtain ⟨_, _, _, hc, hw⟩ := hlink p hp
    exact hx.isThirdRowFactor («T» := T) (c := cfg) hj hR hp h hrp hv hflow hc hw href
      (hbase p hp) hα hτ (hstrip p hp) ho hi hd hη hs
  refine ⟨hadded, ?_⟩
  intro i hi b hb hy
  have hQ := h.inputs.toHasRealPoints
  have hreg (d) (hd : d ∈ bondsIn (Rₘ m).Y) := hana d (bondsIn_mono (Rₘ m).Y_subset_X hd)
  have hforms (d) (hd : d ∈ bondsIn (Rₘ m).Y) := stageForms_analytic_real hQ 𝔫.cubeTest.hG
    θ (hreg d hd).1 (hreg d hd).2.1 (hreg d hd).2.2
  have hsub := hcol.containsLayerBlocks 𝔫.two_mul_L_le_mul_pow_eMc i hi b hb
    (Scales.mem_bondsWithin.1 hy).1 (Scales.mem_bondsWithin.1 hy).2
  have hrep (p) (hp : p ∈ Q) := (hbase p hp).isBaseRep.congr
    (eqOnBondsIn_toConfig_extend_restrict (Rₘ m).X U 1) (.refl _ _)
  have hEq (p : E) : (T m).exponent p = h𝒳.stageSharedExponent hX hL 𝔫 m ((T m).base p)
      θ (f m p) (k p) (paste m p) (src p hj (k p)) := by
    dsimp only
    rw [stageFrameFamily_step hm]
    rfl
  simp_rw [hEq]
  refine stageSharedExponent_analytic_real (B := (T m).base) (F := f m) («k» := k)
    (g := paste m) (D := fun p ↦ src p hj (k p)) hQ.real_subset hb hy ?_ hlog
    (hsrc i hi b hb hy) ?_ ?_ hk hpaste hsub ?_
  · intro p hp
    obtain ⟨t, ht, htc, -, hKt, hunit⟩ := hinner p hp
    exact stageSharedCells (Z := Z) («W» := W p) (A := A p) («f» := f m p)
      («z» := z m p) («k» := k p) hj hR hθ hcol href.mem_regularFields ha ha' (hrep p hp)
      ht' ht htc hKt hs hl (fun d hd ↦ ((hforms d hd).2.2 p hp).1) hunit
      (fun _ _ _ _ _ _ x _ hx ↦ hadded p hp x hx)
  · intro d hd
    have he (p : E) : ((T m).base p).config = (T (m + 1)).config p := by
      rw [stageFrameFamily_step hm]
      rfl
    simp_rw [he]
    have hY : (Rₘ m).Y ⊆ (Rₘ (m + 1)).Y := stageFrameSupport_mono (Nat.le_succ m)
    have hh := bondsIn_mono (hY.trans (Rₘ (m + 1)).Y_subset_X) hd
    exact ⟨h.config_on_X.1 d hh, fun p hp ↦ h.config_on_X.2 p hp d hh⟩
  · exact fun d hd ↦ ⟨(hforms d hd).1.1, fun p hp ↦ ((hforms d hd).2.1 p hp).1⟩
  intro hD p hp
  obtain ⟨t, ht, -, hr, -, hunit⟩ := hinner p hp
  have hτ₀ := (unitNorm_nonneg ((Rₘ m).D.spacingAt_pos _).le).trans
    ((hrep p hp).unitNorm_le _ (Scales.mem_bondsWithin.1 hy).1)
  exact (hrep p hp).stage_averages_defined (hr := 𝔫.cubeTest.hr) C.two_le_mT
    C.two_mul_L_le_mul_pow_eM href.mem_regularFields ha har hτ₀ ht hr
    (fun d hd ↦ ((hforms d hd).2.2 p hp).1) hunit hD hsub

end Label.AreSmallOld

end CoreLean.WilsonLoop
