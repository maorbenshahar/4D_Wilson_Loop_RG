module

public import CoreLean.WilsonLoop.Core.StageFrameLinksCoordinates
public import CoreLean.WilsonLoop.Core.StageFrameReadyStrips
public import CoreLean.WilsonLoop.Core.StageFrameInductionLast
public import CoreLean.WilsonLoop.Core.LayerRowsFamily
public import CoreLean.WilsonLoop.Core.PairSpaceUpstreamBridge
public import CoreLean.WilsonLoop.Core.BoundaryTransport
public import CoreLean.WilsonLoop.Core.BoxFrameField

/-!
# The ordinary rows in the frame of the successor

## Main statements

`stageFrameExponent` is the inverse adjoint of the linearising exponent on
the changed bonds, extended by zero. Its analyticity uses the two data of the
common chart. `stageOuterForm` and `stageInnerForm` transport the comparison
field and cut it off near the hole.

## Implementation notes

The real points determine membership in the complex Lie algebra by projection.
This also works for a disconnected real gauge group.

## References

Core `lem:stage-frame` (b),(c), `eq:label-data`, `eq:link-data`, `lem:real-points`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo LatticeKappa RelativeAverage

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {Q Qℝ : Set E}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- `lem:real-points` (ii) for the parameter sets of `lem:chain-link`. -/
theorem HasRealPoints.mem_lieC (h : HasRealPoints N Q Qℝ) (hG : G.LieInput)
    {f : E → Mat} (ha : AnalyticOnNhd ℂ f Q) (hr : ∀ p ∈ Qℝ, f p ∈ G.lie)
    {p : E} (hp : p ∈ Q) : f p ∈ G.lieC := by
  have hzero := h.eq_zero (fun z ↦ f z - piL hG (f z))
    (fun z hz ↦ (ha z hz).sub (((piL hG).analyticAt _).comp_of_eq (ha z hz) rfl))
    (fun z hz ↦ sub_eq_zero.mpr (piProj_self hG (G.lie_subset_lieC (hr z hz))).symm) p hp
  rw [sub_eq_zero.mp hzero]
  exact proj_mem hG _

omit [NeZero N] in
private theorem analyticAt_inverseAd {k : E → GLN} {f : E → Mat} {p : E}
    (hk : AnalyticAt ℂ (fun q ↦ (k q : Mat)) p) (hf : AnalyticAt ℂ f p) :
    AnalyticAt ℂ (fun q ↦ Ad (k q)⁻¹ (f q)) p := by
  simp only [Ad, inv_inv]
  exact (hk.val_units_inv.fun_mul hf).fun_mul hk

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {j : ℕ} {hj : j < n} {r : ℝ}
  {V : Config N C.size} {B : Form1 N (C.L * C.cellNum (j + 1))}
  {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- The ordinary exponent `E°` of `lem:stage-frame` (b). -/
def stageFrameExponent (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    (r : ℝ) (j : ℕ) (hj : j < n) (V : Config N C.size)
    (B : Form1 N (C.L * C.cellNum (j + 1))) (k : Site C.size → GLN) :
    LayerValues Mat C.toScales :=
  fun i μ y ↦ if e : i = j then
    if (μ, y.cast (congrArg C.cellNum e)) ∈ ℓ.stageFineBonds P X j hj then
      Ad (k ((C.cells j (hj.trans_le ℓ.ord_le).le).centre
        (y.cast (congrArg C.cellNum e))))⁻¹
        (ℓ.stageFineExponent P X r j hj V B μ (y.cast (congrArg C.cellNum e)))
    else 0
  else 0

omit [NeZero N] in
theorem stageFrameExponent_of_mem {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ ℓ.stageFineBonds P X j hj) :
    ℓ.stageFrameExponent P X r j hj V B k j b.1 b.2 =
      Ad (k ((C.cells j (hj.trans_le ℓ.ord_le).le).centre b.2))⁻¹
        (ℓ.stageFineExponent P X r j hj V B b.1 b.2) := by
  simp [stageFrameExponent, hb]

omit [NeZero N] in
/-- A nonzero ordinary source must come from a changed row of its own layer. -/
theorem stageFrameExponent_support {i : ℕ} {b : Fin 4 × Site (C.cellNum i)}
    (h : ℓ.stageFrameExponent P X r j hj V B k i b.1 b.2 ≠ 0) :
    ∃ hi : i < n, i = j ∧ b ∈ ℓ.stageFineBonds P X i hi := by
  unfold stageFrameExponent at h
  split_ifs at h with e hb
  · subst i
    exact ⟨hj, rfl, hb⟩
  all_goals exact (h rfl).elim

/-- Core `lem:stage-frame` (b). The near-real test is needed only at the initial
centre. This gives `2 K_sc (δ + ρ)`, hence `4 K_sc δ` when `ρ ≤ δ`. -/
theorem IsStageStepDefined.norm_stageFrameExponent_le
    (h : ℓ.IsStageStepDefined P X G r j hj V B) (hr : G.IsLogRadius r)
    {B₀ : Form1 N (C.L * C.cellNum (j + 1))} {δ ρ : ℝ}
    (h₀ : ‖B₀‖ ≤ δ) (hB : ‖B - B₀‖ ≤ ρ)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hk : i = j → ∃ w g : GLN, k ((C.cells i hi).centre b.2) = w * g ∧
      ‖(w : Mat) - 1‖ ≤ 1 / 4 ∧ g ∈ G.carrier) :
    ‖ℓ.stageFrameExponent P X r j hj V B k i b.1 b.2‖ ≤
      4 * (1 + 2 * C.L ^ 3 * unitConst r C.L) * (δ + ρ) := by
  by_cases hz : ℓ.stageFrameExponent P X r j hj V B k i b.1 b.2 = 0
  · have := (norm_nonneg _).trans h₀
    have := (norm_nonneg _).trans hB
    have := unitConst_pos hr.pos C.L_pos
    rw [hz, norm_zero]
    positivity
  obtain ⟨_, rfl, hb⟩ := stageFrameExponent_support hz
  obtain ⟨w, g, he, hw, hg⟩ := hk rfl
  rw [stageFrameExponent_of_mem hb, he]
  exact (norm_Ad_mul_le_two hw hg _).2.trans
    ((mul_le_mul_of_nonneg_left (h.norm_stageFineExponent_le hr h₀ hB _ _)
      zero_le_two).trans_eq (by ring))

namespace IsSmallOld

variable [CompactSpace G.carrier] {𝔫 : StageNumbers C G} {hX : ℓ.IsSmallOld P X}
  {hL : 28 ≤ C.L} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}
  {W : E → ComplexData N C.toScales} {A : E → StageForms N C n P} {m : ℕ}

local notation "rows" => fun p a ↦ hX.pairLabelData hL 𝔫 Z (W p) a m
local notation "ord" => P.oldOrder n + m
local notation "nextConfig" => fun p ↦ hX.pairLabelConfig hL 𝔫 Z (W p) (A p) (m + 1)

omit [NormedAddCommGroup E] [NormedSpace ℂ E] in
/-- The logarithm on the changed rows compares the actual and omitted data
even when all higher coordinates are complex (`lem:stage-frame` (b),(c)). -/
theorem stageFineExponent_quotient (hm : ord < n)
    {b : Fin 4 × Site (C.cellNum ord)} (hb : b ∈ ℓ.stageFineBonds P X ord hm) (p : E) :
    expU (Complex.I • ℓ.stageFineExponent P X 𝔫.cubeTest.r ord hm
      (nextConfig p) (A p m hm) b.1 b.2) =
      rows p (A p) ord b.1 b.2 * (rows p (omitStage (A p) m) ord b.1 b.2)⁻¹ := by
  dsimp only
  rw [pairLabelData_eq_stageFineExponent hm hb, hX.pairLabelData_apply_of_mem hL 𝔫 Z hm hb,
    show omitStage (A p) m m hm = 0 from ite_eq_left rfl, linearisedMove_zero,
    Config.cast_apply_cast, pairLabelConfig, pairLabelConfig,
    hX.pairLabelData_congr_forms hL Z (W p) (A := omitStage (A p) m) (A' := A p)
      (m := m + 1) (fun _ _ h ↦ ite_eq_right (by omega)), mul_inv_cancel_right]

omit [NeZero N] [CompactSpace G.carrier] in
/-- The changed bonds remain layer bonds after localisation (Core `def:label-data`). -/
theorem mem_stageLocalSeq_layerBonds_of_fine (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L)
    (𝔫 : StageNumbers C G) (hm : ord < n) {b : Fin 4 × Site (C.cellNum ord)}
    (hb : b ∈ ℓ.stageFineBonds P X ord hm) :
    b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds ord (hm.trans_le ℓ.ord_le).le := by
  have hd := hX.bondsMeeting_stageDomain_subset_minimalDomain hL 𝔫.M₁_le 𝔫.eMc_add_two_le
    (hm.trans_le ℓ.ord_le).le (Nat.le_add_right _ _) hm le_rfl (mem_stageFineBonds.1 hb).1
  obtain ⟨hs, ht⟩ := Scales.mem_bondsWithin.1 hd
  rw [hX.stageFineBonds_eq hL hm] at hb
  obtain ⟨h, h₁, h₂⟩ := (hX.stageSeq hL m).mem_layerBonds.1 (mem_sdiff.1 hb).1
  rw [DomainSeq.mem_layerBonds, stageLocalSeq, DomainSeq.localisedSeq_Ω_of_le hm.le,
    DomainSeq.localisedSeq_Ω_of_le hm]
  exact ⟨h.imp (fun hx ↦ mem_inter.2 ⟨hx, minimalDomain_anti (Nat.le_succ _) hs⟩)
    (fun hx ↦ mem_inter.2 ⟨hx, minimalDomain_anti (Nat.le_succ _) ht⟩),
    fun hx ↦ h₁ (mem_inter.1 hx).1, fun hx ↦ h₂ (mem_inter.1 hx).1⟩

/-- Holomorphy and reality at a changed bond of `lem:stage-frame` (b). The real
test uses just the two group values in the common chart. -/
theorem stageFineExponent_analytic_real (hm : ord < n)
    {b : Fin 4 × Site (C.cellNum ord)} (hb : b ∈ ℓ.stageFineBonds P X ord hm)
    (hQ : HasRealPoints N Q Qℝ) {s : ℝ}
    (hp : ∀ p ∈ Q, hX.IsStageFramePair hL 𝔫 Z (W p) (A p) m s)
    (hW : ∀ i hi, ∀ d ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi,
      AnalyticOnNhd ℂ (fun p ↦ (W p i d.1 d.2 : Mat)) Q)
    (hA : ∀ k hk, AnalyticOnNhd ℂ (fun p ↦ A p k hk) Q)
    (hre : ∀ p ∈ Qℝ, rows p (A p) ord b.1 b.2 ∈ G.carrier ∧
      rows p (omitStage (A p) m) ord b.1 b.2 ∈ G.carrier)
    {δ ρ : ℝ} (hδ : ‖Z.coord.toForms m hm‖ ≤ δ)
    (hρ : ∀ p ∈ Q, ‖A p m hm - Z.coord.toForms m hm‖ ≤ ρ)
    (hsmall : Real.exp (2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) *
      (δ + ρ)) - 1 ≤ 𝔫.cubeTest.r) :
    AnalyticOnNhd ℂ (fun p ↦ ℓ.stageFineExponent P X 𝔫.cubeTest.r ord hm
      (nextConfig p) (A p m hm) b.1 b.2) Q ∧
    ∀ p ∈ Qℝ, ℓ.stageFineExponent P X 𝔫.cubeTest.r ord hm
      (nextConfig p) (A p m hm) b.1 b.2 ∈ G.lie := by
  let f := fun p ↦ ℓ.stageFineExponent P X 𝔫.cubeTest.r ord hm (nextConfig p) (A p m hm) b.1 b.2
  let v := fun p ↦ rows p (A p) ord
  let u := fun p ↦ rows p (omitStage (A p) m) ord
  have he (p) : expU (Complex.I • f p) = v p b.1 b.2 * (u p b.1 b.2)⁻¹ :=
    stageFineExponent_quotient (hX := hX) (hL := hL) (Z := Z) (W := W) (A := A) hm hb p
  have hr := 𝔫.cubeTest.hr
  have hsize (p) (h : p ∈ Q) : Real.exp ‖f p‖ - 1 ≤ 𝔫.cubeTest.r :=
    (sub_le_sub (Real.exp_le_exp.mpr (((hp p h).current.step m hm).norm_stageFineExponent_le
      hr hδ (hρ p h) b.1 b.2)) le_rfl).trans hsmall
  constructor
  · intro p h
    have eq : f =ᶠ[𝓝 p] fun q ↦ bondRows (v q) (u q) b := by
      filter_upwards [hQ.isOpen.mem_nhds h] with q hq
      change f q = (-Complex.I) • LogM ((v q b.1 b.2 * (u q b.1 b.2)⁻¹ : GLN) : Mat)
      rw [← he, neg_I_smul_LogM_expU]
      exact (Real.lt_log_iff_exp_lt two_pos).2 (by linarith [hsize q hq, hr.lt_one])
    have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
    have hl := hX.mem_stageLocalSeq_layerBonds_of_fine hL 𝔫 hm hb
    have ha {F : E → StageForms N C n P}
        (hd : hX.IsLabelDataDefined hL 𝔫 Z (W p) (F p))
        (hf : ∀ k hk, AnalyticAt ℂ (fun q ↦ F q k hk) p) :=
      (hd.analyticAt_of_data (W := W) (A := F) (fun i hi d hd ↦ hW i hi d hd p h)
        hf (show m ≤ P.depth by omega)).1 _ _ b hl
    refine AnalyticAt.congr (analyticAt_bondRows (V := v) (V₀ := u) (b := b)
      (ha (F := A) (hp p h).current (fun k hk ↦ hA k hk p h))
      (ha (F := fun q ↦ omitStage (A q) m) (hp p h).omitted ?_) ?_) eq.symm
    · intro k hk
      by_cases e : k = m
      · simp only [omitStage, e, ite_true]
        exact analyticAt_const
      simp only [omitStage, e, ite_false]
      exact hA k hk p h
    rw [← he]
    refine (BakerCampbellHausdorff.norm_exp_sub_one_le ℂ (Complex.I • f p)).trans_lt ?_
    rw [norm_I_smul']
    exact (hsize p h).trans_lt hr.lt_one
  intro p h
  apply hr.mem_lie_of_expU_mem _ (hsize p (hQ.real_subset h))
  rw [he]
  exact mul_mem (hre p h).1 (inv_mem (hre p h).2)

end IsSmallOld

end Label

namespace Label.AreSmallOld

open IsSmallOld

variable [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {𝔫 : StageNumbers C G} {hL : 28 ≤ C.L} {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG}
  {W : E → ComplexData N C.toScales} {A : E → StageForms N C n P} {m : ℕ}

local notation "j" => P.oldOrder n + m

/-- The exponent tests in `StageLinkInputs`, for every internal layer row of
the actual refinement. The complex radius contributes once before taking the
inverse adjoint. The real test concerns the current and omitted recursions. -/
theorem stageFrameExponent_inputs (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳)
    (hm : j < n) (hQ : HasRealPoints N Q Qℝ) {s : ℝ}
    (hp : ∀ p ∈ Q, (h𝒳 X hX).IsStageFramePair hL 𝔫 Z (W p) (A p) m s)
    (hW : ∀ i hi, ∀ d ∈ ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).layerBonds i hi,
      AnalyticOnNhd ℂ (fun p ↦ (W p i d.1 d.2 : Mat)) Q)
    (hA : ∀ l hl, AnalyticOnNhd ℂ (fun p ↦ A p l hl) Q)
    (hre : ∀ b ∈ ℓ.stageFineBonds P X j hm, ∀ p ∈ Qℝ,
      (h𝒳 X hX).pairLabelData hL 𝔫 Z (W p) (A p) m j b.1 b.2 ∈ G.carrier ∧
      (h𝒳 X hX).pairLabelData hL 𝔫 Z (W p) (omitStage (A p) m) m j b.1 b.2 ∈ G.carrier)
    {δ ρ : ℝ} (hδ : ‖Z.coord.toForms m hm‖ ≤ δ)
    (hρ : ∀ p ∈ Q, ‖A p m hm - Z.coord.toForms m hm‖ ≤ ρ)
    (hsmall : Real.exp (2 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) *
      (δ + ρ)) - 1 ≤ 𝔫.cubeTest.r)
    {k : E → Site C.size → GLN}
    (hk : ∀ b ∈ ℓ.stageFineBonds P X j hm,
      AnalyticOnNhd ℂ (fun p ↦ (k p ((C.cells j (hm.trans_le ℓ.ord_le).le).centre b.2) : Mat)) Q ∧
      (∀ p ∈ Qℝ, k p ((C.cells j (hm.trans_le ℓ.ord_le).le).centre b.2) ∈ G.carrier) ∧
      ∀ p ∈ Q, ∃ w g : GLN, k p ((C.cells j (hm.trans_le ℓ.ord_le).le).centre b.2) = w * g ∧
        ‖(w : Mat) - 1‖ ≤ 1 / 4 ∧ g ∈ G.carrier)
    {F : E → LayerValues Mat C.toScales}
    (hF : ∀ p, F p = ℓ.stageFrameExponent P X 𝔫.cubeTest.r j hm
      ((h𝒳 X hX).pairLabelConfig hL 𝔫 Z (W p) (A p) (m + 1)) (A p m hm) (k p)) :
    (∀ p ∈ Q, (h𝒳.stageFrameSetting 𝔫.toBoundaryParams hL hX m).IsLinkExponent G (F p)
      (4 * (1 + 2 * C.L ^ 3 * unitConst 𝔫.cubeTest.r C.L) * (δ + ρ))) ∧
    ∀ i μ y, AnalyticOnNhd ℂ (fun p ↦ F p i μ y) Q ∧ ∀ p ∈ Qℝ, F p i μ y ∈ G.lie := by
  have supp {i} {b : Fin 4 × Site (C.cellNum i)} {p} (hne : F p i b.1 b.2 ≠ 0) :
      ∃ hi : i < n, i = j ∧ b ∈ ℓ.stageFineBonds P X i hi := by
    rw [hF] at hne
    exact stageFrameExponent_support hne
  have han (i μ y) : AnalyticOnNhd ℂ (fun p ↦ F p i μ y) Q ∧
      ∀ p ∈ Qℝ, F p i μ y ∈ G.lie := by
    by_cases hz : ∀ p, F p i μ y = 0
    · simp_rw [hz]
      exact ⟨fun _ _ ↦ analyticAt_const, fun _ _ ↦ G.zero_mem_lie⟩
    push Not at hz
    obtain ⟨p, hne⟩ := hz
    obtain ⟨_, rfl, hb⟩ := supp (b := (μ, y)) hne
    obtain ⟨ha, hr⟩ := stageFineExponent_analytic_real hm hb hQ hp hW hA
      (hre _ hb) hδ hρ hsmall
    obtain ⟨hka, hkr, -⟩ := hk _ hb
    simp_rw [hF, stageFrameExponent_of_mem hb]
    exact ⟨fun p hp ↦ analyticAt_inverseAd (hka p hp) (ha p hp),
      fun p hp ↦ G.Ad_mem_lie (inv_mem (hkr p hp)) (hr p hp)⟩
  refine ⟨fun p h ↦ ⟨fun i _ b _ _ ↦ hQ.mem_lieC 𝔫.cubeTest.hG
    (han i b.1 b.2).1 (han i b.1 b.2).2 h, ?_, ?_⟩, han⟩
  · intro i hi b _ _ hn
    by_contra hne
    obtain ⟨_, rfl, hb⟩ := supp hne
    rw [(h𝒳 X hX).stageFineBonds_eq hL hm] at hb
    exact hn (mem_sdiff.1 hb).1
  intro i hi b _ _
  by_cases hz : F p i b.1 b.2 = 0
  · have := (norm_nonneg _).trans hδ
    have := (norm_nonneg _).trans (hρ p h)
    have := unitConst_pos 𝔫.cubeTest.hr.pos C.L_pos
    rw [hz, norm_zero]
    positivity
  obtain ⟨_, rfl, hb⟩ := supp hz
  rw [hF]
  exact ((hp p h).current.step m hm).norm_stageFrameExponent_le 𝔫.cubeTest.hr hδ (hρ p h)
    hi (fun _ ↦ (hk _ hb).2.2 p h)

end Label.AreSmallOld

open PairConcrete Transports

/-- The uncut field `h'_m` of Core `lem:stage-frame` (c). -/
def stageOuterForm {n : ℕ} (k : Site n → GLN) (f : Form1 N n) : Form1 N n :=
  AdF1 k⁻¹ f

/-- The field `𝒜_m` of Core `lem:stage-frame` (c), with the cutoff at the
initial site of each bond. -/
def stageInnerForm {n : ℕ} [NeZero n] (θ : Site n → ℝ) (k : Site n → GLN) (f : Form1 N n) :
    Form1 N n :=
  scaleForm (fun x ↦ (θ x : ℂ)) (stageOuterForm k f)

variable {θ : Site S.size → ℝ} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {f : Form1 N S.size} {x : Site S.size} {e h : ℕ} {hole : Finset (Site S.size)}

omit [NeZero N] in
/-- Both cutoff identities of `lem:stage-frame` (c), including the whole
six-block neighbourhood where the field is substituted into an average. -/
theorem stageInnerForm_support (ht : IsHoleCutoff S e h hole θ) (μ : Fin 4) :
    (x ∈ siteNbhd hole (6 * S.L ^ e * S.L ^ h) →
      stageInnerForm θ k f μ x = stageOuterForm k f μ x) ∧
    (x ∉ siteNbhd hole (8 * S.L ^ e * S.L ^ h) → stageInnerForm θ k f μ x = 0) := by
  constructor
  · intro hx
    simp [stageInnerForm, ht.eq_one x hx]
  intro hx
  simp [stageInnerForm, ht.eq_zero x hx]

omit [NeZero N] in
/-- The field tests in `lem:stage-frame` (c) on a single fine bond, including
complex Lie membership by continuation. -/
theorem stageForms_analytic_real (hQ : HasRealPoints N Q Qℝ) (hG : G.LieInput)
    (θ : Site S.size → ℝ) {k : E → Site S.size → GLN} {f : E → Form1 N S.size}
    {μ : Fin 4} (hk : AnalyticOnNhd ℂ (fun p ↦ (k p x : Mat)) Q)
    (hf : AnalyticOnNhd ℂ (fun p ↦ f p μ x) Q)
    (hre : ∀ p ∈ Qℝ, k p x ∈ G.carrier ∧ f p μ x ∈ G.lie) :
    (AnalyticOnNhd ℂ (fun p ↦ stageInnerForm θ (k p) (f p) μ x) Q ∧
      AnalyticOnNhd ℂ (fun p ↦ stageOuterForm (k p) (f p) μ x) Q) ∧
    (∀ p ∈ Qℝ, stageInnerForm θ (k p) (f p) μ x ∈ G.lie ∧
      stageOuterForm (k p) (f p) μ x ∈ G.lie) ∧
    ∀ p ∈ Q, stageInnerForm θ (k p) (f p) μ x ∈ G.lieC ∧
      stageOuterForm (k p) (f p) μ x ∈ G.lieC := by
  have ha : AnalyticOnNhd ℂ (fun p ↦ stageOuterForm (k p) (f p) μ x) Q :=
    fun p hp ↦ analyticAt_inverseAd (hk p hp) (hf p hp)
  have hr (p) (hp : p ∈ Qℝ) : stageOuterForm (k p) (f p) μ x ∈ G.lie :=
    G.Ad_mem_lie (inv_mem (hre p hp).1) (hre p hp).2
  refine ⟨⟨fun p hp ↦ (ha p hp).fun_const_smul (c := (θ x : ℂ)), ha⟩,
    fun p hp ↦ ⟨G.smul_mem_lie (hr p hp) (θ x), hr p hp⟩, fun p hp ↦ ?_⟩
  have hc := hQ.mem_lieC hG ha hr hp
  exact ⟨(G.lieCSubmodule hG).smul_mem (θ x : ℂ) hc, hc⟩

/-- Transfer the estimate of `exists_relative_move_on_strips` to the reference
field at an outgoing star in the successor frame. The loss is at most three
for `h'_m` and six for `𝒜_m` in the hole strip. The uncut estimate applies on
both strips regardless of the layer. -/
theorem unitNorm_stageForms_le {U V c : Config N S.size} {A : Form1 N S.size}
    {Y : Finset (Site S.size)} {a a' b : ℝ}
    (hU : IsGField G U) (he : EqOnBondsIn Y V (expMul (S.spacing 0 : ℂ) A U))
    (hk : EqOnBondsIn Y c (V.gauge k)) (hx : x ∈ Y) (hn : ∀ μ, x + unit _ μ ∈ Y)
    {w g : GLN} (hwg : k x = w * g) (hw : ‖(w : Mat) - 1‖ ≤ 1 / 4) (hg : g ∈ G.carrier)
    (ha : S.spacing 0 ≤ a) (ha' : a ≤ a') (hbase : unitNorm U A a x ≤ 1 / 32)
    (hf : unitNorm c f a' x ≤ b) (ht : IsHoleCutoff S e h hole θ) :
    unitNorm U (stageOuterForm k f) a x ≤ 3 * b ∧
    (a ≤ S.spacing h → unitNorm U (stageInnerForm θ k f) a x ≤ 6 * b) := by
  have ha₀ := (S.spacing_pos 0).le.trans ha
  have hh := (unitNorm_mono_unit (U := c) (c := f) (x := x) ha₀ ha').trans hf
  have hv := unitNorm_stageFrame_relative_le (f := f) hk hx hn hwg hw hg ha₀
  have ho : unitNorm U (stageOuterForm k f) a x ≤ 3 * b := by
    refine (unitNorm_le_expMul (A := A) (c := stageOuterForm k f) (x := x) hU ha le_rfl (fun μ ↦
      (mul_norm_le_unitNorm ha₀ μ).trans hbase)).trans ?_
    rw [← unitNorm_congr he hx hn]
    unfold stageOuterForm
    linarith only [hv, hh]
  refine ⟨ho, fun hah ↦ ?_⟩
  refine (unitNorm_scaleForm_le_mul (φ := θ) (κ := 1) ha₀ (fun y ↦ abs_le.2
    ⟨by linarith [(ht.mem_Icc y).1], (ht.mem_Icc y).2⟩)
      (ht.isUnitCutoff.mul_abs_inv_mul_sub_le hah x)).trans ?_
  linarith only [ho]

open SequenceIndex RetainedVariational SupportField WalkLocal

/-- Apply the joint chart of `eq:chain-far-configuration` to the two rows of
`lem:stage-frame` (c). This produces the field tests for the explicit relative
logarithm, as well as the reality and analyticity of its gauge. -/
theorem DomainSeq.IsSupportBackgroundBase.exists_stageForms_of_rows
    [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      {D : DomainSeq S e he R}, 2 * S.L ≤ R * S.L ^ e → ∀ {Y : Finset (Site S.size)},
      D.HasCollar Y → ∀ {a ρ M α : ℝ} {V : Data G S} {U : GField G S.size},
      D.IsSupportBackgroundBase hG Y a V U ρ M → 0 ≤ α → α ≤ c →
      restrict Y U ∈ regularFields D Y hG α → HasRealPoints N Q Qℝ →
      ∀ {B F : E → LBond D.toSeqDom → Mat},
      (∀ p ∈ Q, B p ∈ rowPolydiscC G _ ρ ∧ F p ∈ rowPolydiscC G _ ρ ∧
        M * ‖B p‖ ≤ c ∧ M * ‖F p‖ ≤ c) →
      AnalyticOnNhd ℂ B Q → AnalyticOnNhd ℂ F Q →
      (∀ p ∈ Qℝ, B p ∈ rowPolydisc G _ ρ ∧ F p ∈ rowPolydisc G _ ρ) →
      ∀ {k : E → Site S.size → GLN} {x : Site S.size},
      AnalyticOnNhd ℂ (fun p ↦ (k p x : Mat)) Q → (∀ p ∈ Qℝ, k p x ∈ G.carrier) →
      ∀ (θ : Site S.size → ℝ) (μ : Fin 4) {f : E → Form1 N S.size}
        {w : E → Site S.size → GLN},
      (∀ p, f p = D.linkDifferenceForm U.toConfig (D.backgroundForm hG Y V U ρ M (B p))
        (D.backgroundForm hG Y V U ρ M (F p))) →
      (∀ p, w p = D.linkGauge U.toConfig (D.backgroundForm hG Y V U ρ M (B p))
        (D.backgroundForm hG Y V U ρ M (F p))) →
      AnalyticOnNhd ℂ (fun p ↦ (w p x : Mat)) Q ∧ (∀ p ∈ Qℝ, w p x ∈ G.carrier) ∧
      (AnalyticOnNhd ℂ (fun p ↦ stageInnerForm θ (k p) (f p) μ x) Q ∧
        AnalyticOnNhd ℂ (fun p ↦ stageOuterForm (k p) (f p) μ x) Q) ∧
      (∀ p ∈ Qℝ, stageInnerForm θ (k p) (f p) μ x ∈ G.lie ∧
        stageOuterForm (k p) (f p) μ x ∈ G.lie) ∧
      ∀ p ∈ Q, stageInnerForm θ (k p) (f p) μ x ∈ G.lieC ∧
        stageOuterForm (k p) (f p) μ x ∈ G.lieC := by
  obtain ⟨c, hc, H⟩ := exists_analyticAt_linkDifferenceForm hG L
  refine ⟨min c (1 / 32), by positivity, ?_⟩
  intro S hS e he R _ D hR Y hY a ρ M α V U h ha hα hU hQ B F hBF hB hF hr k x hk hkr
    θ μ f w hf hw
  have analytic (p) (hp : p ∈ Q) : AnalyticAt ℂ (fun t ↦ f t μ x) p ∧
      AnalyticAt ℂ (fun t ↦ (w t x : Mat)) p := by
    obtain ⟨hb, hq, hm, hn⟩ := hBF p hp
    obtain ⟨hu, hv⟩ := H hS hR hY h ha (le_min_iff.mp hα).1 hU hb hq
      (le_min_iff.mp hm).1 (le_min_iff.mp hn).1 μ x
    have han := (hB p hp).prod (hF p hp)
    simp_rw [hf, hw]
    have h₁ := hu.comp_of_eq (f := fun t ↦ (B t, F t)) han rfl
    have h₂ := hv.comp_of_eq (f := fun t ↦ (B t, F t)) han rfl
    exact ⟨h₁, h₂⟩
  have real (p) (hp : p ∈ Qℝ) : f p μ x ∈ G.lie ∧ w p x ∈ G.carrier := by
    obtain ⟨-, -, hm, hn⟩ := hBF p (hQ.real_subset hp)
    rw [hf, hw]
    exact h.linkDifferenceForm_real (hr p hp).1 (hr p hp).2
      (by linarith only [(le_min_iff.mp hm).2, (le_min_iff.mp hn).2]) μ x
  exact ⟨fun p hp ↦ (analytic p hp).2, fun p hp ↦ (real p hp).2,
    stageForms_analytic_real hQ hG θ hk (fun p hp ↦ (analytic p hp).1)
      (fun p hp ↦ ⟨hkr p hp, (real p hp).1⟩)⟩

namespace Label.AreSmallOld

open IsSmallOld Blocks

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {h𝒳 : ℓ.AreSmallOld P 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {m : ℕ}

local notation "R" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX m
local notation "D" => IsSmallOld.stageLocalSeq (h𝒳 X hX) hL 𝔫 m
local notation "Y" => Label.stageFrameDomain ℓ P X m
local notation "W" => Label.chainNbhd ℓ P 𝒳 2
local notation "ord" => OperationParams.oldOrder P n
local notation "Mc" => C.L ^ (CubeTestParams.eMc
  (BoundaryParams.toCubeTestParams (StageNumbers.toBoundaryParams 𝔫)))

/-- The two different test sets of `lem:stage-frame` (c). The input estimate is
the strip conclusion of `relative_move_on_strips` with all constant factors
collected in `b`. Only stars in the strip and its one-site stencil are tested. -/
theorem stageForms_on_strips (hm : ord + m < n) (hR : P.depth + 2 ≤ C.R n)
    {U V c : Config N C.size} {A f : Form1 N C.size} {k w : Site C.size → GLN}
    {θ : Site C.size → ℝ} (ht : IsHoleCutoff C.toScales 𝔫.cubeTest.eMc ord W θ)
    {δ b : ℝ} (hb : 0 ≤ b) (hU : IsGField G U)
    (hf : ∀ x ∈ siteNbhd Y 1, ∀ d, StageStrip ℓ P X m x d →
      unitNorm c f ((D).spacingAt x) x + ChainFar.gaugeError (w x) ≤
        b * Real.exp (-(δ / 4) * d))
    (hstar : ∀ x ∈ siteNbhd Y 1, ∀ d, StageStrip ℓ P X m x d →
      (R).D.spacingAt x ≤ (D).spacingAt x ∧
      unitNorm U A ((R).D.spacingAt x) x ≤ 1 / 32 ∧
      (∃ v g : GLN, k x = v * g ∧ ‖(v : Mat) - 1‖ ≤ 1 / 4 ∧ g ∈ G.carrier) ∧
      ∃ T : Finset (Site C.size), x ∈ T ∧ (∀ μ, x + unit _ μ ∈ T) ∧
        EqOnBondsIn T V (expMul (C.spacing 0 : ℂ) A U) ∧ EqOnBondsIn T c (V.gauge k))
    (hh : ∀ y ∈ (R).plusSites, y ∈ siteNbhd W (9 * Mc * C.L ^ ord) →
      (R).D.spacingAt y ≤ C.spacing ord) :
    (∀ y ∈ (R).boundarySites n Y, unitNorm U (stageOuterForm k f) ((R).D.spacingAt y) y ≤
      3 * (b * Real.exp (-(δ / 4) * (C.M * C.R n : ℝ)))) ∧
    ∀ y ∈ (R).plusSites, unitNorm U (stageInnerForm θ k f) ((R).D.spacingAt y) y ≤
      6 * (b * Real.exp (-(δ / 4) * (C.L * C.M * C.R (ord + 1) : ℝ))) := by
  have hs (x) (hx : x ∈ siteNbhd Y 1) (d) (hd : StageStrip ℓ P X m x d) :
      unitNorm U (stageOuterForm k f) ((R).D.spacingAt x) x ≤ 3 * (b * Real.exp (-(δ / 4) * d)) ∧
      ((R).D.spacingAt x ≤ C.spacing ord → unitNorm U (stageInnerForm θ k f)
        ((R).D.spacingAt x) x ≤ 6 * (b * Real.exp (-(δ / 4) * d))) := by
    obtain ⟨hu, ha, ⟨v, g, he, hv, hg⟩, T, hx', hn, hV, hk⟩ := hstar x hx d hd
    have hw : 0 ≤ ChainFar.gaugeError (w x) := (norm_nonneg _).trans (le_max_left _ _)
    exact unitNorm_stageForms_le hU hV hk hx' hn he hv hg
      (C.spacing_monotone (Nat.zero_le _)) hu ha
      ((le_add_of_nonneg_right hw).trans (hf x hx d hd)) ht
  constructor
  · intro y hy
    exact (hs y (mem_inter.1 (mem_inter.1 hy).1).2 _
      (stageStrip_outer hL h𝒳 hX 𝔫.toBoundaryParams hm hR hy)).1
  intro y hy
  have hy' : y ∈ siteNbhd Y 1 := siteNbhd_mono sdiff_subset le_rfl (mem_inter.1 hy).2
  by_cases hw : y ∈ siteNbhd W (9 * Mc * C.L ^ ord)
  · have hdep : ord + P.depth = n := Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le
    have hxy := siteNbhd_stageFrameDomain_subset hL (show m ≤ P.depth + 1 by omega)
      (siteNbhd_mono Subset.rfl (by norm_num : 1 ≤ 2) hy')
    exact (hs y hy' _ (stageStrip_hole (h𝒳 := h𝒳) (hX := hX)
      (𝔟 := 𝔫.toBoundaryParams) hL hxy hw)).2 (hh y hy hw)
  have hz (μ z) (hd : dinf y z ≤ 1) : stageInnerForm θ k f μ z = 0 := by
    apply (stageInnerForm_support ht μ).2
    intro hz
    apply hw
    have hpos : 0 < Mc * C.L ^ ord := by have := C.L_pos; positivity
    refine siteNbhd_mono Subset.rfl ?_ (siteNbhd_siteNbhd_subset _ _ 1
      (mem_siteNbhd.2 ⟨z, hz, hd⟩))
    change 8 * Mc * C.L ^ ord + 1 ≤ 9 * Mc * C.L ^ ord
    simp only [mul_assoc]
    omega
  rw [unitNorm_congr_form (c' := 0) hz, unitNorm_zero]
  positivity

end Label.AreSmallOld

end CoreLean.WilsonLoop
