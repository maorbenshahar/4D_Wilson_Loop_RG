module

public import CoreLean.WilsonLoop.Core.BoxPairReferenceMove
public import CoreLean.WilsonLoop.Core.GluedFieldStages
public import CoreLean.WilsonLoop.Core.StageFrameSettings
public import CoreLean.WilsonLoop.Core.StageFrameStep
public import CoreLean.WilsonLoop.GaugeGroup.TwistFunction

/-!
# The last stage of a component in the frame

Core, `lem:stage-frame`, the step `N`. On the old layer bonds inside the punctured set
the last data do not read the auxiliary field at the hole. The move at a box bond combines
the prescribed exponent with the reference value of `prop:box-pair`(iv) below layer `n`.
The estimate is on the logarithm in the frame, including the inverse adjoint.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- The complex exponential need not be unitary. Keep the quadratic error when comparing
the lower layer datum of the box with the identity. -/
theorem norm_stageBox_mul_sub_one_le {B : Mat} {T : GLN} {δ t : ℝ}
    (hB : ‖B‖ ≤ δ) (hT : ‖(T : Mat) - 1‖ ≤ t) (hs : δ + t ≤ 1 / 32) :
    ‖((expU (Complex.I • B) * T : GLN) : Mat) - 1‖ ≤ 9 / 8 * (δ + t) := by
  have ht := (norm_nonneg _).trans hT
  have hδ := (norm_nonneg _).trans hB
  have he : ‖((expU (Complex.I • B) : GLN) : Mat) - 1‖ ≤ 17 / 16 * δ := by
    refine (norm_expU_I_smul_sub_one_le_of_le (hB.trans (by linarith))).trans ?_
    nlinarith [norm_nonneg B]
  have h := norm_mul_mul_sub_one_le he hT (show ‖(1 : Mat) - 1‖ ≤ (0 : ℝ) by simp)
  rw [mul_one, add_zero, mul_one] at h
  rw [Units.val_mul]
  exact h.trans (by nlinarith [mul_nonneg (show 0 ≤ 1 / 32 - δ by linarith) ht])

/-- Reserve a factor `3/2` for conjugation in the box estimate (Core, `lem:stage-frame`,
step `N`, (b)). -/
theorem norm_stageBox_Ad_le {w g : GLN} (hw : ‖(w : Mat) - 1‖ ≤ 1 / 16)
    (hg : g ∈ G.carrier) (B : Mat) : ‖Ad (w * g)⁻¹ B‖ ≤ 3 / 2 * ‖B‖ := by
  have h₁ := norm_le_one_add_of_norm_sub_one_le (by simp) hw
  have h₂ := norm_le_one_add_of_norm_sub_one_le (by simp)
    (Units.norm_inv_sub_one_le_two_mul w hw (by norm_num))
  rw [mul_inv_rev, Ad_mul, SupportCont.opNorm_Ad_unitary (G.unitary _ (inv_mem hg)), Ad, inv_inv]
  calc _ ≤ ‖(↑w⁻¹ : Mat)‖ * ‖B‖ * ‖(w : Mat)‖ :=
            (norm_mul_le _ _).trans (by gcongr; exact norm_mul_le _ _)
       _ = ‖(↑w⁻¹ : Mat)‖ * ‖(w : Mat)‖ * ‖B‖ := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right
         ((mul_le_mul h₂ h₁ (norm_nonneg _) (by norm_num)).trans (by norm_num)) (norm_nonneg _)

variable [CompactSpace G.carrier]

/-- A box row in the frame. Take `T = 1` on layer `n` and `T = V₀(c)` on a lower layer.
The reference datum at the two ends is `a V b⁻¹`. -/
theorem exists_stageBox_move {B : Mat} {T a : GLN} {δ t : ℝ}
    (hB : B ∈ G.lieC) (hBδ : ‖B‖ ≤ δ) (hT : T ∈ G.complexified ⊔ G.carrier)
    (hTt : ‖(T : Mat) - 1‖ ≤ t) (hs : δ + t ≤ 1 / 32)
    (hr : 9 / 8 * (δ + t) ≤ (exists_bondRows_mem_lieC G).choose)
    (ha : ∃ w g : GLN, a = w * g ∧ w ∈ G.complexified ∧ ‖(w : Mat) - 1‖ ≤ 1 / 16 ∧
      g ∈ G.carrier) (V b : GLN) :
    ∃ E : Mat, E ∈ G.lieC ∧ ‖E‖ ≤ 2 * δ + 2 * t ∧
      expU (Complex.I • B) * (T * (a * V * b⁻¹)) = a * (expU (Complex.I • E) * V) * b⁻¹ := by
  let q := expU (Complex.I • B) * T
  have hq : q ∈ G.complexified ⊔ G.carrier :=
    Subgroup.mul_mem _ (Subgroup.mem_sup_left (Subgroup.subset_closure ⟨B, hB, rfl⟩)) hT
  have hn : ‖(q : Mat) - 1‖ ≤ 9 / 8 * (δ + t) := norm_stageBox_mul_sub_one_le hBδ hTt hs
  let Y := (-Complex.I) • LogM (q : Mat)
  have hY : Y ∈ G.lieC ∧ expU (Complex.I • Y) = q := by
    obtain ⟨_, H⟩ := (exists_bondRows_mem_lieC G).choose_spec
    obtain ⟨hm, -, he⟩ := H (m := 1) (V := fun _ _ ↦ q) (V₀ := fun _ _ ↦ 1)
      (b := (0, 0)) (by simpa using hq) (by simpa using hn) hr
    simpa only [Y, bondRows, layerRows, Average.logU, inv_one, mul_one] using And.intro hm he
  have hYn : ‖Y‖ ≤ 4 / 3 * (δ + t) := by
    dsimp only [Y]
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    refine (norm_logM_le_div (by linarith)).trans ?_
    rw [div_le_iff₀ (by linarith)]
    have h0 : 0 ≤ δ + t := by linarith [norm_nonneg ((q : Mat) - 1)]
    nlinarith [mul_nonneg h0 (show 0 ≤ 1 / 16 - ‖(q : Mat) - 1‖ by linarith)]
  obtain ⟨w, g, rfl, hw, hw₁, hg⟩ := ha
  refine ⟨Ad (w * g)⁻¹ Y, ?_, ?_, ?_⟩
  · exact G.Ad_mem_lieC_of_mem_lieCStabilizer
      (inv_mem (mul_mem (G.complexified_le_lieCStabilizer G.lieInput_of_compactSpace hw)
        (G.carrier_le_lieCStabilizer hg))) hY.1
  · exact (norm_stageBox_Ad_le hw₁ hg Y).trans (by linarith)
  · rw [← Ad_smul, ← expU_conj, inv_inv, hY.2]
    dsimp only [q]
    group

namespace Label.AreSmallOld

open IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
  (h𝒳 : ℓ.AreSmallOld P 𝒳) (hX : X ∈ 𝒳) (hL : 28 ≤ C.L)

/-- A bond in the punctured support cannot read the auxiliary data at the hole. -/
theorem notMem_chainNbhd_one_of_stageFrame {m : ℕ}
    (hy : b ∈ C.bondsWithin i hi (ℓ.stageFrameSupport P 𝒳 X m)) :
    b ∉ C.bondsMeeting i hi (ℓ.chainNbhd P 𝒳 1) := by
  obtain ⟨hx, hz⟩ := Scales.mem_bondsWithin.1 hy
  exact fun h ↦ (Scales.mem_bondsMeeting.1 (Scales.bondsMeeting_mono
    (chainNbhd_mono (by norm_num : 1 ≤ 2)) h)).elim (mem_sdiff.1 hx).2 (mem_sdiff.1 hz).2

/-- A bond of the original last sequence inside the frame belongs to layer `n` or to
the box. This assertion concerns the original sequence before refining at the boundaries. -/
theorem lastStage_eq_or_box
    (hb : b ∈ ((h𝒳 X hX).stageSeq hL P.depth).layerBonds i hi)
    (hy : b ∈ C.bondsWithin i hi (ℓ.stageFrameSupport P 𝒳 X P.depth)) :
    i = n ∨ b ∈ (h𝒳 X hX).boxBonds hL i hi := by
  have h := h𝒳 X hX
  have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (by
    rw [stageSeq_Ω, stageΩ_depth h.isActive.depth_lt.le, reducedΩ_of_gt n.lt_succ_self]) hb
  refine hin.eq_or_lt.imp_right fun hlt ↦ (h.mem_boxBonds hL).2 ⟨hb, ?_, ?_⟩
  · obtain ⟨hx, hw⟩ := mem_sdiff.1 (Scales.mem_bondsWithin.1 hy).1
    have hxX := stageFrameDomain_subset hx
    have hn : (C.cells i hi).centre b.2 ∉ ℓ.oldNbhd X (P.oldOrder n) 1 :=
      fun h' ↦ hw (mem_chainNbhd.2 ⟨X, hX, oldNbhd_mono (by norm_num) h'⟩)
    refine Scales.mem_bondsMeeting.2 (.inl (mem_sdiff.2 ⟨?_, hn⟩))
    rw [DomainSeq.mem_layerBonds, stageSeq_Ω, stageΩ_depth h.isActive.depth_lt.le,
      stageΩ_depth h.isActive.depth_lt.le] at hb
    have hn' := hb.2.1
    rcases le_or_gt (i + 1) (P.oldOrder n) with hj | hj
    · rw [reducedΩ_of_le_oldOrder hj] at hn'
      exact absurd (oldNbhd_mono (Nat.zero_le 1) (h.sdiff_Ω_oldOrder_subset
        (mem_sdiff.2 ⟨hxX, fun hm ↦ hn' (ℓ.toDomainSeq.Ω_anti hj hm)⟩))) hn
    · apply h.reducedRegion_self_subset_treatedBox
      apply h.reducedRegion_mono hj.le hlt
      by_contra h'
      exact hn' ((mem_reducedΩ_iff_of_mem_unionSites hj hxX).2 h')
  · exact fun h' ↦ notMem_chainNbhd_one_of_stageFrame hy
      (Scales.bondsMeeting_mono (fun _ hz ↦ mem_chainNbhd.2 ⟨X, hX, hz⟩) h')

omit [NeZero N] in
/-- The cut reference on a box bond in the punctured set, using the reference of this
component on layer `n`. Lower layers read the trivial part of the cut data. -/
theorem pairCutData_stageBox {V₀ : ComplexData N C.toScales} {U : Config N C.size}
    (hb : b ∈ (h𝒳 X hX).boxBonds hL i hi)
    (hy : b ∈ C.bondsWithin i hi (ℓ.stageFrameSupport P 𝒳 X P.depth)) :
    ℓ.pairCutData P 𝒳 V₀ U i b.1 b.2 = if i = n then V₀ i b.1 b.2 else 1 := by
  have h := h𝒳 X hX
  obtain rfl | hin := (h.le_and_mem_bondsWithin_of_mem hL (R := 1) (.inr hb)).1.eq_or_lt
  · have hb' : b ∈ ℓ.chainBoxBonds P 𝒳 i hi := mem_chainBoxBonds.2 ⟨rfl,
      Scales.bondsMeeting_mono (fun _ hx ↦ mem_treatedBoxRegion.2
        ⟨X, hX, (mem_sdiff.1 hx).1⟩) ((h.mem_boxBonds hL).1 hb).2.1⟩
    rw [pairCutData, ComplexData.piecewise_apply_of_mem hi hb', ite_eq_left rfl]
  · rw [ite_eq_right hin.ne]
    apply pairCutData_of_mem_chainCutTrivialBonds
    refine mem_chainCutTrivialBonds.2 ⟨hin, ?_, notMem_chainNbhd_one_of_stageFrame hy⟩
    have hZ : ℓ.boxShell P X 1 = ℓ.reducedRegion P X n := by
      rw [← boxShell_succ_sub_eq_reducedRegion h.oldOrder_lt le_rfl, Nat.add_sub_cancel_left]
    refine Scales.mem_bondsMeeting.2 (.inl (mem_chainReducedRegion.2 ⟨X, hX, ?_⟩))
    rw [← hZ]
    exact h.centre_mem_boxShell_one_of_mem (R := 1) hL (.inr hb) hin (by simp [bondEnds])

variable (𝔫 : StageNumbers C G)

omit [NeZero N] [CompactSpace G.carrier] in
/-- Every common layer bond inside the support is a prescribed bond of the localisation
to `X`, at any stage. The two inclusions of the domains go in opposite directions at
the two consecutive scales. -/
theorem mem_stageDataBonds_of_stageFrame {m : ℕ} (hm : m ≤ P.depth + 1)
    (hb : b ∈ ((h𝒳 X hX).stageSeq hL m).layerBonds i hi)
    (hr : b ∈ (h𝒳.stageFrameSetting 𝔫.toBoundaryParams hL hX m).D'.layerBonds i hi)
    (hy : b ∈ C.bondsWithin i hi (ℓ.stageFrameSupport P 𝒳 X m)) :
    b ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 m i hi := by
  refine mem_inter.2 ⟨?_, Scales.bondsWithin_mono (sdiff_subset.trans stageFrameDomain_subset) hy⟩
  have hsub := (h𝒳.isFiner_stageLocalisation 𝔫.toBoundaryParams hL hX hm).Ω_subset i
  have hsub' : ((h𝒳 X hX).stageLocalSeq hL 𝔫 m).Ω (i + 1) ⊆
      ((h𝒳 X hX).stageSeq hL m).Ω (i + 1) := DomainSeq.localisedSeq_Ω_subset _
  rw [DomainSeq.mem_layerBonds] at hb hr ⊢
  exact ⟨hr.1.imp (fun h ↦ hsub h) (fun h ↦ hsub h), mt (@hsub' _) hb.2.1, mt (@hsub' _) hb.2.2⟩

omit [NeZero N] [CompactSpace G.carrier] in
/-- Off the box the last datum on a common bond is exactly the cut datum. The auxiliary
field `F` and both box reference functions are arbitrary. -/
theorem lastStageData_eq_pairCutData {U : Config N C.size} {V₀ W₀ F : ComplexData N C.toScales}
    {B : ∀ i, Fin 4 × Site (C.cellNum i) → Mat}
    (hb : b ∈ ((h𝒳 X hX).stageSeq hL P.depth).layerBonds i hi)
    (hr : b ∈ (h𝒳.stageFrameSetting 𝔫.toBoundaryParams hL hX P.depth).D'.layerBonds i hi)
    (hy : b ∈ C.bondsWithin i hi (ℓ.stageFrameSupport P 𝒳 X P.depth))
    (hn : b ∉ (h𝒳 X hX).boxBonds hL i hi) :
    (h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverage n ℓ.ord_le U) V₀ B F i b.1 b.2 =
      ℓ.pairCutData P 𝒳 W₀ U i b.1 b.2 := by
  have h := h𝒳 X hX
  have hdata := h𝒳.mem_stageDataBonds_of_stageFrame hX hL 𝔫 (Nat.le_succ _) hb hr hy
  have hw : b ∉ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) := fun h' ↦
    notMem_chainNbhd_one_of_stageFrame hy (Scales.bondsMeeting_mono
      (fun _ hx ↦ mem_chainNbhd.2 ⟨X, hX, hx⟩) h')
  have hbox := h.notMem_bondsMeeting_treatedBox_of_mem_stageDataBonds hL 𝔫 hdata hn hw
  have hreg {x} (hx : x ∈ ℓ.stageFrameSupport P 𝒳 X P.depth)
      (hx' : x ∈ ℓ.treatedBoxRegion P 𝒳) : x ∈ ℓ.treatedBox P X := by
    obtain ⟨Y, hY, hy'⟩ := mem_treatedBoxRegion.1 hx'
    rcases eq_or_ne X Y with rfl | hne
    · exact hy'
    · exact False.elim (disjoint_left.1 (h.disjoint_unionSites (h𝒳 Y hY) hne)
        (stageFrameDomain_subset (mem_sdiff.1 hx).1) ((h𝒳 Y hY).treatedBox_subset_unionSites hy'))
  have hn' : b ∉ ℓ.chainBoxBonds P 𝒳 i hi := by
    intro h'
    obtain ⟨hx, hz⟩ := Scales.mem_bondsWithin.1 hy
    exact hbox (Scales.mem_bondsMeeting.2
      ((Scales.mem_bondsMeeting.1 (mem_chainBoxBonds.1 h').2).imp (hreg hx) (hreg hz)))
  obtain rfl := (h𝒳.lastStage_eq_or_box hX hL hb hy).resolve_right hn
  have ht : b ∉ ℓ.chainCutTrivialBonds P 𝒳 i hi :=
    fun h' ↦ (mem_chainCutTrivialBonds.1 h').1.ne rfl
  rw [h.lastStageData_apply_of_notMem hL 𝔫 hdata hn hw, Scales.complexStraightData_self,
    pairCutData, ComplexData.piecewise_apply_of_notMem hi hn',
    ComplexData.piecewise_apply_of_notMem hi ht, Scales.complexAverages_of_le _ hi]

end Label.AreSmallOld

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hX : X ∈ 𝒳} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s ϑ : ℝ} {z : BoxPairCentre C n G}
  {U W₂ : Config N C.size} {k : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {B : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
  {F : ComplexData N C.toScales}

local notation "Vn" => C.complexAverage n ℓ.ord_le U
local notation "V₀" => ℓ.boxPairReferenceAt P X 𝔫 R s z Vn
local notation "D" => IsSmallOld.lastStageData (h𝒳 X hX) hL 𝔫 Vn V₀ B F
local notation "𝔖" => h𝒳.stageFrameSetting 𝔫.toBoundaryParams hL hX P.depth

/-- Step `N`, (b), on all common layer bonds. The cut datum is read in the second frame,
with the box reference of this component. The exponent vanishes outside `𝐁₀`.
The two smallness conditions on `δ'_n + ϑ` are uniform in the layer. -/
theorem exists_lastStageFrame_move
    (hp : (h𝒳 X hX).BoxPairProperty hL 𝔫 R s z Vn ϑ)
    (hu : ∀ c ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), Vn c.1 c.2 ∈ G.complexified ⊔ G.carrier)
    (hϑ : 0 ≤ ϑ) (hc : ϑ ≤ (IsSmallOld.exists_boxPairReferenceAt_mem_sup G C.L).choose)
    (hs : P.δ' n + ϑ ≤ 1 / 32)
    (hlog : 9 / 8 * (P.δ' n + ϑ) ≤ (exists_bondRows_mem_lieC G).choose)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (𝔖).D.layerBonds i hi) (hr : b ∈ (𝔖).D'.layerBonds i hi)
    (hy : b ∈ C.bondsWithin i hi (𝔖).Y)
    (hB : b ∈ (h𝒳 X hX).boxBonds hL i hi → B i b ∈ G.lieC ∧ ‖B i b‖ ≤ P.δ' n)
    (hk : b ∈ (h𝒳 X hX).boxBonds hL i hi → ∃ w g : GLN, k ((C.cells i hi).centre b.2) = w * g ∧
      w ∈ G.complexified ∧ ‖(w : Mat) - 1‖ ≤ 1 / 16 ∧ g ∈ G.carrier)
    (hcut : ℓ.pairCutData P.toOperationParams 𝒳 V₀ U i b.1 b.2 =
      k ((C.cells i hi).centre b.2) * C.complexAverage i hi W₂ b.1 b.2 *
        (k ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹) :
    ∃ E : Mat, E ∈ G.lieC ∧ ‖E‖ ≤ 2 * P.δ' n + 2 * ϑ * (C.spacing i / C.spacing n) ∧
      (b ∉ (h𝒳 X hX).boxBonds hL i hi → E = 0) ∧
      D i b.1 b.2 = k ((C.cells i hi).centre b.2) *
        (expU (Complex.I • E) * C.complexAverage i hi W₂ b.1 b.2) *
          (k ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹ := by
  have hi₀ := C.spacing_pos i
  have hn₀ := C.spacing_pos n
  have hδ := P.δ'_pos n
  by_cases h : b ∈ (h𝒳 X hX).boxBonds hL i hi
  swap
  · refine ⟨0, (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem, by rw [norm_zero]; positivity,
      fun _ ↦ rfl, ?_⟩
    rw [smul_zero, expU_zero, one_mul]
    exact (h𝒳.lastStageData_eq_pairCutData hX hL 𝔫 hb hr hy h).trans hcut
  have hin := ((h𝒳 X hX).le_and_mem_bondsWithin_of_mem hL (R := R) (.inr h)).1
  have ht : ϑ * (C.spacing i / C.spacing n) ≤ ϑ := mul_le_of_le_one_right hϑ
    ((div_le_one hn₀).2 (C.spacing_monotone hin))
  obtain ⟨T, hm, ht', he⟩ : ∃ T : GLN, T ∈ G.complexified ⊔ G.carrier ∧
      ‖(T : Mat) - 1‖ ≤ ϑ * (C.spacing i / C.spacing n) ∧ V₀ i b.1 b.2 =
        T * ℓ.pairCutData P.toOperationParams 𝒳 V₀ U i b.1 b.2 := by
    rw [h𝒳.pairCutData_stageBox hX hL h hy]
    rcases hin.eq_or_lt with h' | h'
    · refine ⟨1, one_mem _, ?_, by rw [ite_eq_left h', one_mul]⟩
      rw [Units.val_one, sub_self, norm_zero]
      positivity
    · refine ⟨V₀ i b.1 b.2, ?_, hp.norm_reference_sub_one_le_of_lt i hi h' b h,
        by rw [ite_eq_right h'.ne, mul_one]⟩
      exact (IsSmallOld.exists_boxPairReferenceAt_mem_sup G C.L).choose_spec.2 C rfl hL n ℓ
        P X (h𝒳 X hX) 𝔫 R s z Vn ϑ hc hp hu i hi b h
  obtain ⟨E, hE, hEn, hEq⟩ := exists_stageBox_move (hB h).1 (hB h).2 hm ht'
    (by linarith) (by linarith) (hk h) (C.complexAverage i hi W₂ b.1 b.2)
    (k ((C.cells i hi).centre (b.2 + unit _ b.1)))
  refine ⟨E, hE, by rwa [mul_assoc 2 ϑ], fun h' ↦ absurd h h', ?_⟩
  rw [IsSmallOld.lastStageData, ComplexData.piecewise_apply_of_mem hi
    ((h𝒳 X hX).boxBonds_subset_stageDataBonds hL 𝔫 i hi h),
    ComplexData.piecewise_apply_of_mem hi h, he, hcut, hEq]

/-- Assemble the layer exponent of step `N`. The comparison next to the hole and at the
outer boundary is an input on precisely the refined bonds which are not original layer
bonds. There the link uses the two fields with zero exponent. -/
theorem exists_lastStageFrame_exponent
    (hp : (h𝒳 X hX).BoxPairProperty hL 𝔫 R s z Vn ϑ)
    (hu : ∀ c ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), Vn c.1 c.2 ∈ G.complexified ⊔ G.carrier)
    (hϑ : 0 ≤ ϑ) (hc : ϑ ≤ (IsSmallOld.exists_boxPairReferenceAt_mem_sup G C.L).choose)
    (hs : P.δ' n + ϑ ≤ 1 / 32)
    (hlog : 9 / 8 * (P.δ' n + ϑ) ≤ (exists_bondRows_mem_lieC G).choose)
    {base : FlowBase N C.toScales} {A H : Form1 N C.size} {V : ComplexData N C.toScales}
    (hB : ∀ i hi, ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi, B i b ∈ G.lieC ∧ ‖B i b‖ ≤ P.δ' n)
    (hk : ∀ i hi, ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi, b ∈ C.bondsWithin i hi (𝔖).Y →
      ∃ w g : GLN, k ((C.cells i hi).centre b.2) = w * g ∧ w ∈ G.complexified ∧
        ‖(w : Mat) - 1‖ ≤ 1 / 16 ∧ g ∈ G.carrier)
    (hcommon : ∀ i hi, ∀ b ∈ (𝔖).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖).Y →
      b ∈ (𝔖).D.layerBonds i hi →
        V i b.1 b.2 = D i b.1 b.2 ∧
        (∀ c ∈ bondsIn (C.bondCells hi b), A c.1 c.2 = 0) ∧
        ℓ.pairCutData P.toOperationParams 𝒳 V₀ U i b.1 b.2 =
          k ((C.cells i hi).centre b.2) * C.complexAverage i hi base.config b.1 b.2 *
            (k ((C.cells i hi).centre (b.2 + unit _ b.1)))⁻¹)
    (hother : ∀ i hi, ∀ b ∈ (𝔖).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖).Y →
      b ∉ (𝔖).D.layerBonds i hi → V i b.1 b.2 =
        ((𝔖).linkData n (ℓ.stageFrameDomain P.toOperationParams X P.depth)
          (stageLinkArgument base A H 0)).transform k i b.1 b.2) :
    ∃ E : LayerValues Mat C.toScales, (𝔖).IsLinkExponent G E (2 * P.δ' n + 2 * ϑ) ∧
      ∀ i hi, ∀ b ∈ (𝔖).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (𝔖).Y →
        (b ∉ (h𝒳 X hX).boxBonds hL i hi → E i b.1 b.2 = 0) ∧
        ‖E i b.1 b.2‖ ≤ 2 * P.δ' n + 2 * ϑ * (C.spacing i / C.spacing n) ∧
        V i b.1 b.2 = ((𝔖).linkData n (ℓ.stageFrameDomain P.toOperationParams X P.depth)
          (stageLinkArgument base A H E)).transform k i b.1 b.2 := by
  have hrow (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i))
      (hr : b ∈ (𝔖).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (𝔖).Y)
      (hb : b ∈ (𝔖).D.layerBonds i hi) :=
    exists_lastStageFrame_move (B := B) (F := F) (k := k) hp hu hϑ hc hs hlog hb hr hy
      (hB i hi b) (fun h ↦ hk i hi b h hy) (hcommon i hi b hr hy hb).2.2
  choose! E hm hn hz he using hrow
  let E' : LayerValues Mat C.toScales := LayerValues.piecewise (𝔖).D.layerBonds
    (fun i μ y ↦ E i (μ, y)) 0
  have h₀ (i) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i))
      (hb : b ∉ (𝔖).D.layerBonds i hi) : E' i b.1 b.2 = 0 :=
    LayerValues.piecewise_apply_of_notMem hi hb
  have h₁ (i) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i))
      (hb : b ∈ (𝔖).D.layerBonds i hi) : E' i b.1 b.2 = E i b :=
    LayerValues.piecewise_apply_of_mem hi hb
  have hδ := P.δ'_pos n
  refine ⟨E', ⟨?_, fun i hi b _ _ ↦ h₀ i hi b, ?_⟩, ?_⟩
  · intro i hi b hr hy
    by_cases hb : b ∈ (𝔖).D.layerBonds i hi
    · rw [h₁ i hi b hb]
      exact hm i hi b hr hy hb
    rw [h₀ i hi b hb]
    exact (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem
  · intro i hi b hr hy
    by_cases hb : b ∈ (𝔖).D.layerBonds i hi
    · rw [h₁ i hi b hb]
      have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds
        (subset_empty.1 ((h𝒳.stageΩ_subset_chainOldΩ hX P.depth _).trans_eq
          (chainOldΩ_of_gt n.lt_succ_self))) hb
      exact (hn i hi b hr hy hb).trans (add_le_add le_rfl
        (mul_le_of_le_one_right (by positivity)
          ((div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hin))))
    rw [h₀ i hi b hb, norm_zero]
    positivity
  · intro i hi b hr hy
    by_cases hb : b ∈ (𝔖).D.layerBonds i hi
    · obtain ⟨hV, hA, -⟩ := hcommon i hi b hr hy hb
      have hnb : b ∉ (𝔖).boundaryBonds n (ℓ.stageFrameDomain P.toOperationParams X P.depth) i hi :=
        fun h ↦ (mem_sdiff.1 (mem_inter.1 h).1).2 hb
      rw [LocalisedSetting.stageLinkData_eq hnb hA, hV, h₁ i hi b hb]
      exact ⟨hz i hi b hr hy hb, hn i hi b hr hy hb, he i hi b hr hy hb⟩
    refine ⟨fun _ ↦ h₀ i hi b hb, ?_, ?_⟩
    · have := C.spacing_pos i
      have := C.spacing_pos n
      rw [h₀ i hi b hb, norm_zero]
      positivity
    rw [hother i hi b hr hy hb, ComplexData.transform, ComplexData.transform,
      dite_eq_left hi, dite_eq_left hi, LocalisedSetting.linkData, LocalisedSetting.linkData]
    by_cases h : b ∈ (𝔖).boundaryBonds n (ℓ.stageFrameDomain P.toOperationParams X P.depth) i hi
    · rw [ComplexData.piecewise_apply_of_mem hi h, ComplexData.piecewise_apply_of_mem hi h]
      rfl
    rw [ComplexData.piecewise_apply_of_notMem hi h, ComplexData.piecewise_apply_of_notMem hi h]
    simp only [stageLinkArgument, h₀ i hi b hb, Pi.zero_apply]
    rfl

end Label.AreSmallOld

namespace DomainSeq

open RetainedVariational SequenceIndex

variable {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {W : Finset (Site S.size)} {V : Data G S} {U : GField G S.size}
  {r βb : ℝ} {Kd : BackgroundFieldNumbers}
  {B P : LBond D.toSeqDom → Matrix (Fin N) (Fin N) ℂ}

omit [CompactSpace G.carrier] in
/-- Step `N`, (c), in a common real chart. Use separate source sets for the box, the
hole and the outside boundary, each with its own size and distance to the observation
site. A changed row need only have one witness, even if the sets overlap. There is no
need to interpolate through auxiliary rows in the polydisc. -/
theorem lastStageMove_sub_le {F F₀} {r₀ a₅ : ℝ}
    (hc : IsInnerLandauChart hG a₅ D.toSeqDom (S.toTorus W)
      (U.toConfig.cast D.size_eq_N0) (V.toLayer D) F F₀ r₀)
    (hi : RetainedSupportedInnerBackgroundAt (S := D.toSeqDom) hG (S.toTorus W)
      (U.toConfig.cast D.size_eq_N0) (V.toLayer D) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆')
    (hr : r < r₀) (hs : Kd.B₆ * r ≤ a₅)
    (hB : B ∈ rowPolydiscC G (LBond D.toSeqDom) r)
    (hP : P ∈ rowPolydiscC G (LBond D.toSeqDom) r)
    (hRM : S.L ≤ R * S.L ^ e)
    (hR : summationR1 S.L (1 / 2) Kd.δ₂ ≤ ((R * S.L ^ e : ℕ) : ℝ))
    {ι : Type*} {t : Finset ι} {A d : ι → ℝ} (hA : ∀ j ∈ t, 0 ≤ A j)
    {Z : ι → Set (Site S.size)}
    (hb : ∀ c, B c ≠ P c → ∃ j ∈ t, D.lbondCentre c ∈ Z j ∧ ‖B c - P c‖ ≤ A j)
    {x : Site S.size} (hd : ∀ j ∈ t, ∀ z ∈ Z j, d j ≤ D.siteDist x z) :
    unitNorm U.toConfig
        (D.backgroundForm hG W V U r Kd.B₆ B - D.backgroundForm hG W V U r Kd.B₆ P)
        (D.spacingAt x) x ≤
      Kd.B₆ * (8 * summationC1 S.L (1 / 2) Kd.δ₂ * Real.exp Kd.δ₂) *
        ∑ j ∈ t, A j * Real.exp (-(Kd.δ₂ / 2) * d j) := by
  classical
  obtain ⟨hu, hf, hder⟩ := hc.link_bounds hi hr Kd.B₆_nonneg hs
  have hnorm := unitNorm_backgroundForm_sub_le (D := D) (Kd := Kd) (W := W) (U := U)
    (V := V) hu hf hder hB hP x
  let f (j : ι) (c : LBond D.toSeqDom) :=
    if D.lbondCentre c ∈ Z j ∧ ‖B c - P c‖ ≤ A j then B c - P c else 0
  have hsplit (c : LBond D.toSeqDom) : ‖(B - P) c‖ ≤ ∑ j ∈ t, ‖f j c‖ := by
    by_cases he : B c = P c
    · rw [Pi.sub_apply, he, sub_self, norm_zero]
      exact sum_nonneg fun _ _ ↦ norm_nonneg _
    obtain ⟨j, hj, hy⟩ := hb c he
    refine le_trans ?_ (single_le_sum (f := fun k ↦ ‖f k c‖) (fun _ _ ↦ norm_nonneg _) hj)
    simp only [f, ite_eq_left hy, Pi.sub_apply, le_refl]
  let M := fun (b : LBond D.toSeqDom → Mat) ↦ D.linkMoment Kd.δ₂ b x
  have hsum : M (B - P) ≤ ∑ j ∈ t, M (f j) := by
    unfold M linkMoment retainedComparisonMoment
    rw [sum_comm (s := t)]
    refine sum_le_sum fun c _ ↦ ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hsplit c) (Real.exp_pos _).le
  refine (hnorm.trans (mul_le_mul_of_nonneg_left hsum Kd.B₆_nonneg)).trans ?_
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun j hj ↦ ?_
  have hbound := retainedComparisonMoment_le_of_supported (D := D) (b := f j) Kd.δ₂_pos
    (hA j hj) hRM hR (fun c hc ↦ by simp [f, hc]) (fun c _ ↦ by
      unfold f
      split
      · exact ‹_ ∧ _›.2
      · exact (norm_zero).trans_le (hA j hj)) (hd j hj)
  exact (mul_le_mul_of_nonneg_left hbound Kd.B₆_nonneg).trans_eq (by ring)

end DomainSeq

end CoreLean.WilsonLoop
