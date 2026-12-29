module

public import CoreLean.WilsonLoop.Core.StageFrameLinksCentres
public import CoreLean.WilsonLoop.Core.StageFrameReadyRows
public import CoreLean.WilsonLoop.Core.ThirdConfigRows

/-!
# The logarithmic correction on common rows of a stage

## Main statements

* `exists_stageTransition` uses the two cells of a row to bound the logarithm of
  the base average divided by the average of the cut-off move.
* `StageCutoffCells` separates this case from a full move at the hole. The
  original `StageCells` suffices when the correction vanishes.
* `StageCutoffCells.hasStageRestriction` reconstructs the data in the new frame.

## Implementation notes

In Core `lem:stage-frame` (b) the displayed zero exponent away from the changed
bonds does not account for the cut-off in (c). We use the quotient from case
(4) of `prop:third-configuration` on common rows. The term enters the first
summand of `ω_X`, independently of the observation layer.

## References

Core `lem:stage-frame` (b)–(d), `prop:relative-average-order` (vi), `eq:link-data`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo LocalisedSetting SupportField SmallFieldBlocks SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {r : ℝ} {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT}
  [NeZero R] [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- The transition exponent of `lem:stage-frame` (b), in the orientation of
`eq:link-data`. The two configurations here are the two **averages**. -/
structure IsStageTransition (G : GaugeGroup N) {l : ℕ} (V W : Config N l)
    (b : Fin 4 × Site l) (E : Mat) (η : ℝ) : Prop where
  log_eq : E = bondRows V W b
  mem : E ∈ G.lieC
  norm_le : ‖E‖ ≤ η
  recover : expU (Complex.I • E) * W b.1 b.2 = V b.1 b.2

/-- Core `prop:relative-average-order` (vi) in `lem:stage-frame` (b).
The constants are uniform in the layer. Only the two cells are tested, with
the move measured in the local units of the given sequence. -/
theorem exists_stageTransition (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ K ≥ (1 : ℝ), ∀ {S : Scales}, S.L = L → 2 ≤ S.mT →
    ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R), 2 * S.L ≤ R * S.L ^ e →
    ∀ {X : Finset (Site S.size)} {U : GField G S.size} {α : ℝ}, 0 ≤ α → α ≤ c →
      restrict X U ∈ regularFields D X hG α →
    ∀ {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)},
      b ∈ S.bondsMeeting i hi (D.Ω i) → S.bondCells hi b ⊆ X →
    ∀ {A I : Form1 N S.size} {W : Config N S.size} {t : ℝ}, 0 ≤ t → t ≤ c →
      EqOnBondsIn (S.bondCells hi b) W (expMul (S.spacing 0 : ℂ) A U.toConfig) →
      (∀ d ∈ bondsIn (S.bondCells hi b), A d.1 d.2 ∈ G.lieC ∧
        D.spacingAt d.2 * ‖A d.1 d.2‖ ≤ c) →
      (∀ d ∈ bondsIn (S.bondCells hi b), I d.1 d.2 ∈ G.lieC ∧
        D.spacingAt d.2 * ‖I d.1 d.2‖ ≤ t) →
      IsStageTransition G (S.complexAverage i hi W)
        (S.complexAverage i hi (expMul (S.spacing 0 : ℂ) I W)) b
        (bondRows (S.complexAverage i hi W)
          (S.complexAverage i hi (expMul (S.spacing 0 : ℂ) I W)) b) (4 * K * t) := by
  obtain ⟨a, ha, K, hK, H⟩ := IsThirdRowComparison.exists_stage_average hr hG L
  obtain ⟨d, hd, hlog⟩ := exists_bondRows_mem_lieC G
  have hK₀ : 0 < K := by linarith
  let c := min a (min (1 / (2 * K)) (d / (2 * K)))
  have hca : c ≤ a := min_le_left _ _
  refine ⟨c, by unfold c; positivity, K, hK, ?_⟩
  intro S hL hm e he R D hR X U α hα hαc hU i hi b hb hx A I W t ht htc heq hA hI
  have h := (H hL hm D hR hα (hαc.trans hca) hU hb hx ht (htc.trans hca)
    heq (fun l hl ↦ ⟨(hA l hl).1, (hA l hl).2.trans hca⟩) hI).2.2
  have hs := (le_div_iff₀ (by positivity : 0 < 2 * K)).1
    (htc.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs' := (le_div_iff₀ (by positivity : 0 < 2 * K)).1
    (htc.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hu := (IsThirdRowFactor.one G (le_refl (0 : ℝ))).div h (by linarith)
  rw [one_mul, mul_inv_rev, inv_inv, zero_add] at hu
  rw [show 4 * K * t = 2 * (2 * (K * t)) by ring]
  obtain ⟨hm, hn, heq⟩ := hlog (V := S.complexAverage i hi W)
    (V₀ := S.complexAverage i hi (expMul (S.spacing 0 : ℂ) I W)) (b := b) hu.1 hu.2 (by linarith)
  exact ⟨rfl, hm, hn, heq⟩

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

variable {F : LayerValues (Matrix (Fin N) (Fin N) ℂ) C.toScales} {η : ℝ}

variable (h𝒳 hX hL 𝔫 Z W A B θ f z k g m F η) in
/-- Local tests for `lem:stage-frame` (b),(c). The exponent is unchanged on
the outer boundary and on cells missing the move. On a common row away from
the changed bonds the logarithm pays for the cut-off. A full hole row has
zero exponent and uses the relative gauge at its two ends. -/
def StageCutoffCells (hm : P.oldOrder n + m < n) : Prop :=
  ∀ i hi, ∀ b ∈ (setting).D'.layerBonds i hi, b ∈ C.bondsWithin i hi (setting).Y →
    if b ∈ (setting).boundaryBonds n domain i hi then
      F i b.1 b.2 = src hm i b.1 b.2 ∧
      ∀ x ∈ ({(C.cells i hi).centre b.2, (C.cells i hi).centre (b.2 + unit _ b.1)} :
        Finset (Site C.size)), g x * (setting).D.moveGauge (stageOuterForm k f) B.config x =
          z x * k x
    else
      (b ∈ (setting).D.layerBonds i hi ∧
        (∀ x ∈ ({(C.cells i hi).centre b.2, (C.cells i hi).centre (b.2 + unit _ b.1)} :
          Finset (Site C.size)), g x = k x) ∧
        ((F i b.1 b.2 = src hm i b.1 b.2 ∧
          ∀ d ∈ bondsIn (C.bondCells hi b), stageInnerForm θ k f d.1 d.2 = 0) ∨
        (src hm i b.1 b.2 = 0 ∧ IsStageTransition G (C.complexAverage i hi B.config)
          (C.complexAverage i hi innerMove) b (F i b.1 b.2) η))) ∨
      (F i b.1 b.2 = 0 ∧ src hm i b.1 b.2 = 0 ∧
        (∀ x ∈ ({(C.cells i hi).centre b.2, (C.cells i hi).centre (b.2 + unit _ b.1)} :
          Finset (Site C.size)), g x = z x * k x) ∧
        C.complexAverage i hi fullMove b.1 b.2 = C.complexAverage i hi innerMove b.1 b.2)

variable {hm : P.oldOrder n + m < n}

/-- The original cells of `lem:stage-frame` are the case of no correction. -/
theorem StageCells.stageCutoffCells
    (h : h𝒳.StageCells hX hL 𝔫 m Z W A B θ f z k g hm) :
    h𝒳.StageCutoffCells hX hL 𝔫 m Z W A B θ f z k g (src hm) 0 hm := by
  intro i hi b hb hy
  obtain ⟨hout, hin⟩ := h i hi b hb hy
  split_ifs with ht
  · exact ⟨rfl, hout ht⟩
  rcases hin ht with ⟨hd, hzero, hg⟩ | ⟨hz, hg, hcut⟩
  · exact .inl ⟨hd, hg, .inl ⟨rfl, hzero⟩⟩
  refine .inr ⟨hz, hz, hg, ?_⟩
  by_cases he : ∀ d ∈ bondsIn (C.bondCells hi b),
      stageInnerForm θ k f d.1 d.2 = stageOuterForm k f d.1 d.2
  · exact Scales.complexAverage_congr (fun d hd ↦ by rw [expMul, expMul, he d hd])
  push Not at he
  exact hcut he

namespace StageCutoffCells

variable (h : h𝒳.StageCutoffCells hX hL 𝔫 m Z W A B θ f z k g F η hm)
include h

/-- A changed exponent belongs to the complex Lie algebra, is small and
is supported on common rows (`lem:stage-frame` (b)). -/
theorem row {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (setting).D'.layerBonds i hi) (hy : b ∈ C.bondsWithin i hi (setting).Y) :
    F i b.1 b.2 = src hm i b.1 b.2 ∨
      b ∈ (setting).D.layerBonds i hi ∧ F i b.1 b.2 ∈ G.lieC ∧ ‖F i b.1 b.2‖ ≤ η := by
  have H := h i hi b hb hy
  split_ifs at H
  · exact .inl H.1
  rcases H with ⟨hd, -, ⟨he, -⟩ | ⟨-, ht⟩⟩ | ⟨he, hz, -⟩
  · exact .inl he
  · exact .inr ⟨hd, ht.mem, ht.norm_le⟩
  · exact .inl (he.trans hz.symm)

/-- The transition cost and the fine-row cost need only be maximised,
since the two row tests are alternatives in `lem:stage-frame` (b). -/
theorem isLinkExponent {s : ℝ} (hs : (setting).IsLinkExponent G (src hm) s) :
    (setting).IsLinkExponent G F (max s η) := by
  constructor
  · intro i hi b hb hy
    exact (h.row hb hy).elim (fun e ↦ e.symm ▸ hs.mem i hi b hb hy) (fun ht ↦ ht.2.1)
  · intro i hi b hb hy hn
    exact ((h.row hb hy).resolve_right fun ht ↦ hn ht.1).trans (hs.eq_zero i hi b hb hy hn)
  intro i hi b hb hy
  rcases h.row hb hy with he | ht
  · rw [he]
    exact (hs.norm_le i hi b hb hy).trans (le_max_left _ _)
  exact ht.2.2.trans (le_max_right _ _)

/-- At every observation site the transition contributes at most its
unweighted size to `e_E` in `lem:stage-frame` (d). -/
theorem dataNorm_le (hη : 0 ≤ η) {δ : ℝ} (hδ : 0 ≤ δ) (x : Site C.size) :
    (setting).dataNorm δ F x ≤ (setting).dataNorm δ (src hm) x + η := by
  refine (dataNorm_le_iff (add_nonneg dataNorm_nonneg hη)).2 fun i hi b hb hy ↦ ?_
  rcases h.row hb hy with he | ht
  · rw [he]
    exact ((dataNorm_le_iff dataNorm_nonneg).1 le_rfl i hi b hb hy).trans
      (le_add_of_nonneg_right hη)
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hδ)
      (DomainSeq.siteDist_nonneg _ _ _)))).trans
        (ht.2.2.trans (le_add_of_nonneg_left dataNorm_nonneg))

/-- Apply the transition identity only on the common row. Both other
rows use the relative move of `lem:stage-frame` (c). -/
theorem isStageLinkData
    (ha : ∀ l ∈ ({m, m + 1} : Finset ℕ), ∀ i hi, ∀ b ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 l i hi,
      b ∈ C.bondsWithin i hi (ℓ.componentSupport X) →
      (h𝒳 X hX).pairLabelData hL 𝔫 Z W A l i b.1 b.2 =
        C.complexAverage i hi ((h𝒳 X hX).pairLabelConfig hL 𝔫 Z W A l) b.1 b.2)
    (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) current
      ((expMul (C.spacing 0 : ℂ) f nextCfg).gauge z))
    (hframe : EqOnBondsIn (setting).Y nextCfg (B.config.gauge k))
    (hblocks : (setting).D'.ContainsLayerBlocks (setting).Y) :
    (setting).IsStageLinkData n domain (stageLinkArgument B (stageInnerForm θ k f)
      (stageOuterForm k f) F) g (C.complexAverages current) := by
  intro i hi b hb hy
  have H := h i hi b hb hy
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hy
  have hsub := hblocks i hi b hb h₁ h₂
  have hk : EqOnBondsIn (C.bondCells hi b) nextCfg (B.config.gauge k) :=
    fun d hd ↦ hframe d (bondsIn_mono hsub hd)
  have hrel : EqOnBondsIn (C.bondCells hi b) current
      ((expMul (C.spacing 0 : ℂ) f nextCfg).gauge z) :=
    fun d hd ↦ hc d (bondsIn_mono (hsub.trans (sdiff_subset.trans stageFrameDomain_subset)) hd)
  rw [Scales.complexAverages_of_le _ hi]
  simp only [stageLinkArgument]
  split_ifs at H ⊢
  · rw [stageFrame_boundary_average (setting).D hrel hk H.2,
      Scales.complexAverage_gauge, Config.gauge]
    rfl
  rcases H with ⟨hb', hg, hh⟩ | ⟨hz, -, hg, hcut⟩
  · rw [hg _ (mem_insert_self ..), hg _ (mem_insert_of_mem (mem_singleton_self _)),
      stageCommonRow hm hb' hb hy hk (fun l hl hd ↦ ha l hl i hi b hd
        (Scales.bondsWithin_mono (h𝒳.stageFrameSupport_subset_componentSupport hX) hy))]
    rcases hh with ⟨he, hz⟩ | ⟨hz, ht⟩
    · have hu : EqOnBondsIn (C.bondCells hi b) innerMove B.config := fun d hd ↦ by
        rw [expMul, hz d hd, smul_zero, expU_zero, one_mul]
      rw [he, Scales.complexAverage_congr hu]
    rw [ht.recover, hz, smul_zero, expU_zero, one_mul]
  rw [hz, smul_zero, expU_zero, one_mul, ← hcut,
    stageFrame_hole_average (A := stageOuterForm k f) hrel hk (fun _ _ ↦ rfl) hg,
    Scales.complexAverage_gauge, Config.gauge]
  rfl

end StageCutoffCells

local notation "parent" => stageFrameSetting h𝒳 (StageNumbers.toBoundaryParams 𝔫) hL hX (m + 1)

/-- Restriction with the corrected exponent (`lem:stage-frame` (d)).
The real comparison is the conclusion of `exists_stageRealData_le`. -/
theorem StageCutoffCells.hasStageRestriction {ν : FlowNumbers} {z' u : Site C.size → GLN}
    {T : MinimiserCentre G C.toScales} {U : GField G C.size}
    {g₀ : Site C.size → G.carrier} {a b d t ϑf ϑ s : ℝ}
    (h : h𝒳.StageCutoffCells hX hL 𝔫 m Z W A B θ f z k (fun y ↦ z' y * u y * k y) F η hm)
    (ha : ∀ l ∈ ({m, m + 1} : Finset ℕ), ∀ i hi, ∀ l' ∈ (h𝒳 X hX).stageDataBonds hL 𝔫 l i hi,
      (h𝒳 X hX).pairLabelData hL 𝔫 Z W A l i l'.1 l'.2 =
        C.complexAverage i hi ((h𝒳 X hX).pairLabelConfig hL 𝔫 Z W A l) l'.1 l'.2)
    (hc : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) current
      ((expMul (C.spacing 0 : ℂ) f nextCfg).gauge z))
    (hframe : EqOnBondsIn (parent).Y nextCfg (B.config.gauge k))
    (hcol : (setting).D'.HasCollar (setting).Y)
    (hwidth : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc)
    (hT : (setting).D'.IsRegularCentre 𝔫.cubeTest.hr 𝔫.cubeTest.hG (setting).Y ν.a₀v ν.a₁v T)
    (hradius : ν.radius ≤ T.radius) (hbound : T.bound = ν.bound)
    (ht : 0 ≤ t) (hδ : t ≤ (exists_hasStageRestriction G).choose) (hf : 2 * t ≤ ϑf)
    (hreal : ∀ i hi, ∀ l ∈ (setting).D'.layerBonds i hi, l ∈ C.bondsWithin i hi (setting).Y →
      ‖(((stageRealData T g₀ i l.1 l.2 : GLN) *
        (Data.averages 𝔫.cubeTest.hr ((restrict (setting).X U).extend 1) i l.1 l.2 : GLN)⁻¹ :
          GLN) : Mat) - 1‖ ≤ t)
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
      (stageLinkArgument B (stageInnerForm θ k f) (stageOuterForm k f) F)
      current (fun y ↦ z' y * u y * k y) := by
  have h₁ : (setting).Y ⊆ (parent).Y := stageFrameSupport_mono (Nat.le_succ m)
  exact (exists_hasStageRestriction G).choose_spec.2 hT hradius hbound ht hδ hf hreal
    hz hu hk ha₀ hb₀ hd₀ hs (h.isStageLinkData (fun l hl i hi d hd _ ↦ ha l hl i hi d hd) hc
      (fun l hl ↦ hframe l (bondsIn_mono h₁ hl)) (hcol.containsLayerBlocks hwidth)) hmin

/-- Include the transition rows with `ω_X` in `lem:stage-frame` (ii). The
factor two for the product and the number of links are already included.
Here `t` is the strip bound before decay and `H` includes the logarithm
constant. No distance from the observation site to the hole is needed. -/
theorem stageTransition_le_stageFrameOmega {P : ROperationParams}
    {K H δ₂ δ t v q : ℝ} (hδ₂ : 0 ≤ δ₂) (ht : 0 ≤ t) (hv : 0 ≤ v) (hq : 0 ≤ q)
    (hH : 0 ≤ H) (hK : 2 * H ≤ K) :
    2 * (P.depth + 1) * (H * (t *
      Real.exp (-(δ₂ / 4) * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ)))) ≤
      stageFrameOmega C P n K δ₂ δ t v q := by
  have hL : (1 : ℝ) ≤ C.L := by exact_mod_cast C.L_pos
  have he : Real.exp (-(δ₂ / 4) * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ)) ≤
      Real.exp (-(δ₂ * (C.M * C.R (P.oldOrder n + 1) : ℝ)) / 4) := by
    apply Real.exp_le_exp.2
    have h : 0 ≤ δ₂ * (C.M * C.R (P.oldOrder n + 1) : ℝ) := by positivity
    linarith only [le_mul_of_one_le_left h hL]
  rw [mul_comm t, ← mul_assoc, mul_right_comm (2 : ℝ)]
  unfold stageFrameOmega
  refine mul_le_mul (mul_le_mul_of_nonneg_right hK (by positivity)) ?_
    (by positivity) (by have := (by positivity : 0 ≤ 2 * H).trans hK; positivity)
  unfold stageStripError
  exact (mul_le_mul_of_nonneg_right he ht).trans
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity)))

end Label.AreSmallOld

end CoreLean.WilsonLoop
