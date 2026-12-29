module

public import CoreLean.WilsonLoop.Core.ChainFarLastLink
public import CoreLean.WilsonLoop.Core.ChainFarStepPair
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined
public import CoreLean.WilsonLoop.Core.RootBaseField

/-!
# The common base in the comparison with the plain chain

## Main definitions

* `Comparison.ofMoves` uses the two background fields at the same regular datum.
* `Comparison.Bounds` records the estimates used both here and at the next outer bond.

## Main statements

`Comparison.exists_bounds` gives uniform constants for all the links. The input on
each datum is a bound on the exponents on the layers, before taking logarithms.

## References

Core `lem:chain-far`, “The links as moved minimisers”, `eq:link-difference`,
`eq:gauged-difference`, `eq:background-bounds`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ChainFar.Comparison

open DomainSeq RetainedVariational SequenceIndex PairConcrete WalkLocal LatticeKappa

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e R : ℕ} {he : e ≤ S.mT} [NeZero R]
  {D : DomainSeq S e he R}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- Estimates at the output of a link in Core `lem:chain-far`. Both fields have size
at most `m` in the block norm, so they can be used in smaller units on any patch. -/
structure Bounds (a : Comparison G S) (D : DomainSeq S e he R) (Q : Numbers) (m : ℝ) : Prop where
  small : ‖layerRows (a.actual.toLayer D) (a.regular.toLayer D)‖ ≤ Q.radius
  smallp : ‖layerRows (a.plain.toLayer D) (a.regular.toLayer D)‖ ≤ Q.radius
  inverse : ∀ c, ‖((a.regular.toLayer D c)⁻¹ : GLN).val‖ ≤ 1
  near : ∀ c, ‖((a.actual.toLayer D c * (a.regular.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 2
  nearp : ∀ c, ‖((a.plain.toLayer D c * (a.regular.toLayer D c)⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 2
  field : ∀ Y, D.InBlockDisc G Y m a.K
  fieldp : ∀ Y, D.InBlockDisc G Y m a.P
  unit : ∀ x, unitNorm a.base.toConfig a.K (D.spacingAt x) x ≤ 2 * m
  unitp : ∀ x, unitNorm a.base.toConfig a.P (D.spacingAt x) x ≤ 2 * m
  gauge : ∀ x, ‖(D.moveGauge a.K a.base.toConfig x : Mat) - 1‖ ≤ 1 / 4
  gaugep : ∀ x, ‖(D.moveGauge a.P a.base.toConfig x : Mat) - 1‖ ≤ 1 / 4
  response : ∀ x, a.error D x ≤ Q.response * D.linkMoment Q.δ₂ (a.rows D) x

variable [NeZero N]

/-- The comparison at a common base `(V,U)` in Core `lem:chain-far`. Use the data
after undoing the box rotation and extending by the regular datum off the support. -/
def ofMoves (D : DomainSeq S e he R) (hG : G.LieInput) (W : Finset (Site S.size))
    (V : Data G S) (U : GField G S.size) (r B₆ : ℝ) (B P : ComplexData N S)
    (H : Form1 N S.size) (g : Site S.size → GLN) (Uref : Config N S.size)
    (X : Finset (Site S.size)) : Comparison G S where
  base := U
  K := D.complexAxialForm hG W V U r B₆ (B.toLayer D)
  P := D.complexAxialForm hG W V U r B₆ (P.toLayer D)
  actual := B
  plain := P
  regular := V.toComplex
  F := H
  gauge := g
  reference := Uref
  sites := X

variable {W : Finset (Site S.size)} {hG : G.LieInput} {V : Data G S} {U : GField G S.size}
  {r a₀ B₆ η : ℝ}

private theorem field_bounds (h : D.IsSupportBackgroundBase hG W a₀ V U r B₆)
    (hc : 0 ≤ B₆) (hr : η ≤ r) {B : LBond D.toSeqDom → Mat}
    (hb : B ∈ rowPolydiscC G _ η) :
    (∀ Y, D.InBlockDisc G Y (B₆ * η) (D.backgroundForm hG W V U r B₆ B)) ∧
    ∀ x, unitNorm U.toConfig (D.backgroundForm hG W V U r B₆ B) (D.spacingAt x) x ≤
      2 * (B₆ * η) := by
  have hb' := rowPolydiscC_mono hr hb
  have hl := mul_le_mul_of_nonneg_left hb.2 hc
  exact ⟨fun _ b _ ↦ ⟨h.backgroundForm_mem_lieC hb' _ _,
    (h.spacingAt_mul_norm_backgroundForm_le hb' _ _).trans hl⟩,
    fun x ↦ (h.unitNorm_backgroundForm_le hb' (D.spacingAt_pos x) le_rfl).trans
      (mul_le_mul_of_nonneg_left hl (by norm_num))⟩

/-- **Common constants for the response and both small gauges**, Core `lem:chain-far`.
The regularity test is on the support only. The collar suffices even at points of
blocks outside the support, where the layer is zero. -/
theorem exists_bounds [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ ρ C : ℝ, 0 < ρ ∧ 0 < C ∧ ∀ {S : Scales}, S.L = L →
      ∀ {e R : ℕ} {he : e ≤ S.mT} [NeZero R] (D : DomainSeq S e he R)
        (W : Finset (Site S.size)) (V : Data G S) (U : GField G S.size)
        (Kd : BackgroundFieldNumbers) (Q : Numbers) {F F₀} {r₀ r a₅ βb a₀ η : ℝ},
      D.HasCollar W → SupportField.restrict W U ∈ regularFields D W hG ρ →
      D.IsSupportBackgroundBase hG W a₀ V U r Kd.B₆ →
      IsInnerLandauChart hG a₅ D.toSeqDom (S.toTorus W)
        (U.toConfig.cast D.size_eq_N0) (V.toLayer D) F F₀ r₀ →
      RetainedSupportedInnerBackgroundAt (S := D.toSeqDom) hG (S.toTorus W)
        (U.toConfig.cast D.size_eq_N0) (V.toLayer D) F F₀ r₀ Kd.δ₂ βb Kd.B₆ Kd.B₆' →
      r < r₀ → Kd.B₆ * r ≤ a₅ → Q.δ₂ = Kd.δ₂ → (1 + 16 * C) * Kd.B₆ ≤ Q.response →
      0 ≤ η → η ≤ r → η ≤ Q.radius → Real.exp η ≤ 3 / 2 → Kd.B₆ * η ≤ ρ / 4 →
      ∀ {B P : ComplexData N S},
      (∀ j hj, G.IsMoveOn (D.layerBonds j hj) (V.toComplex j) η (B j)) →
      (∀ j hj, G.IsMoveOn (D.layerBonds j hj) (V.toComplex j) η (P j)) →
      ∀ H g Uref X, (ofMoves D hG W V U r Kd.B₆ B P H g Uref X).Bounds D Q (Kd.B₆ * η) := by
  obtain ⟨ρ, C, hρ, hC, hg⟩ := exists_linkError_le hG L
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro S hS e R he _ D W V U Kd Q F F₀ r₀ r a₅ βb a₀ η hw hU h hc hi hr hs hδ hq
    hη hηr hηq hexp hsmall B P hB hP H g Uref X
  have hlog : η < Real.log 2 := (Real.lt_log_iff_exp_lt (by norm_num)).2 (by linarith)
  have hb := ComplexData.layerRows_toLayer_mem_rowPolydiscC hη hlog hB
  have hp := ComplexData.layerRows_toLayer_mem_rowPolydiscC hη hlog hP
  obtain ⟨bk, uk⟩ := field_bounds h Kd.B₆_nonneg hηr hb
  obtain ⟨bp, up⟩ := field_bounds h Kd.B₆_nonneg hηr hp
  obtain ⟨hu, hf, hd⟩ := hc.link_bounds hi hr Kd.B₆_nonneg hs
  have hm := unitNorm_backgroundForm_sub_le (D := D) (Kd := Kd) hu hf hd
    (rowPolydiscC_mono hηr hb) (rowPolydiscC_mono hηr hp)
  have joint (x : Site S.size) := hg hS D U _ _ x (D.mem_blockSites_blockPoint x)
    (hw.plaqDev_le_of_mem_regularFields hU _ (D.mem_blockSites_blockPoint x)
      (sc_eq_of_mem_blockSites (D.mem_blockSites_blockPoint x)))
    ((bk _).mono hsmall) ((bp _).mono hsmall) Kd.B₆_nonneg (fun z _ ↦ hm z)
  refine ⟨hb.2.trans hηq, hp.2.trans hηq, ?_, ?_, ?_, bk, bp, uk, up,
    fun x ↦ (joint x).1, fun x ↦ (joint x).2.1, ?_⟩
  · intro c
    exact (isU_of_mem (V c.scale c.1.2.2 (D.lbondSite c)).property).inv.norm_le_one
  · exact fun c ↦ (ComplexData.norm_toLayer_mul_inv_sub_one_le hB c).trans (by linarith)
  · exact fun c ↦ (ComplexData.norm_toLayer_mul_inv_sub_one_le hP c).trans (by linarith)
  · intro x
    rw [hδ]
    exact (joint x).2.2.trans
      (mul_le_mul_of_nonneg_right hq (retainedComparisonMoment_nonneg _ _ _ _ _))

end CoreLean.WilsonLoop.ChainFar.Comparison

namespace CoreLean.WilsonLoop.DomainSeq

open Blocks Finset SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e R k M : ℕ} {he : e ≤ S.mT}
  {hk : k ≤ S.mT} [NeZero R] [NeZero M] {D : DomainSeq S e he R} {D₀ : DomainSeq S k hk M}
  {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)} {r : ℝ}

/-- The determining blocks read by the outer datum in Core `lem:chain-far`. -/
def outerBlocks (D : DomainSeq S e he R) (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) :=
  (S.bondCells hj b).biUnion fun x ↦ D.blockSites (D.blockPoint x)

/-- Every block meeting the two cells is retained whole, Core `lem:chain-far`. -/
theorem isBlockUnion_outerBlocks : D.IsBlockUnion (D.outerBlocks hj b) := by
  intro z hz
  obtain ⟨x, hx, hz⟩ := mem_biUnion.1 hz
  refine Subset.trans ?_ (subset_biUnion_of_mem (fun y ↦ D.blockSites (D.blockPoint y)) hx)
  have h {i : ℕ} (hi : i ≤ S.k) (heq : i = (D.blockPoint x).val.1) :
      (S.cells i hi).sites ((S.cells i hi).cubeOf z) ⊆ D.blockSites (D.blockPoint x) := by
    subst i
    rw [CubeGrid.mem_sites.1 hz]
    exact Subset.rfl
  exact h _ (sc_eq_of_mem_blockSites hz)

/-- A uniform width in the common distance for the outer average of `lem:chain-far`.
Only the layer at sites of the two cells needs to be compared. -/
theorem siteDist_le_of_mem_outerBlocks (hM : 3 * S.L ≤ M * S.L ^ k)
    (hΩ : S.bondCells hj b ⊆ D.Ω j)
    (hsc : ∀ x ∈ S.bondCells hj b, D.toDomSeq.sc x ≤ D₀.toDomSeq.sc x)
    {z : Site S.size} (hz : z ∈ D.outerBlocks hj b) :
    D₀.siteDist ((S.cells j hj).centre b.2) z ≤ 12 * S.L := by
  obtain ⟨x, hx, hz⟩ := mem_biUnion.1 hz
  have hp := D.mem_blockSites_blockPoint x
  have hle := Nat.pow_le_pow_right S.L_pos (hsc x hx)
  have h₁ : dinf x ((S.cells j hj).centre b.2) ≤ 2 * S.L ^ D₀.toDomSeq.sc x := by
    have h := Nat.pow_le_pow_right S.L_pos
      ((D.toDomSeq.mem_iff x j).1 (D.mem_toDomSeq_Ω.2 (hΩ hx)))
    have := S.dinf_centre_le_of_mem_bondCells hx (Or.inl rfl)
    omega
  have h₂ : dinf x z ≤ 1 * S.L ^ D₀.toDomSeq.sc x := by
    have h := CubeGrid.dinf_le_side_sub_one_of_mem_sites hp hz
    change dinf x z ≤ S.L ^ (D.blockPoint x).val.1 - 1 at h
    rw [← sc_eq_of_mem_blockSites hp] at h
    omega
  refine (D₀.siteDist_triangle _ x _).trans ?_
  rw [D₀.siteDist_comm _ x]
  exact (add_le_add (D₀.siteDist_le_of_dinf_le hM h₁)
    (D₀.siteDist_le_of_dinf_le (by omega) h₂)).trans_eq (by ring)

omit [NeZero M] in
/-- Plaquette tests for the outer datum from the preceding base on a patch.
A larger previous layer gives the required bound also at the current scale,
Core `lem:chain-far`, “The differences of the data”. -/
theorem outerPatch_of_plaqDevLE {U : GField G S.size} {W : Finset (Site S.size)}
    (hr : 0 ≤ r) (hU : D₀.PlaqDevLE W r U) (hW : D.outerBlocks hj b ⊆ W)
    (hΩ : S.bondCells hj b ⊆ D.Ω j)
    (hsc : ∀ x ∈ D.outerBlocks hj b, D.toDomSeq.sc x ≤ D₀.toDomSeq.sc x) :
    D.OuterPatch hj b (D.outerBlocks hj b) U r := by
  have blocks (x) (hx : x ∈ S.bondCells hj b) :
      D.blockSites (D.blockPoint x) ⊆ D.outerBlocks hj b :=
    subset_biUnion_of_mem (fun y ↦ D.blockSites (D.blockPoint y)) hx
  have cells : S.bondCells hj b ⊆ D.outerBlocks hj b :=
    fun x hx ↦ blocks x hx (D.mem_blockSites_blockPoint x)
  have sub {Y : Finset (Site S.size)} (hy : Y ⊆ D.outerBlocks hj b)
      {i : ℕ} (hi : ∀ z ∈ Y, i ≤ D.toDomSeq.sc z) : Y ⊆ W ∩ D₀.Ω i :=
    subset_inter (hy.trans hW) fun z hz ↦ D₀.mem_toDomSeq_Ω.1
      ((D₀.toDomSeq.mem_iff z i).2 ((hi z hz).trans (hsc z (hy hz))))
  refine ⟨blocks, hΩ, (Scales.plaqLeOnBlocks_iff_forall_mem_plaquettesIn hr).2 ?_, ?_⟩
  · exact fun q hq ↦ hU j hj q (plaquettesIn_mono (sub cells fun z hz ↦
      (D.toDomSeq.mem_iff z j).1 (D.mem_toDomSeq_Ω.2 (hΩ hz))) hq)
  · exact fun x hx q hq ↦ hU _ (D.toDomSeq.sc_le x) q (plaquettesIn_mono
      (sub (blocks x hx) fun z hz ↦ le_of_eq ((sc_eq_of_mem_blockSites
        (D.mem_blockSites_blockPoint x)).trans (sc_eq_of_mem_blockSites hz).symm)) hq)

end CoreLean.WilsonLoop.DomainSeq

namespace CoreLean.WilsonLoop.ChainFar

open DomainSeq SequenceIndex AverageHolo Transports RetainedSmallField.SignedPerm

variable {N : ℕ} {G : GaugeGroup N} {S : Scales} {e e' k R R' M : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} {hk : k ≤ S.mT} [NeZero R] [NeZero R'] [NeZero M]
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {D₀ : DomainSeq S k hk M}
  {a : Comparison G S} {Q : Numbers} {m r l : ℝ}
  {j : ℕ} {hj : j ≤ S.k} {b : Fin 4 × Site (S.cellNum j)}
  {I Ip B Bp : ComplexData N S} {W Wp : Config N S.size} {H F : Form1 N S.size}

local notation "Y" => D.outerBlocks hj b
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- On an outer bond, replacing either input of the gauged move on the
determining blocks suffices for the datum in Core `lem:chain-far`. -/
private theorem outer_eq (hb : b ∉ D.layerBonds j hj)
    (h : B j b.1 b.2 = D.linkData I H W j b.1 b.2)
    (hs : S.bondCells hj b ⊆ Y) (hw : EqOnBondsIn Y W Wp) (hf : EqOnBondsIn Y H F) :
    B j b.1 b.2 = D.linkData 1 F Wp j b.1 b.2 := by
  rw [h, linkData_of_notMem hj hb, linkData_of_notMem hj hb]
  exact Scales.complexAverage_congr fun _ ht ↦
    D.gaugedMove_congr isBlockUnion_outerBlocks hw hf (bondsIn_mono hs ht)

/-- At link 3 both preceding configurations are the same move, with no change
of gauge, Core `lem:chain-far`. The agreement is needed only on the patch. -/
theorem outerModels_initial {U : GField G S.size} {A : Form1 N S.size}
    (hb : b ∉ D.layerBonds j hj) (hr : 0 ≤ r)
    (h : B j b.1 b.2 = D.linkData I H W j b.1 b.2)
    (hp : Bp j b.1 b.2 = D.linkData Ip 0 W j b.1 b.2)
    (patch : D.OuterPatch hj b Y U r) (ha : D.InBlockDisc G Y (r / 2) A)
    (hh : D.InBlockDisc G Y r F)
    (hw : EqOnBondsIn Y W (expMul (S.spacing 0 : ℂ) A U.toConfig))
    (hf : EqOnBondsIn Y H F) :
    Nonempty (OuterModels D G r l hj b Y B Bp F 0) := by
  have h₁ : EqOnBondsIn Y W
      ((moveC U.toConfig ((S.spacing 0 : ℂ) • A)).gauge 1) := by
    simpa only [expMul_eq_moveC, Config.gauge_one] using hw
  have ho : AdF1 1 F = F := funext₂ fun _ _ ↦ by simp only [AdF1, Pi.one_apply, Ad_one]
  exact ⟨{ base := U
           A := A
           P := A
           w := 1
           v := 1
           patch := patch
           smallA := ha.mono (half_le_self hr)
           smallP := ha
           smallH := hh
           smallw := by intros; simp
           smallv := by intros; simp
           before := Previous.initial _ _ _ _ _
           actual := outer_eq hb h patch.subset h₁ (ho.symm ▸ hf)
           plain := outer_eq hb hp patch.subset h₁ (fun _ _ ↦ rfl) }⟩

/-- At links 2 and 1 the preceding comparison supplies the small fields and
gauges, and the error bound, Core `lem:chain-far`. The form of this link is
tested after removing the preceding axial gauge. -/
theorem Comparison.Bounds.outerModels [NeZero N] (ha : a.Bounds D' Q m)
    (hb : b ∉ D.layerBonds j hj) (hr : 0 ≤ r) (hl : 1 ≤ l) (hm : l * m ≤ r / 2)
    (h : B j b.1 b.2 = D.linkData I H W j b.1 b.2)
    (hp : Bp j b.1 b.2 = D.linkData Ip 0 Wp j b.1 b.2)
    (patch : D.OuterPatch hj b Y a.base r) (hh : D.InBlockDisc G Y r F)
    (hs : ∀ x ∈ Y, D.spacingAt x ≤ l * D'.spacingAt x)
    (hw : EqOnBondsIn Y W (D'.gaugedMove a.K a.base.toConfig))
    (hwp : EqOnBondsIn Y Wp (D'.gaugedMove a.P a.base.toConfig))
    (hf : EqOnBondsIn Y H (AdF1 (D'.moveGauge a.K a.base.toConfig) F)) :
    Nonempty (OuterModels D G r l hj b Y B Bp F (a.error D')) := by
  have small {A} (ht : D'.InBlockDisc G Y m A) : D.InBlockDisc G Y (r / 2) A := by
    intro c hc
    refine ⟨(ht c hc).1, (mul_le_mul_of_nonneg_right (hs _ (mem_bondsIn.1 hc).1)
      (norm_nonneg _)).trans ?_⟩
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ht c hc).2 (zero_le_one.trans hl)).trans hm
  rw [gaugedMove_eq_gauge] at hw hwp
  exact ⟨{ base := a.base
           A := a.K
           P := a.P
           w := D'.moveGauge a.K a.base.toConfig
           v := D'.moveGauge a.P a.base.toConfig
           patch := patch
           smallA := (small (ha.field Y)).mono (half_le_self hr)
           smallP := small (ha.fieldp Y)
           smallH := hh
           smallw := fun x _ ↦ ha.gauge x
           smallv := fun x _ ↦ ha.gaugep x
           before := Previous.of_linkError hl hs
           actual := outer_eq hb h patch.subset hw hf
           plain := outer_eq hb hp patch.subset hwp (fun _ _ ↦ rfl) }⟩

variable {d d' T T' : ℕ} {hd : d ≤ S.mT} {hd' : d' ≤ S.mT}
  {𝔖 : LocalisedSetting hd T hd' T'} {Z : Finset (Site S.size)}
  {prev : Site S.size → ℝ} {β : ℝ}

/-- Local tests at one outer bond of Core `lem:chain-far`. The model is obtained
from `outerModels_initial` or `Comparison.Bounds.outerModels`. -/
structure Comparison.Patch (a : Comparison G S) (D₀ : DomainSeq S k hk M)
    (D : DomainSeq S e he R) (𝔖 : LocalisedSetting hd T hd' T') (prev : Site S.size → ℝ)
    (r l : ℝ) (hj : j ≤ S.k) (b : Fin 4 × Site (S.cellNum j)) : Prop where
  layers : ∀ x ∈ S.bondCells hj b, D.toDomSeq.sc x ≤ D₀.toDomSeq.sc x
  sites : ∀ x ∈ D.outerBlocks hj b, x ∈ a.sites ∧ D.spacingAt x ≤ l * 𝔖.D.spacingAt x ∧
    ∀ E : Matrix (Fin N) (Fin N) ℂ, ‖Ad (a.gauge x) E‖ ≤ 16 * ‖E‖
  model : Nonempty (OuterModels D G r l hj b (D.outerBlocks hj b) a.actual a.plain
    (AdF1 a.gauge a.F) prev)

/-- **The hypotheses of a comparison step** from the common base bounds and
the local representatives of the outer averages, Core `lem:chain-far`. The
agreement with the prescribed data must hold on the whole layer away from
`Z`, including the bottom layer outside the support of the minimiser. -/
theorem Comparison.Bounds.fits (ha : a.Bounds D' Q m)
    (hw : 3 * S.L ≤ M * S.L ^ k) (hw' : 12 * (S.L : ℝ) ≤ Q.width)
    (h : ∀ c, D'.lbondCentre c ∉ Z →
      a.actual.toLayer D' c = (D.linkData I H W).toLayer D' c)
    (hp : ∀ c, D'.lbondCentre c ∉ Z →
      a.plain.toLayer D' c = (D.linkData Ip 0 Wp).toLayer D' c)
    (hf : 𝔖.UnitDecaysFrom D₀ a.sites Z β (Q.δ₅ / 2) Q.KH a.reference a.F)
    (ho : ∀ c, D'.lbondCentre c ∉ Z →
      (c.1.2.2, D'.lbondSite c) ∉ D.layerBonds c.scale c.2.1 →
      a.Patch D₀ D 𝔖 prev r l c.2.1 (c.1.2.2, D'.lbondSite c)) :
    a.Fits D' Q D₀ Z D 𝔖 I Ip H W Wp prev β r l := by
  refine ⟨⟨h, hp, ha.small, ha.smallp, ?_⟩, hf, ha.response⟩
  intro c hz hb
  obtain ⟨hsc, hy, ⟨model⟩⟩ := ho c hz hb
  exact ⟨ha.inverse c, ha.near c, ha.nearp c, _, fun x hx ↦ (hy x hx).1,
    fun _ hx ↦ (siteDist_le_of_mem_outerBlocks hw model.patch.layer hsc hx).trans hw',
    fun x hx ↦ (hy x hx).2.1, fun x hx ↦ (hy x hx).2.2, ⟨model⟩⟩

/-- **The step for the supported prescriptions** of Core `def:chain-pair` and
`def:plain-chain`, after passage to the common base of `lem:chain-far`. On the
complement of the support the two data agree with the common centre. Hence the
difference vanishes there even on outer bonds. Only supported outer bonds
require a patch. -/
theorem Comparison.Bounds.isStep_of_supported [NeZero N] (ha : a.Bounds D' Q m)
    {X : Finset (Site S.size)} (hG : G.LieInput) (hr : 0 < r)
    (hc : HasOuterAverageChart G S.L r) (hl : 1 ≤ l) (hav : outerDataConst r * l ≤ Q.Cav)
    (hm : 2 ≤ S.mT) (hw : 3 * S.L ≤ M * S.L ^ k) (hw' : 12 * (S.L : ℝ) ≤ Q.width)
    (hD : ∀ j, D'.Ω j ⊆ D₀.Ω j) (hL : S.L ≤ R' * S.L ^ e')
    (hsep : summationR1 S.L (1 / 2) (Q.rate / 8) ≤ ((R' * S.L ^ e' : ℕ) : ℝ))
    (h : ∀ i hi, ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∉ Z →
      a.actual i b.1 b.2 =
        ComplexData.piecewise (fun j hj ↦ S.bondsWithin j hj X)
          (D.linkData I H W) a.regular i b.1 b.2)
    (hp : a.plain = ComplexData.piecewise (fun j hj ↦ S.bondsWithin j hj X)
      (D.linkData Ip 0 Wp) a.regular)
    (hi : ∀ i (hi : i ≤ S.k) (b : Fin 4 × Site (S.cellNum i)),
      (S.cells i hi).centre b.2 ∉ Z → I i b.1 b.2 = Ip i b.1 b.2)
    (hf : 𝔖.UnitDecaysFrom D₀ a.sites Z β (Q.δ₅ / 2) Q.KH a.reference a.F)
    (ho : ∀ i hi, ∀ b ∈ D'.layerBonds i hi, (S.cells i hi).centre b.2 ∉ Z →
      b ∈ S.bondsWithin i hi X → b ∉ D.layerBonds i hi → a.Patch D₀ D 𝔖 prev r l hi b) :
    IsStep Q (Source.ofSeq D₀ ↑Z) D' (a.rows D') prev (a.error D') (a.size 𝔖) := by
  refine ⟨siteDist_le_of_Ω_subset hD, hL, hsep, ?_, ha.response⟩
  intro c
  by_cases hz : D'.lbondCentre c ∈ Z
  · refine .inr (.inl ⟨hz, ?_⟩)
    rw [two_mul, Comparison.rows, rowDifference, Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm _ c).trans ha.small)
      ((norm_le_pi_norm _ c).trans ha.smallp))
  have hb := D'.mem_layerBonds_lbondSite c
  have vanish (heq : a.actual.toLayer D' c = a.plain.toLayer D' c) : a.rows D' c = 0 := by
    simp only [Comparison.rows, rowDifference, Pi.sub_apply, layerRows, heq, sub_self]
  have heq := h _ c.2.1 _ hb hz
  have plain (i) (b : Fin 4 × Site (S.cellNum i)) :=
    congrFun₂ (congrFun hp i) b.1 b.2
  have heqp := plain c.1.1 (c.1.2.2, D'.lbondSite c)
  by_cases hx : (c.1.2.2, D'.lbondSite c) ∈ S.bondsWithin c.scale c.2.1 X
  swap
  · left
    apply vanish
    exact heq.trans ((ComplexData.piecewise_apply_of_notMem c.2.1 hx).trans
      (heqp.trans (ComplexData.piecewise_apply_of_notMem c.2.1 hx)).symm)
  by_cases hd : (c.1.2.2, D'.lbondSite c) ∈ D.layerBonds c.scale c.2.1
  · left
    apply vanish
    have h₁ := heq.trans (ComplexData.piecewise_apply_of_mem c.2.1 hx)
    have h₂ := heqp.trans (ComplexData.piecewise_apply_of_mem c.2.1 hx)
    exact (h₁.trans (linkData_of_mem c.2.1 hd)).trans
      ((hi _ c.2.1 (c.1.2.2, D'.lbondSite c) hz).trans (h₂.trans (linkData_of_mem c.2.1 hd)).symm)
  obtain ⟨hsc, hy, ⟨model⟩⟩ := ho _ _ _ hb hz hx hd
  refine .inr (.inr ⟨↑(D.outerBlocks c.2.1 (c.1.2.2, D'.lbondSite c)), ?_, ?_, ?_⟩)
  · exact fun _ hy ↦ (siteDist_le_of_mem_outerBlocks hw model.patch.layer hsc hy).trans hw'
  · exact fun x hx t _ ht ↦ move_decay hf (hy x hx).1 (hy x hx).2.2 ht
  · exact fun t ht hs ↦ (model.rows_le hG hr hc hm hd (B₀ := a.regular)
      (ha.inverse c) (ha.near c) (ha.nearp c) hl (fun x hx ↦ (hy x hx).2.1) ht hs).trans
        (mul_le_mul_of_nonneg_right hav ht)

end CoreLean.WilsonLoop.ChainFar
