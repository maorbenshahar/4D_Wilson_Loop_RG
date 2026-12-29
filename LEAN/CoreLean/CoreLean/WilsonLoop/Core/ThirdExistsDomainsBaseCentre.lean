module

public import CoreLean.WilsonLoop.Core.BoxActionCritical
public import CoreLean.WilsonLoop.Core.CentredMinimiserPolydisc
public import CoreLean.WilsonLoop.Core.CentredMinimiserReal
public import CoreLean.WilsonLoop.Core.ChainBase
public import CoreLean.WilsonLoop.Core.ComplexMinimiserAverages
public import CoreLean.WilsonLoop.Core.FrameBaseGauge
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation

/-!
# The bases for the chain do not depend on the centre

The bases of the chain (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:chain-base`(iii)) are
transforms of the minimiser `U_{Y'}(𝖵_W)` at complex data, which is formed about a centre: the
averages of the reference field with their minimal configuration in the axial gauge
(`LocalisedSetting.IsReferenceCentre`).  The averages are prescribed on the bonds of the layers in
`Y'` only, so a reference field has many centres.  The remark after `def:chain-pair` says that at
data in `G` the minimiser does not depend on the centre.  By the identity theorem this holds at
complex data near those of the centre.  So a base with its transformation about one centre is one
about every other centre of the same reference field.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.exists_minimiserAt_eq_of_eqOnLayers`: two regular centres with the
  same data on the layers in the support have the same minimiser at complex data near them.
* `CoreLean.WilsonLoop.LocalisedSetting.IsFlowBase.exists_of_isReferenceCentre`: a base about one
  centre of a reference field is one about every other.
* `CoreLean.WilsonLoop.LocalisedSetting.IsBaseGauge`: the family of transformations of
  `def:chain-base`(iii) about a given centre.
* `CoreLean.WilsonLoop.LocalisedSetting.HasBaseGauges.exists_isBaseGauge`: a base for the chain has
  such a family about every centre of its reference field.

## References

* Core, `def:chain-pair`(ii) and the remark after it, `def:chain-base`(iii), `lem:collar-flow`,
  `thm:background-field`(ii), (iii).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup SupportField RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### Two centres with the same data -/

namespace DomainSeq

/-- **The minimiser about a regular centre is defined on a polydisc of rows** (Core,
`thm:background-field`(ii), `def:chain-pair`(ii)): at the data `e^{iB}V₀`, `V₀` the data of the
centre, for `B` with values in `𝔤^c` and `‖B‖ ≤ s`, if `s` is at most the radius of the centre,
`s < log 2`, and `V₀` is regular with a constant `ε ≤ a^v_1` for which `B₃ε` and `B₆ s` are small in
terms of `G` and `L`. -/
theorem IsRegularCentre.exists_isComplexAxialMinimiserDefined_movedData (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
      {D : DomainSeq S e he R} {hr : G.IsLogRadius r} {W : Finset (Site S.size)} {a₀v a₁v B₃ : ℝ},
      D.MinimiserHyp hr W hG a₀v a₁v B₃ → 0 ≤ B₃ → ∀ {Z : MinimiserCentre G S},
      D.IsRegularCentre hr hG W a₀v a₁v Z → 0 ≤ Z.bound → ∀ {ε s : ℝ},
      IsRegularData hr D W Z.data ε → 0 ≤ ε → ε ≤ a₁v → B₃ * ε ≤ c → s < Real.log 2 →
      s ≤ Z.radius → Z.bound * s ≤ c → ∀ B ∈ rowPolydiscC G (LBond D.toSeqDom) s,
      D.IsComplexAxialMinimiserDefined hG W a₀v Z.data Z.field Z.radius Z.bound
        (retainedBackgroundMovedData (Z.data.toLayer D) B) := by
  obtain ⟨c, hc, hdefined⟩ := exists_isComplexAxialMinimiserDefined (G := G) hG L
  refine ⟨c, hc, ?_⟩
  intro S hS e he R _ D hr W a₀v a₁v B₃ H hB₃ Z hZ hb ε s hε hε₀ hεa hBε hlog hsZ hbs B hB
  have hrows := layerRows_retainedBackgroundMovedData (V := Z.data.toLayer D)
    (hB.2.trans_lt hlog)
  refine hdefined hS D H.two_mul_L_le W H.hasCollar a₀v _ _ Z.data Z.field hZ.isBase (B₃ * ε)
    (by positivity) hBε (hZ.restrict_field ▸ H.axialMinimiser_mem_regularFields _ hε₀ hεa hε) _
      (fun c ↦ ?_) ?_ ?_
  · rw [retainedBackgroundMovedData, mul_inv_cancel_right, expU_val]
    refine norm_exp_sub_one_lt_one ?_
    rw [norm_smul, Complex.norm_I, one_mul]
    exact ((norm_le_pi_norm B c).trans hB.2).trans_lt hlog
  · rw [hrows]
    exact rowPolydiscC_mono hsZ hB
  · rw [hrows]
    exact (mul_le_mul_of_nonneg_left hB.2 hb).trans hbs

/-- **Two centres with the same data have the same minimiser on a polydisc of rows** (Core, the
remark after `def:chain-pair`), by the identity theorem: if the data of the regular centres `Z` and
`Z'` agree on the bonds of the layers in `W`, if the minimisers about them are defined at
`e^{iB}V₀` and `e^{iB}V₀'` for `B` in `𝔤^c` with `‖B‖ ≤ s`, and if the data `e^{iB}V₀` are regular
for `B` in `𝔤`, then the two minimisers are equal on `W`. -/
theorem IsRegularCentre.complexAxialMinimiser_movedData_eq {S : Scales} {e : ℕ} {he : e ≤ S.mT}
    {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {W : Finset (Site S.size)} {a₀v a₁v B₃ s : ℝ} (H : D.MinimiserHyp hr W hG a₀v a₁v B₃)
    {Z Z' : MinimiserCentre G S} (hZ : D.IsRegularCentre hr hG W a₀v a₁v Z)
    (hZ' : D.IsRegularCentre hr hG W a₀v a₁v Z') (hdata : Z.data.EqOnLayers D W Z'.data)
    (hdZ : ∀ B ∈ rowPolydiscC G (LBond D.toSeqDom) s,
      D.IsComplexAxialMinimiserDefined hG W a₀v Z.data Z.field Z.radius Z.bound
        (retainedBackgroundMovedData (Z.data.toLayer D) B))
    (hdZ' : ∀ B ∈ rowPolydiscC G (LBond D.toSeqDom) s,
      D.IsComplexAxialMinimiserDefined hG W a₀v Z'.data Z'.field Z'.radius Z'.bound
        (retainedBackgroundMovedData (Z'.data.toLayer D) B))
    (hreg : ∀ B : (j : ℕ) → Fin 4 × Site (S.cellNum j) → LieSpace hG,
      (∀ j b, ‖LieSpace.val (B j b)‖ ≤ s) → IsRegularData hr D W (Data.expMul hG B Z.data) a₁v)
    {B : LBond D.toSeqDom → Mat} (hB : B ∈ rowPolydiscC G (LBond D.toSeqDom) s) :
    EqOnBondsIn W (D.complexAxialMinimiser hG W Z.data Z.field Z.radius Z.bound
        (retainedBackgroundMovedData (Z.data.toLayer D) B))
      (D.complexAxialMinimiser hG W Z'.data Z'.field Z'.radius Z'.bound
        (retainedBackgroundMovedData (Z'.data.toLayer D) B)) := by
  intro b hbW
  have hW := H.hasCollar
  have hRM := H.two_mul_L_le
  have H₀ := H.toMinimiserUniquenessHyp
  refine Units.ext (complexAxialMinimiser_eqOn_rowPolydiscC H₀ hW hZ.isRegularData
    hZ.restrict_field hdZ (fun B _ ↦ analyticAt_retainedBackgroundMovedData _ B) hbW
    (F := fun B ↦ (D.complexAxialMinimiser hG W Z'.data Z'.field Z'.radius Z'.bound
      (retainedBackgroundMovedData (Z'.data.toLayer D) B) b.1 b.2 : Mat))
    (fun B hB ↦ (hdZ' B hB).analyticAt hW.Ω_one_subset
      (analyticAt_retainedBackgroundMovedData _ B) hbW) (fun B hB ↦ ?_) hB)
  obtain ⟨B', hB', hBn⟩ := D.exists_lieRows_eq hG hB.1
  have hr₁ := hreg B' fun j b ↦ (hBn j b).trans hB.2
  have heq := hdata.expMul hG B'
  have hr₂ := (heq.isRegularData_iff hRM hW).1 hr₁
  have hlay' : (Data.expMul hG B' Z'.data).toLayer D =
      retainedBackgroundMovedData (Z'.data.toLayer D) B := by
    rw [toLayer_expMul, hB']
  obtain ⟨m, hm, hmin⟩ := hZ'.exists_complexAxialMinimiser_eq H₀ hW hr₂
    (hlay' ▸ hdZ' B (rowPolydisc_subset_rowPolydiscC hB))
  refine ⟨_, by rw [toLayer_expMul, hB'], hr₁, ?_⟩
  rw [heq.axialMinimiser_eq hRM hW, ← hmin, ← hlay', hm]
  rfl

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The rows of complex data against two centres with the same data** (Core,
`def:chain-pair`(ii)): let `V` be `e^{iB}V₀` on the bonds of the layers in `W`, `‖B‖ ≤ s`, and let
`V₀'` agree with `V₀` there.  Then there is one function `B` on the bonds of the layers in the
complex polydisc of radius `s` for which `V`, continued off `W` by `V₀` or by `V₀'`, is `e^{iB}V₀`
or `e^{iB}V₀'`. -/
theorem exists_toLayer_piecewise_eq_movedData {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    [NeZero R] {D : DomainSeq S e he R} (hG : G.LieInput) {W : Finset (Site S.size)}
    {V₀ V₀' : Data G S} (h : V₀.EqOnLayers D W V₀') {s : ℝ} (hs : 0 ≤ s) {V : ComplexData N S}
    (hV : ∀ i (hi : i ≤ S.k),
      G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W) (V₀.toComplex i) s (V i)) :
    ∃ B ∈ rowPolydiscC G (LBond D.toSeqDom) s,
      (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V V₀.toComplex).toLayer D =
        retainedBackgroundMovedData (V₀.toLayer D) B ∧
      (ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V V₀'.toComplex).toLayer D =
        retainedBackgroundMovedData (V₀'.toLayer D) B := by
  have key (i) (hi : i ≤ S.k) (b) (hb : b ∈ D.layerBonds i hi) : ∃ X ∈ G.lieC, ‖X‖ ≤ s ∧
      ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V V₀.toComplex i b.1 b.2 =
        expU (Complex.I • X) * V₀.toComplex i b.1 b.2 ∧
      ComplexData.piecewise (fun i hi ↦ S.bondsWithin i hi W) V V₀'.toComplex i b.1 b.2 =
        expU (Complex.I • X) * V₀'.toComplex i b.1 b.2 := by
    by_cases hbW : b ∈ S.bondsWithin i hi W
    · have hbW' := Scales.mem_bondsWithin.1 hbW
      obtain ⟨X, hX, hXs, hXV⟩ := hV i hi b (mem_inter.2 ⟨hb, hbW⟩)
      have e : V₀.toComplex i b.1 b.2 = V₀'.toComplex i b.1 b.2 :=
        congrArg Subtype.val (h.layer i hi b hb hbW'.1 hbW'.2)
      refine ⟨X, hX, hXs, ?_, ?_⟩
      · rw [ComplexData.piecewise_apply_of_mem hi hbW, hXV]
      · rw [ComplexData.piecewise_apply_of_mem hi hbW, hXV, e]
    · refine ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.trans_le hs, ?_, ?_⟩ <;>
        rw [ComplexData.piecewise_apply_of_notMem hi hbW, smul_zero, expU_zero, one_mul]
  choose B hB hBs h₁ h₂ using fun c : LBond D.toSeqDom ↦
    key _ c.2.1 _ (D.mem_layerBonds_lbondSite c)
  exact ⟨B, ⟨hB, (pi_norm_le_iff_of_nonneg hs).2 hBs⟩, funext h₁, funext h₂⟩

/-- **The minimiser at complex data does not depend on the centre** (Core, the remark after
`def:chain-pair`: at data in `G` the configuration "does not depend on `𝖣^r`"; at complex data by
the identity theorem).  There are `c > 0` and `C ≥ 1`, depending on `G`, `r_G` and `L` only, with
the following property.  Let `W` be a support of a sequence `D`, and let `Z` and `Z'` be regular
centres on `W` whose data agree on the bonds of the layers in `W` and are regular with a constant
`ε ≤ c`, `B₃ε ≤ c`, `Cε ≤ a^v_1`.  Let `V` be complex data which on these bonds are `e^{iB}` times
those of the centres, `‖B‖ ≤ s ≤ ε`, with `s` at most the radii of the two centres and `B₆ s ≤ c`.
Then the minimisers about `Z` and about `Z'` are defined at `V`, and they are equal on `W`. -/
theorem exists_minimiserAt_eq_of_eqOnLayers (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
      [NeZero R] {D : DomainSeq S e he R} {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}
      (W : D.Support eM₁ heM₁ R₂), 1 ≤ eM₁ → 5 < R₂ → ∀ {a₀v a₁v B₃ : ℝ},
      D.MinimiserHyp hr W.sites hG a₀v a₁v B₃ → 0 ≤ B₃ → ∀ {Z Z' : MinimiserCentre G S},
      D.IsRegularCentre hr hG W.sites a₀v a₁v Z → D.IsRegularCentre hr hG W.sites a₀v a₁v Z' →
      Z.data.EqOnLayers D W.sites Z'.data → 0 ≤ Z.bound → 0 ≤ Z'.bound →
      ∀ {ε s : ℝ}, IsRegularData hr D W.sites Z.data ε → 0 ≤ s → s ≤ ε → ε ≤ c → B₃ * ε ≤ c →
      C * ε ≤ a₁v → s ≤ Z.radius → s ≤ Z'.radius → Z.bound * s ≤ c → Z'.bound * s ≤ c →
      ∀ {V : ComplexData N S}, (∀ i (hi : i ≤ S.k),
        G.IsMoveOn (D.layerBonds i hi ∩ S.bondsWithin i hi W.sites) (Z.data.toComplex i) s (V i)) →
      D.IsMinimiserAtDefined hG W.sites a₀v Z V ∧ D.IsMinimiserAtDefined hG W.sites a₀v Z' V ∧
        EqOnBondsIn W.sites (D.minimiserAt hG W.sites Z V) (D.minimiserAt hG W.sites Z' V) := by
  obtain ⟨c₁, hc₁, hdef⟩ :=
    IsRegularCentre.exists_isComplexAxialMinimiserDefined_movedData (G := G) (r := r) hG L
  obtain ⟨c₂, C, hc₂, hC, hreg⟩ := exists_isRegularData_expMul hr hG L
  refine ⟨min (min c₁ c₂) (1 / 2), C, by positivity, by linarith, ?_⟩
  intro S hS e he R _ D eM₁ heM₁ R₂ W heM hR₂ a₀v a₁v B₃ H hB₃ Z Z' hZ hZ' hdata hb hb' ε s hε hs
    hsε hεc hBε hCε hsZ hsZ' hbs hbs' V hV
  simp only [le_min_iff] at hεc hBε hbs hbs'
  have hε₀ := hs.trans hsε
  have hεa : ε ≤ a₁v := (le_mul_of_one_le_left hε₀ (by linarith)).trans hCε
  have hlog : s < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hε' := (hdata.isRegularData_iff H.two_mul_L_le H.hasCollar).1 hε
  have hdZ := hdef hS H hB₃ hZ hb hε hε₀ hεa hBε.1.1 hlog hsZ hbs.1.1
  have hdZ' := hdef hS H hB₃ hZ' hb' hε' hε₀ hεa hBε.1.1 hlog hsZ' hbs'.1.1
  obtain ⟨B, hB, hZV, hZV'⟩ := exists_toLayer_piecewise_eq_movedData hG hdata hs hV
  rw [IsMinimiserAtDefined, IsMinimiserAtDefined, minimiserAt, minimiserAt, hZV, hZV']
  exact ⟨hdZ B hB, hdZ' B hB, hZ.complexAxialMinimiser_movedData_eq H hZ' hdata hdZ hdZ'
    (fun B' hB' ↦ (hreg hS D H.two_mul_L_le W heM hR₂ hε₀ hεc.1.2 hε B'
      fun j _ b _ _ _ ↦ (hB' j b).trans hsε).mono hCε) hB⟩

end DomainSeq

/-! ### A base about two centres -/

/-- **A base for a link is one about every centre of the reference field** (Core,
`def:chain-base`(iii), the hypotheses of `lem:collar-flow` on the base): there are `c > 0` and
`K₁ ≥ 1`, depending on `G`, `r_G` and `L` only, with the following property.  Let `U` be a reference
field with the constant `t` on a setting whose set `Y'` is a support, and let `Z` and `Z'` be
centres of it (`IsReferenceCentre`).  Let `W₀ = e^{ia₀𝐒₀}U` be a base with the constant `τ₀`, and
`g₀` its transformation about `Z`: `W₀ = U_{Y'}(𝖵_{W₀})^{g₀}`.  If `t` and `τ₀` are small, in terms
of `c`, `K₁` and the numbers `B₃`, `a^v_1`, `B₆` and the radius of the polydisc, then the same holds
about `Z'`, with the same `g₀`. -/
theorem LocalisedSetting.IsFlowBase.exists_of_isReferenceCentre (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c K₁ : ℝ, 0 < c ∧ 1 ≤ K₁ ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' : ℕ}
      {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
      {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}, 𝔖.IsSupport eM₁ heM₁ R₂ → 1 ≤ eM₁ → 5 < R₂ →
      ∀ {ν : FlowNumbers} {B₃ : ℝ}, 𝔖.D'.MinimiserHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ → 0 ≤ B₃ →
      0 ≤ ν.bound → ∀ {U : SupportField G 𝔖.X} {t τ₀ : ℝ}, IsReferenceField 𝔖 hG t U →
      0 ≤ t → 0 ≤ τ₀ → K₁ * (t + τ₀) ≤ c → B₃ * (K₁ * (t + τ₀)) ≤ c → K₁ * (t + τ₀) ≤ ν.a₁v →
      K₁ * τ₀ ≤ ν.radius → ν.bound * (K₁ * τ₀) ≤ c → ∀ {Z Z' : MinimiserCentre G S},
      𝔖.IsReferenceCentre hr hG ν U Z → 𝔖.IsReferenceCentre hr hG ν U Z' →
      ∀ {B : FlowBase N S}, 𝔖.IsFlowBase hG ν U Z τ₀ B → 𝔖.IsFlowBase hG ν U Z' τ₀ B := by
  obtain ⟨c₁, K₁, hc₁, hK₁, hdef⟩ := exists_isMinimiserAtDefined_of_isBaseRep (G := G) hr hG L
  obtain ⟨c₂, C, hc₂, hC, hcen⟩ := DomainSeq.exists_minimiserAt_eq_of_eqOnLayers (G := G) hr hG L
  rcases Nat.eq_zero_or_pos L with hL | hL
  · exact ⟨1, 1, one_pos, le_rfl, fun {S} hS ↦ absurd S.L_pos (by omega)⟩
  have hL₁ : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 hL)
  have hreg₀ : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos hL
  have hA : 0 ≤ C * (2 * (L : ℝ) ^ 2 + K₁) := by positivity
  refine ⟨min (min c₁ c₂) (regAvgSmallConst G r L), C * (2 * (L : ℝ) ^ 2 + K₁),
    by positivity, one_le_mul_of_one_le_of_one_le hC (by linarith), ?_⟩
  intro S hS hmT e e' he he' R R' _ 𝔖 eM₁ heM₁ R₂ hsup heM hR₂ ν B₃ H hB₃ hbd U t τ₀ hU ht hτ hsm
    hB₃t hat hrad hbt Z Z' hZ hZ' B hB
  subst hS
  -- the numbers
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (2 * (S.L : ℝ) ^ 2 + K₁) * (t + τ₀) := ⟨_, rfl⟩
  have hεs : 2 * ((S.L : ℝ) ^ 2 * t) + K₁ * τ₀ ≤ ε := by
    rw [hε]
    nlinarith [mul_nonneg (zero_le_one.trans hK₁) ht, mul_nonneg (zero_le_one.trans hL₁) hτ]
  have hLt : 0 ≤ (S.L : ℝ) ^ 2 * t := by positivity
  have hK₁τ : 0 ≤ K₁ * τ₀ := by positivity
  have hCε : C * (2 * (S.L : ℝ) ^ 2 + K₁) * (t + τ₀) = C * ε := by rw [hε]; ring
  have hε₀ : 0 ≤ ε := by linarith
  have hεC : ε ≤ C * ε := le_mul_of_one_le_left hε₀ hC
  have hKC : K₁ ≤ C * (2 * (S.L : ℝ) ^ 2 + K₁) := by nlinarith
  have hKCτ : K₁ * τ₀ ≤ C * (2 * (S.L : ℝ) ^ 2 + K₁) * τ₀ := by gcongr
  rw [hCε] at hsm hB₃t hat
  simp only [le_min_iff] at hsm hB₃t hbt
  have ht₁ : t ≤ (S.L : ℝ) ^ 2 * t := le_mul_of_one_le_left ht hL₁
  have hτ₁ : τ₀ ≤ K₁ * τ₀ := le_mul_of_one_le_left hτ hK₁
  have hbK := (mul_le_mul_of_nonneg_left hKCτ hbd)
  have hBε : B₃ * ε ≤ B₃ * (C * ε) := by gcongr
  have hBt : B₃ * (2 * ((S.L : ℝ) ^ 2 * t)) ≤ B₃ * (C * ε) :=
    mul_le_mul_of_nonneg_left (by linarith) hB₃
  have hrad' := hKCτ.trans hrad
  -- the averages of the base are a move of the data of the centre
  have hform : ∀ b ∈ bondsIn 𝔖.Y, 𝔖.D'.spacingAt b.2 * ‖B.form b.1 b.2‖ ≤ τ₀ := fun b hb ↦
    (mul_le_mul_of_nonneg_right (𝔖.spacingAt_le b.2) (norm_nonneg _)).trans
      ((mul_norm_le_unitNorm (𝔖.D.spacingAt_pos _).le b.1).trans
        (hB.isBaseRep.unitNorm_le b.2 (mem_bondsIn.1 hb).1))
  have hZs : 𝔖.IsReferenceCentre hr hG { ν with radius := K₁ * τ₀ } U
      ⟨Z.data, Z.field, K₁ * τ₀, Z.bound⟩ :=
    { isRegularData := hZ.isRegularData
      restrict_field := hZ.restrict_field
      isBase := hZ.isBase.mono (hrad'.trans hZ.radius_le)
      data_eq := hZ.data_eq
      radius_le := le_rfl
      bound_eq := hZ.bound_eq }
  have hdefs := (hdef rfl hmT (ν := { ν with radius := K₁ * τ₀ }) H.toMinimiserUniquenessHyp
    H.hasCollar hU ht (by linarith) (by linarith) (by linarith) hZs
    (hZ.bound_eq.symm ▸ hbd) (hB.isBaseRep.eq.mono 𝔖.Y_subset_X)
    (fun b hb ↦ hB.isBaseRep.form_mem b (bondsIn_mono 𝔖.Y_subset_X hb)) hform hτ (by linarith)
    le_rfl (by rw [show _ = ν.bound from hZ.bound_eq]; linarith)).2
  have hmove (i) (hi : i ≤ S.k) : G.IsMoveOn (𝔖.D'.layerBonds i hi ∩ S.bondsWithin i hi 𝔖.Y)
      (Z.data.toComplex i) (K₁ * τ₀) (S.complexAverages B.config i) := fun b hb ↦ by
    obtain ⟨hbl, hbY⟩ := mem_inter.1 hb
    have hc := expU_I_smul_layerRows_mul
      (hdefs.norm_mul_inv_sub_one_lt (𝔖.D'.toLBond hi b hbl))
    refine ⟨_, hdefs.layerRows_mem.1 (𝔖.D'.toLBond hi b hbl),
      (norm_le_pi_norm _ _).trans hdefs.layerRows_mem.2, ?_⟩
    rw [ComplexData.toLayer_toLBond, Data.toLayer_toLBond,
      ComplexData.piecewise_apply_of_mem hi hbY] at hc
    exact hc.symm
  have hdata : Z.data.EqOnLayers 𝔖.D' 𝔖.Y Z'.data := ⟨fun i hi b hb h₁ h₂ ↦
    (hZ.data_eq i hi b hb (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)).trans
      (hZ'.data_eq i hi b hb (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)).symm⟩
  have hreg : IsRegularData hr 𝔖.D' 𝔖.Y Z.data ε := by
    have hU' : IsReferenceField 𝔖 hG t (restrict 𝔖.X (U.extend 1)) := by rwa [restrict_extend]
    have heq : Z.data.EqOnLayers 𝔖.D' 𝔖.Y (Data.averages hr (U.extend 1)) :=
      ⟨fun i hi b hb h₁ h₂ ↦ hZ.data_eq i hi b hb (Scales.mem_bondsWithin.2 ⟨h₁, h₂⟩)⟩
    exact ((heq.isRegularData_iff H.two_mul_L_le H.hasCollar).2
      (hU'.isRegularData_averages (hr := hr) ht (by linarith) H.two_mul_L_le
        (fun _ ↦ subset_rfl) 𝔖.Y_subset_X H.hasCollar)).mono (by linarith)
  obtain ⟨-, hd, heq⟩ := hcen rfl hsup.toSupport heM hR₂ H hB₃ hZ.toIsRegularCentre
    hZ'.toIsRegularCentre hdata (hZ.bound_eq.symm ▸ hbd) (hZ'.bound_eq.symm ▸ hbd) hreg hK₁τ
    (by linarith) (by linarith) (by linarith) hat (hrad'.trans hZ.radius_le)
    (hrad'.trans hZ'.radius_le) (by rw [hZ.bound_eq]; linarith) (by rw [hZ'.bound_eq]; linarith)
    hmove
  exact { hB with
    isDefined := hd
    eq_gauge := hB.eq_gauge.trans fun b hb ↦ by
      rw [Config.gauge, Config.gauge]
      exact congrArg (fun u ↦ _ * u * _) (heq b hb) }

/-! ### The transformations of a base for the chain about a given centre -/

namespace LocalisedSetting

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : Scales} {e e' R R' : ℕ}
  {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R']

/-- **The transformations `g₀` of `def:chain-base`(iii) about the centre `Z`** (Core): the family is
holomorphic in the parameters in `s`, it has values in `G` at the real parameters, `‖g₀ - 1‖ ≤ τ₀`,
and `W₀ = e^{ia₀𝐒₀}U` with `g₀` satisfies the hypotheses of `lem:collar-flow` about `Z`.  In
`HasBaseGauges` the centre is not given (`hasBaseGauges_iff`). -/
structure IsBaseGauge (𝔖 : LocalisedSetting he R he' R') (hG : G.LieInput) (ν : FlowNumbers)
    (s sℝ : Set E) (U : GField G S.size) (F : E → Form1 N S.size) (τ : ℝ)
    (Z : MinimiserCentre G S) (g : E → Site S.size → GLN) : Prop where
  analyticOnNhd : ∀ x ∈ 𝔖.Y, AnalyticOnNhd ℂ (fun b ↦ (g b x : Mat)) s
  mem_carrier : ∀ b ∈ sℝ, ∀ x ∈ 𝔖.Y, g b x ∈ G.carrier
  norm_sub_one_le : ∀ b ∈ s, ∀ x ∈ 𝔖.Y, ‖(g b x : Mat) - 1‖ ≤ τ
  isFlowBase : ∀ b ∈ s, 𝔖.IsFlowBase hG ν (restrict 𝔖.X U) Z τ
    ⟨expMul (S.spacing 0 : ℂ) (F b) U.toConfig, F b, g b⟩

variable {𝔖 : LocalisedSetting he R he' R'} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {ν : FlowNumbers} {s sℝ : Set E} {U : GField G S.size} {F : E → Form1 N S.size} {τ : ℝ}

theorem hasBaseGauges_iff : 𝔖.HasBaseGauges hr hG ν s sℝ U F τ ↔
    ∃ Z g, 𝔖.IsReferenceCentre hr hG ν (restrict 𝔖.X U) Z ∧
      𝔖.IsBaseGauge hG ν s sℝ U F τ Z g :=
  ⟨fun ⟨Z, g, hZ, h₁, h₂, h₃⟩ ↦
      ⟨Z, g, hZ, h₁, h₂, fun b hb ↦ (h₃ b hb).1, fun b hb ↦ (h₃ b hb).2⟩,
    fun ⟨Z, g, hZ, h⟩ ↦ ⟨Z, g, hZ, h.analyticOnNhd, h.mem_carrier,
      fun b hb ↦ ⟨h.norm_sub_one_le b hb, h.isFlowBase b hb⟩⟩⟩

/-- **A base for the chain has its transformations about every centre of the reference field**
(Core, `def:chain-base`(iii), where `U_{Y'}(𝖵_{W₀})` does not name a centre): the centre which
exists by `HasBaseGauges` can be replaced by a given one, with the same family `g₀`, if the
constants `t` and `τ₀` are small as in `IsFlowBase.exists_of_isReferenceCentre`. -/
theorem HasBaseGauges.exists_isBaseGauge (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c K₁ : ℝ, 0 < c ∧ 1 ≤ K₁ ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e e' : ℕ}
      {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R'] {𝔖 : LocalisedSetting he R he' R'}
      {eM₁ : ℕ} {heM₁ : eM₁ ≤ S.mT + S.k} {R₂ : ℕ}, 𝔖.IsSupport eM₁ heM₁ R₂ → 1 ≤ eM₁ → 5 < R₂ →
      ∀ {ν : FlowNumbers} {B₃ : ℝ}, 𝔖.D'.MinimiserHyp hr 𝔖.Y hG ν.a₀v ν.a₁v B₃ → 0 ≤ B₃ →
      0 ≤ ν.bound → ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {s sℝ : Set E}
      {U : GField G S.size} {F : E → Form1 N S.size} {t τ₀ : ℝ},
      IsReferenceField 𝔖 hG t (restrict 𝔖.X U) → 0 ≤ t → 0 ≤ τ₀ → K₁ * (t + τ₀) ≤ c →
      B₃ * (K₁ * (t + τ₀)) ≤ c → K₁ * (t + τ₀) ≤ ν.a₁v → K₁ * τ₀ ≤ ν.radius →
      ν.bound * (K₁ * τ₀) ≤ c → 𝔖.HasBaseGauges hr hG ν s sℝ U F τ₀ →
      ∀ {Z : MinimiserCentre G S}, 𝔖.IsReferenceCentre hr hG ν (restrict 𝔖.X U) Z →
      ∃ g, 𝔖.IsBaseGauge hG ν s sℝ U F τ₀ Z g := by
  obtain ⟨c, K₁, hc, hK₁, H⟩ := IsFlowBase.exists_of_isReferenceCentre (G := G) hr hG L
  refine ⟨c, K₁, hc, hK₁, ?_⟩
  intro S hS hmT e e' he he' R R' _ 𝔖 eM₁ heM₁ R₂ hsup heM hR₂ ν B₃ hmin hB₃ hbd E _ _ s sℝ U F t τ₀
    hU ht hτ h₁ h₂ h₃ h₄ h₅ h Z hZ
  obtain ⟨Z', g, hZ', hg⟩ := hasBaseGauges_iff.1 h
  exact ⟨g, { hg with
    isFlowBase := fun b hb ↦ H hS hmT hsup heM hR₂ hmin hB₃ hbd hU ht hτ h₁ h₂ h₃ h₄ h₅ hZ' hZ
      (hg.isFlowBase b hb) }⟩

end LocalisedSetting

end CoreLean.WilsonLoop
