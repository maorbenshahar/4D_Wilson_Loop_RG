module

public import CoreLean.WilsonLoop.Core.LastStageOutside
public import CoreLean.WilsonLoop.Core.RealLabelSetting
public import CoreLean.WilsonLoop.Core.WilsonTailAtMinimisers
public import CoreLean.WilsonLoop.Core.WilsonTailReal

/-!
# The actions of a component off the weight of the box — `prop:lumped-real`, step (5)

The weight `ζ_X` of the box is one at the plaquettes of `X` farther than `5/2 MR_na_n` from the
complement of `X`.  The two configurations of the local part of the Wilson part, `c^{(N)}_X` of the
last stage of the label (on the support `X ∩ W⁺`, which contains the remaining plaquettes) and the
minimal configuration `U^r_0` of the box (on `X`), are compared there, with the weight `1 - ζ_X`.  There both are minimal configurations with the
same data and the same domains (`Core/LastStageOutside.lean`), so the comparison near the complement
of a component (`Core/ShellComparison.lean`, with `lem:two-minimisers`(ii)) shows that the two
actions differ by an exponentially small number, `ω₅` of the Core.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.exists_norm_outerAction_sub_le`: the bound
  `g_n⁻²|A((1 - ζ_X)χ_X, c^{(N)}_X) - A((1 - ζ_X)χ_X, U^r_0)| ≤
  A g_n⁻² (LMR_n)⁴ a_⋆² e^{-δ₂MR_n/8}` for the data of the last stage at a gauge field `V`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_outerAction_sub_le`: the same under the
  hypotheses of `lem:label-data-real`, with the numbers in the order of the Core.

## Implementation notes

* The Core restricts to the depth `4MR_na_n` and bounds the data on `𝐁_0`, by `δ'_n`.  Here the
  comparison is made outside `X^{∼-5}`, where the two data agree, so no size of the data on `𝐁_0`
  occurs: the factor is `a_⋆²` where the Core has `a_⋆(δ'_n + a_⋆)`.
* The count is `(LMR_n)⁴`, the sites near the complement of `X` in units of `a_n`, up to a constant
  which depends on `L`, `G` and the numbers only (`MinimiserConstants.exists_norm_shell_sub_le`).

## References

* Core, `prop:lumped-real` (the proof, "The local part", (5)), `lem:two-minimisers`(ii),
  `lem:wilson-tail` (the proof, (5)), `prop:wilson-terms`, `lem:label-data-real`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}

open Label

/-- **The actions of `c^{(N)}_X` and `U^r_0` off the weight `ζ_X`** (Core, `prop:lumped-real`, "The
local part", (5)).  There are `C_s ≥ 1` and `c_s > 0`, depending on `G`, `r_G`, `L` and the numbers
of `thm:minimiser`, and for all numbers `Q` of `lem:two-minimisers`(ii) a constant `A ≥ 0`, with the
following property.  Let `W` be the data of the last stage of a small and old component `X`, formed
with a gauge field `V`, regular with the constant `2a` on `X ∩ W⁺`, and let the background of the box of `X` at
`V` have plaquettes of at most `2a`, where `a` is small (`IsWilsonTailNumbers`).  Then for every `g`
`g⁻²|A((1 - ζ_X)χ_X, c^{(N)}_X) - A((1 - ζ_X)χ_X, U^r_0)| ≤ A g⁻² (LMR_n)⁴ a² e^{-δ₂MR_n/8}`. -/
theorem MinimiserConstants.exists_norm_outerAction_sub_le (hr : G.IsLogRadius r) (hG : G.LieInput)
    (K : MinimiserConstants G r L) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ Q : LocalisedBackgroundConstants, ∃ A : ℝ, 0 ≤ A ∧
    ∀ {C : CubeSystem} (𝔫 : StageNumbers C G) {eMc : ℕ} {Kd : BackgroundFieldNumbers},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      K.TwoMinimisersComparison hr hG eMc Kd Q →
    ∀ {a : ℝ} (hnum : K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cs cs a 0),
      32 * Real.log C.L ≤ 27 * Q.δ₂ * (C.L : ℝ) ^ eMc →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      (hX : ℓ.IsSmallOld P.toOperationParams X) {R : SignedPerm (Fin 4)} {s : ℝ}
      {V : GField G (C.cellNum n)} {V₀ F : ComplexData N C.toScales}
      {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {W : Data G C.toScales},
      W.toComplex = hX.lastStageData hnum.le_L 𝔫 V.toConfig V₀ B' F →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hnum.le_L 𝔫 P.depth)
        (ℓ.componentSupport X) W (2 * a) →
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (2 * a)
        (ℓ.boxBackgroundAt P X 𝔫 R s V) →
    ∀ g : ℝ,
      ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
            (1 - ℓ.boxActionWeight X)
            ((hX.localMinimiser hnum.le_L 𝔫 P.depth W).extend 1).toConfig -
          plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (1 - ℓ.boxActionWeight X)
            ((ℓ.boxMinimiserAt P X 𝔫 R s V).extend 1).toConfig)‖ ≤
        A * (g ^ 2)⁻¹ * (C.L * C.M * C.R n) ^ 4 * a ^ 2 *
          Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) := by
  classical
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := MinimiserConstants.exists_norm_shell_sub_le hr hG K
  refine ⟨Cs, hCs, cs, hcs, fun Q ↦ ?_⟩
  obtain ⟨A, hA, H⟩ := H Q
  refine ⟨A, hA, ?_⟩
  intro C 𝔫 eMc Kd hS h𝔱 hcomp a hnum hδ n ℓ P X hX R s V V₀ F B' W hW hreg hbox g
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  obtain rfl := hS.eMc_eq
  have hK := hS.isMinimalOrbit
  have ha := hnum.aStar_nonneg
  have ha₁ : 2 * a ≤ 𝔫.cubeTest.a₁v := hnum.two_mul_le_a₁v.trans_eq hS.a₁v_eq.symm
  have ha₀ : 𝔫.cubeTest.a₀v = K.a₀v := hS.a₀v_eq
  have hτ : 𝔫.𝔱 = TransportRule.ofRetained C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG .mean := by
    rw [h𝔱.transport_eq, TransportRule.ofRetained_mean]
  have hbox' := CubeTestParams.isRegularData_cubeData_freeSeq 𝔫.cubeTest hbox (by positivity)
    (isUnion_cells_unionSites ℓ X)
  have HD := hS.minimiserHyp_stageLocalSeq hX hnum.le_L P.depth
  obtain ⟨l₁, t, l₂⟩ := HD.isMinimal_and_isAxialGaugeOn hτ (hreg.mono ha₁)
    (F := (hX.localMinimiser hnum.le_L 𝔫 P.depth W).extend 1)
    (by rw [restrict_extend, IsSmallOld.localMinimiser, HD.measurableAxialMinimiser_eq])
  have HS := hS.minimiserHyp hS.eMc_eq.ge (𝔫.cubeTest.freeSeq n ℓ.ord_le _)
    (𝔫.cubeTest.freeSeqSupport (heM₁ := hS.eM₁_le) K.R₂_pos hnum.M₁_pos hnum.R₂_mul_M₁_le
      (hS.eMc_eq.trans_le hS.eMc_le_eM₂) (CubeGrid.isUnion_unionSites X))
  obtain ⟨x₁, t', x₂⟩ := HS.isMinimal_and_isAxialGaugeOn hτ (hbox'.mono ha₁)
    (F := (ℓ.boxMinimiserAt P X 𝔫 R s V).extend 1) (restrict_extend _ _)
  rw [ha₀] at l₁ x₁
  rw [plaquetteActionOn_eq_plaquetteAction_ite, plaquetteActionOn_eq_plaquetteAction_ite]
  refine H 𝔫.toBoundaryParams hK hcomp hnum hδ hX (m := 5)
    { k := 4
      room := by norm_num
      B := hX.stageLocalSeq hnum.le_L 𝔫 P.depth
      heM₁ := hS.eM₁_le
      support := hS.stageSupport hX hnum.le_L P.depth
      shell_subset_support := hX.sdiff_componentInterior_subset_componentSupport (by norm_num)
      subset_free := fun i ↦ DomainSeq.localisedSeq_Ω_subset_minimalSeq i
      shell_subset := fun i hi ↦
        hX.minimalDomain_sdiff_subset_stageLocalSeq_Ω hnum.le_L 𝔫 (by norm_num) hi
      V := W
      V' := _
      agree := fun i hi c hc hcX hcI ↦ (hX.lastStageData_eq_cubeData hnum.le_L 𝔫 (by norm_num)
        hW (fun b hb ↦ congrArg Subtype.val (CubeTestParams.boxBackground_mem_extensions b
          (Scales.mem_outerBonds.1 hb).2).symm) hc hcX hcI).symm
      regular := hreg
      regular_free := hbox'
      t := t
      t' := t'
      minimal := l₁
      minimal_free := x₁
      axial := l₂
      axial_free := x₂ } (fun p ↦ ?_) (fun p ↦ ?_) (fun p hp hw ↦ ?_) g
  · have := ℓ.boxActionWeight_mem_Icc (X := X) p
    split_ifs
    exacts [sub_nonneg.2 this.2, le_rfl]
  · have := ℓ.boxActionWeight_mem_Icc (X := X) p
    split_ifs
    exacts [sub_le_self _ this.1, zero_le_one]
  · split_ifs at hw with hpX
    · intro z hz
      refine ⟨hpX hz, ?_⟩
      by_contra! hfar
      refine hw (sub_eq_zero.2 (boxActionWeight_eq_one_of_forall_le (ℓ := ℓ)
        fun c hc y hy ↦ ?_).symm)
      have h₁ := hfar y hy
      have h₂ := dinf_triangle z c y
      have h₃ := dinf_le_one_of_mem_plaqCorners hp.ne hz hc
      rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
      exact_mod_cast (by omega : 5 * (C.M * C.R n * C.L ^ n) ≤ dinf c y * 2)
    · exact (hw rfl).elim

variable {hr : G.IsLogRadius r} {hG : G.LieInput} {K : MinimiserConstants G r L}
  {Kd Kd' : BackgroundFieldNumbers} {eMc : ℕ} {Q : LocalisedBackgroundConstants}
  {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **The bound `ω₅` at a real pair** (Core, `prop:lumped-real`, "The local part", (5)), under the
hypotheses of `lem:label-data-real`.  There are `a₀ > 0`, `δ > 0` and `A ≥ 0`, and for every
`a_⋆ ≤ a₀` numbers `0 < c₁₀' ≤ c₁₀` and `c_X > 0`, chosen before the lattice, the label and the
fields, such that for `M¹⁶ε ≤ 5c₁₀'`, `M⁵R_nε ≤ 5c₁₀'` and data of the label of size at most `c_X`
the data `W = 𝖵^{(N)}_X` have values in `G` and
`g⁻²|A((1 - ζ_X)χ_X, c^{(N)}_X) - A((1 - ζ_X)χ_X, U^r_0)| ≤ A g⁻² (LMR_n)⁴ a_⋆² e^{-δ₂MR_n/8}`. -/
theorem HasSupportMovedMinimiser.exists_norm_outerAction_sub_le
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q)
    (hδQ : 32 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc) :
    ∃ a₀ δ A : ℝ, 0 < a₀ ∧ 0 < δ ∧ 0 ≤ A ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ d : RealLabelSetting K hr hG eMc, d.P.aStar = a → d.IsSmall δ c₁₀' cX →
      ∃ W : Data G d.C.toScales,
        W.toComplex = d.hX.lastStageDataAt d.hL d.𝔫 K Kd c₉ B₈ d.ε d.R d.V d.V.toConfig d.B'
          d.F.toComplex ∧
        ∀ g : ℝ,
          ‖((g ^ 2)⁻¹ : ℝ) * (plaquetteActionOn ((d.C.pi d.n d.ℓ.ord_le).unionSites d.X)
                (1 - d.ℓ.boxActionWeight d.X)
                ((d.hX.realLabelConfig d.hL d.𝔫 W d.B d.P.depth).extend 1).toConfig -
              plaquetteActionOn ((d.C.pi d.n d.ℓ.ord_le).unionSites d.X)
                (1 - d.ℓ.boxActionWeight d.X)
                ((d.ℓ.boxMinimiserAt d.P d.X d.𝔫 d.R
                  (c₉ * (d.C.M : ℝ)⁻¹ ^ 10) d.V).extend 1).toConfig)‖ ≤
            A * (g ^ 2)⁻¹ * (d.C.L * d.C.M * d.C.R d.n) ^ 4 * d.P.aStar ^ 2 *
              Real.exp (-(Q.δ₂ * d.C.M * d.C.R d.n / 8)) := by
  obtain ⟨a₁, δ, ha₁, hδ, Hreg⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  obtain ⟨Cs, -, cs, hcs, H⟩ := MinimiserConstants.exists_norm_outerAction_sub_le hr hG K
  obtain ⟨A, hA, H⟩ := H (Q.withCs Cs)
  obtain ⟨a₂, ha₂, Hnum⟩ :=
    MinimiserConstants.exists_isWilsonTailNumbers hr K (Q.withCs Cs) Kd' eMc (le_max_right _ _) hcs
  refine ⟨min a₁ a₂, δ, A, lt_min ha₁ ha₂, hδ, hA, fun a ha haa ↦ ?_⟩
  obtain ⟨haa₁, haa₂⟩ := le_min_iff.1 haa
  obtain ⟨c₁, cX, hc₁, hc₁le, hcX, Hreg⟩ := Hreg a ha haa₁
  obtain ⟨c₂, D, hc₂, -, Hplaq⟩ := hb.exists_small hc.one_le (by positivity : 0 < 2 * a)
  refine ⟨min c₁ c₂, cX, lt_min hc₁ hc₂, (min_le_left _ _).trans hc₁le, hcX, ?_⟩
  rintro d hPa ⟨h16, h5, hsize⟩
  have hε := d.ε_pos
  have h₁ : 5 * min c₁ c₂ ≤ 5 * c₁ := by gcongr; exact min_le_left _ _
  have h₂ : 5 * min c₁ c₂ ≤ 5 * c₂ := by gcongr; exact min_le_right _ _
  obtain ⟨W, hW, hreg⟩ := Hreg d.C d.hL d.𝔫 d.setting d.mean d.n d.ℓ d.P d.X d.hX hPa d.ε hε
    (h16.trans h₁) (h5.trans h₁)
    hsize d.R d.V d.F d.B' d.B d.realFields
  obtain ⟨εp, εb, α, hbox, hεp, -⟩ := Hplaq d.C d.setting.L_eq
    d.setting.eMc_le_mT d.setting.eMc_le_eM₂ d.𝔫.𝔱 d.n d.ℓ
    d.P.toOperationParams d.X d.hX d.ε hε (h16.trans h₂) (h5.trans h₂) d.V d.realFields.plaqSmallOn
  subst hPa
  have hdepth : d.P.oldOrder d.n + d.P.depth = d.n := Nat.sub_add_cancel d.hX.isActive.depth_lt.le
  have hCL : (d.C.L : ℝ) = L := by exact_mod_cast d.setting.L_eq
  have hreg := hreg d.P.depth hdepth.le
  rw [d.hX.realLabelData_of_not_lt d.hL d.𝔫 hdepth.not_lt] at hreg
  refine ⟨W, hW, fun g ↦ ?_⟩
  rw [d.hX.realLabelConfig_depth]
  have hRM : K.R₂ * K.M₁ ≤ d.C.L ^ eMc := by
    rw [d.setting.L_eq]
    exact (Nat.le_mul_of_pos_left _ K.L_pos).trans ((mul_assoc ..).symm.trans_le hMc)
  have hplaq : d.C.PlaqSmallOn d.n d.ℓ.ord_le
    ((d.C.pi d.n d.ℓ.ord_le).unionSites d.X) (2 * d.P.aStar)
      (d.ℓ.boxBackgroundAt d.P d.X d.𝔫 d.R (c₉ * (d.C.M : ℝ)⁻¹ ^ 10) d.V) := by
    rw [Label.boxBackgroundAt, d.setting.cubeTest_eq]
    exact (hbox.plaqSmallOn _ _).mono hεp
  have hM₁ : 0 < d.𝔫.cubeTest.M₁ := by
    rw [d.setting.M₁_eq]
    exact K.M₁_pos
  have hnum := (Hnum d.setting.L_eq d.hL hRM hM₁ d.setting.eMc_le_eM₂ ha.le haa₂).mono_aStar
    ha.le le_rfl ha.le
  exact H d.𝔫 d.setting d.mean (hQ.withCs Cs) hnum (hCL ▸ hδQ) d.hX hW hreg hplaq g

end CoreLean.WilsonLoop
