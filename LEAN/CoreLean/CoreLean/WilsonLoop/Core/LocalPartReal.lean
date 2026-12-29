module

public import CoreLean.WilsonLoop.Core.ActionOffSupport
public import CoreLean.WilsonLoop.Core.LabelConfigAction
public import CoreLean.WilsonLoop.Core.LabelFieldOffSupport
public import CoreLean.WilsonLoop.Core.LocalPartInequality
public import CoreLean.WilsonLoop.Core.OldRegionActionBound
public import CoreLean.WilsonLoop.Core.OuterActionComparison
public import CoreLean.WilsonLoop.Core.WilsonTermsExists

/-!
# The local part of the Wilson part at a real pair — `prop:lumped-real`

For a small and old component `X` let `W^loc_X` be the local part of the Wilson part
(`Label.localWilsonPartInner`), formed with the configurations `c^{(0)}_X` of the label and `U^r_0`
of the box at a gauge field `V` and real fields.  The proof of `prop:lumped-real` in the Core, "The
local part", shows

`W^loc_X ≤ -A(g''(·)⁻²χ_{W_h}, U_{h,1/2}(F)) + η_W(ε) + 3ω' + ω₅ + 6(N + 1)β_max 𝒩_𝖻 t²`.

Its six steps are results of other files; here they are put together
(`Label.IsSmallOld.re_localWilsonPartInner_le`), with numbers which serve all of them:

1. the action does not increase along the stages (`Core/LabelConfigAction.lean`);
2. the actions of `W_h` at the stages `0` and `N` (`Core/OldRegionActionBound.lean`);
3. the weights (`Core/LocalPartInequality.lean`);
4. `prop:wilson-terms` (`Core/WilsonTermsExists.lean`), where the quadratic form is dropped;
5. the actions off the weight `ζ_X` (`Core/OuterActionComparison.lean`);
6. the action of `W_h` with the weight `g''(·)⁻²`, as (2).

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.plaqDev_realLabelConfig_zero_le_bodyDomain`: the plaquettes
  of `c^{(0)}_X` where `χ_in ≠ 0`, in the units of the layers of the label localised to the body.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_wilsonTerms_le`: step (4).
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_re_localWilsonPartInner_le`: the bound of
  `W^loc_X`.

## Implementation notes

* **The order of the constants.**  `C_o`, `Cω` and a threshold for the block size `M_c` come first;
  then `M_c` and the numbers of `prop:free-data`, `prop:box-general` and `lem:two-minimisers`(ii);
  then `a₀`, `δ`, `C₀`, `c`, `A`; then `a_⋆ ≤ a₀`; then `c₁₀'` and `c_X`, which bound `ε` and the
  size of the data; the lattice, the label and the fields come last.
* The coupling term has the factor `3` where the Core has `6`, and `t = 2L²B₃a_⋆`
  (`Label.AreSmallOld.WilsonTailRegular.isWilsonTailAt`).
* `lem:two-minimisers`(ii) is the hypothesis `MinimiserConstants.TwoMinimisersComparison`.

What is left of `prop:lumped-real`: the term `𝖥_X` and its other parts (`def:left-behind`,
`def:component-cost`), the terms attached to `Z`, the bound of the kernels of (K5), the number
`ω'_T`, and the integral.

## References

* Core, `prop:lumped-real` (the proof, "The local part"), `lem:stage-action`, `lem:label-data-real`,
  `lem:old-region-configuration`, `prop:wilson-terms`, `lem:two-minimisers`(ii),
  `lem:treated-coupling`(iii), `lem:wilson-tail`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}

/-- The condition of `lem:summation` on the block size `M_c` gives that of
`Core/ShellComparison.lean`, with which the decay absorbs the powers of `L` of the layers. -/
theorem log_le_of_summationR1_le {eMc : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (h : summationR1 L (1 / 2) (δ / 2) ≤ 27 * (L : ℝ) ^ eMc) :
    32 * Real.log L ≤ 27 * δ * (L : ℝ) ^ eMc := by
  have h := (le_max_right _ _).trans h
  rw [div_le_iff₀ (by positivity)] at h
  have : 0 ≤ Real.log L := Real.log_natCast_nonneg L
  nlinarith

/-- **The plaquettes of `c^{(0)}_X` in the units of the layers of the body** (Core,
`prop:lumped-real`, "The local part": "the plaquettes of `c^{(0)}` are at most `t(a₀/a_j)²`").  For
data regular with a constant `a`, a plaquette in `W⁺` with `χ_in ≠ 0` is at most
`L²B₃a (a₀/a_j)²`, `j` the layer of its base point in the sequence of the label localised to the
body of `X`.  At the sites of `χ_in` this is the layer of the label, and the localisation to `X`,
whose minimal configuration is `c^{(0)}_X`, has no lower layer there. -/
theorem Label.IsSmallOld.plaqDev_realLabelConfig_zero_le_bodyDomain {hr : G.IsLogRadius r}
    {hG : G.LieInput} {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem}
    {𝔫 : StageNumbers C G} (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.UsesMeanTransports)
    {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) {W : Data G C.toScales} {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG} {a : ℝ}
    (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hW : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 0) (ℓ.componentSupport X)
      (hX.realLabelData hL 𝔫 W B 0) a) {p : Site C.size × Fin 4 × Fin 4} (hp : p.2.1 < p.2.2)
    (hpi : ℓ.wilsonInnerWeight X p ≠ 0) (hpW : plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.supportPlus)
    (F : GField G C.size) :
    (plaqDev ((hX.realLabelConfig hL 𝔫 W B 0).extend F) p : ℝ) ≤ (C.L : ℝ) ^ 2 * (K.B₃ * a) *
      (C.spacing 0 / C.spacing
        ((ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc p.1)) ^ 2 := by
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have hB₃ := K.B₃_nonneg
  have haK' : a ≤ 𝔫.cubeTest.a₁v := haK.trans_eq hS.a₁v_eq.symm
  have hτ : 𝔫.𝔱 = TransportRule.ofRetained C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG .mean := by
    rw [h𝔱.transport_eq, TransportRule.ofRetained_mean]
  have HD := hS.minimiserHyp_stageLocalSeq hX hL 0
  obtain ⟨hmin, -⟩ := HD.isMinimal_and_isAxialGaugeOn hτ (hW.mono haK')
    (F := (hX.realLabelConfig hL 𝔫 W B 0).extend F)
    (by rw [restrict_extend, IsSmallOld.realLabelConfig, IsSmallOld.localMinimiser,
      HD.measurableAxialMinimiser_eq])
  have hcor (z) (hz : z ∈ plaqCorners p.1 p.2.1 p.2.2) : z ∈ (C.pi n ℓ.ord_le).unionSites X :=
    by_contra fun h ↦ hpi (wilsonInnerWeight_eq_zero_of_notMem hz h)
  refine (HD.plaqDev_le_of_isMinimal hB₃ ha haK' hW hmin p
    (mem_plaquettesIn.2 ⟨hp, subset_inter (fun _ ↦ hcor _) hpW⟩)).trans ?_
  -- the layers of the base point
  have hin : p.1 ∈ ℓ.wilsonInnerSites X := by
    refine mem_wilsonInnerSites.2 ⟨hcor _ (mem_plaqCorners_self ..), fun y hy ↦ ?_⟩
    have h := of_not_not fun h ↦ hpi (ite_eq_right h)
    exact h _ (mem_plaqCorners_self ..) y hy
  set j := (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc p.1 with hj
  have hjΩ : p.1 ∈ (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).Ω j :=
    ((ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.mem_iff p.1 _).2 le_rfl
  have hjn : j ≤ n := DomainSeq.le_of_mem_Ω (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hjΩ
  have hle : j ≤ (hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc p.1 :=
    ((hX.stageLocalSeq hL 𝔫 0).toDomSeq.mem_iff p.1 _).1
      (hX.mem_stageLocalSeq_Ω_of_mem_wilsonInnerSites hL 𝔫 hjn hin
        (DomainSeq.localisedSeq_Ω_subset _ hjΩ))
  have h₀ := C.spacing_pos 0
  have h₁ := C.spacing_pos j
  have h₃ := C.spacing_pos ((hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc p.1)
  have h₂ : C.spacing j ≤ C.spacing ((hX.stageLocalSeq hL 𝔫 0).toDomSeq.sc p.1) :=
    C.spacing_monotone hle
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (div_le_div_of_nonneg_left h₀.le h₁ h₂) 2) (by positivity)

/-- In step (1) of `prop:lumped-real` the plaquettes omitted from both minimisations
have the same action, by the layer-zero convention after `def:successive-sequences`. -/
private theorem action_le_on_component {hr : G.IsLogRadius r} {hG : G.LieInput}
    {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
    {hL : 28 ≤ C.L} {W : Data G C.toScales} {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG}
    {a : ℝ} (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hreg : ∀ m, P.oldOrder n + m ≤ n →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X)
        (hX.realLabelData hL 𝔫 W B m) a)
    (hle : (hX.realLabelConfig hL 𝔫 W B P.depth).action ≤ (hX.realLabelConfig hL 𝔫 W B 0).action)
    (F : GField G C.size) :
    (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) 1
      ((hX.realLabelConfig hL 𝔫 W B P.depth).extend F).toConfig).re ≤
    (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) 1
      ((hX.realLabelConfig hL 𝔫 W B 0).extend F).toConfig).re := by
  have hext (U : SupportField G (ℓ.componentSupport X)) :
      (plaquetteActionOn (ℓ.componentSupport X) 1 (U.extend F).toConfig).re = U.action := by
    rw [← re_plaquetteActionOn_one]
    refine congrArg Complex.re (plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := 1) ?_)
    rw [Config.gauge_one]
    exact fun b hb ↦ congrArg Subtype.val (extend_congr _ _ _ hb)
  rw [← sub_nonpos, ← Complex.sub_re, ℓ.hasCollar_supportPlus.plaquetteActionOn_sub_eq 1,
    Complex.sub_re, ← Label.componentSupport, hext, hext]
  · exact sub_nonpos.2 hle
  intro b _ h₀ h₁
  rw [GField.toConfig_apply, GField.toConfig_apply]
  by_cases hb : b ∈ bondsIn (ℓ.componentSupport X)
  · have key (m : ℕ) (hm : P.oldOrder n + m ≤ n) :
        (hX.realLabelConfig hL 𝔫 W B m).extend F b.1 b.2 = W.background b.1 b.2 := by
      have hΩ : (hX.stageLocalSeq hL 𝔫 m).Ω 1 ⊆ ℓ.Ω 1 :=
        (DomainSeq.localisedSeq_Ω_subset 1).trans (hX.stageΩ_one m).subset
      have h := extend_background_apply_of_notMem_Ω_one
        (hX.localMinimiser_mem_regularFields_inter_fieldsWithData hS hL ha haK (hreg m hm)).2
        (μ := b.1) (y := b.2) (mt (@hΩ _) h₀) (mt (@hΩ _) h₁)
      refine (extend_congr F _ _ hb).trans (h.trans ?_)
      rw [Data.background, Data.background, hX.realLabelData_zero hL 𝔫]
    rw [key _ (Nat.sub_add_cancel hX.isActive.depth_lt.le).le, key _ (P.oldOrder_le n)]
  · rw [extend_of_notMem _ _ hb, extend_of_notMem _ _ hb]

omit [NeZero N] [CompactSpace G.carrier] in
/-- Both shell weights in steps (4) and (5) of `prop:lumped-real` read only the minimiser. -/
private theorem shell_actions_eq {C : CubeSystem} {n : ℕ} {ℓ : Label C n}
    {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (U : SupportField G (ℓ.componentSupport X))
    (F : GField G C.size) (ζ : Site C.size × Fin 4 × Fin 4 → ℝ)
    (hζ : ζ = ℓ.boxShellActionWeight P.toOperationParams X ∨ ζ = 1 - ℓ.boxActionWeight X) :
    plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ (U.extend 1).toConfig =
      plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ (U.extend F).toConfig := by
  have hz (p) (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
      (hs : p ∉ plaquettesIn (ℓ.componentSupport X)) : ζ p = 0 := by
    have h := hX.boxShellActionWeight_eq_zero_of_notMem_componentSupport hp hs
    rcases hζ with rfl | rfl
    · exact h
    obtain ⟨hlt, hpX⟩ := mem_plaquettesIn.1 hp
    obtain ⟨z, hz, hn⟩ := not_subset.1 fun h ↦ hs (mem_plaquettesIn.2 ⟨hlt, h⟩)
    have h₂ : z ∈ ℓ.oldNbhd X (P.oldOrder n) 2 := by
      by_contra h'
      exact hn (hX.mem_componentSupport_of_notMem_oldNbhd (hpX hz) h')
    rw [Pi.sub_apply, Pi.one_apply, hX.boxActionWeight_eq_add, h,
      hX.boxOldActionWeight_eq_one hlt.ne hz h₂, add_zero, sub_self]
  rw [plaquetteActionOn_eq_of_subset (ℓ.componentSupport_subset X) hz,
    plaquetteActionOn_eq_of_subset (ℓ.componentSupport_subset X) hz]
  refine plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := 1) ?_
  rw [Config.gauge_one]
  exact fun b hb ↦ congrArg Subtype.val (extend_congr _ _ _ hb)

variable [ConnectedSpace G.carrier] {hr : G.IsLogRadius r} {hG : G.LieInput}
  {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **Step (4) of the local part** (Core, `prop:lumped-real`, "The local part", (4)): by
`prop:wilson-terms`, `g_n⁻²[A(ζ, c^{(N)}_X) - A(ζ_X, U^r_0)] ≥ -η_W(ε)`, `ζ = ζ_X(1 - ζ₁)`, since
the quadratic form of `eq:wilson-terms` is nonnegative. -/
theorem HasSupportMovedMinimiser.exists_wilsonTerms_le {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}
    {Q : LocalisedBackgroundConstants} (hK : K.IsMinimalOrbit hr hG)
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q)
    (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc) :
    ∃ a₀ δ C₀ c : ℝ, 0 < a₀ ∧ 0 < δ ∧ 0 ≤ C₀ ∧ 0 < c ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F B' B →
      ∃ W : Data G C.toScales,
        W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B' F.toComplex ∧
        (𝔫.g n ^ 2)⁻¹ * (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
              (ℓ.boxActionWeight X)
              ((ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V).extend 1).toConfig).re -
            (𝔫.g n ^ 2)⁻¹ * (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X)
              (ℓ.boxShellActionWeight P.toOperationParams X)
              ((hX.realLabelConfig hL 𝔫 W B P.depth).extend 1).toConfig).re ≤
          wilsonTermsBound C P n C₀ c (𝔫.g n) ε := by
  obtain ⟨a₀, δ, C₀, c, ha₀, hδ, hC₀, hc₀, H⟩ := hS.exists_wilsonTerms hK hMc hc hb hQ hsum
  refine ⟨a₀, δ, C₀, c, ha₀, hδ, hC₀, hc₀, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, hc₁, hle, hcX, H⟩ := H a ha haa
  refine ⟨c₁, cX, hc₁, hle, hcX, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V F B' B hF
  obtain ⟨W, W₀, hW, -, H⟩ := H C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V F B' B hF
  refine ⟨W, hW, ?_⟩
  have h := (abs_le.1 (H _ (restrict_extend 1 (hX.realLabelConfig hL 𝔫 W₀ B P.depth))).2).2
  rw [inv_pow] at h
  exact (le_add_of_nonneg_right (mul_nonneg (by positivity) (sum_nonneg fun p _ ↦
    mul_nonneg (boxShellActionWeight_mem_Icc ..).1 (sq_nonneg _)))).trans h

/-- **The bound of the local part at a real pair** (Core, `prop:lumped-real`, the proof, "The local
part").  Let `K`, `Kd` be numbers of `thm:minimiser` and `lem:support-moved-minimiser`, and `Q'` of
`prop:comparison`.  There are `C_o`, `Cω` and a threshold for `M_c = L^{eMc}`; for numbers `c₉`,
`B₈`, `c₁₀` of `prop:free-data` and `prop:box-general` and `Q` of `lem:two-minimisers`(ii) at `M_c`
there are `a₀`, `δ`, `C₀`, `c`, `A`; and for `a_⋆ ≤ a₀` numbers `c₁₀'`, `c_X`, with the following
property.  Let `X` be small and old, let the plaquettes of `V` in `X` be at most `ε`, let the real
fields `F`, `B'`, `B_j` have the bounds of `lem:label-data-real`, and let `ε` and the size of the
data be small.  Then, with `c^{(0)}_X` and `U^r_0` formed at `V`,

`W^loc_X ≤ -A(g''(·)⁻²χ_{W_h}, U_{h,1/2}(F)) + η_W(ε) + 3ω' + ω₅ + 3(N + 1)β 𝒩_𝖻 t²`,

for the couplings of an admissible system of parameters, with `|g_{i-1}⁻² - g_i⁻²| ≤ β` for
`h ≤ i ≤ n`, `t = 2L²B₃a_⋆`,

* `η_W(ε)` the number of `prop:wilson-terms` (`wilsonTermsBound`);
* `ω' = C_o N g_n⁻² (LMR_{h+1})⁴ a_⋆ ω_o`, `ω_o = Cω a_⋆ e^{-½δ₂LMR_{h+1}}`, the number of
  `lem:old-region-configuration` (`Label.oldRegionActionBound`);
* `ω₅ = A g_n⁻² (LMR_n)⁴ a_⋆² e^{-δ₂MR_n/8}`;
* `𝒩_𝖻` the number of `lem:wilson-tail` (`Label.wilsonCount`): the sites of `X^∼` outside `W_h`, in
  the units of the layers of the label localised to the body of `X`.  It is at most
  `3N(100LMR_{h+1})⁴`
  (`Label.IsSmallOld.wilsonCount_bodyDomain_le`). -/
theorem HasSupportMovedMinimiser.exists_re_localWilsonPartInner_le (hL28 : 28 ≤ L)
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    {Q' : ComparisonConstants} (hQ' : Q'.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (Co Cω : ℝ) (eMc₀ : ℕ), 0 ≤ Co ∧ 0 ≤ Cω ∧
      ∀ ⦃eMc : ℕ⦄ ⦃c₉ B₈ c₁₀ C₁₄ : ℝ⦄ ⦃Q : LocalisedBackgroundConstants⦄,
      eMc₀ ≤ eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ →
      K.TwoMinimisersComparison hr hG eMc Kd Q →
      summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc →
    ∃ a₀ δ C₀ c A : ℝ, 0 < a₀ ∧ 0 < δ ∧ 0 ≤ C₀ ∧ 0 < c ∧ 0 ≤ A ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales)
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V F B' B →
      ∃ W : Data G C.toScales,
        W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B' F.toComplex ∧
        ∀ (s : StepNumbers) (D : ThresholdData) (β : ℝ) (φ : ℕ → Site C.size → ℝ),
          ℓ.Separated → ℓ.AreCutoffs φ → s.IsAdmissible D C → 𝔫.g = s.g →
          (∀ i, P.oldOrder n ≤ i → i ≤ n → |(s.g (i - 1) ^ 2)⁻¹ - (s.g i ^ 2)⁻¹| ≤ β) →
          (ℓ.localWilsonPartInner X 𝔫.g φ
              ((hX.realLabelConfig hL 𝔫 W B 0).extend F.background).toConfig
              ((ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V).extend 1).toConfig).re ≤
            -(weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator
                (invCouplingSq 𝔫.g φ n))
                ((ℓ.boxHalfMinimiser P X 𝔫 F).extend F.background).toConfig).re +
              wilsonTermsBound C P n C₀ c (𝔫.g n) ε +
              3 * oldRegionActionBound C P n Co Cω (Q'.δ₂ / 2) (𝔫.g n) +
              A * (𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R n) ^ 4 * P.aStar ^ 2 *
                Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) +
              3 * (P.depth + 1) * β * ℓ.wilsonCount P.toOperationParams X
                (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc *
                (2 * (C.L : ℝ) ^ 2 * K.B₃ * P.aStar) ^ 2 := by
  obtain ⟨Co, Cω, eMc₀, hCo, hCω, H₂⟩ := hS.exists_norm_oldRegionAction_sub_le hL28 hK hQ'
  refine ⟨Co, Cω, eMc₀, hCo, hCω, fun eMc c₉ B₈ c₁₀ C₁₄ Q heMc₀ hMc hc hb hQ hsum ↦ ?_⟩
  have hδQ := log_le_of_summationR1_le Q.δ₂_pos hsum
  obtain ⟨a₁, δ₁, ha₁, hδ₁, H₁⟩ := hS.exists_action_realLabelConfig_le hK hMc hc hb hQ
  obtain ⟨a₂, δ₂, ha₂, hδ₂, H₂⟩ := H₂ heMc₀ hMc hc hb hQ
  obtain ⟨a₄, δ₄, C₀, c, ha₄, hδ₄, hC₀, hc₀, H₄⟩ := hS.exists_wilsonTerms_le hK hMc hc hb hQ hsum
  obtain ⟨a₅, δ₅, A, ha₅, hδ₅, hA, H₅⟩ := hS.exists_norm_outerAction_sub_le hK hMc hc hb hQ hδQ
  obtain ⟨a₆, δ₆, ha₆, hδ₆, H₆⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  have hK₁ := K.a₁v_pos
  refine ⟨min a₁ (min a₂ (min a₄ (min a₅ (min a₆ (K.a₁v / 2))))),
    min δ₁ (min δ₂ (min δ₄ (min δ₅ δ₆))), C₀, c, A,
    by positivity, by positivity, hC₀, hc₀, hA, fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨haa₁, haa₂, haa₄, haa₅, haa₆, haa₇⟩ := haa
  obtain ⟨c₁, X₁, hc₁, hcc, hX₁, H₁⟩ := H₁ a ha haa₁
  obtain ⟨c₂, X₂, hc₂, -, hX₂, H₂⟩ := H₂ a ha haa₂
  obtain ⟨c₄, X₄, hc₄, -, hX₄, H₄⟩ := H₄ a ha haa₄
  obtain ⟨c₅, X₅, hc₅, -, hX₅, H₅⟩ := H₅ a ha haa₅
  obtain ⟨c₆, X₆, hc₆, -, hX₆, H₆⟩ := H₆ a ha haa₆
  refine ⟨min c₁ (min c₂ (min c₄ (min c₅ c₆))), min X₁ (min X₂ (min X₄ (min X₅ X₆))),
    by positivity, (min_le_left _ _).trans hcc, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V F B' B hF
  simp only [le_min_iff] at hsize
  obtain ⟨w₁, w₂, w₄, w₅, w₆⟩ := hsize
  have hcle {x y : ℝ} (hx : x ≤ 5 * min c₁ (min c₂ (min c₄ (min c₅ c₆))))
      (h : min c₁ (min c₂ (min c₄ (min c₅ c₆))) ≤ y) : x ≤ 5 * y :=
    hx.trans (mul_le_mul_of_nonneg_left h (by norm_num))
  have hδle {δ' x : ℝ} (h : min δ₁ (min δ₂ (min δ₄ (min δ₅ δ₆))) ≤ δ')
      (hx : Label.labelDataSize C P n (min δ₁ (min δ₂ (min δ₄ (min δ₅ δ₆)))) ε ≤ x) :
      Label.labelDataSize C P n δ' ε ≤ x := (Label.labelDataSize_antitone h).trans hx
  let d : RealLabelSetting K hr hG eMc :=
    { C := C
      hL := hL
      𝔫 := 𝔫
      setting := h𝔫
      mean := h𝔱
      n := n
      ℓ := ℓ
      P := P
      X := X
      hX := hX
      ε := ε
      ε_pos := hε
      R := R
      V := V
      F := F
      B' := B'
      B := B
      realFields := hF }
  obtain ⟨W, hW, H₁⟩ := H₁ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε (hcle h16 (by simp))
    (hcle h5 (by simp)) (hδle (by simp) w₁) R V F B' B hF
  obtain ⟨W₂, hW₂, H₂⟩ := H₂ d hPa
    ⟨hcle h16 (by simp), hcle h5 (by simp), hδle (by simp) w₂⟩
  obtain ⟨W₄, hW₄, H₄⟩ := H₄ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε (hcle h16 (by simp))
    (hcle h5 (by simp)) (hδle (by simp) w₄) R V F B' B hF
  obtain ⟨W₅, hW₅, H₅⟩ := H₅ d hPa
    ⟨hcle h16 (by simp), hcle h5 (by simp), hδle (by simp) w₅⟩
  obtain ⟨W₆, hW₆, H₆⟩ := H₆ C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε (hcle h16 (by simp))
    (hcle h5 (by simp)) (hδle (by simp) w₆) R V F B' B hF
  obtain rfl : W₂ = W := Data.toComplex_injective (hW₂.trans hW.symm)
  obtain rfl : W₄ = W₂ := Data.toComplex_injective (hW₄.trans hW.symm)
  obtain rfl : W₅ = W₄ := Data.toComplex_injective (hW₅.trans hW.symm)
  obtain rfl : W₆ = W₅ := Data.toComplex_injective (hW₆.trans hW.symm)
  refine ⟨W₆, hW, fun s D β φ hℓ hφ hs hg hβ ↦ ?_⟩
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have h0 : P.oldOrder n + 0 ≤ n := P.oldOrder_le n
  have haP := P.aStar_pos
  have hB₃ := K.B₃_nonneg
  have hmono := H₁ 0 P.depth (Nat.zero_le _) hdepth.le
  have haK : 2 * P.aStar ≤ K.a₁v := by rw [hPa]; linarith
  have hact := action_le_on_component h𝔫 (by positivity) haK H₆ hmono F.background
  have hshell := shell_actions_eq hX (hX.realLabelConfig hL 𝔫 W₆ B P.depth) F.background
  rw [hshell _ (.inl rfl)] at H₄
  have hout := H₅ (𝔫.g n)
  rw [hshell _ (.inr rfl)] at hout
  have hone := mul_le_mul_of_nonneg_left
    (max_le ((H₂ 0 h0).1 (𝔫.g n)) ((H₂ P.depth hdepth.le).1 (𝔫.g n))) zero_le_two
  rw [← mul_max_of_nonneg _ _ (by positivity)] at hone
  refine (hX.re_localWilsonPartInner_le hℓ hφ (hg ▸ hβ)
    (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)).toDomSeq.sc
    (t := 2 * (C.L : ℝ) ^ 2 * K.B₃ * P.aStar) (fun p hp hpW hpi ↦ ?_) hact (le_max_left _ _)
    (le_max_right _ _) H₄ hout (hg ▸ (H₂ 0 h0).2 hℓ hφ hs)).trans ?_
  · have hΩ : p.1 ∈ ℓ.Ω 1 := by
      by_contra h
      exact hpW (hX.sdiff_Ω_one_subset_oldNbhd 0 (mem_sdiff.2 ⟨by
        exact by_contra fun hn ↦ hpi (wilsonInnerWeight_eq_zero_of_notMem
          (mem_plaqCorners_self ..) hn), h⟩))
    refine (hX.plaqDev_realLabelConfig_zero_le_bodyDomain h𝔫 h𝔱 hL (by positivity)
      haK (H₆ 0 h0) hp hpi ?_ F.background).trans_eq (by ring)
    exact fun z hz ↦ ℓ.hasCollar_supportPlus z p.1 hΩ
      ((dinf_le_one_of_mem_plaqCorners hp.ne hz (mem_plaqCorners_self ..)).trans
        (Nat.mul_pos two_pos C.L_pos))
  · linarith

end CoreLean.WilsonLoop
