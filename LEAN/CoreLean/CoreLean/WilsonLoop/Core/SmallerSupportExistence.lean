import CoreLean.MovedTransports
import CoreLean.WilsonLoop.Core.AxialStraightData
import CoreLean.WilsonLoop.Core.MinimiserSetting
import CoreLean.WilsonLoop.Core.MovedAverageDeviation
import CoreLean.WilsonLoop.Core.RegularDataPerturbation
import CoreLean.WilsonLoop.Core.SmallerSupport
import CoreLean.WilsonLoop.Core.StepRegionDistance

/-!
# The numbers of the new background on a smaller support — `lem:localised-background`

The numbers `a_∘`, `C_c`, `C_s`, `C_gm`, `C'_3`, `δ₂` of Core `lem:localised-background`
(`Continuum Limit Drafts/BALABAN_CORE.tex`; `LocalisedBackgroundConstants`,
`MinimiserConstants.IsLocalisedBackgroundConstants` in `Core/SmallerSupport.lean`) exist for
every block size `M_c` beyond a bound.

## Main statements

* `CoreLean.WilsonLoop.MinimiserConstants.IsLocalisedBackgroundSetting.mixedData_eqOnLayers`,
  `….mixedData_eq_of_notMem_collarBonds`: the data of `U_Y` are the averages of `U_{n+1}` at the
  bonds of the layers of the new sequence in `Y`, and so off the set `S` of the lemma (`B = 0`
  off `S`).
* `CoreLean.WilsonLoop.MinimiserConstants.exists_mixedData_deviationOnLayersLe`: the data of
  `U_Y` deviate from the averages of `U_{n+1}` by at most `C_s B₃ ε'` on the bonds of the layers
  of `{Ω'_i}` in `Y`, with `C_s` depending on `G`, `r_G` and `L` only (`cor:axial-straight`,
  `exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet`, with the two
  properties of the lemma, `IsLocalisedBackgroundSetting.centre_mem_Ω_succ_iff`).
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_mixedDataRegular`: the data of
  `U_Y` are regular, from the regularity of the averages of `U_{n+1}` (`lem:two-minimisers`(i),
  `isRegularData_averages_extend_of_mem_regularFields`), the deviation, and
  `thm:background-field`(iii) (`exists_isRegularData_of_deviationOnLayersLe`).
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_localisedComparison`: parts (i),
  (ii) of the lemma (`sorry`: `prop:comparison`(ii), (iii), `lem:gauged-bound`).
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_movedAverageLe`:
  `prop:relative-average-order`(vi) in the setting, from the proposition for `fieldAverage`
  (`exists_bondDeviation_fieldAverage_move_le`) and the regularity of `U_{n+1}`
  (`thm:minimiser`(i)).
* `CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.exists_isLocalisedBackgroundConstants`:
  there are numbers of the lemma for every block size `M_c` beyond a bound.

## Implementation notes

* **Homes.**  `DomainSeq.MinimiserHyp.axialMinimiser_mem_constraintSet` belongs to
  `Core/AxialMinimiser.lean`, next to `DomainSeq.MinimiserHyp.axialMinimiser_mem`; it is here
  because that file has many dependents.

## References

* Core, `lem:localised-background`, `prop:comparison`, `lem:two-minimisers`, `cor:axial-straight`,
  `lem:gauged-bound`, `prop:relative-average-order`(vi), `thm:minimiser`(i).
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **The minimiser for regular data lies in the constraint set** (`thm:minimiser`(i)): for data
regular with a constant `0 ≤ ε₁ ≤ a^v_1`, the minimiser lies in `𝔘_W(B₃ ε₁) ∩ 𝔙_W(V)`
(`DomainSeq.MinimiserHyp.axialMinimiser_mem`, without the maximum with `0`). -/
theorem DomainSeq.MinimiserHyp.axialMinimiser_mem_constraintSet [NeZero N] {G : GaugeGroup N}
    [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {W : Finset (Site S.size)}
    {a₀v a₁v B₃ : ℝ} (H : D.MinimiserHyp hr W hG a₀v a₁v B₃) (𝔱 : TransportRule G S)
    {V : Data G S} {ε₁ : ℝ} (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v) (hV : IsRegularData hr D W V ε₁) :
    axialMinimiser hr D W hG 𝔱 a₀v a₁v V ∈ constraintSet hr D W hG (B₃ * ε₁) V := by
  have h := H.axialMinimiser_mem 𝔱 hε₁ hV
  rwa [max_eq_left hε₁₀] at h

namespace MinimiserConstants

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

namespace IsLocalisedBackgroundSetting

variable {eMc : ℕ} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
  {heMc : eMc ≤ S.mT} {D' : DomainSeq S eMc heMc 27} {heM₁ : K.eM₁ ≤ S.mT + S.k}
  {W : D.Support K.eM₁ heM₁ K.R₂} {Y : D'.Support K.eM₁ heM₁ K.R₂} {n : ℕ} {hn : n + 1 ≤ S.k}
  {V : Data G S} {V' : GField G (S.cellNum (n + 1))} {Vn : GField G (S.cellNum n)} {ε : ℝ}

/-- The separation `R ≥ 27` of the new sequence is not `0`. -/
theorem neZero (hX : K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε) : NeZero R :=
  ⟨by have := hX.twentySeven_le; omega⟩

/-- **The ends of a bond which is not a bond of the new sequence are near the complement of `Y`**
(Core, the proof of `lem:localised-background`, "its ends lie within the distance
`20 M_c a_{n+1} + a_n ≤ 21 M_c a_{n+1}` of the complement of `Y`"): a bond of the layer `i ≤ n + 1`
of `{Ω'_i}` which is not a bond of the layer `i` of the new sequence has an end within
`20 M_c a_{n+1}` of the complement of `Y`, by the first property, and its ends are at the distance
`a_i` of each other. -/
theorem centre_mem_siteNbhd_of_notMem_layerBonds
    (hX : K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε) {i : ℕ} (hin : i ≤ n + 1)
    {hi : i ≤ S.k} {c : Fin 4 × Site (S.cellNum i)} (hcL : c ∈ D'.layerBonds i hi)
    (hcD : c ∉ D.layerBonds i hi) {y : Site (S.cellNum i)} (hy : y ∈ bondEnds c) :
    (S.cells i hi).centre y ∈ siteNbhd Y.sitesᶜ (21 * S.L ^ eMc * S.L ^ (n + 1)) := by
  refine siteNbhd_mono subset_rfl ?_ (siteNbhd_siteNbhd_subset _ _ _
    (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting
      (hX.layerBonds_sdiff_subset i hi (mem_sdiff.2 ⟨hcL, hcD⟩)) hy))
  have h₁ : S.L ^ i ≤ S.L ^ (n + 1) := Nat.pow_le_pow_right S.L_pos hin
  have h₂ : S.L ^ (n + 1) ≤ S.L ^ eMc * S.L ^ (n + 1) :=
    Nat.le_mul_of_pos_left _ (pow_pos S.L_pos _)
  rw [mul_assoc, mul_assoc]
  omega

/-- **A bond of a layer `i ≤ n` of `{Ω'_i}` in `Y` does not leave `Ω_{n+1}`** (Core, the remark
after `lem:localised-background`: such a bond "is not a bond of a layer of the new sequence, whose
layers below `n + 1` lie outside `Ω_{n+1}`; so it lies in `S` by the first property, and the second
property excludes it"): in the setting of the lemma, of the two ends of a bond of the layer `i ≤ n`
of `{Ω'_i}` with both ends in `Y`, either both lie in `Ω_{n+1}` or neither does.  If one does, the
bond has an end within `20 M_c a_{n+1}` of the complement of `Y`, and both ends lie within
`20 M_c a_{n+1} + a_i ≤ 21 M_c a_{n+1}` of it and within `a_i < 2 a_{n+1}` of each other. -/
theorem centre_mem_Ω_succ_iff
    (hX : K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε) {i : ℕ} (hin : i ≤ n)
    {hi : i ≤ S.k} {c : Fin 4 × Site (S.cellNum i)} (hcL : c ∈ D'.layerBonds i hi)
    (hc : (S.cells i hi).centre c.2 ∈ Y.sites)
    (hc' : (S.cells i hi).centre (c.2 + unit _ c.1) ∈ Y.sites) :
    (S.cells i hi).centre c.2 ∈ D.Ω (n + 1) ↔
      (S.cells i hi).centre (c.2 + unit _ c.1) ∈ D.Ω (n + 1) := by
  by_contra hne
  have hanti : D.Ω (n + 1) ⊆ D.Ω (i + 1) := D.Ω_anti (by omega)
  -- the bond is not a bond of the layer `i` of the new sequence, which does not meet `Ω_{i+1}`
  have hcD : c ∉ D.layerBonds i hi := fun h ↦ by
    obtain ⟨-, h₁, h₂⟩ := D.mem_layerBonds.1 h
    exact hne (iff_of_false (mt (@hanti _) h₁) (mt (@hanti _) h₂))
  -- its ends lie within `a_i` of each other
  have hd : Blocks.dinf ((S.cells i hi).centre c.2) ((S.cells i hi).centre (c.2 + unit _ c.1)) ≤
      S.L ^ (n + 1) :=
    ((S.cells i hi).dinf_centre_add_unit_le c.2 c.1).trans
      (Nat.pow_le_pow_right S.L_pos (by omega))
  have hd' := (Blocks.dinf_comm _ _).trans_le hd
  have hpow : 0 < S.L ^ (n + 1) := pow_pos S.L_pos _
  have hn₁ := hX.centre_mem_siteNbhd_of_notMem_layerBonds (Nat.le_succ_of_le hin) hcL hcD
    (Sym2.mem_mk_left _ _)
  have hn₂ := hX.centre_mem_siteNbhd_of_notMem_layerBonds (Nat.le_succ_of_le hin) hcL hcD
    (Sym2.mem_mk_right _ _)
  -- so the second property puts both ends in `Ω_{n+1}` if one is
  refine hne ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine (hX.mem_or_le_dinf _ hc' hn₂).resolve_right fun h' ↦ ?_
    have := (h' _ h).trans hd'
    omega
  · refine (hX.mem_or_le_dinf _ hc hn₁).resolve_right fun h' ↦ ?_
    have := (h' _ h).trans hd
    omega

/-- **The data of `U_Y` are the averages of `U_{n+1}` on the layers of the new sequence** (Core, the
proof of `lem:localised-background`, "the function `B`"): at every bond `c` with both ends in `Y`
of a layer `i` of the new sequence, `𝖣(c) = M^i(U_{n+1})(c)`.  As `Y ⊆ Ω_n` and `Ω_{n+2} = ∅`, `c`
is a bond of the layer `n + 1`, with an end in `Ω_{n+1}`, or of the layer `n`, with no end in
`Ω_{n+1}`.  In the first case both sides are the datum `V_{n+1}(c)`, in the second `V_n(c)`
(`thm:minimiser`(i); `lem:chain-transport`(iii), `fieldAverage_straightExt_self`).  The transport
rule of the axial gauge plays no role. -/
theorem mixedData_eqOnLayers (hK : K.IsMinimalOrbit hr hG)
    (hX : K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε) (𝔱 : TransportRule G S) :
    (mixedData S hr (D.Ω (n + 1)) n hn V' Vn).EqOnLayers D Y.sites
      (Data.averages hr (stepBackgroundField hr D W.sites hG 𝔱 K.a₀v K.a₁v V)) := by
  refine ⟨fun i hi c hcL hc hc' ↦ ?_⟩
  have := hX.neZero
  have hU := (hK.minimiserHyp hX.fits W).axialMinimiser_mem_constraintSet 𝔱 hX.ε_nonneg
    hX.ε_le_a₁v hX.isRegularData
  obtain ⟨hcW, hcΩ⟩ := mem_inter.1 (hX.Y_subset hc)
  obtain ⟨hcW', -⟩ := mem_inter.1 (hX.Y_subset hc')
  -- the averages of `U_{n+1}` are the data `V`
  rw [Data.averages_apply_of_le hr _ hi]
  refine Eq.trans ?_ (hU.2 i hi c hcL hcW hcW').symm
  obtain ⟨hcD, hcD₁, hcD₂⟩ := D.mem_layerBonds.1 hcL
  -- the bond lies in the layer `n + 1` or in the layer `n`
  have hin : i ≤ n + 1 := not_lt.1 fun h ↦ D.notMem_layerBonds_of_lt hX.Ω_eq_empty hi h c hcL
  have hni : n ≤ i := not_lt.1 fun h ↦ hcD₁ (D.Ω_anti h hcΩ)
  obtain rfl | rfl : i = n + 1 ∨ i = n := by omega
  · exact ((mixedData_of_mem hi (Scales.mem_bondsMeeting.2 hcD)).trans
      (congrFun₂ (fieldAverage_straightExt_self S hr hi V') c.1 c.2)).trans
      (hX.eqOnLayer_succ c hcL hcW hcW').symm
  · exact ((mixedData_of_notMem hi (mt Scales.mem_bondsMeeting.1 (not_or.2 ⟨hcD₁, hcD₂⟩))).trans
      (congrFun₂ (fieldAverage_straightExt_self S hr hi Vn) c.1 c.2)).trans
      (hX.eqOnLayer c hcL hcW hcW').symm

/-- **`B = 0` off the set `S`** (Core, `lem:localised-background`(i) and its proof, "the function
`B`"): at a bond of a layer of `{Ω'_i}` with both ends in `Y` which has no end within
`20 M_c a_{n+1}` of the complement of `Y` (`DomainSeq.collarBonds`), the data `𝖣` of `U_Y` are the
averages `𝖵` of `U_{n+1}`: by the first property the bond is a bond of the same layer of the new
sequence (`mixedData_eqOnLayers`).  The decay in `d'(y, S)` of part (ii) of the lemma rests on
this. -/
theorem mixedData_eq_of_notMem_collarBonds (hK : K.IsMinimalOrbit hr hG)
    (hX : K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε) (𝔱 : TransportRule G S)
    {i : ℕ} {hi : i ≤ S.k} {c : Fin 4 × Site (S.cellNum i)} (hcL : c ∈ D'.layerBonds i hi)
    (hc : (S.cells i hi).centre c.2 ∈ Y.sites)
    (hc' : (S.cells i hi).centre (c.2 + unit _ c.1) ∈ Y.sites)
    (hcS : c ∉ D'.collarBonds Y.sites (20 * S.L ^ eMc * S.L ^ (n + 1)) i hi) :
    mixedData S hr (D.Ω (n + 1)) n hn V' Vn i c.1 c.2 =
      Data.averages hr (stepBackgroundField hr D W.sites hG 𝔱 K.a₀v K.a₁v V) i c.1 c.2 := by
  refine (hX.mixedData_eqOnLayers hK 𝔱).layer i hi c (by_contra fun hcD ↦ hcS ?_) hc hc'
  exact DomainSeq.mem_collarBonds.2
    ⟨hcL, hX.layerBonds_sdiff_subset i hi (mem_sdiff.2 ⟨hcL, hcD⟩)⟩

end IsLocalisedBackgroundSetting

/-- **The data of `U_Y` are near the averages of `U_{n+1}`** (Core, the proof of
`lem:localised-background`, "the function `B`", by `cor:axial-straight`): for a compact group there
are numbers `C_s ≥ 1` and `c > 0`, depending on `G`, `r_G` and `L` only, such that for all numbers
`K` at which `thm:minimiser` holds, in every setting of the lemma
(`IsLocalisedBackgroundSetting`) with `B₃ ε' ≤ c`, the data of `U_Y` (`mixedData`) deviate from
the averages `𝖵_i = M^i(U_{n+1})` of the minimal configuration `U_{n+1}` of the new sequence on `W`
in the axial gauge of the mean transports (`stepBackgroundField`) by at most `C_s B₃ ε'`, at every
bond of a layer of `{Ω'_i}` with both ends in `Y` (`Data.DeviationOnLayersLe`).  With
`lem:logarithm`(ii), (iii) this is the Core's `𝖣 = e^{iB}𝖵` with `‖B‖_∞ ≤ 2 C_s B₃ ε'`.

The Core's proof.  Let `c` be a bond of the layer `i` of `{Ω'_i}` with both ends in
`Y ⊆ W ∩ Ω_n`; `i ≤ n + 1` as `Ω_{n+2} = ∅`.
* `i = n + 1`: `c` has an end in `Ω'_{n+1} ⊆ Ω_{n+1}`, so it is a bond of the layer `n + 1` of the
  new sequence, and the deviation is `0`
  (`IsLocalisedBackgroundSetting.mixedData_eqOnLayers`).
* `i ≤ n`: the ends lie both in `Ω_{n+1}` or both off it
  (`IsLocalisedBackgroundSetting.centre_mem_Ω_succ_iff`, by the two properties of the lemma), that
  is, both in the layer `Ω_j \ Ω_{j+1}` with `j = n + 1` or both in that with `j = n`, and the
  datum of `U_Y` at `c` is `M^i(Q^{s*}_j V_j)(c)`.  There `U_{n+1}` is in the axial gauge of the
  blocks of `T^{(j)}` (`def:axial-gauge`) with plaquettes at most `B₃ ε' (a₀/a_j)²`, and
  `M^j(U_{n+1}) = V_j`; `cor:axial-straight`
  (`exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet`, with the rule `m`)
  bounds the deviation by `C_s B₃ ε'`.  For the bonds of the layer `n` of the new sequence the Core
  has the deviation `0`, by the same lemma, which is not needed here.

At a bond with one end in `Ω_{n+1}` and the other off it the Core multiplies the datum of `U_Y` by
a mean transport of `V_n`, and `mixedData` carries no such factor: such a bond is a bond of the
layer `n + 1`, where the factor is `1`. -/
theorem exists_mixedData_deviationOnLayersLe (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ c : ℝ, 0 < c ∧ ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG →
      ∀ (eMc : ℕ) ⦃S : Scales⦄ ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄
      ⦃R : ℕ⦄ ⦃D : DomainSeq S e he R⦄ ⦃heMc : eMc ≤ S.mT⦄ ⦃D' : DomainSeq S eMc heMc 27⦄
      ⦃heM₁ : K.eM₁ ≤ S.mT + S.k⦄
      ⦃W : D.Support K.eM₁ heM₁ K.R₂⦄ ⦃Y : D'.Support K.eM₁ heM₁ K.R₂⦄ ⦃n : ℕ⦄
      ⦃hn : n + 1 ≤ S.k⦄ ⦃V : Data G S⦄ ⦃V' : GField G (S.cellNum (n + 1))⦄
      ⦃Vn : GField G (S.cellNum n)⦄ ⦃ε : ℝ⦄,
      K.IsLocalisedBackgroundSetting hr eMc D D' W Y hn V V' Vn ε → K.B₃ * ε ≤ c →
      (mixedData S hr (D.Ω (n + 1)) n hn V' Vn).DeviationOnLayersLe D' Y.sites
        (Data.averages hr (stepBackgroundField hr D W.sites hG (TransportRule.mean S hr hG)
          K.a₀v K.a₁v V))
        (Cs * (K.B₃ * ε)) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ :=
    exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet hr hG L
  refine ⟨Cs, hCs, cs, hcs, fun K hK eMc S e he R D heMc D' heM₁ W Y n hn V V' Vn ε hX hε ↦ ?_⟩
  intro i hi c hcL hc hc'
  have := hX.neZero
  have hδ : 0 ≤ K.B₃ * ε := mul_nonneg K.B₃_nonneg hX.ε_nonneg
  -- the minimal configuration `U_{n+1}` of the new sequence
  obtain ⟨U, hUe⟩ : ∃ U, axialMinimiser hr D W.sites hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V =
    U := ⟨_, rfl⟩
  have hM := hK.minimiserHyp hX.fits W
  have hU : U ∈ constraintSet hr D W.sites hG (K.B₃ * ε) V := hUe ▸
    hM.axialMinimiser_mem_constraintSet _ hX.ε_nonneg hX.ε_le_a₁v hX.isRegularData
  have hax : D.IsAxialGaugeOn W.sites (TransportRule.mean S hr hG) hr V U :=
    hUe ▸ hM.isAxialGaugeOn_axialMinimiser _ (hX.isRegularData.mono hX.ε_le_a₁v)
  have hV : Data.averages hr (stepBackgroundField hr D W.sites hG (TransportRule.mean S hr hG)
      K.a₀v K.a₁v V) i = fieldAverage S hr i hi (U.extend V.background) := by
    rw [stepBackgroundField, hUe, Data.averages_apply_of_le]
  have key := H hX.fits.L_eq .mean D W.Ω_one_subset hδ hε U hU hax
  rw [hV, bondDeviation_comm]
  -- the two ends of the bond
  obtain ⟨hcW, hcΩ⟩ := mem_inter.1 (hX.Y_subset hc)
  obtain ⟨hcW', hcΩ'⟩ := mem_inter.1 (hX.Y_subset hc')
  obtain ⟨hcD, hcD₁, hcD₂⟩ := D'.mem_layerBonds.1 hcL
  have hin : i ≤ n + 1 := by
    by_contra h
    exact D'.notMem_layerBonds_of_lt (subset_empty.1 (hX.Ω_eq_empty ▸ hX.Ω_subset (n + 2))) hi
      (not_le.1 h) c hcL
  have hΩ : ∀ x, x ∉ D.Ω (n + 1 + 1) := fun x hx ↦ notMem_empty x (hX.Ω_eq_empty ▸ hx)
  rcases hin.eq_or_lt with rfl | hin
  · -- a bond of the layer `n + 1` of the new sequence: the data agree
    have hcm : c ∈ D.layerBonds (n + 1) hi := D.mem_layerBonds.2
      ⟨hcD.imp (fun h ↦ hX.Ω_subset _ h) fun h ↦ hX.Ω_subset _ h, hΩ _, hΩ _⟩
    have h := (hX.mixedData_eqOnLayers hK (TransportRule.mean S hr hG)).layer _ hi c hcm hc hc'
    rw [hV] at h
    rw [bondDeviation_congr h.symm rfl, bondDeviation_self]
    exact zero_le
  have hiff := hX.centre_mem_Ω_succ_iff (Nat.le_of_lt_succ hin) hcL hc hc'
  by_cases h₁ : (S.cells i hi).centre c.2 ∈ D.Ω (n + 1)
  · -- both ends in `Ω_{n+1}`: the corollary with `j = n + 1`
    exact (bondDeviation_congr rfl (mixedData_of_mem hi
      (Scales.mem_bondsMeeting.2 (Or.inl h₁)))).trans_le
      (key hn hX.eqOnLayer_succ hin.le c (mem_inter.2 ⟨hcW, mem_sdiff.2 ⟨h₁, hΩ _⟩⟩)
        (mem_inter.2 ⟨hcW', mem_sdiff.2 ⟨hiff.1 h₁, hΩ _⟩⟩))
  · -- both ends off `Ω_{n+1}`: the corollary with `j = n`
    have h₂ := mt hiff.2 h₁
    exact (bondDeviation_congr rfl (mixedData_of_notMem hi
      (mt Scales.mem_bondsMeeting.1 (not_or.2 ⟨h₁, h₂⟩)))).trans_le
      (key (Nat.le_of_succ_le hn) hX.eqOnLayer (Nat.le_of_lt_succ hin) c
        (mem_inter.2 ⟨hcW, mem_sdiff.2 ⟨hcΩ, h₁⟩⟩) (mem_inter.2 ⟨hcW', mem_sdiff.2 ⟨hcΩ', h₂⟩⟩))

/-- **The data of `U_Y` are regular** (Core, the proof of `lem:localised-background`): for a
compact connected group and numbers `K` at which `thm:minimiser` holds, there is, for every block
size `M_c = L^{eMc}`, a threshold `a_∘ > 0` below which, in every setting of the lemma, the data
of `U_Y` are regular with `a^v_1` (`MixedDataRegular`: `U_Y` is the minimal configuration of
`thm:minimiser`).

*The averages of `U_{n+1}`*: `U_{n+1} ∈ 𝔘_W(B₃ ε')` (`thm:minimiser`(i)), so its averages `𝖵` on
the layers of `{Ω'_i}` are regular on `Y` with the constant `2 L² B₃ ε'`, for `L² B₃ ε' ≤ c₂`
(`lem:two-minimisers`(i), `isRegularData_averages_extend_of_mem_regularFields`).  *The function
`B`*: the data `𝖣` of `U_Y` deviate from `𝖵` by at most `C_s B₃ ε'` on the bonds of the layers of
`{Ω'_i}` in `Y` (`cor:axial-straight` with the two properties of the lemma,
`exists_mixedData_deviationOnLayersLe`).  *The regularity*: with `ε_♯ = (2 L² + C_s) B₃ ε'`, the
data `𝖣` are regular with the constant `C ε_♯ ≤ a^v_1` (`thm:background-field`(iii),
`exists_isRegularData_of_deviationOnLayersLe`).

The threshold is the least of `c₂ / (L² B₃)`, `c / B₃`, `c' / ((2L² + C_s) B₃)` and
`a^v_1 / (C (2L² + C_s) B₃)`, with the numbers `c`, `C_s` of the deviation and `c'`, `C` of
`thm:background-field`(iii).  It does not depend on `M_c`, and the statement holds for every
`M_c`: the Core passes through the largest constant `ε_⋆ = a^v_1 R₂ M₁ / (40 M_c C'_d)` of
`thm:background-field` for the sequences with the block size `M_c`, which the regularity of the
moved data on a support does not need. -/
theorem IsMinimalOrbit.exists_mixedDataRegular [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ a : ℝ, 0 < a ∧ K.MixedDataRegular hr eMc a := by
  obtain ⟨Cs, hCs, cs, hcs, hdev⟩ := exists_mixedData_deviationOnLayersLe hr hG L
  obtain ⟨cA, CA, hcA, hCA, hA⟩ := exists_isRegularData_of_deviationOnLayersLe hr hG L
  have hL : (0 : ℝ) < L := by exact_mod_cast zero_lt_one.trans K.one_lt_L
  have hB : 0 < K.B₃ := K.B₃_pos
  have hc₂ := regAvgSmallConst_pos G hr.pos (zero_lt_one.trans K.one_lt_L)
  set κ : ℝ := (2 * (L : ℝ) ^ 2 + Cs) * K.B₃ with hκ
  have hκ₀ : 0 < κ := by positivity
  have ha₁ := K.a₁v_pos
  refine ⟨0, fun eMc _ ↦ ⟨min (min (regAvgSmallConst G r L / ((L : ℝ) ^ 2 * K.B₃)) (cs / K.B₃))
    (min (cA / κ) (K.a₁v / (CA * κ))),
    lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)), ?_⟩⟩
  intro S e he R D heMc D' heM₁ W Y n hn V V' Vn ε hX hε
  have := hX.neZero
  obtain rfl : S.L = L := hX.fits.L_eq
  have hε₀ := hX.ε_nonneg
  have h₁ : (S.L : ℝ) ^ 2 * (K.B₃ * ε) ≤ regAvgSmallConst G r S.L := by
    have := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have h₂ : K.B₃ * ε ≤ cs := by
    have := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ hB] at this
    linarith
  have h₃ : κ * ε ≤ cA := by
    have := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [le_div_iff₀ hκ₀] at this
    linarith
  have h₄ : CA * (κ * ε) ≤ K.a₁v := by
    have := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hBε : 0 ≤ K.B₃ * ε := mul_nonneg hB.le hε₀
  have hκ₁ : 2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε)) ≤ κ * ε := by
    rw [hκ]; nlinarith
  have hκ₂ : Cs * (K.B₃ * ε) ≤ κ * ε := by
    rw [hκ]; nlinarith [mul_nonneg (sq_nonneg (S.L : ℝ)) hBε]
  have hreg := (hK.minimiserHyp hX.fits W).axialMinimiser_mem_regularFields
    (TransportRule.mean S hr hG) hε₀ hX.ε_le_a₁v hX.isRegularData
  have hV₀ : IsRegularData hr D' Y.sites (Data.averages hr (stepBackgroundField hr D W.sites hG
      (TransportRule.mean S hr hG) K.a₀v K.a₁v V)) (2 * ((S.L : ℝ) ^ 2 * (K.B₃ * ε))) :=
    isRegularData_averages_extend_of_mem_regularFields hr D' hX.fits'.two_mul_L_le
      (fun _ _ hy hxy ↦ Y.mem_of_dinf_le_two_mul hX.fits'.two_le_R₂_mul hy hxy) D hX.Ω_subset
      (hX.Y_subset.trans inter_subset_left) hG hBε h₁ hreg V.background
  have hR₂ : 5 < K.R₂ := by
    have := K.twentyOne_mul_le_R₂
    have := K.one_lt_L
    omega
  exact (hA rfl D' hX.fits'.two_mul_L_le Y (le_trans (by omega) K.two_le_eM₁) hR₂
    (mul_nonneg hκ₀.le hε₀) h₃ (hV₀.mono hκ₁) ((hdev K hK eMc hX h₂).mono hκ₂ subset_rfl)).mono h₄

/-- **`lem:localised-background`(i), (ii)** (Core): for a compact connected group and numbers `K`
at which `thm:minimiser` holds, there are, for every block size `M_c = L^{eMc}` beyond a bound,
numbers `a_∘`, `C_c`, `C_s`, `C_gm` and `δ₂` at which, in every setting of the lemma, parts (i)
and (ii) of the lemma hold with the rule `m` of the mean transports (`LocalisedComparison`).

The Core's proof.  The averages `𝖵` of `U_{n+1}` on the layers of `{Ω'_i}` are regular with the
constant `ε_⋆`, and the data of `U_Y` are `𝖣 = e^{iB}𝖵` with `B = 0` off the set `S`
(`IsLocalisedBackgroundSetting.mixedData_eq_of_notMem_collarBonds`) and `‖B‖_∞ ≤ 2 C_s B₃ ε'`
(`cor:axial-straight`, `exists_mixedData_deviationOnLayersLe`, with `lem:logarithm`(ii), (iii)).
*(i)*: `prop:comparison`(ii), (iii) give `𝓗'` with `eq:comparison` and `w` such that
`(e^{ia₀𝓗'}U_{n+1})^w` is the minimal configuration of `{Ω'_i}` for the data `𝖣` in the axial
gauge, which is `U_Y` by the uniqueness
(`thm:minimiser`(ii), `lem:axial-representative`).  *(ii)*: the second line of `eq:comparison`,
with `16 B₆ c₁(½, δ₂) = 2 C_c`, bounds its first line by `ρ(d)`, and `lem:gauged-bound`
(for the rule `m`; upstream's `gauged_bound`) bounds `‖w(x) - 1‖` by `C_gm` times the supremum
of the field over the block of `x`. -/
theorem IsMinimalOrbit.exists_localisedComparison [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ Q : LocalisedBackgroundConstants,
      K.LocalisedComparison hr hG eMc Q := by
  have _ := @gauged_bound
  have _ := @exists_mixedData_deviationOnLayersLe
  have _ := @IsLocalisedBackgroundSetting.mixedData_eq_of_notMem_collarBonds
  have _ := @IsMinimalOrbit.exists_mixedDataRegular
  have _ := @DomainSeq.MeanChains.isAxialGaugeOf_iff_inAxialGauge
  sorry

/-- **`prop:relative-average-order`(vi) in the setting of `lem:localised-background`** (Core): for
numbers `K` at which `thm:minimiser` holds there are numbers `C'_3 ≥ 0` and `c > 0` such that, in
every setting of the lemma with `ε' ≤ c`, the averages `M^n` of the moves of `U_{n+1}` by the
forms with `‖a_n 𝓗‖ ≤ ρ ≤ c` on the blocks of a bond `b` of `T^{(n)}` in `Y` deviate from
`M^n(U_{n+1})(b)` by at most `C'_3 ρ` (`MovedAverageLe`).

`U_{n+1}` is in `𝔘_W(B₃ ε')` (`thm:minimiser`(i)), so that its plaquettes with corners in
`B^n(b) ⊆ Y ⊆ W ∩ Ω_n` are at most `B₃ ε' (a₀/a_n)²`, and `prop:relative-average-order`(vi) with
the scales `0` and `n` (`exists_bondDeviation_fieldAverage_move_le`) applies for `B₃ ε' ≤ c'_4`
and `ρ < c'_4`. -/
theorem IsMinimalOrbit.exists_movedAverageLe (hK : K.IsMinimalOrbit hr hG) :
    ∃ C₃' : ℝ, 0 ≤ C₃' ∧ ∃ c : ℝ, 0 < c ∧ ∀ eMc : ℕ, K.MovedAverageLe hr hG eMc c c C₃' := by
  obtain ⟨c, hc, C, hC, h⟩ := exists_bondDeviation_fieldAverage_move_le hr L
  have hB := K.one_le_B₃
  have hB₀ : 0 < K.B₃ := by linarith
  refine ⟨C, hC, min (c / K.B₃) (c / 2), lt_min (by positivity) (by positivity), fun eMc ↦ ?_⟩
  intro S e he R _ D heMc D' heM₁ W Y n hn V V' Vn ε 𝔱 hX hε b hb H hH ρ hHρ hρ
  have hreg := (hK.minimiserHyp hX.fits W).axialMinimiser_mem_regularFields 𝔱 hX.ε_nonneg
    hX.ε_le_a₁v hX.isRegularData
  have hα : K.B₃ * ε ≤ c := by
    have h₁ := hε.trans (min_le_left _ _)
    rw [le_div_iff₀ hB₀] at h₁
    linarith
  have hρc : ρ < c := lt_of_le_of_lt (hρ.trans (min_le_right _ _)) (by linarith)
  refine h hX.fits.L_eq (Nat.le_of_succ_le hn) _ b hα (fun p hp ↦ ?_) H hH hHρ hρc
  obtain ⟨x, ν, κ⟩ := p
  exact plaqDev_extend_le_of_mem_regularFields D hG (mul_nonneg K.B₃_nonneg hX.ε_nonneg) hreg _
    (Nat.le_of_succ_le hn) ((mem_plaquettesIn.1 hp).2.trans (hb.trans hX.Y_subset))

/-- **The numbers of `lem:localised-background`** (Core): for a compact connected group and
numbers `K` at which `thm:minimiser` holds, there are, for every block size `M_c = L^{eMc}`
beyond a bound, numbers of the lemma (`IsLocalisedBackgroundConstants`), at which the data of
`U_Y` are regular (`IsLocalisedBackgroundConstants.mixedDataRegular`) and its parts (i),
(ii) (`IsLocalisedBackgroundConstants.comparison`) and (iii)
(`IsLocalisedBackgroundConstants.bondDeviation_fieldAverage_le`) hold in every setting.  The
numbers of (i), (ii) (`exists_localisedComparison`) are taken with the threshold `a_∘` lowered
below that of the regularity of the data of `U_Y` (`exists_mixedDataRegular`), and so that the
bound `ρ(0)` of the field and `B₃ ε'` are below the threshold of
`prop:relative-average-order`(vi) (`exists_movedAverageLe`). -/
theorem IsMinimalOrbit.exists_isLocalisedBackgroundConstants [ConnectedSpace G.carrier]
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc → ∃ Q : LocalisedBackgroundConstants,
      K.IsLocalisedBackgroundConstants hr hG eMc Q := by
  obtain ⟨eMc₁, hR⟩ := hK.exists_mixedDataRegular
  obtain ⟨eMc₂, hA⟩ := hK.exists_localisedComparison
  obtain ⟨C₃', hC₃', c, hc, hB⟩ := hK.exists_movedAverageLe
  refine ⟨max eMc₁ eMc₂, fun eMc he ↦ ?_⟩
  obtain ⟨a', ha', hreg⟩ := hR eMc (le_of_max_le_left he)
  obtain ⟨Q, hQ⟩ := hA eMc (le_of_max_le_right he)
  have hB₃ := K.one_le_B₃
  have hm : 0 ≤ 4 * Q.Cc * Q.Cs * K.B₃ := mul_nonneg Q.four_mul_Cc_mul_Cs_nonneg (by linarith)
  set a := min (min Q.aCirc a') (min c (c / (4 * Q.Cc * Q.Cs * K.B₃ + 1))) with ha
  have ha₀ : 0 < a := lt_min (lt_min Q.aCirc_pos ha') (lt_min hc (by positivity))
  refine ⟨{ Q with aCirc := a, C₃' := C₃', aCirc_pos := ha₀, C₃'_nonneg := hC₃' },
    hreg.mono ((min_le_left _ _).trans (min_le_right _ _)),
    hQ.mono ((min_le_left _ _).trans (min_le_left _ _)) le_rfl le_rfl le_rfl le_rfl,
    (hB eMc).mono ((min_le_right _ _).trans (min_le_left _ _)) ?_⟩
  have h₁ : a ≤ c / (4 * Q.Cc * Q.Cs * K.B₃ + 1) := (min_le_right _ _).trans (min_le_right _ _)
  rw [le_div_iff₀ (by positivity)] at h₁
  simp only [LocalisedBackgroundConstants.ρ, mul_zero, neg_zero, Real.exp_zero, mul_one]
  nlinarith [mul_nonneg hm ha₀.le]

end MinimiserConstants

end WilsonLoop

end CoreLean

end
