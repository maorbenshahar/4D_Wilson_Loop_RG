module

public import CoreLean.WilsonLoop.Core.RegularFieldsRestrict
public import CoreLean.WilsonLoop.Core.SupportedFibreBridge
public import CoreLean.WilsonLoop.Core.TorusComparison

/-!
# `prop:comparison`(i) on supports: the criticality and the minimality of a restriction

Core `prop:comparison`(i) (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares the variational
problems of two sequences of domains `D`, `D'` with the same scales and `Ω'_j ⊂ Ω_j`, on a set `W₁`
for the first and a smaller set `W ⊂ W₁` for the second: the restriction to `W` of a field critical
on `W₁` for `D` is critical on `W` for `D'`, for its averages on the layers of `D'` (the kernel of
the averages of `D'` lies in that of `D`), and it is then minimal by `thm:minimiser`(ii) for `D'`.
The proof of `prop:chain-identities`(i) applies it with the new sequence of the chain as the
first, the outer part of the cut sequence as the second, and the restriction of `U_{n,Λ}` to
`𝒴 ∩ W`.  Upstream proves the criticality for its sequences on supports
(`RetainedVariational.retained_comparison_restrict_critical`); `TorusComparison.lean` states it for
the torus problems (`IsCritical.of_Ω_subset`), and this file on sets with the collar of
`def:support`.

## Main statements

* `CoreLean.WilsonLoop.SupportField.restrict_congr_of_subset`: the restrictions of two fields to
  a set agree on its subsets.
* `CoreLean.WilsonLoop.Data.background_averages`: the averages of a field have the field as their
  datum of the order `0`.
* `CoreLean.WilsonLoop.restrict_mem_fieldsWithData_averages`: the restriction of a field lies in
  `𝔙_W` of its averages.
* `CoreLean.WilsonLoop.DomainSeq.ContainsLayerBlocks.restrict_extend_mem_fieldsWithData`: the
  restriction of a field with the data `V` to a smaller support has the data `V`; and
  `…_of_forall_mem_Ω_iff`, for a second sequence whose domains agree with the first on that support.
* `CoreLean.WilsonLoop.DomainSeq.mem_layerBonds_of_forall_mem_Ω_iff`,
  `DomainSeq.mem_layerPlaquettes_of_forall_mem_Ω_iff`, `dataPlaqField_apply_congr_of_iff`: the bonds
  and the plaquettes of the layers in a set, and the data on them, read the domains on the set only.
* `CoreLean.WilsonLoop.IsRegularData.of_forall_mem_Ω_iff`: regularity passes to a sequence whose
  domains agree with the first on a smaller set.
* `CoreLean.WilsonLoop.IsCritical.restrict_of_Ω_subset`: `prop:comparison`(i), the criticality, on
  sets with the collar.
* `CoreLean.WilsonLoop.CriticalOrbit.isMinimal_restrict_of_Ω_subset`: the restriction is minimal
  when `thm:minimiser`(i), (ii) holds for the second sequence on `W`.

## References

* Core, `prop:comparison`(i), `thm:minimiser`(ii), `def:support`, `def:minimal`,
  `def:regular-fields`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open Lattices SequenceIndex RetainedGauge RetainedVariational SupportField

/-! ### The averages of a field as its data -/

/-- **The restriction to a smaller set reads the field on the larger one**: two fields with the
same restriction to `D` have the same restriction to every `D' ⊆ D`. -/
theorem SupportField.restrict_congr_of_subset {G : GaugeGroup N} {n : ℕ} [NeZero n]
    {D D' : Finset (Site n)} (hD : D' ⊆ D) {V V' : GField G n} (h : restrict D V = restrict D V') :
    restrict D' V = restrict D' V' :=
  funext fun b ↦ congrFun h ⟨b.1, bondsIn_mono hD b.2⟩

section Averages

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {S : Scales}

/-- **The datum of the order `0` of the averages of a field is the field**: `M^0 = id`. -/
@[simp]
theorem Data.background_averages (U : GField G S.size) : (Data.averages hr U).background = U := by
  funext μ x
  rw [Data.background, GField.cast_apply_eq, Data.averages_apply_of_le hr U (Nat.zero_le _)]
  exact (GField.cast_apply_eq (S.fineSize_cellNum (j := 0) (Nat.zero_le _)) U μ _).trans
    (congrArg (U μ) (by simp))

variable {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (W : Finset (Site S.size))

/-- **A field has its averages as data on every set** (Core, `def:regular-fields`(ii),
`def:support`(ii)): the restriction of `U` to `W`, continued by the datum `M^0(U) = U`, has the
averages `M^j(U)` at the bonds of the layers. -/
theorem restrict_mem_fieldsWithData_averages (U : GField G S.size) :
    restrict W U ∈ fieldsWithData hr D W (Data.averages hr U) := by
  intro j hj b _ _ _
  rw [Data.background_averages, extend_restrict, Data.averages_apply_of_le hr U hj]

end Averages

section Restrict

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) {S : Scales}
  {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R}
  {D' : DomainSeq S e' he' R'} {V : Data G S} {Y W : Finset (Site S.size)}

omit [CompactSpace G.carrier] in
/-- **Sequences with the same domains on `Y` have the same layer bonds in `Y`**: a bond of a layer
of `D'` whose two ends (the centres of their cells) lie in `Y` is a bond of the same layer of `D`,
if the domains of the two sequences agree on `Y`. -/
theorem DomainSeq.mem_layerBonds_of_forall_mem_Ω_iff
    (hΩ : ∀ j, ∀ x ∈ Y, x ∈ D'.Ω j ↔ x ∈ D.Ω j) {j : ℕ} {hj : j ≤ S.k}
    {b : Fin 4 × Site (S.cellNum j)} (hb : b ∈ D'.layerBonds j hj)
    (h₁ : (S.cells j hj).centre b.2 ∈ Y) (h₂ : (S.cells j hj).centre (b.2 + unit _ b.1) ∈ Y) :
    b ∈ D.layerBonds j hj := by
  rw [DomainSeq.mem_layerBonds] at hb ⊢
  rw [← hΩ j _ h₁, ← hΩ j _ h₂, ← hΩ (j + 1) _ h₁, ← hΩ (j + 1) _ h₂]
  exact hb

/-- **The restriction to a smaller support keeps the data** (Core, `def:support`(ii),
`lem:support`), for a second sequence `D'` whose domains agree with those of `D` on `Y`: if
`Y ⊆ W` contains the blocks of the bonds of the layers of `D'` with both ends in `Y`
(`DomainSeq.ContainsLayerBlocks`), the restriction to `Y` of a field of `𝔙_W(V)` of `D`, continued
by the datum, lies in `𝔙_Y(V)` of `D'`: these bonds are bonds of the layers of `D`
(`DomainSeq.mem_layerBonds_of_forall_mem_Ω_iff`), and the averages at them read the field on the
bonds of `Y` only. -/
theorem DomainSeq.ContainsLayerBlocks.restrict_extend_mem_fieldsWithData_of_forall_mem_Ω_iff
    (hY : D'.ContainsLayerBlocks Y) (hYW : Y ⊆ W) (hΩ : ∀ j, ∀ x ∈ Y, x ∈ D'.Ω j ↔ x ∈ D.Ω j)
    {U : SupportField G W} (hU : U ∈ fieldsWithData hr D W V) :
    restrict Y (U.extend V.background) ∈ fieldsWithData hr D' Y V := by
  intro j hj b hb h₁ h₂
  rw [← hU j hj b (DomainSeq.mem_layerBonds_of_forall_mem_Ω_iff hΩ hb h₁ h₂) (hYW h₁) (hYW h₂)]
  refine fieldAverage_apply_congr_of_bondCells S hr hj b fun μ x hx hx' ↦ ?_
  have hxY : (μ, x) ∈ bondsIn Y := mem_bondsIn.2 ⟨hY j hj b hb h₁ h₂ hx, hY j hj b hb h₁ h₂ hx'⟩
  rw [extend_congr _ (U.extend V.background) _ hxY, extend_restrict]

/-- **The restriction to a smaller support keeps the data** (Core, `def:support`(ii),
`lem:support`): if `Y ⊆ W` contains the blocks of the bonds of the layers with both ends in `Y`
(`DomainSeq.ContainsLayerBlocks`), the restriction to `Y` of a field of `𝔙_W(V)`, continued by the
datum, lies in `𝔙_Y(V)`: the averages at these bonds read the field on the bonds of `Y` only. -/
theorem DomainSeq.ContainsLayerBlocks.restrict_extend_mem_fieldsWithData
    (hY : D.ContainsLayerBlocks Y) (hYW : Y ⊆ W) {U : SupportField G W}
    (hU : U ∈ fieldsWithData hr D W V) :
    restrict Y (U.extend V.background) ∈ fieldsWithData hr D Y V :=
  hY.restrict_extend_mem_fieldsWithData_of_forall_mem_Ω_iff hr hYW (fun _ _ _ ↦ Iff.rfl) hU

omit [CompactSpace G.carrier] in
/-- **Sequences with the same domains on `Y` have the same plaquettes of the data in `Y`**: a
plaquette of the data of a layer of `D'` whose corners lie in `Y` is one of the same layer of `D`,
if the domains of the two sequences agree on `Y`. -/
theorem DomainSeq.mem_layerPlaquettes_of_forall_mem_Ω_iff
    (hΩ : ∀ j, ∀ x ∈ Y, x ∈ D'.Ω j ↔ x ∈ D.Ω j) {j : ℕ} {hj : j ≤ S.k}
    {p : Site (S.cellNum j) × Fin 4 × Fin 4} (hp : p ∈ D'.layerPlaquettes j hj)
    (hpY : DomainSeq.plaqCornerSites j hj p ⊆ Y) : p ∈ D.layerPlaquettes j hj := by
  rw [DomainSeq.mem_layerPlaquettes] at hp ⊢
  obtain ⟨hμν, ⟨x, hx, hxΩ⟩, hno⟩ := hp
  exact ⟨hμν, ⟨x, hx, (hΩ j x (hpY hx)).1 hxΩ⟩,
    fun x hx hxΩ ↦ hno x hx ((hΩ (j + 1) x (hpY hx)).2 hxΩ)⟩

/-- **The data on the plaquettes of a layer read the domains at the ends of the bond only**: two
sequences whose domains of order `j` contain an end of `b` together give the same datum
`dataPlaqField` at `b`. -/
theorem dataPlaqField_apply_congr_of_iff (V : Data G S) {j : ℕ} (hj : j ≤ S.k)
    {b : Fin 4 × Site (S.cellNum j)}
    (h : (S.cells j hj).centre b.2 ∈ D'.Ω j ∨ (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D'.Ω j ↔
      (S.cells j hj).centre b.2 ∈ D.Ω j ∨ (S.cells j hj).centre (b.2 + unit _ b.1) ∈ D.Ω j) :
    dataPlaqField hr D' V j hj b.1 b.2 = dataPlaqField hr D V j hj b.1 b.2 := by
  cases j with
  | zero => rfl
  | succ i =>
    by_cases hc : (S.cells (i + 1) hj).centre b.2 ∈ D.Ω (i + 1) ∨
        (S.cells (i + 1) hj).centre (b.2 + unit _ b.1) ∈ D.Ω (i + 1)
    · rw [dataPlaqField_apply_of_mem hr D' V hj (h.2 hc), dataPlaqField_apply_of_mem hr D V hj hc]
    · rw [dataPlaqField_succ_apply_of_not_mem hr D' V hj (mt h.1 hc),
        dataPlaqField_succ_apply_of_not_mem hr D V hj hc]

omit hr in
/-- **Regularity passes to a sequence with the same domains on a smaller set** (Core,
`def:regular-data`): if the domains of `D'` agree with those of `D` on `Y ⊆ W`, data regular on
`W` for `D` are regular on `Y` for `D'` with the same constant: the plaquettes of the data of `D'`
with their corners in `Y` are those of `D`, and the data on them (`dataPlaqField`) read the
domains at their corners only. -/
theorem IsRegularData.of_forall_mem_Ω_iff {r : ℝ} {hr : G.IsLogRadius r} {ε₁ : ℝ}
    (hΩ : ∀ j, ∀ x ∈ Y, x ∈ D'.Ω j ↔ x ∈ D.Ω j) (hYW : Y ⊆ W)
    (h : IsRegularData hr D W V ε₁) : IsRegularData hr D' Y V ε₁ := by
  intro j hj p hp hpY
  have hp' := DomainSeq.mem_layerPlaquettes_of_forall_mem_Ω_iff hΩ hp hpY
  have heq : EqOnBondsIn (plaqCorners p.1 p.2.1 p.2.2) (dataPlaqField hr D' V j hj).toConfig
      (dataPlaqField hr D V j hj).toConfig := by
    refine eqOnBondsIn_toConfig_iff.2 fun b hb ↦ ?_
    obtain ⟨hb₁, hb₂⟩ := mem_bondsIn.1 hb
    exact dataPlaqField_apply_congr_of_iff hr V hj <| or_congr
      (hΩ j _ (hpY (DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₁)))
      (hΩ j _ (hpY (DomainSeq.centre_mem_plaqCornerSites_of_mem hj hb₂)))
  rw [plaqDev_congr heq]
  exact h j hj p hp' (hpY.trans hYW)

end Restrict

/-! ### The restriction to a smaller set of a smaller sequence -/

section Comparison

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R] [NeZero R']
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'} {hG : G.LieInput} {α : ℝ}
  {V V' : Data G S} {W₁ W : Finset (Site S.size)} {U : GField G S.size}

/-- **`prop:comparison`(i), the criticality, on sets with the collar** (Core): let `D'` have the
same scales as `D` and smaller domains, `Ω'_j ⊂ Ω_j`, both with `2L ≤ RM`, and let `W ⊂ W₁` have
the collar of `def:support` for `D'` and `D` (`DomainSeq.HasCollar`).  If the restriction of `U`
to `W₁` is critical in `𝔘_{W₁}(α) ∩ 𝔙_{W₁}(V)` for `D`, its restriction to `W` is critical in
`𝔘'_W(α) ∩ 𝔙'_W(V')` for `D'`, for every data `V'` of `D'` which it has (in the Core, its
averages on the layers of `D'`, `restrict_mem_fieldsWithData_averages`): the forms of the kernel
of the averages of `D'` lie in that of `D` (upstream's `retained_comparison_restrict_critical`),
and the bounds of `D'` on `W` are read on fewer plaquettes and bonds
(`restrict_mem_regularFields_of_subset`, `regularFields_subset_of_Ω_subset`). -/
theorem IsCritical.restrict_of_Ω_subset (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hRM' : 2 * S.L ≤ R' * S.L ^ e') (hW₁ : D.HasCollar W₁)
    (hW : D'.HasCollar W) (hWW : W ⊆ W₁) (h : IsCritical hr D W₁ hG α V (restrict W₁ U))
    (hV' : restrict W U ∈ fieldsWithData hr D' W V') :
    IsCritical hr D' W hG α V' (restrict W U) := by
  refine ⟨⟨regularFields_subset_of_Ω_subset hΩ (restrict_mem_regularFields_of_subset hWW h.1.1),
    hV'⟩, ?_⟩
  have hc := h.2
  rw [toSupported_restrict] at hc ⊢
  exact retained_comparison_restrict_critical D.toSeqDom D'.toSeqDom hG rfl rfl rfl _ _ _
    (DomainSeq.supportCollar_iff.2 hW₁) (DomainSeq.supportCollar_iff.2 hW) hRM hRM'
    (fun j _ hx ↦ Scales.toTorus_mono (hΩ j) hx) hc

/-- **`prop:comparison`(i) on sets with the collar: the restriction is minimal** (Core, with
`thm:minimiser`(ii) for the second sequence): in the setting of `IsCritical.restrict_of_Ω_subset`,
if `W` contains the blocks of the bonds of the layers of `D'` which it reads, the data `V'` are
regular on `W` with a constant `0 ≤ ε₁ ≤ a^v_1`, and the critical fields of `D'` on `W` form the
orbit of a minimal one (`CriticalOrbit`), then the restriction of `U` to `W` is minimal in
`𝔘'_W(a^v_0) ∩ 𝔙'_W(V')` (`CriticalOrbit.isMinimal_of_isCritical`). -/
theorem CriticalOrbit.isMinimal_restrict_of_Ω_subset {a₀v a₁v B₃ ε₁ : ℝ}
    (H : CriticalOrbit hr D' W hG a₀v a₁v B₃) (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j)
    (hRM : 2 * S.L ≤ R * S.L ^ e) (hRM' : 2 * S.L ≤ R' * S.L ^ e') (hW₁ : D.HasCollar W₁)
    (hW : D'.HasCollar W) (hWW : W ⊆ W₁) (hWL : D'.ContainsLayerBlocks W)
    (h : IsCritical hr D W₁ hG a₀v V (restrict W₁ U))
    (hV' : restrict W U ∈ fieldsWithData hr D' W V') (hε₁₀ : 0 ≤ ε₁) (hε₁ : ε₁ ≤ a₁v)
    (hreg : IsRegularData hr D' W V' ε₁) :
    IsMinimal hr D' W hG a₀v V' (restrict W U) :=
  H.isMinimal_of_isCritical hRM' hWL hε₁₀ hε₁ hreg
    (h.restrict_of_Ω_subset hΩ hRM hRM' hW₁ hW hWW hV')

end Comparison

end CoreLean.WilsonLoop
