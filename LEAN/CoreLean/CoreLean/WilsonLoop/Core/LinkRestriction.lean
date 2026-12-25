module

public import CoreLean.WilsonLoop.Core.HistoryRegular
public import CoreLean.WilsonLoop.Core.MinimiserLocality
public import CoreLean.WilsonLoop.Core.SupportComparisonCritical

/-!
# The minimiser in the axial gauge and a smaller sequence

Let `{Ω'_j}` be a sequence of domains with `Ω'_j ⊆ Ω_j`, for example a localisation of `{Ω_j}`
(`def:localised-sequence` of the Core, `Continuum Limit Drafts/BALABAN_CORE.tex`), on a support
`W'`.  A gauge field which on `W` is in the axial gauge of `{Ω_j}` is on `W'` in that of `{Ω'_j}`:
"a block of the localised sequence lies in a block of the new sequence, of an index which is at
least its own", and "the chain of a point in the smaller block is the beginning of its chain in the
larger one" (the proof of `prop:chain-real`).  So, if it is also minimal on `W'`, it is there the
minimiser in the axial gauge of `{Ω'_j}`, by the uniqueness of `lem:axial-representative`.  This is
the argument by which each configuration of the chain at a pair is the restriction of a member.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.IsAxialGaugeOn.restrict_of_Ω_subset`: the axial gauge of a field
  on a set, for a smaller sequence on another set.
* `CoreLean.WilsonLoop.DomainSeq.MinimiserUniquenessHyp.restrict_eq_axialMinimiser`: a field in the
  axial gauge of the larger sequence whose restriction is minimal for the smaller one restricts to
  the minimiser in the axial gauge.
* `CoreLean.WilsonLoop.DomainSeq.MinimiserUniquenessHyp.restrict_eq_axialMinimiser_of_Ω_subset`:
  the same for the minimiser in the axial gauge of the larger sequence.
* `CoreLean.WilsonLoop.DomainSeq.MinimiserUniquenessHyp.restrict_eq_axialMinimiser_of_subset`: for
  one sequence, the minimiser in the axial gauge on a support restricts to that on a smaller one
  (`lem:support`).

## Implementation notes

* **The sets** need not be nested: the axial gauge of a sequence reads the field on its first domain
  only (`DomainSeq.isAxialGauge_congr`), so that `Ω₁ ⊆ W` and `Ω'₁ ⊆ W'` suffice.
* **The data** of the larger sequence are arbitrary; on a set which contains `Ω₁` the axial gauge
  does not depend on them (`DomainSeq.isAxialGaugeOn_congr_of_Ω_one_subset`).

## References

* Core, the proof of `prop:chain-real`, `def:axial-gauge`, `lem:axial-representative`,
  `thm:minimiser`(ii), `thm:support`, `lem:support`, `def:localised-sequence`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open SupportField

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} {D : DomainSeq S e he R}
  {D' : DomainSeq S e' he' R'} {W W' : Finset (Site S.size)} {𝔱 : TransportRule G S}
  {V V' : Data G S} {U : GField G S.size}

/-- **A field in the axial gauge of a sequence is in that of a sequence with smaller domains**
(Core, the proof of `prop:chain-real`), for the restrictions of a gauge field to sets `W ⊇ Ω₁` and
`W' ⊇ Ω'₁`; on the torus this is `DomainSeq.IsAxialGauge.of_Ω_subset`. -/
theorem IsAxialGaugeOn.restrict_of_Ω_subset (h : D.IsAxialGaugeOn W 𝔱 hr V (restrict W U))
    (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (hW : D.Ω 1 ⊆ W) (hW' : D'.Ω 1 ⊆ W') :
    D'.IsAxialGaugeOn W' 𝔱 hr V' (restrict W' U) :=
  (isAxialGauge_congr hW' fun _ hb ↦ extend_of_mem _ _ hb).2
    (((isAxialGauge_congr hW fun _ hb ↦ extend_of_mem _ _ hb).1 h).of_Ω_subset hΩ)

variable [NeZero N] [NeZero R] [NeZero R'] {hG : G.LieInput} {a₀v a₁v B₃ : ℝ}

omit [NeZero R] in
/-- **A field in the axial gauge of a sequence which is minimal for a smaller one is its minimiser
in the axial gauge** (Core, the proof of `prop:chain-real`; `thm:minimiser`(ii),
`lem:axial-representative`): if `U` is on `W ⊇ Ω₁` in the axial gauge of `{Ω_j}`, and its
restriction to `W'` is a minimal configuration of `{Ω'_j}`, `Ω'_j ⊆ Ω_j`, for regular data `V'`,
then this restriction is the minimiser in the axial gauge for `V'`. -/
theorem MinimiserUniquenessHyp.restrict_eq_axialMinimiser
    (H : D'.MinimiserUniquenessHyp hr W' hG a₀v a₁v B₃)
    (hax : D.IsAxialGaugeOn W 𝔱 hr V (restrict W U)) (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j) (hW : D.Ω 1 ⊆ W)
    (hV' : IsRegularData hr D' W' V' a₁v) (hmin : IsMinimal hr D' W' hG a₀v V' (restrict W' U)) :
    restrict W' U = axialMinimiser hr D' W' hG 𝔱 a₀v a₁v V' :=
  H.eq_axialMinimiser 𝔱 hV' hmin
    (hax.restrict_of_Ω_subset hΩ hW H.containsΩOneBonds.Ω_one_subset)

/-- **The minimiser in the axial gauge of a sequence is, where it is minimal for a smaller one, the
minimiser in the axial gauge of the smaller one** (Core, the proofs of `cor:chain-gauged` and
`prop:chain-real`): `restrict_eq_axialMinimiser` for a gauge field `U` which is on `W` the minimiser
in the axial gauge of `{Ω_j}` for regular data `V`, with `thm:minimiser` on both sets. -/
theorem MinimiserUniquenessHyp.restrict_eq_axialMinimiser_of_Ω_subset
    (H₁ : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃)
    (H : D'.MinimiserUniquenessHyp hr W' hG a₀v a₁v B₃) (hΩ : ∀ j, D'.Ω j ⊆ D.Ω j)
    (hV : IsRegularData hr D W V a₁v) (hU : restrict W U = axialMinimiser hr D W hG 𝔱 a₀v a₁v V)
    (hV' : IsRegularData hr D' W' V' a₁v) (hmin : IsMinimal hr D' W' hG a₀v V' (restrict W' U)) :
    restrict W' U = axialMinimiser hr D' W' hG 𝔱 a₀v a₁v V' :=
  H.restrict_eq_axialMinimiser (V := V) (hU ▸ H₁.isAxialGaugeOn_axialMinimiser 𝔱 hV) hΩ
    H₁.containsΩOneBonds.Ω_one_subset hV' hmin

/-- **The minimiser in the axial gauge on a support restricts to that on a smaller one** (Core,
`lem:support` with `lem:axial-representative`): for supports `W ⊆ W₁` with the collar of
`def:support`, `thm:minimiser` on both, and data `V` regular on `W₁`, a gauge field `U` which is on
`W₁` the minimiser in the axial gauge for `V` is this minimiser on `W` as well: its restriction is
minimal (`MinimalOrbit.isMinimal_restrict_extend`) and in the axial gauge. -/
theorem MinimiserUniquenessHyp.restrict_eq_axialMinimiser_of_subset {W₁ : Finset (Site S.size)}
    (H₁ : D.MinimiserUniquenessHyp hr W₁ hG a₀v a₁v B₃)
    (H : D.MinimiserUniquenessHyp hr W hG a₀v a₁v B₃) (hW₁ : D.HasCollar W₁) (hW : D.HasCollar W)
    (hWW : W ⊆ W₁) (hV : IsRegularData hr D W₁ V a₁v)
    (hU : restrict W₁ U = axialMinimiser hr D W₁ hG 𝔱 a₀v a₁v V) :
    restrict W U = axialMinimiser hr D W hG 𝔱 a₀v a₁v V := by
  refine H₁.restrict_eq_axialMinimiser_of_Ω_subset H (fun _ ↦ subset_rfl) hV hU
    (hV.mono_set hWW) ?_
  rw [restrict_congr_of_subset hWW (V' := (restrict W₁ U).extend V.background)
    (restrict_extend _ _).symm, hU]
  exact H₁.minimalOrbit.isMinimal_restrict_extend H.minimalOrbit.criticalOrbit H₁.two_mul_L_le hW₁
    hW hWW H.containsLayerBlocks H₁.a₁v_nonneg le_rfl hV (H₁.isMinimal_axialMinimiser 𝔱 hV)

end CoreLean.WilsonLoop.DomainSeq
