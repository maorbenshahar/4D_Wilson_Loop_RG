import CoreLean.WilsonLoop.Core.UnitBondProjOne

/-!
# Transfer of the unit projection between tori

## Main statements

* `unitQ_apply_eq_of_agree` transfers the plain linearised average between matching boxes.
* `unitProj_apply_eq_of_agree` transfers the projection between bonds with matching frames.

## Implementation notes

At a central bond both `Q̃` and the diagonal map `q_c` transfer, so their combination in
`1 - h L Q̃` transfers even with the totalised inverse. Elsewhere the projection is the identity.

## References

Core `def:unit-average`, `lem:unit-average-bond`, `prop:relative-average`(viii).
-/

noncomputable section

namespace CoreLean.WilsonLoop

open RelativeAverage LatticePaths

variable {N L m m' : ℕ} [NeZero (L * m)] [NeZero (L * m')] {r : ℝ}
  {V : Config N (L * m)} {V' : Config N (L * m')}
  {B : Form1 N (L * m)} {B' : Form1 N (L * m')}

/-- **Agreement of the plain linearised averages** (Core `def:unit-average`(i)).
Transfer both forms to the second box, where the two transports agree pointwise. -/
theorem unitQ_apply_eq_of_agree (hL : Odd L) (hm : 2 ≤ m) (hm' : 2 ≤ m')
    (μ : Fin 4) {y : Site m} {y' : Site m'}
    (h : Agree (L / 2) V B (scaleSite L y) V' B' (scaleSite L y')) :
    unitQ r L V B μ y = unitQ r L V' B' μ y' := by
  rw [unitQ_apply_eq_of_forall_inR hL hm hm' μ (fun v hv ν ↦ (h v hv ν).1),
    unitQ_apply_eq_of_forall_inR hL hm' hm' μ (V' := V') (y' := y') (fun _ _ _ ↦ rfl) B']
  apply congrArg (fun X ↦ unitQ r L V' X μ y')
  funext ν x
  rw [boxTransport_apply, boxTransport_apply]
  split
  · exact (h _ ‹_› ν).2
  · rfl

/-- **Agreement of the projections on the full torus** (Core `def:unit-average`(iii),
`lem:unit-average-bond`). The frame specifies the direction, whether the bond is central
and the origin of the box on which to compare the configurations and forms. -/
theorem unitProj_apply_eq_of_agree [NeZero m] [NeZero m'] (hL : Odd L) (hm : 2 ≤ m)
    (hm' : 2 ≤ m') {b : Fin 4 × Site (L * m)} {b' : Fin 4 × Site (L * m')}
    (hb : (centralFrame L b).1 = (centralFrame L b').1)
    (h : Agree (L / 2) V B (centralFrame L b).2 V' B' (centralFrame L b').2) :
    unitProj r L V Finset.univ B b.1 b.2 = unitProj r L V' Finset.univ B' b'.1 b'.2 := by
  have hμ : b.1 = b'.1 := congrArg Prod.fst hb
  have hc : (∃ c, unitCentralBond L c = b) ↔ ∃ c, unitCentralBond L c = b' :=
    Iff.of_eq (congrArg Prod.snd hb)
  have hB : B b.1 b.2 = B' b'.1 b'.2 := by
    have e := (h _ (inR_single _ b.1) b.1).2
    unfold ofs at e
    rw [centralFrame_snd_add, hμ, centralFrame_snd_add] at e
    rw [hμ]
    exact e
  by_cases h₀ : ∃ c, unitCentralBond L c = b
  · obtain ⟨c', rfl⟩ := hc.mp h₀
    obtain ⟨c, rfl⟩ := h₀
    rw [centralFrame_unitCentralBond, centralFrame_unitCentralBond] at h
    change c.1 = c'.1 at hμ
    rw [unitProj_apply_unitCentralBond hL (Finset.mem_univ c),
      unitProj_apply_unitCentralBond hL (Finset.mem_univ c'), hB,
      unitQc_eq_of_forall_inR hL hm hm' hμ (fun v hv ν ↦ (h v hv ν).1),
      unitQ_apply_eq_of_agree hL hm hm' c.1 h, hμ]
  · rw [unitProj_apply_of_forall_ne (fun c _ he ↦ h₀ ⟨c, he⟩),
      unitProj_apply_of_forall_ne (fun c _ he ↦ h₀ (hc.mpr ⟨c, he⟩)), hB]

end CoreLean.WilsonLoop
