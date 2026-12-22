import CoreLean.WilsonLoop.Core.AxialStraightAverages
import CoreLean.WilsonLoop.Core.SmallerSupport

/-!
# The averages of a field with given data in the axial gauge — `cor:axial-straight`

Core `cor:axial-straight` compares the averages `M^i(U)`, `i ≤ j`, of a field in the axial gauge
with the averages `M^i(Q^{s*}_j M^j(U))` of the straight extension of its own average of the order
`j`.  The Core applies it to fields whose averages of the order `j` are known data: in the proof of
`lem:localised-background`, "the function `B`", to the minimal configuration `U_{n+1}` of a
sequence of domains, with `j = n + 1` in `Ω_{n+1}` and `j = n` in `Ω_n \ Ω_{n+1}`, "because
`M^{n+1}(U_{n+1})(c') = V_{n+1}(c')`".  This file states the corollary in these two forms.

## Main statements

* `CoreLean.WilsonLoop.fieldAverage_straightExt_congr`: the average of a straight extension at a
  bond of `T^{(i)}` reads the field at the bond of `T^{(j)}` between the blocks of the ends only.
* `CoreLean.WilsonLoop.exists_bondDeviation_fieldAverage_straightExt_le_of_eq`:
  **`cor:axial-straight` with given data**: the field `A` of `T^{(j)}` need agree with `M^j(U)` at
  the bonds of the union of blocks only.
* `CoreLean.WilsonLoop.exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet`:
  **`cor:axial-straight` on a layer of a sequence of domains**, for a field of the constraint set
  `𝔘_W(α) ∩ 𝔙_W(V)` in the axial gauge of the sequence, at the bonds with both ends in
  `W ∩ (Ω_j \ Ω_{j+1})`.

## References

* Core, `cor:axial-straight`, `lem:chain-transport`(iii), `lem:localised-background`,
  `def:axial-gauge`, `def:regular-fields`, `def:support`.
-/

open Finset

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The average of a straight extension at a bond reads one bond** (Core,
`lem:chain-transport`(iii)): for `i ≤ j`, `M^i(Q^{s*}_j A)` at the bond `(ρ, y)` of `T^{(i)}` is
`1` if the ends lie in one block of the order `j`, and otherwise the value of `A` at the bond of
`T^{(j)}` between their blocks (`fieldAverage_straightExt_apply`); so two fields which agree at
this bond give the same value. -/
theorem fieldAverage_straightExt_congr {S : Scales} (hr : G.IsLogRadius r) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ S.k) {A A' : GField G (S.cellNum j)} {ρ : Fin 4}
    {y : Site (S.cellNum i)}
    (h : (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre y) ≠
        (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre (y + unit _ ρ)) →
      A ρ ((S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre y)) =
        A' ρ ((S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre y))) :
    fieldAverage S hr i (hij.trans hj) (straightExt S j hj A) ρ y =
      fieldAverage S hr i (hij.trans hj) (straightExt S j hj A') ρ y := by
  refine (fieldAverage_straightExt_apply hr hij hj A ρ y).trans
    (Eq.trans ?_ (fieldAverage_straightExt_apply hr hij hj A' ρ y).symm)
  split_ifs with hc
  · rfl
  · exact h hc

/-- **The blocks of the ends of a bond which leaves its block**: if the ends of a bond `(ρ, y)` of
`T^{(i)}` lie in two blocks of the order `j ≥ i`, that of the second end is the neighbour in the
direction `ρ` of that of the first (`CubeGrid.parent_add_unit` for the cells). -/
theorem Scales.cubeOf_centre_add_unit_of_ne {S : Scales} {i j : ℕ} (hij : i ≤ j) (hj : j ≤ S.k)
    {ρ : Fin 4} {y : Site (S.cellNum i)}
    (h : (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre y) ≠
      (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre (y + unit _ ρ))) :
    (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre (y + unit _ ρ)) =
      (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre y) +
        unit (S.cells j hj).num ρ := by
  have hdvd := S.cells_side_dvd_cells (hij.trans hj) hj hij
  have e : ∀ z : Site (S.cellNum i), (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre z) =
      CubeGrid.parent (S.cells i (hij.trans hj)) (S.cells j hj) z :=
    CubeGrid.cubeOf_centre_eq_parent hdvd
  rcases CubeGrid.parent_add_unit hdvd y ρ with hp | hp
  · exact absurd ((e y).trans (hp.symm.trans (e _).symm)) h
  · exact (e _).trans (hp.trans (congrArg (· + unit (S.cells j hj).num ρ) (e y).symm))

variable [NeZero N]

/-- **`cor:axial-straight` with given data** (Core, as it is applied in the proof of
`lem:localised-background`): the numbers `C_s`, `c_s` of the corollary
(`exists_bondDeviation_fieldAverage_straightExt_le`) serve for every field `A` of `T^{(j)}` which
agrees with `M^j(U)` at the bonds of `T^{(j)}` with both ends in the union `R` of blocks: at the
bonds of `T^{(i)}` with both ends in `R`, `i ≤ j`, the average `M^i(U)` deviates from
`M^i(Q^{s*}_j A)` by at most `C_s α`. -/
theorem exists_bondDeviation_fieldAverage_straightExt_le_of_eq (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ ⦃S : Scales⦄, S.L = L →
      ∀ (t : RetainedGauge.TransportRule) ⦃j : ℕ⦄ (hj : j ≤ S.k)
      ⦃R : Finset (Site S.size)⦄, (S.cells j hj).IsUnion R → ∀ (U : GField G S.size)
      (A : GField G (S.cellNum j)) ⦃α : ℝ⦄, 0 ≤ α → α ≤ cs →
      (∀ x ν ρ, plaqCorners x ν ρ ⊆ R →
        (plaqDev U (x, ν, ρ) : ℝ) ≤ α * (S.spacing 0 / S.spacing j) ^ 2) →
      (∀ x ∈ R, ∀ n < j, (TransportRule.ofRetained S hr hG t).chainStep hr U n x = 1) →
      (∀ b : Fin 4 × Site (S.cellNum j), (S.cells j hj).centre b.2 ∈ R →
        (S.cells j hj).centre (b.2 + unit _ b.1) ∈ R →
        fieldAverage S hr j hj U b.1 b.2 = A b.1 b.2) →
      ∀ ⦃i : ℕ⦄ (hij : i ≤ j) (c : Fin 4 × Site (S.cellNum i)),
        (S.cells i (hij.trans hj)).centre c.2 ∈ R →
        (S.cells i (hij.trans hj)).centre (c.2 + unit _ c.1) ∈ R →
        bondDeviation (fieldAverage S hr i (hij.trans hj) U)
          (fieldAverage S hr i (hij.trans hj) (straightExt S j hj A)) c ≤
          ENNReal.ofReal (Cs * α) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_fieldAverage_straightExt_le hr hG L
  refine ⟨Cs, hCs, cs, hcs, fun S hS t j hj R hR U A α hα hαc hplaq hchain hA i hij c hc hc' ↦ ?_⟩
  -- the blocks of the points of `R` lie in `R`
  have hcen : ∀ x ∈ R, (S.cells j hj).centre ((S.cells j hj).cubeOf x) ∈ R := fun x hx ↦
    (hR.mem_iff_centre x).1 hx
  refine (bondDeviation_congr rfl (fieldAverage_straightExt_congr hr hij hj fun hne ↦ ?_)).trans_le
    (H hS t hj hR U hα hαc hplaq hchain hij c hc hc')
  exact (hA (c.1, (S.cells j hj).cubeOf ((S.cells i (hij.trans hj)).centre c.2)) (hcen _ hc)
    (Eq.subst (motive := fun q ↦ (S.cells j hj).centre q ∈ R)
      (Scales.cubeOf_centre_add_unit_of_ne hij hj hne) (hcen _ hc'))).symm

/-- **`cor:axial-straight` on a layer of a sequence of domains** (Core, the proof of
`lem:localised-background`, "the function `B`"): there are numbers `C_s ≥ 1` and `c_s > 0`,
depending on `G`, `r_G` and `L` only, with the following property.  Let `𝔱` be the rule `ax` or the
rule `m` (`TransportRule.ofRetained`), `D` a sequence of domains, `W ⊇ Ω₁` a set of sites, and `U` a
field on `W` of the constraint set `𝔘_W(α) ∩ 𝔙_W(V)`, `0 ≤ α ≤ c_s`, in the axial gauge of `D`.  Let
`A` be a field of `T^{(j)}` which agrees with the datum `V_j` at the bonds of the layer `j` in `W`.
Then for `i ≤ j` and every bond `c` of `T^{(i)}` with both ends in `W ∩ (Ω_j \ Ω_{j+1})`, the
average `M^i(U)` deviates from `M^i(Q^{s*}_j A)` by at most `C_s α` at `c`.

The set `Ω_j \ Ω_{j+1}` is a union of blocks of points of `T^{(j)}`, on which the plaquettes of `U`
are at most `α (a₀/a_j)²`, the chains have the length `j`, so that their transports are trivial,
and `M^j(U)` is the datum `V_j`; for `j ≥ 1` it lies in `Ω₁ ⊆ W`, and for `j = 0` the blocks are
the sites.  The Core applies the corollary to the two blocks of the ends. -/
theorem exists_bondDeviation_fieldAverage_straightExt_le_of_mem_constraintSet
    (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ ⦃S : Scales⦄, S.L = L →
      ∀ (t : RetainedGauge.TransportRule) ⦃e : ℕ⦄ ⦃he : e ≤ S.mT⦄ ⦃R : ℕ⦄
      (D : DomainSeq S e he R) ⦃W : Finset (Site S.size)⦄,
      D.Ω 1 ⊆ W → ∀ ⦃V : Data G S⦄ ⦃α : ℝ⦄, 0 ≤ α → α ≤ cs →
      ∀ U ∈ constraintSet hr D W hG α V,
        D.IsAxialGaugeOn W (TransportRule.ofRetained S hr hG t) hr V U →
      ∀ ⦃j : ℕ⦄ (hj : j ≤ S.k) ⦃A : GField G (S.cellNum j)⦄, D.EqOnLayer W j hj (V j) A →
      ∀ ⦃i : ℕ⦄ (hij : i ≤ j) (c : Fin 4 × Site (S.cellNum i)),
        (S.cells i (hij.trans hj)).centre c.2 ∈ W ∩ (D.Ω j \ D.Ω (j + 1)) →
        (S.cells i (hij.trans hj)).centre (c.2 + unit _ c.1) ∈ W ∩ (D.Ω j \ D.Ω (j + 1)) →
        bondDeviation (fieldAverage S hr i (hij.trans hj) (U.extend V.background))
          (fieldAverage S hr i (hij.trans hj) (straightExt S j hj A)) c ≤
          ENNReal.ofReal (Cs * α) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_fieldAverage_straightExt_le_of_eq hr hG L
  refine ⟨Cs, hCs, cs, hcs, fun S hS t e he R D W hW V α hα hαc U hU hax j hj A hA ↦ ?_⟩
  have hunion : (S.cells j hj).IsUnion (W ∩ (D.Ω j \ D.Ω (j + 1))) := by
    rcases Nat.eq_zero_or_pos j with rfl | h0
    · exact CubeGrid.isUnion_of_side_eq_one (by rw [Scales.cells_side, pow_zero]) _
    · rw [inter_eq_right.2 (sdiff_subset.trans ((D.Ω_anti h0).trans hW))]
      exact (D.isUnion_cells hj).sdiff (D.isUnion_cells_succ hj)
  refine H hS t hj hunion (U.extend V.background) A hα hαc (fun x ν ρ hx ↦ ?_)
    (fun x hx n hn ↦ ?_) fun b hb hb' ↦ ?_
  · exact plaqDev_extend_le_of_mem_regularFields D hG hα hU.1 _ hj
      (hx.trans (inter_subset_inter_left sdiff_subset))
  · exact hax x n (hn.trans_eq (D.mem_sdiff_iff_eq_sc.1 (mem_inter.1 hx).2))
  · obtain ⟨hbW, hbΩ⟩ := mem_inter.1 hb
    obtain ⟨hbW', hbΩ'⟩ := mem_inter.1 hb'
    have hlayer : b ∈ D.layerBonds j hj := D.mem_layerBonds.2
      ⟨Or.inl (mem_sdiff.1 hbΩ).1, (mem_sdiff.1 hbΩ).2, (mem_sdiff.1 hbΩ').2⟩
    exact (hU.2 j hj b hlayer hbW hbW').trans (hA b hlayer hbW hbW')

end WilsonLoop

end CoreLean
