module

public import CoreLean.WilsonLoop.Proof.CarriedProduction
import CoreLean.WilsonLoop.Proof.CarriedRealInsertion

/-!
# The deviation clauses on the carried and the new groups — [WL] `def:dressed-loop`(ii)

On the term without large-field regions of the order `k + 1` a group of the deviation species was
either made at a step `j ≤ k`, and is then carried unchanged from the form of the order `k`, or
made at the step `k + 1`.  [WL] bounds the first by `prop:carried-real`(i) and the second by
`prop:new-deviation`.  This file joins the two cases to the clauses of the deviation species for
all groups of the form of the order `k + 1`: the insertions vanish at the reference data, and
`eq:per-insertion` holds on the support of the term.

## Main definitions

* `DressedLoopForm.DeviationBounds`: the two clauses of the deviation species for a form.
* `DressedLoopForm.Carries`: the groups of a form made at the steps `j ≤ k` are groups of a form
  of the order `k`, with the same insertions, no larger weights and no smaller coefficients.

## Main statements

* `FullDressedLoopForm.IsFullyDressed.deviationBounds_of_carries`: the two clauses at an order
  `n ≥ k`, from the carried groups and the clauses for the groups made after the step `k`.
* `FullDressedLoopForm.deviationBounds_of_carried_and_made`: the case `n = k + 1`, where the
  groups made after the step `k` are those of `DressedLoopForm.madeGroups`.

## Implementation notes

* **No class assumption on the later form.**  The form of the order `n` is a candidate for the
  strong class, and the theorems give two of its clauses.  Only the form of the order `k` is
  assumed to be in the class.
* **The support.**  The vanishing at the reference data does not refer to a field, so it is proved
  without choosing one and holds also if the integrand of the later term vanishes identically.
* **The order `0`.**  No group is made at a step `j ≤ 0`, so `deviationBounds_of_carries` asks for
  the fields of the earlier term only if `0 < k`.

## References

[WL] `def:dressed-loop`(ii), `eq:per-insertion`, `prop:new-deviation`, `prop:carried-real`(i),
`prop:regrouping`, `lem:background-averages`.
-/

public section

open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {κ : Type*} [DecidableEq κ] {d : κ → ℕ}
  {γ : κ → List (Bond C.size)} {k n : ℕ} {t : CoreTerm C G k} {u : CoreTerm C G n}

namespace DressedLoopForm

/-- **The clauses of the deviation species** ([WL] `def:dressed-loop`(ii)) for a form `H` of a
term: the insertions of its groups of the deviation species vanish at the reference data, and they
satisfy `eq:per-insertion` at the fields of the support of the term. -/
structure DeviationBounds (a : ℂ) (hG : G.LieInput) (H : DressedLoopForm u γ (d := d)) : Prop where
  /-- The insertions of the deviation species vanish at the reference data. -/
  insertion_trivial : ∀ V, H.IsDeviationSpecies V → H.insertion V PairOn.trivial 0 = 0
  /-- `eq:per-insertion`: `e^{θ(V)} ‖Y_V‖ ≤ b_V Dev_p(V; U)` on the support of the term, for every
  traversal `p` of the step of `V` in its interval. -/
  perInsertion_le : ∀ x, u.integrand x ≠ 0 → ∀ V, H.IsDeviationSpecies V →
    ∀ p ∈ V.2.traversals C.M, Real.exp (H.θ V) * ‖H.insertionAt a hG x V‖ ≤
      H.perInsertionCoeff V * V.insertionDeviation p (u.backgroundField x)

/-- **A form carries the groups of an earlier form** ([WL] `prop:regrouping`, `prop:carried-real`):
every group of the form `H` of the order `n` made at a step `j ≤ k` is a group of the form `F` of
the order `k ≤ n`, with the same insertion, no larger weight `θ(W)` and no smaller coefficient
`b_W`.  A group of `F` need not remain in `H`. -/
structure Carries (H : DressedLoopForm u γ (d := d)) (F : DressedLoopForm t γ (d := d))
    (h : k ≤ n) : Prop where
  /-- The groups made at the steps `j ≤ k` are groups of the earlier form. -/
  mem_groups : ∀ W : TermGroup C γ t.label.ord_le, W.castLE h _ u.label.ord_le ∈ H.groups →
    W ∈ F.groups
  /-- The insertion of a carried group is the same function. -/
  insertion_eq : ∀ W : TermGroup C γ t.label.ord_le, W.castLE h _ u.label.ord_le ∈ H.groups →
    ∀ q o, H.insertion (W.castLE h _ u.label.ord_le) q o = F.insertion W q o
  /-- The weight `θ(W)` of a carried group does not increase. -/
  θ_le : ∀ W : TermGroup C γ t.label.ord_le, W.castLE h _ u.label.ord_le ∈ H.groups →
    H.θ (W.castLE h _ u.label.ord_le) ≤ F.θ W
  /-- The coefficient `b_W` of a carried group does not decrease. -/
  perInsertionCoeff_le : ∀ W : TermGroup C γ t.label.ord_le,
    W.castLE h _ u.label.ord_le ∈ H.groups →
      F.perInsertionCoeff W ≤ H.perInsertionCoeff (W.castLE h _ u.label.ord_le)

/-- **A carried group of the deviation species is of the deviation species of the earlier form**,
if the earlier form has no attached groups: whether a group embeds in the torus is read at the step
at which it was made. -/
theorem Carries.isDeviationSpecies {H : DressedLoopForm u γ (d := d)}
    {F : DressedLoopForm t γ (d := d)} {h : k ≤ n} (hH : H.Carries F h) (hF : F.attached = ∅)
    {W : TermGroup C γ t.label.ord_le}
    (hW : H.IsDeviationSpecies (W.castLE h _ u.label.ord_le)) : F.IsDeviationSpecies W :=
  ⟨hH.mem_groups W hW.1, by simp [hF], (W.embeds_castLE h).1 hW.2.2⟩

end DressedLoopForm

namespace FullDressedLoopForm

variable [Fintype κ] {π : ∀ i, UnitaryRep G (d i)} {Λ : ℝ} {c : DressedLoopConstants Λ}
  {bs : ℕ → DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- **The clauses of the deviation species at a later order** ([WL] `def:dressed-loop`(ii),
`prop:carried-real`(i)): let `F` be a form of the order `k` in the strong class, on a term without
large-field regions, and `H` a form of an order `n ≥ k`.  Then the insertions of all groups of the
deviation species of `H` vanish at the reference data and satisfy `eq:per-insertion` on the support
of the term of `H`.

Assumed here: `H` carries the groups of `F` (`hH`, expected from `prop:regrouping`); if `0 < k`,
every field of the support of the later term has the background and the outer variables of a field
of the support of the earlier one (`hlift`, expected from `lem:background-averages`); and the two
clauses for the groups made after the step `k` (`hzero`, `hle`, expected from
`prop:new-deviation`). -/
theorem IsFullyDressed.deviationBounds_of_carries {F : FullDressedLoopForm t γ (d := d)}
    {H : FullDressedLoopForm u γ (d := d)} (hF : F.IsFullyDressed π c bs a hG)
    (hℓ : t.label.NoLargeFields) (h : k ≤ n)
    (hH : H.toDressedLoopForm.Carries F.toDressedLoopForm h)
    (hlift : 0 < k → ∀ x, u.integrand x ≠ 0 → ∃ y, t.integrand y ≠ 0 ∧
      t.backgroundField y = u.backgroundField x ∧ t.outerVariables y = u.outerVariables x)
    (hzero : ∀ V : TermGroup C γ u.label.ord_le, k < (V.1 : ℕ) + 1 → H.IsDeviationSpecies V →
      H.insertion V PairOn.trivial 0 = 0)
    (hle : ∀ x, u.integrand x ≠ 0 → ∀ V : TermGroup C γ u.label.ord_le, k < (V.1 : ℕ) + 1 →
      H.IsDeviationSpecies V → ∀ p ∈ V.2.traversals C.M,
        Real.exp (H.θ V) * ‖H.insertionAt a hG x V‖ ≤
          H.perInsertionCoeff V * V.insertionDeviation p (u.backgroundField x)) :
    H.DeviationBounds a hG := by
  have hatt := hF.isDressed.attached_eq_empty hℓ
  constructor
  · intro V hV
    obtain hk | hk := lt_or_ge k ((V.1 : ℕ) + 1)
    · exact hzero V hk hV
    obtain ⟨W, rfl⟩ := (TermGroup.mem_range_castLE (hk := t.label.ord_le) h).2 hk
    exact (hH.insertion_eq W hV.1 _ _).trans
      (hF.insertion_trivial W (hH.isDeviationSpecies hatt hV))
  · intro x hx V hV p hp
    obtain hk | hk := lt_or_ge k ((V.1 : ℕ) + 1)
    · exact hle x hx V hk hV p hp
    obtain ⟨y, hy, hU, ho⟩ := hlift (by omega) x hx
    obtain ⟨W, rfl⟩ := (TermGroup.mem_range_castLE (hk := t.label.ord_le) h).2 hk
    exact hF.isDressed.perInsertion_le_of_carried h (hH.isDeviationSpecies hatt hV) hy hU ho
      (hH.insertion_eq W hV.1) (hH.θ_le W hV.1) (hH.perInsertionCoeff_le W hV.1) hp

/-- **The clauses of the deviation species on the carried and the new groups** ([WL]
`def:dressed-loop`(ii), `prop:carried-real`(i), `prop:new-deviation`): let `F` be a form of the
order `k` in the strong class, on a term without large-field regions, and `H` a form of the order
`k + 1`.  Then the insertions of all groups of the deviation species of `H`, those made at the
steps `j ≤ k` and those made at the step `k + 1`, vanish at the reference data and satisfy
`eq:per-insertion` on the support of the term of `H`.

Assumed here: `H` carries the groups of `F` (`hH`, expected from `prop:regrouping`); every field
of the support of the later term has the background and the outer variables of a field of the
support of the earlier one (`hlift`, expected from `lem:background-averages`); and the two clauses
for the groups made at the step `k + 1` (`hzero`, `hle`, expected from `prop:new-deviation`).  No
clause of the class is assumed of `H`. -/
theorem deviationBounds_of_carried_and_made {u : CoreTerm C G (k + 1)}
    {F : FullDressedLoopForm t γ (d := d)} {H : FullDressedLoopForm u γ (d := d)}
    (hF : F.IsFullyDressed π c bs a hG) (hℓ : t.label.NoLargeFields)
    (hlift : ∀ x, u.integrand x ≠ 0 → ∃ y, t.integrand y ≠ 0 ∧
      t.backgroundField y = u.backgroundField x ∧ t.outerVariables y = u.outerVariables x)
    (hH : H.toDressedLoopForm.Carries F.toDressedLoopForm k.le_succ)
    (hzero : ∀ V ∈ H.madeGroups, H.IsDeviationSpecies V → H.insertion V PairOn.trivial 0 = 0)
    (hle : ∀ x, u.integrand x ≠ 0 → ∀ V ∈ H.madeGroups, H.IsDeviationSpecies V →
      ∀ p ∈ V.2.traversals C.M, Real.exp (H.θ V) * ‖H.insertionAt a hG x V‖ ≤
        H.perInsertionCoeff V * V.insertionDeviation p (u.backgroundField x)) :
    H.DeviationBounds a hG := by
  have hmade {V : TermGroup C γ u.label.ord_le} (hk : k < (V.1 : ℕ) + 1)
      (hV : H.IsDeviationSpecies V) : V ∈ H.madeGroups :=
    (DressedLoopForm.mem_madeGroups _).2 ⟨hV.1, by have := V.1.isLt; omega⟩
  exact hF.deviationBounds_of_carries hℓ k.le_succ hH (fun _ ↦ hlift)
    (fun V hk hV ↦ hzero V (hmade hk hV) hV) fun x hx V hk hV ↦ hle x hx V (hmade hk hV) hV

end FullDressedLoopForm

end CoreLean.WilsonLoop
