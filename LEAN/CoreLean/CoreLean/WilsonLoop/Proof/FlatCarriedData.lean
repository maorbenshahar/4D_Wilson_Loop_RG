module

public import CoreLean.WilsonLoop.Proof.FullyDressed

/-!
# Carried and newly made groups on a flat term

## Main definitions

* `FullDressedLoopForm.flatCarriedData` combines selected old groups with the groups made
  at the successor step. A template supplies the new data and the ambient fields of the form.

## Main statements

* `cast_mem_flatCarriedData_groups` and `flatCarriedData_madeGroups` recover the two parts.
* `exists_flat_carried_data` gives their insertion functions, domains and numerical data,
  and preserves the choice of interaction exponent in [WL] `sec:assembly`.

## Implementation notes

The production index determines which form to read. Its value determines the grid, so both
the dependence set and the tensor factors of a carried insertion stay definitionally equal.
The template is arbitrary. The estimates for the new reference gas, in particular the sum
over clusters incompatible with a carried group, remain separate from this construction.

## References

[WL] `def:dressed-loop`(i)–(iii), (vii), `def:groups-of-step`, `prop:regrouping`,
`prop:carried-real`, `sec:assembly`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.FullDressedLoopForm

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {k : ℕ}
  {κ : Type*} {γ : κ → List (Bond C.size)}

namespace flatCarriedData

variable (hk : k ≤ C.k) {hu : k + 1 ≤ C.k} {β : TermGroup C γ hu → Type*}
  (new : ∀ V, β V)
  (old : ∀ W : TermGroup C γ hk, β ⟨Fin.castLE (Nat.le_succ k) W.1, W.2⟩)

/-- Split a dependent group field of [WL] `def:dressed-loop` by production index.
The type of the earlier value is the fibre at its cast. -/
def byProduction (V : TermGroup C γ hu) : β V :=
  if h : V.1.val < k then old ⟨⟨V.1.val, h⟩, V.2⟩ else new V

/-- The earlier indices read from the old form ([WL] `prop:carried-real`). -/
@[simp] theorem byProduction_cast (W : TermGroup C γ hk) :
    byProduction hk new old ⟨Fin.castLE (Nat.le_succ k) W.1, W.2⟩ = old W := by
  simp [byProduction]

/-- The last index reads from the new form ([WL] `def:groups-of-step`). -/
theorem byProduction_of_last (V : TermGroup C γ hu) (h : V.1.val + 1 = k + 1) :
    byProduction hk new old V = new V := by
  simp [byProduction, (Nat.succ.inj h).ge.not_gt]

end flatCarriedData

variable [DecidableEq κ] {d : κ → ℕ} {t : CoreTerm C G k} {u : CoreTerm C G (k + 1)}
  (F : FullDressedLoopForm t γ (d := d)) (A : FullDressedLoopForm u γ (d := d))
  (S : Set (TermGroup C γ t.label.ord_le))

open flatCarriedData

/-- The flat candidate of [WL] `sec:assembly` after `prop:regrouping`. Keep the ambient
data (including the incompatibility relation and scalar terms) of `A`, with no attached
groups or atoms. Only the old groups in `S` are included, but the old functions give the
extension at every earlier index, even outside the recorded domains. -/
def flatCarriedData : FullDressedLoopForm u γ (d := d) :=
  { A with
    groups := (fun W : TermGroup C γ t.label.ord_le ↦
      (⟨Fin.castLE (Nat.le_succ k) W.1, W.2⟩ : TermGroup C γ u.label.ord_le)) '' S ∪ A.madeGroups
    attached := ∅
    atoms := fun _ ↦ ∅
    θ := byProduction t.label.ord_le A.θ F.θ
    perInsertionCoeff := byProduction t.label.ord_le A.perInsertionCoeff F.perInsertionCoeff
    madeSize := byProduction t.label.ord_le A.madeSize F.madeSize
    subtracted := byProduction t.label.ord_le A.subtracted F.subtracted
    insertion := byProduction t.label.ord_le A.insertion F.insertion
    domain := byProduction t.label.ord_le A.domain F.domain }

/-- The two sets of groups in [WL] `sec:assembly`, with the old index viewed at order
`k + 1`. -/
theorem flatCarriedData_groups :
    (F.flatCarriedData A S).groups = (fun W : TermGroup C γ t.label.ord_le ↦
      (⟨Fin.castLE (Nat.le_succ k) W.1, W.2⟩ : TermGroup C γ u.label.ord_le)) '' S ∪ A.madeGroups :=
  rfl

/-- The flat candidate has no attached groups ([WL] `def:dressed-loop`(ii)). -/
@[simp] theorem flatCarriedData_attached : (F.flatCarriedData A S).attached = ∅ := rfl

/-- The flat candidate has no atoms at any step ([WL] `def:dressed-loop`(ii)). -/
@[simp] theorem flatCarriedData_atoms (j : ℕ) : (F.flatCarriedData A S).atoms j = ∅ := rfl

/-- The ambient data and scalar terms in [WL] `sec:assembly` come from the template. -/
@[simp] theorem flatCarriedData_ambient :
    (F.flatCarriedData A S).Incompatible = A.Incompatible ∧
    (F.flatCarriedData A S).realConf = A.realConf ∧
    (F.flatCarriedData A S).stepSpace = A.stepSpace ∧
    (F.flatCarriedData A S).constant = A.constant ∧
    (F.flatCarriedData A S).localTerm = A.localTerm := by
  simp [flatCarriedData]

omit [DecidableEq κ] in
/-- No old production index belongs to the new part of [WL] `def:groups-of-step`. -/
private theorem cast_step_ne {hk : k ≤ C.k} (W : TermGroup C γ hk) :
    (Fin.castLE (Nat.le_succ k) W.1).val + 1 ≠ k + 1 :=
  (Nat.succ_lt_succ W.1.isLt).ne

/-- Exactly the selected groups survive the cast in [WL] `sec:assembly`. -/
@[simp] theorem cast_mem_flatCarriedData_groups (W : TermGroup C γ t.label.ord_le) :
    (⟨Fin.castLE (Nat.le_succ k) W.1, W.2⟩ : TermGroup C γ u.label.ord_le) ∈
      (F.flatCarriedData A S).groups ↔ W ∈ S := by
  rw [flatCarriedData_groups, Set.mem_union, or_iff_left]
  · apply Function.Injective.mem_set_image
    exact (Fin.castLE_injective (Nat.le_succ k)).sigma_map
      (β₂ := fun j ↦ TaggedGroup (C.groupGrid u.label.ord_le j) γ ℕ) fun _ ↦ Function.injective_id
  · exact fun h ↦ cast_step_ne W h.2

/-- The candidate keeps exactly the groups made at this step in the template
([WL] `def:groups-of-step`, `sec:assembly`). -/
@[simp] theorem flatCarriedData_madeGroups :
    (F.flatCarriedData A S).madeGroups = A.madeGroups := by
  ext V
  rw [DressedLoopForm.mem_madeGroups, flatCarriedData_groups, Set.mem_union]
  constructor
  · rintro ⟨⟨W, _, rfl⟩ | hV, hstep⟩
    · exact (cast_step_ne W hstep).elim
    · exact hV
  · exact fun hV ↦ ⟨Or.inr hV, hV.2⟩

/-- A carried group keeps its data of [WL] `def:dressed-loop`(i)–(iii), (vii), including
the whole function used at the new background in `prop:carried-real`(i). -/
@[simp] theorem flatCarriedData_cast (W : TermGroup C γ t.label.ord_le) :
    (F.flatCarriedData A S).θ ⟨Fin.castLE (Nat.le_succ k) W.1, W.2⟩ = F.θ W ∧
    (F.flatCarriedData A S).perInsertionCoeff ⟨Fin.castLE (Nat.le_succ k) W.1, W.2⟩ =
      F.perInsertionCoeff W ∧
    (F.flatCarriedData A S).madeSize ⟨Fin.castLE (Nat.le_succ k) W.1, W.2⟩ = F.madeSize W ∧
    (F.flatCarriedData A S).subtracted ⟨Fin.castLE (Nat.le_succ k) W.1, W.2⟩ = F.subtracted W ∧
    (F.flatCarriedData A S).insertion ⟨Fin.castLE (Nat.le_succ k) W.1, W.2⟩ = F.insertion W ∧
    (F.flatCarriedData A S).domain ⟨Fin.castLE (Nat.le_succ k) W.1, W.2⟩ = F.domain W := by
  simp [flatCarriedData]

/-- At a group made at the new step all six fields of [WL] `def:dressed-loop`(i)–(iii),
(vii) are those of the template. -/
@[simp] theorem flatCarriedData_of_mem_madeGroups
    (V : TermGroup C γ u.label.ord_le) (hV : V ∈ A.madeGroups) :
    (F.flatCarriedData A S).θ V = A.θ V ∧
    (F.flatCarriedData A S).perInsertionCoeff V = A.perInsertionCoeff V ∧
    (F.flatCarriedData A S).madeSize V = A.madeSize V ∧
    (F.flatCarriedData A S).subtracted V = A.subtracted V ∧
    (F.flatCarriedData A S).insertion V = A.insertion V ∧
    (F.flatCarriedData A S).domain V = A.domain V := by
  simp only [flatCarriedData, byProduction_of_last _ _ _ V hV.2, and_self]

/-- The choice `θ(W) = ν σ(W)/16` in [WL] `sec:assembly` passes from the two parts
to the candidate. It suffices to have the equation on the selected groups of each part. -/
theorem hasProductionTheta_flatCarriedData (ν : ℝ)
    (hF : ∀ W ∈ S, F.θ W = ν * W.2.size / 16)
    (hA : ∀ V ∈ A.madeGroups, A.θ V = ν * V.2.size / 16) :
    (F.flatCarriedData A S).toDressedLoopForm.HasProductionTheta ν := by
  intro V hV
  rw [flatCarriedData_groups] at hV
  rcases hV with ⟨W, hW, rfl⟩ | hV
  · exact (F.flatCarriedData_cast A S W).1.trans (hF W hW)
  · exact (F.flatCarriedData_of_mem_madeGroups A S V hV).1.trans (hA V hV)

/-- Group data for the flat term of [WL] `thm:inductive-step`. With any selection of
old groups and any successor template, the carried and newly made groups retain their
respective data, including the functions in `prop:carried-real`(i), the production domains
and the recorded sizes. The last implication transfers the choice in `sec:assembly`. -/
theorem exists_flat_carried_data :
    S ⊆ F.groups → ∃ H : FullDressedLoopForm u γ (d := d),
      H.groups = ((fun W : TermGroup C γ t.label.ord_le ↦
        (⟨Fin.castLE (Nat.le_succ k) W.1, W.2⟩ : TermGroup C γ u.label.ord_le)) '' S) ∪
        A.madeGroups ∧ H.attached = ∅ ∧ H.madeGroups = A.madeGroups ∧
      H.Incompatible = A.Incompatible ∧ H.realConf = A.realConf ∧ H.stepSpace = A.stepSpace ∧
      (∀ W ∈ S, ∀ V : TermGroup C γ u.label.ord_le, V = ⟨Fin.castLE (Nat.le_succ k) W.1, W.2⟩ →
        H.θ V = F.θ W ∧ H.perInsertionCoeff V = F.perInsertionCoeff W ∧
        H.madeSize V = F.madeSize W ∧ H.subtracted V = F.subtracted W ∧
        (∀ q o, H.insertion ⟨Fin.castLE (Nat.le_succ k) W.1, W.2⟩ q o = F.insertion W q o) ∧
        H.domain ⟨Fin.castLE (Nat.le_succ k) W.1, W.2⟩ = F.domain W) ∧
      (∀ V ∈ A.madeGroups, H.θ V = A.θ V ∧ H.perInsertionCoeff V = A.perInsertionCoeff V ∧
        H.madeSize V = A.madeSize V ∧ H.subtracted V = A.subtracted V ∧
        H.insertion V = A.insertion V ∧ H.domain V = A.domain V) ∧
      ∀ ν : ℝ, (∀ W ∈ S, F.θ W = ν * W.2.size / 16) →
        (∀ V ∈ A.madeGroups, A.θ V = ν * V.2.size / 16) →
        ∀ V ∈ H.groups, H.θ V = ν * V.2.size / 16 := by
  intro _
  refine ⟨F.flatCarriedData A S, F.flatCarriedData_groups A S, ?_⟩
  simp only [flatCarriedData_attached, flatCarriedData_madeGroups,
    flatCarriedData_ambient, true_and]
  refine ⟨?_, F.flatCarriedData_of_mem_madeGroups A S, F.hasProductionTheta_flatCarriedData A S⟩
  rintro W _ _ rfl
  simp only [flatCarriedData_cast, implies_true, and_self]

end CoreLean.WilsonLoop.FullDressedLoopForm
