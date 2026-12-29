module

public import CoreLean.WilsonLoop.Core.OperationPairs
public import CoreLean.WilsonLoop.Core.BaseOfProduct
public import CoreLean.WilsonLoop.Core.ChainCentreArgument
public import CoreLean.WilsonLoop.Core.ChainSourceFrame
public import CoreLean.WilsonLoop.Core.ConstructionPairField

/-!
# The moves between successive operations

## Main statements

* `History.moves` identifies the base and its gauge field at each argument.
* `Level.fields` supplies the fields in the order of their product, with at most two of
  each scale, including at the last operation.

## Implementation notes

Use equality on bonds, since extension by one need not commute with a gauge change.
A chain starts a new product at the particular reading supplied by the formation.
This keeps all the frame and plain alternatives of the construction class.

## References

Core `def:evaluation-pairs`(ii)–(v), `prop:membership-operation`, `prop:membership-through`(c),
`lem:factor-field`, `prop:membership-moves`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop.OperationPairs

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {A : ConstructionNumbers C G} {P : PairSpaceParams N C G}
  {D : ℕ → Set (Finset (Site C.size))}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {r p p' : Stage P D A} {l : List (Level P D A)}
  {W V : Config N C.size}

/-- Restriction of the base and its gauge field up to one simultaneous real transform,
Core `def:evaluation-pairs`. -/
def Stage.Over (p : Stage P D A) (W V : Config N C.size) : Prop :=
  ∃ u : Site C.size → G.carrier,
    EqOnBondsIn p.place.X (p.q.base (C.spacing 0) p.B) (W.gauge fun x ↦ (u x : GLN)) ∧
    EqOnBondsIn p.place.X (p.U.extend 1).toConfig (V.gauge fun x ↦ (u x : GLN))

/-- The argument has first entry `exp(ia₀𝔄) W` in that same gauge, on every bond
of the argument domain (`prop:membership-through`(c)). -/
theorem Stage.Over.exp_eq (h : p.Over W V) :
    ∃ u : Site C.size → G.carrier,
      EqOnBondsIn p.place.X p.q.toConfig
        (expMul (C.spacing 0) p.B (W.gauge fun x ↦ (u x : GLN))) ∧
      EqOnBondsIn p.place.X (p.U.extend 1).toConfig (V.gauge fun x ↦ (u x : GLN)) := by
  obtain ⟨u, hw, hv⟩ := h
  refine ⟨u, ?_, hv⟩
  have he := hw.expMul (C.spacing 0) p.B
  have hi := expMul_neg_expMul (C.spacing 0) (-p.B) p.q.toConfig
  rw [neg_neg] at hi
  rwa [PairOn.base, hi] at he

private theorem over_of_zero (h : p.B = 0)
    (hw : EqOnBondsIn p.place.X p.q.toConfig W)
    (hv : EqOnBondsIn p.place.X (p.U.extend 1).toConfig V) : p.Over W V := by
  refine ⟨1, ?_, ?_⟩
  · change EqOnBondsIn _ _ (W.gauge 1)
    rwa [Config.gauge_one, h, PairOn.base_zero]
  · change EqOnBondsIn _ _ (V.gauge 1)
    rwa [Config.gauge_one]

/-- Each intervening group of moves starts at the previous reading, or at the root
for the first group (Core `prop:membership-operation`). -/
inductive Moves (r : Stage P D A) : List (Level P D A) → Stage P D A → Prop
  | first {p : Stage P D A} (h : p.Over r.q.toConfig (r.U.extend 1).toConfig) : Moves r [] p
  | next {l : List (Level P D A)} {p : Stage P D A} (s : Level P D A) (prev : Moves r l s.arg)
      {Y : Finset (Site C.size)} {q : PairOn N Y} {U : SupportField G Y}
      (read : s.arg.Reads s.op q U) (hx : s.out.X ⊆ Y)
      (h : p.Over q.toConfig (U.extend 1).toConfig) : Moves r (l ++ [s]) p

private theorem Moves.map (h : Moves r l p)
    (f : ∀ W V, p.Over W V → p'.Over W V) : Moves r l p' := by
  cases h with
  | first h => exact .first (f _ _ h)
  | next s prev read hx h => exact .next s prev read hx (f _ _ h)

/-- **The bases between chains**, Core `prop:membership-through`(c).
All three kinds of move preserve the same base. A simultaneous transform
multiplies the gauge accumulated since the last chain. -/
theorem History.moves (h : History r l p) : Moves r l p := by
  induction h with
  | start h => exact .first (over_of_zero h.2.2.1 (.refl _ _) (.refl _ _))
  | @chain l s _ Y q U read hx hf ih =>
    exact .next s ih read hx (over_of_zero rfl (q.toConfig_restrict hx)
      (SupportField.eqOnBondsIn_toConfig_extend_restrict s.out.X (U.extend 1) 1))
  | @step l p _ a i κ q B F ψ hx hs hf ih =>
    apply ih.map
    rintro W V ⟨u, hw, hv⟩
    have hb := PairOn.eqOnBondsIn_base hs.U_eq hf.field.product
    exact ⟨u, hb.trans (((p.q.toConfig_restrict hx).expMul _ (-p.B)).trans (hw.mono hx)),
      (SupportField.eqOnBondsIn_toConfig_extend_restrict _ _ _).trans (hv.mono hx)⟩
  | @gauge l p _ u ih =>
    apply ih.map
    rintro W V ⟨v, hw, hv⟩
    let w := fun x ↦ (u x : GLN)
    have hg {X : Finset (Site C.size)} {F F' : Config N C.size}
        (h : EqOnBondsIn X F (F'.gauge fun x ↦ (v x : GLN))) :
        EqOnBondsIn X (F.gauge w) (F'.gauge fun x ↦ ((u * v) x : GLN)) := by
      have he := h.gauge (u := w) (v := w) (fun _ _ ↦ rfl)
      rw [Config.gauge_gauge] at he
      exact he
    have hn : -AdF1 w p.B = AdF1 w (-p.B) := by
      funext μ x
      simp [AdF1, Ad_neg]
    refine ⟨u * v, ?_, (SupportField.eqOnBondsIn_extend_gauge p.U u).trans (hg hv)⟩
    apply EqOnBondsIn.trans _ (hg hw)
    change EqOnBondsIn _ ((p.q.gauge w).base _ (AdF1 w p.B)) _
    rw [PairOn.base, PairOn.base, ← DirectAction.expMul_gauge', hn]
    exact (p.q.eqOnBondsIn_toConfig_gauge w).expMul _ _

/-- The actual move field of every argument is the successive logarithm of a list
of Lie algebra fields of size `ρ₂` at scales from the order up to `k`, with at most
two at each scale. The proof for (iii)–(v) is `IsConstructionPair.exists_isFormationFields`. -/
theorem Level.fields (s : Level P D A) :
    ∃ fs, IsFormationFields A.radii s.arg.kind s.arg.place.j s.arg.U s.arg.B fs ∧
      ∀ i, (fs.map Prod.fst).count i ≤ 2 := by
  obtain ⟨fs, hf⟩ := s.arg.formed.exists_isFormationFields
  exact ⟨fs, hf, hf.count_le_two⟩

end CoreLean.WilsonLoop.OperationPairs
