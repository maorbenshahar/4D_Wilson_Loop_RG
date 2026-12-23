import CoreLean.SecondEntry12
import CoreLean.WilsonLoop.Core.WalkTermFamily

/-!
# Dependence of walk terms on the second entry

In `lem:second-entry`(i), `eq:same-second-entry` compares two quadruples on the set of a
walk. The configuration takes values in `G^c` and the two-form is antisymmetric
(`def:configurations`, `def:walk-expansion`). We use upstream's `VOk G` on torus representatives
of these quadruples. Admissibility is a separate condition on the enlarged cubes of the walk.

`WalkFamilySecondEntry` relates `IsPairFunction` to `SEProper` and gives the comparison for
configurations agreeing only on the bonds of the walk.
-/

namespace CoreLean.WilsonLoop

open Lattices WalkBridge WalkFamilies

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}
  {ΩD : Set (Tor (ellT T.L T.mT))}

namespace WalkTermFamily

variable {hD : GridDirichlet T hM hR ΩD} {RW : ℕ} {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℂ E₁] [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {G : GaugeGroup N}

/-- **`lem:second-entry`(i)** for terms with values in sources, fields or data.
Two quadruples of the Core, admissible on the set of the walk and with the same
configuration and second entry there, give the same term. -/
def IsPairFunction (F : WalkTermFamily hD RW N E₁ E₂) (G : GaugeGroup N)
    (𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)) : Prop :=
  ∀ ι Φ Φ', VOk G Φ → VOk G Φ' → WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ →
    WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ' → SameSecondEntryOn Φ Φ' (F.walk ι).X →
      F.term ι Φ = F.term ι Φ'

/-- The union of two families whose terms depend on the second entry only depends on the second
entry only. -/
theorem IsPairFunction.union {F F' : WalkTermFamily hD RW N E₁ E₂}
    {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    (h : F.IsPairFunction G 𝔔) (h' : F'.IsPairFunction G 𝔔) :
    (F.union F').IsPairFunction G 𝔔 :=
  Sum.rec h h'

/-- A family whose terms depend on the second entry only, at the quadruples admissible for `𝔔'`,
does so at those admissible for smaller local domains. -/
theorem IsPairFunction.mono {F : WalkTermFamily hD RW N E₁ E₂}
    {𝔔 𝔔' : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}
    (h : F.IsPairFunction G 𝔔')
    (h𝔔 : ∀ q r, 𝔔 q r ⊆ 𝔔' q r) : F.IsPairFunction G 𝔔 :=
  fun ι Φ Φ' ho ho' hΦ hΦ' ↦ h ι Φ Φ' ho ho'
    (fun q r hq hr hX ↦ h𝔔 q r (hΦ q r hq hr hX))
    (fun q r hq hr hX ↦ h𝔔 q r (hΦ' q r hq hr hX))

end WalkTermFamily

end CoreLean.WilsonLoop
