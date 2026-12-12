import CoreLean.WilsonLoop.Core.PairAction
import CoreLean.WilsonLoop.Core.WordGauge

/-!
# Covariant insertions and the gauge invariance of the word of a family

[WL] `def:dressed-loop`(iii): the insertion `Y_W` of a group `W` is a function of the pair
`(𝐔, 𝐉)` on its dependence set `X^+_W`, defined on a gauge invariant set `𝒟_W` of pairs
(`eq:production-space`), and it is covariant under the gauge transformations with values in `G`
(`eq:covariance-law`): for a group with one interval from `x_W` to `x'_W`,
`Y_W(𝐔^v, R(v)𝐉) = π(v(x_W)) Y_W(𝐔, 𝐉) π(v(x'_W))⁻¹`, and for several intervals "each factor of
the tensor is transformed in this way".  Here `IsCovariantInsertion 𝕜 γ ρ S D Y` says this of a
function `Y : PairOn N X → ⨂_{I ∈ S} 𝒜_I` on a set `D` of pairs, for representations
`ρ_c : G → 𝒜_cˣ` of the gauge group by units of the algebras of the loops (in [WL],
`ρ_c = π_c`, `UnitaryRep.toGL`), the units at the sites being `ρ_c(v(x))`
(`GaugeTransform.repUnits`).  On a gauge invariant set (`PairOn.IsGaugeInvariant`) it is [WL]'s
law at every pair of the set (`IsCovariantInsertion.map_gauge_of_isGaugeInvariant`).  The covariant
insertions are closed under the linear operations (`IsCovariantInsertion.add`,
`IsCovariantInsertion.smul`), the restriction of the domain (`IsCovariantInsertion.mono`) and the
composition with the restriction of pairs to a smaller set (`IsCovariantInsertion.comp_restrict`).

The pair of a configuration and its current transforms as the pair under the gauge transformations
with values in `G` (`PairOn.ofCurrent_toConfig_smul`, Core `eq:current-covariance`), so the word
of a family whose insertions are covariant, at a gauge field `V` and the pairs of `V`, is gauge
invariant (`IsArcFamily.word_ofCurrent_smul`,
`IsArcFamily.word_ofCurrent_smul_of_isGaugeInvariant`): this is [WL]
`sec:localisation-expansion`, "by the covariance of its factors the word of `𝔅` is gauge
invariant", by which the word at the configuration of integration is the word at a gauge transform
of the minimal configuration.

## Main definitions

* `CoreLean.WilsonLoop.GaugeTransform.repUnits`: the units `ρ_c(v(x))` of a gauge transformation in
  the representations of the loops.
* `CoreLean.WilsonLoop.IsCovariantInsertion`: an insertion covariant under the gauge
  transformations with values in `G` ([WL] `eq:covariance-law`).

## Main statements

* `CoreLean.WilsonLoop.IsCovariantInsertion.map_gauge_of_isGaugeInvariant`: [WL]'s covariance law
  on a gauge invariant set of pairs.
* `CoreLean.WilsonLoop.IsArcFamily.word_gauge`: the word of a family at the transports of `v • V`
  and the covariant insertions at the transformed pairs is the word at `V` and the pairs.
* `CoreLean.WilsonLoop.IsArcFamily.word_ofCurrent_smul`,
  `CoreLean.WilsonLoop.IsArcFamily.word_ofCurrent_smul_of_isGaugeInvariant`: **the word of a family
  with covariant insertions at a gauge field and its pairs is gauge invariant**.

## Implementation notes

* The insertion is a function on all the pairs on `X`, and the covariance is asked on a set `D` of
  pairs, at the pairs `q` of `D` whose transform lies in `D`: [WL]'s insertions are defined on the
  gauge invariant set `𝒟_W` of complex pairs, on which this is [WL]'s law; the law is asked for the
  gauge transformations with values in `G`, as in [WL] (the complex ones are
  `lem:complexified-covariance`).  A gauge transformation `v` with values in `G` acts on the pairs
  through `GaugeTransform.map G.carrier.subtype v` (`PairOn.instMulAction`).
* The representations are any homomorphisms `ρ_c : G → 𝒜_cˣ` to the units of any normed algebras,
  the transports along the bonds of the loops are `ρ_c(V(b))`, and the functionals any class
  functions; [WL]'s case is `𝒜_c = End(V_{π_c})`, `ρ_c = π_c` and the normalised traces.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`, `def:dressed-loop`(iii)
  (`eq:production-space`, `eq:covariance-law`); Section `sec:localisation-expansion`, "The
  expansion of a word"; the proof of `prop:one-carried`, "(ii), the gauge".
* The Core (`BALABAN_CORE.tex`), `def:current`(ii), `eq:current-covariance`.
-/

open Finset PiTensorProduct

open scoped TensorProduct

namespace CoreLean.WilsonLoop

variable {N n : ℕ} {G : GaugeGroup N}

/-! ### The units of a gauge transformation in representations -/

namespace GaugeTransform

variable {K : Type*} [Group K] {κ : Type*} {𝒜 : κ → Type*} [∀ c, Monoid (𝒜 c)]

/-- **The units of a gauge transformation in representations**: for homomorphisms
`ρ_c : K → 𝒜_cˣ` (in [WL] the representations `π_c` of the loops) and a gauge transformation `v`
with values in `K`, the units `ρ_c(v(x))` at the sites. -/
def repUnits (ρ : ∀ c, K →* (𝒜 c)ˣ) (v : GaugeTransform K n) : ∀ c, Site n → (𝒜 c)ˣ :=
  fun c x ↦ ρ c (v x)

@[simp]
theorem repUnits_apply (ρ : ∀ c, K →* (𝒜 c)ˣ) (v : GaugeTransform K n) (c : κ) (x : Site n) :
    v.repUnits ρ c x = ρ c (v x) :=
  rfl

@[simp]
theorem repUnits_one (ρ : ∀ c, K →* (𝒜 c)ˣ) : (1 : GaugeTransform K n).repUnits ρ = 1 := by
  funext c x
  exact map_one (ρ c)

/-- The units of a product are the products of the units. -/
theorem repUnits_mul (ρ : ∀ c, K →* (𝒜 c)ˣ) (v v' : GaugeTransform K n) :
    (v * v').repUnits ρ = v.repUnits ρ * v'.repUnits ρ := by
  funext c x
  exact map_mul (ρ c) (v x) (v' x)

end GaugeTransform

variable [NeZero n]

/-! ### Covariant insertions -/

section Covariant

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} {γ : κ → List (Bond n)}
  {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra 𝕜 (𝒜 c)]
  {ρ : ∀ c, G.carrier →* (𝒜 c)ˣ} {S : Finset (Σ c, CyclicArc (γ c).length)}
  {X : Finset (Site n)} {D D' : Set (PairOn N X)} {Y Y' : PairOn N X → ⨂[𝕜] I : S, 𝒜 I.1.1}

variable (𝕜 γ) in
/-- **A covariant insertion** ([WL] `def:dressed-loop`(iii), `eq:covariance-law`): a function
`Y` of the pairs on `X` with values in the tensors `⨂_{I ∈ S} 𝒜_I` on a set `S` of intervals of
the loops `γ` such that, for every gauge transformation `v` with values in `G` and every pair `q`
of `D` whose transform `q^v` lies in `D`, `Y(q^v)` is `Y(q)` with the factor of each interval `I`
from `x_I` to `x'_I` conjugated, `A ↦ ρ(v(x_I)) A ρ(v(x'_I))⁻¹` (`insertionConj` by
`GaugeTransform.repUnits`), for the representations `ρ_c : G → 𝒜_cˣ` of the loops.  [WL]'s
insertions are defined on gauge invariant sets `𝒟_W` (`eq:production-space`; the proof of
`prop:one-carried`, "(ii), the gauge"), and on a gauge invariant `D` (`PairOn.IsGaugeInvariant`)
this is [WL]'s law at every pair of `D` (`IsCovariantInsertion.map_gauge_of_isGaugeInvariant`). -/
def IsCovariantInsertion (ρ : ∀ c, G.carrier →* (𝒜 c)ˣ) (S : Finset (Σ c, CyclicArc (γ c).length))
    (D : Set (PairOn N X)) (Y : PairOn N X → ⨂[𝕜] I : S, 𝒜 I.1.1) : Prop :=
  ∀ (v : GaugeTransform G.carrier n), ∀ q ∈ D, GaugeTransform.map G.carrier.subtype v • q ∈ D →
    Y (GaugeTransform.map G.carrier.subtype v • q) = insertionConj 𝕜 γ (v.repUnits ρ) S (Y q)

namespace IsCovariantInsertion

/-- **The covariance law** ([WL] `eq:covariance-law`): `Y(q^v) = ρ(v(x_I)) Y(q) ρ(v(x'_I))⁻¹`
factorwise, at the pairs `q` of `D` with `q^v ∈ D`. -/
theorem map_gauge (hY : IsCovariantInsertion 𝕜 γ ρ S D Y) (v : GaugeTransform G.carrier n)
    {q : PairOn N X} (hq : q ∈ D) (hq' : GaugeTransform.map G.carrier.subtype v • q ∈ D) :
    Y (GaugeTransform.map G.carrier.subtype v • q) = insertionConj 𝕜 γ (v.repUnits ρ) S (Y q) :=
  hY v q hq hq'

/-- **The covariance law on a gauge invariant set** ([WL] `eq:covariance-law` on `𝒟_W`):
`Y(q^v) = ρ(v(x_I)) Y(q) ρ(v(x'_I))⁻¹` factorwise at every pair `q` of `D`. -/
theorem map_gauge_of_isGaugeInvariant (hY : IsCovariantInsertion 𝕜 γ ρ S D Y)
    (hD : PairOn.IsGaugeInvariant G D) (v : GaugeTransform G.carrier n) {q : PairOn N X}
    (hq : q ∈ D) :
    Y (GaugeTransform.map G.carrier.subtype v • q) = insertionConj 𝕜 γ (v.repUnits ρ) S (Y q) :=
  hY.map_gauge v hq (hD v q hq)

/-- **The covariance law at the pairs of a gauge field and of its transform**: `Y` at the pair
of `v • V` is `Y` at the pair of `V`, conjugated. -/
theorem map_ofCurrent_toConfig_smul (hY : IsCovariantInsertion 𝕜 γ ρ S D Y) (a : ℂ)
    (hG : G.LieInput) (v : GaugeTransform G.carrier n) {V : GField G n}
    (hV : PairOn.ofCurrent a hG X V.toConfig ∈ D)
    (hV' : PairOn.ofCurrent a hG X (v • V).toConfig ∈ D) :
    Y (PairOn.ofCurrent a hG X (v • V).toConfig) =
      insertionConj 𝕜 γ (v.repUnits ρ) S (Y (PairOn.ofCurrent a hG X V.toConfig)) := by
  rw [PairOn.ofCurrent_toConfig_smul] at hV' ⊢
  exact hY.map_gauge v hV hV'

/-- A covariant insertion is covariant on every smaller set of pairs. -/
theorem mono (hY : IsCovariantInsertion 𝕜 γ ρ S D Y) (hD : D' ⊆ D) :
    IsCovariantInsertion 𝕜 γ ρ S D' Y :=
  fun v _ hq hq' ↦ hY v _ (hD hq) (hD hq')

/-- The insertion `0` is covariant. -/
theorem zero : IsCovariantInsertion 𝕜 γ ρ S D 0 :=
  fun _ _ _ _ ↦ (map_zero _).symm

/-- **The sum of covariant insertions is covariant.** -/
theorem add (hY : IsCovariantInsertion 𝕜 γ ρ S D Y) (hY' : IsCovariantInsertion 𝕜 γ ρ S D Y') :
    IsCovariantInsertion 𝕜 γ ρ S D (Y + Y') :=
  fun v q hq hq' ↦ by simp only [Pi.add_apply, map_add, hY v q hq hq', hY' v q hq hq']

/-- **A multiple of a covariant insertion is covariant.** -/
theorem smul (hY : IsCovariantInsertion 𝕜 γ ρ S D Y) (r : 𝕜) :
    IsCovariantInsertion 𝕜 γ ρ S D (r • Y) :=
  fun v q hq hq' ↦ by simp only [Pi.smul_apply, map_smul, hY v q hq hq']

/-- **An insertion which reads a pair on a smaller set is covariant**: if `Y` is covariant on a
set `D` of pairs on `X' ⊆ X`, then `q ↦ Y(q|_{X'})` is covariant on the pairs on `X` whose
restriction lies in `D` (the restriction commutes with the gauge transformations,
`PairOn.restrict_smul`).  So is an insertion of [WL] which depends on the pair through its
restriction to `X^+_W`, read on any larger set. -/
theorem comp_restrict {X' : Finset (Site n)} {D : Set (PairOn N X')}
    {Y : PairOn N X' → ⨂[𝕜] I : S, 𝒜 I.1.1} (hY : IsCovariantInsertion 𝕜 γ ρ S D Y)
    (h : X' ⊆ X) :
    IsCovariantInsertion 𝕜 γ ρ S (PairOn.restrict h ⁻¹' D) (Y ∘ PairOn.restrict h) :=
  fun v q hq hq' ↦ hY v (q.restrict h) hq hq'

end IsCovariantInsertion

end Covariant

/-! ### The gauge invariance of the word of a family with covariant insertions -/

section Word

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {γ : κ → List (Bond n)} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra 𝕜 (𝒜 c)]
  {Q : Type*} {ints : Q → Finset (Σ c, CyclicArc (γ c).length)} {𝔅 : Finset Q}
  {x : κ → Site n} {τ : ∀ c, 𝒜 c →L[𝕜] 𝕜} {ρ : ∀ c, G.carrier →* (𝒜 c)ˣ}
  {X : Q → Finset (Site n)} {D : ∀ W, Set (PairOn N (X W))}
  {Y : ∀ W, PairOn N (X W) → ⨂[𝕜] I : ints W, 𝒜 I.1.1}

/-- **The word of a family with covariant insertions is gauge invariant** ([WL]
`sec:localisation-expansion`: "by the covariance of its factors the word of `𝔅` is gauge
invariant"): on closed loops, for class functions `τ_c` and insertions `Y_W` covariant on sets
`D_W` of pairs (`IsCovariantInsertion`), [WL]'s word of the family at the transports
`ρ_c((v • V)(b))` and at the insertions at the transformed pairs `q_W^v` is the word at the
transports `ρ_c(V(b))` and the insertions at the pairs `q_W`, whenever `q_W` and `q_W^v` lie in
`D_W`. -/
theorem IsArcFamily.word_gauge (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
    (h : IsArcFamily ints 𝔅) (hτ : ∀ c, IsClassFunction (τ c))
    (hY : ∀ W ∈ 𝔅, IsCovariantInsertion 𝕜 γ ρ (ints W) (D W) (Y W))
    (v : GaugeTransform G.carrier n) (V : GField G n) {q : ∀ W, PairOn N (X W)}
    (hq : ∀ W ∈ 𝔅, q W ∈ D W)
    (hq' : ∀ W ∈ 𝔅, GaugeTransform.map G.carrier.subtype v • q W ∈ D W) :
    h.word τ (fun c b ↦ (ρ c ((v • V).val b) : 𝒜 c))
        (fun W ↦ Y W (GaugeTransform.map G.carrier.subtype v • q W)) =
      h.word τ (fun c b ↦ (ρ c (V.val b) : 𝒜 c)) fun W ↦ Y W (q W) := by
  have hu : (fun c b ↦ (ρ c ((v • V).val b) : 𝒜 c)) = fun c b ↦
      (v.repUnits ρ c b.site : 𝒜 c) * ρ c (V.val b) * ↑(v.repUnits ρ c b.plus)⁻¹ := by
    simp only [GField.val_smul, map_mul, map_inv, Units.val_mul, GaugeTransform.repUnits_apply]
  rw [hu, ← h.word_units_conj hγ hτ (v.repUnits ρ) (fun c b ↦ (ρ c (V.val b) : 𝒜 c))
    fun W ↦ Y W (q W)]
  exact congrArg _ (funext fun W ↦ (hY W W.2).map_gauge v (hq W W.2) (hq' W W.2))

/-- **The word of a family with covariant insertions at a gauge field and its pairs is gauge
invariant** ([WL] `sec:localisation-expansion`: the word at the configuration of integration,
with the insertions at its pairs `(𝐔, J(𝐔))` on their dependence sets, is the word at a gauge
transform of it): for a gauge transformation `v` with values in `G`, the word at the transports
`ρ_c((v • V)(b))` and the insertions at the pairs of `v • V` and of its current is the word at
`V`, whenever these pairs lie in the sets `D_W` on which the insertions are covariant. -/
theorem IsArcFamily.word_ofCurrent_smul (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c))
    (h : IsArcFamily ints 𝔅) (hτ : ∀ c, IsClassFunction (τ c))
    (hY : ∀ W ∈ 𝔅, IsCovariantInsertion 𝕜 γ ρ (ints W) (D W) (Y W)) (a : ℂ)
    (hG : G.LieInput) (v : GaugeTransform G.carrier n) {V : GField G n}
    (hV : ∀ W ∈ 𝔅, PairOn.ofCurrent a hG (X W) V.toConfig ∈ D W)
    (hV' : ∀ W ∈ 𝔅, PairOn.ofCurrent a hG (X W) (v • V).toConfig ∈ D W) :
    h.word τ (fun c b ↦ (ρ c ((v • V).val b) : 𝒜 c))
        (fun W ↦ Y W (PairOn.ofCurrent a hG (X W) (v • V).toConfig)) =
      h.word τ (fun c b ↦ (ρ c (V.val b) : 𝒜 c))
        fun W ↦ Y W (PairOn.ofCurrent a hG (X W) V.toConfig) := by
  have hgauge (W : Q) := PairOn.ofCurrent_toConfig_smul (X := X W) a hG v V
  have hV'' (W : Q) (hW : W ∈ 𝔅) : GaugeTransform.map G.carrier.subtype v •
      PairOn.ofCurrent a hG (X W) V.toConfig ∈ D W := by
    rw [← hgauge]
    exact hV' W hW
  have hY' : (fun W : 𝔅 ↦ Y W (PairOn.ofCurrent a hG (X W) (v • V).toConfig)) =
      fun W : 𝔅 ↦ Y W (GaugeTransform.map G.carrier.subtype v •
        PairOn.ofCurrent a hG (X W) V.toConfig) :=
    funext fun W ↦ congrArg (Y W) (hgauge W)
  rw [hY']
  exact h.word_gauge (q := fun W ↦ PairOn.ofCurrent a hG (X W) V.toConfig) hγ hτ hY v V hV hV''

/-- **The word of a family with insertions covariant on gauge invariant sets, at a gauge field and
its pairs, is gauge invariant** ([WL] `sec:localisation-expansion`; the insertions are defined
on the gauge invariant sets `𝒟_W`): as `IsArcFamily.word_ofCurrent_smul`, with the pairs of `V`
in the sets `D_W` only. -/
theorem IsArcFamily.word_ofCurrent_smul_of_isGaugeInvariant
    (hγ : ∀ c, IsPathFromTo (x c) (γ c) (x c)) (h : IsArcFamily ints 𝔅)
    (hτ : ∀ c, IsClassFunction (τ c))
    (hY : ∀ W ∈ 𝔅, IsCovariantInsertion 𝕜 γ ρ (ints W) (D W) (Y W))
    (hD : ∀ W ∈ 𝔅, PairOn.IsGaugeInvariant G (D W)) (a : ℂ) (hG : G.LieInput)
    (v : GaugeTransform G.carrier n) {V : GField G n}
    (hV : ∀ W ∈ 𝔅, PairOn.ofCurrent a hG (X W) V.toConfig ∈ D W) :
    h.word τ (fun c b ↦ (ρ c ((v • V).val b) : 𝒜 c))
        (fun W ↦ Y W (PairOn.ofCurrent a hG (X W) (v • V).toConfig)) =
      h.word τ (fun c b ↦ (ρ c (V.val b) : 𝒜 c))
        fun W ↦ Y W (PairOn.ofCurrent a hG (X W) V.toConfig) :=
  h.word_ofCurrent_smul hγ hτ hY a hG v hV fun W hW ↦ by
    rw [PairOn.ofCurrent_toConfig_smul]
    exact hD W hW v _ (hV W hW)

end Word

end CoreLean.WilsonLoop
