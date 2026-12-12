import CoreLean.WilsonLoop.Core.LoopWordIrrep
import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Multilinear.Continuity
import CoreLean.WilsonLoop.Lattice.GField

/-!
# Continuity of the words of the loops in the transports and the insertions

The words of `Core/LoopWord.lean` depend continuously, for the operator norms, on the transports
of the arcs: the word of a loop (`CoreLean.WilsonLoop.continuous_loopWord`), the word of the loops
(`CoreLean.WilsonLoop.continuous_loopsWord`) and the word of a family
(`CoreLean.WilsonLoop.continuous_familyLoopsWord`).  Hence the word of a family is jointly
continuous in the transports and the insertions
(`CoreLean.WilsonLoop.continuous_familyLoopsWord_apply`), as the integrals of [WL]
`eq:pre-grouping` over the fields need.  At the data of [WL], with the transports of a gauge field
along the arcs of the loops, the word is a continuous function of the field and of insertions
which depend continuously on it (`CoreLean.WilsonLoop.Ensemble.continuous_familyLoopsWord_arc`).

## Main statements

* `CoreLean.WilsonLoop.continuous_loopWord`, `CoreLean.WilsonLoop.continuous_loopsWord`,
  `CoreLean.WilsonLoop.continuous_familyLoopsWord`: the words are continuous in the transports.
* `CoreLean.WilsonLoop.continuous_familyLoopsWord_apply`: `x ↦ w_{T x}(Y x)` is continuous for
  continuous transports `T` and insertions `Y`.
* `CoreLean.WilsonLoop.Ensemble.continuous_arcTransport`,
  `CoreLean.WilsonLoop.Ensemble.continuous_familyLoopsWord_arc`: the transports along the arcs,
  and the word with them, depend continuously on the gauge field.

## Implementation notes

* The algebras are any normed algebras, as in `Core/LoopWord.lean`; no finite dimension is used.
* The continuity in the transports rests on that of the interleaved product
  (`ContinuousMultilinearMap.continuous_mkPiAlgebraFinInterleave`), of the composition of
  continuous multilinear maps in the inner maps
  (`ContinuousMultilinearMap.compContinuousMultilinearMapLRight`) and of the contraction with the
  insertions (`ContinuousMultilinearMap.PartitionSplitting.continuous_ofPiTensorProduct_glueAlong`).

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`(c) and `eq:pre-grouping`.
-/

open Finset PiTensorProduct

open scoped TensorProduct

namespace CoreLean.WilsonLoop

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

section LoopWord

variable {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra 𝕜 𝒜] {n : ℕ}

/-- **The word of a loop depends continuously on the transports**, for the operator norm. -/
@[continuity, fun_prop]
theorem continuous_loopWord (τ : 𝒜 →L[𝕜] 𝕜) :
    Continuous (loopWord τ : (Fin (n + 1) → 𝒜) → _) :=
  (ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 _ 𝒜 𝕜 τ).continuous.comp
    (ContinuousMultilinearMap.continuous_mkPiAlgebraFinInterleave 𝕜)

end LoopWord

section LoopsWord

variable {κ : Type*} [Fintype κ] {n : κ → ℕ} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)]
  [∀ c, NormedAlgebra 𝕜 (𝒜 c)]

/-- **The word of the loops depends continuously on the transports**, for the operator norm. -/
@[continuity, fun_prop]
theorem continuous_loopsWord (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) :
    Continuous (loopsWord τ : (∀ c, Fin (n c + 1) → 𝒜 c) → _) :=
  (ContinuousMultilinearMap.compContinuousMultilinearMapLRight
    (ContinuousMultilinearMap.mkPiAlgebra 𝕜 κ 𝕜)).coe_continuous.comp <|
    continuous_pi fun c ↦ (continuous_loopWord (τ c)).comp (continuous_apply c)

variable [DecidableEq κ] {α : Type*}

/-- **The word of a family depends continuously on the transports**, for the operator norm. -/
@[continuity, fun_prop]
theorem continuous_familyLoopsWord (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (b : α → Finset (Σ c, Fin (n c)))
    (𝔐 : Finset α) : Continuous fun T : ∀ c, Fin (n c + 1) → 𝒜 c ↦ familyLoopsWord τ T b 𝔐 :=
  (ContinuousMultilinearMap.PartitionSplitting.continuous_ofPiTensorProduct_glueAlong b 𝔐).comp
    (continuous_loopsWord τ)

/-- **The word of a family is jointly continuous in the transports and the insertions**: for
transports `T x` and insertions `Y x` depending continuously on a parameter `x`, the word
`w_{T x}(Y x)` depends continuously on `x` ([WL] `eq:pre-grouping`: the words are integrated over
the fields). -/
theorem continuous_familyLoopsWord_apply {X : Type*} [TopologicalSpace X]
    (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) {b : α → Finset (Σ c, Fin (n c))} {𝔐 : Finset α}
    {T : X → ∀ c, Fin (n c + 1) → 𝒜 c} {Y : X → ∀ a : 𝔐, ⨂[𝕜] p : b a, 𝒜 p.1.1}
    (hT : Continuous T) (hY : Continuous Y) :
    Continuous fun x ↦ familyLoopsWord τ (T x) b 𝔐 (Y x) :=
  ((continuous_familyLoopsWord τ b 𝔐).comp hT).eval hY

end LoopsWord

/-! ### At the data of [WL]: the transports of a gauge field along the arcs -/

namespace Ensemble

open scoped Matrix.Norms.L2Operator

variable {N n r : ℕ} {G : GaugeGroup N} (E : Ensemble n G) {k : Fin E.loops.length → ℕ}
  (S : ∀ c, ArcSplitting (refinePath r E.loops[c].1.bonds) (k c))

/-- **The transports along the arcs depend continuously on the gauge field.** -/
@[continuity, fun_prop]
theorem continuous_arcTransport : Continuous fun V : GField G (r * n) ↦ E.arcTransport S V :=
  continuous_pi fun c ↦ continuous_pi fun j ↦ continuous_subtype_val.comp <|
    E.loops[c].2.continuous_toHom.comp (GField.continuous_hol _)

/-- **The word with the transports along the arcs is continuous in the gauge field**, for
insertions `Y V` depending continuously on the field ([WL] `eq:pre-grouping`). -/
theorem continuous_familyLoopsWord_arc {α : Type*} {b : α → Finset (Σ c, Fin (k c))}
    {𝔐 : Finset α} {Y : GField G (r * n) → ∀ a : 𝔐, ⨂[ℂ] p : b a,
      Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ} (hY : Continuous Y) :
    Continuous fun V ↦ familyLoopsWord (fun _ ↦ ntrL) (E.arcTransport S V) b 𝔐 (Y V) :=
  continuous_familyLoopsWord_apply _ (E.continuous_arcTransport S) hY

end Ensemble

end CoreLean.WilsonLoop
