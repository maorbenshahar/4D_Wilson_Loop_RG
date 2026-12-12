import CoreLean.WilsonLoop.Core.LoopWordContinuity
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Bounds and integrals of the words of the loops

The words of `Core/LoopWord.lean` are bounded on bounded sets of transports and insertions, and
uniformly on compact sets of transports, and their integrals over the fields exist and are
bounded ([WL] `eq:pre-grouping`, where the words are integrated over the fields with the soft
interactions and the activities).

* At bounded transports and insertions, `|w_T(Y)| ≤ Π_c ‖τ_c‖ Π_j K_{c,j} · Π_a C_a`
  (`CoreLean.WilsonLoop.norm_familyLoopsWord_apply_le_of_le`).
* On a compact set of transports the word is bounded in operator norm, so that
  `|w_T(Y)| ≤ M Π_a ‖Y_a‖` uniformly in `T`
  (`IsCompact.exists_forall_norm_familyLoopsWord_apply_le`).
* For transports and insertions which are almost everywhere strongly measurable and bounded, the
  word is integrable for every finite measure, with `‖∫ w_{T x}(Y x) dμ‖` at most the bound times
  `μ(X)` (`CoreLean.WilsonLoop.integrable_familyLoopsWord_apply`,
  `CoreLean.WilsonLoop.norm_integral_familyLoopsWord_apply_le`).
* At the data of [WL], with the transports `π_c(V(γ_{c,j}))` of a gauge field along paths (in
  [WL] the arcs of the loops) and insertions which are only measurable in the field (as some are
  in [WL] `sec:large-field-step`) and bounded by `C_a`, the word is integrable for every finite
  measure on the fields, and its integral is at most `Π_a C_a · μ(fields)`
  (`CoreLean.WilsonLoop.Ensemble.integrable_familyLoopsWord_hol`,
  `CoreLean.WilsonLoop.Ensemble.norm_integral_familyLoopsWord_hol_le`), so at most `Π_a C_a` for a
  probability measure such as the product `haarField` of the Haar measures
  (`CoreLean.WilsonLoop.Ensemble.norm_integral_familyLoopsWord_hol_le_of_isProbabilityMeasure`);
  the same along the arcs (`CoreLean.WilsonLoop.Ensemble.integrable_familyLoopsWord_arc`,
  `CoreLean.WilsonLoop.Ensemble.norm_integral_familyLoopsWord_arc_le`).

## Implementation notes

* The measures are any finite measures on any measurable space: the product of the Haar measures
  over all the bonds (`CoreLean.WilsonLoop.haarField`, a probability measure,
  `Proof/Haar.lean`), over the bonds of a region (`MeasureTheory.Measure.pi` over a set of
  bonds), or the conditioned measures of the large-field step.
* The bounds hold almost everywhere, as the source's insertions need only be bounded where they
  are defined; no nonnegativity of the bounds is assumed.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `lem:word-norm`, `eq:pre-grouping` and Section
  `sec:large-field-step`.
-/

open Finset PiTensorProduct MeasureTheory

open scoped TensorProduct

namespace CoreLean.WilsonLoop

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {κ : Type*} [Fintype κ] [DecidableEq κ]
  {n : κ → ℕ} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra 𝕜 (𝒜 c)] {α : Type*}
  {b : α → Finset (Σ c, Fin (n c))} {𝔐 : Finset α}

/-- **The word of a family at bounded transports and insertions**: if `‖T_{c,j}‖ ≤ K_{c,j}` and
`‖Y_a‖ ≤ C_a`, then `|w_T(Y)| ≤ Π_c ‖τ_c‖ Π_j K_{c,j} · Π_a C_a` (the remark after [WL]
`lem:word-norm`, with bounds in place of the norms). -/
theorem norm_familyLoopsWord_apply_le_of_le (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    {T : ∀ c, Fin (n c + 1) → 𝒜 c} {K : ∀ c, Fin (n c + 1) → ℝ} (hT : ∀ c j, ‖T c j‖ ≤ K c j)
    {Y : ∀ a : 𝔐, ⨂[𝕜] p : b a, 𝒜 p.1.1} {C : 𝔐 → ℝ} (hY : ∀ a, ‖Y a‖ ≤ C a) :
    ‖familyLoopsWord τ T b 𝔐 Y‖ ≤ (∏ c, (‖τ c‖ * ∏ j, K c j)) * ∏ a, C a :=
  (norm_familyLoopsWord_apply_le τ T Y).trans <|
    mul_le_mul (prod_le_prod₀ (fun _ _ ↦ by positivity) fun c _ ↦
        mul_le_mul_of_nonneg_left
          (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ hT c j) (norm_nonneg _))
      (prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ hY a) (by positivity)
      (prod_nonneg fun c _ ↦ mul_nonneg (norm_nonneg _) <|
        prod_nonneg fun j _ ↦ (norm_nonneg _).trans (hT c j))

/-- **The word of a family is bounded uniformly on a compact set of transports**: there is `M`
with `‖w_T‖ ≤ M` in operator norm, hence `|w_T(Y)| ≤ M Π_a ‖Y_a‖` for all insertions, for all
transports `T` of a compact set. -/
theorem _root_.IsCompact.exists_forall_norm_familyLoopsWord_le
    {s : Set (∀ c, Fin (n c + 1) → 𝒜 c)} (hs : IsCompact s) (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    (b : α → Finset (Σ c, Fin (n c))) (𝔐 : Finset α) :
    ∃ M, ∀ T ∈ s, ‖familyLoopsWord τ T b 𝔐‖ ≤ M :=
  hs.exists_bound_of_continuousOn (continuous_familyLoopsWord τ b 𝔐).continuousOn

/-- **The word of a family is bounded uniformly on a compact set of transports, in terms of the
insertions**: `|w_T(Y)| ≤ M Π_a ‖Y_a‖` for all `T` of the compact set and all insertions `Y`. -/
theorem _root_.IsCompact.exists_forall_norm_familyLoopsWord_apply_le
    {s : Set (∀ c, Fin (n c + 1) → 𝒜 c)} (hs : IsCompact s) (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    (b : α → Finset (Σ c, Fin (n c))) (𝔐 : Finset α) :
    ∃ M, ∀ T ∈ s, ∀ Y : ∀ a : 𝔐, ⨂[𝕜] p : b a, 𝒜 p.1.1,
      ‖familyLoopsWord τ T b 𝔐 Y‖ ≤ M * ∏ a, ‖Y a‖ := by
  obtain ⟨M, hM⟩ := hs.exists_forall_norm_familyLoopsWord_le τ b 𝔐
  exact ⟨M, fun T hT Y ↦ ((familyLoopsWord τ T b 𝔐).le_opNorm Y).trans <|
    mul_le_mul_of_nonneg_right (hM T hT) (prod_nonneg fun a _ ↦ norm_nonneg _)⟩

section Integral

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {T : X → ∀ c, Fin (n c + 1) → 𝒜 c} {K : ∀ c, Fin (n c + 1) → ℝ}
  {Y : X → ∀ a : 𝔐, ⨂[𝕜] p : b a, 𝒜 p.1.1} {C : 𝔐 → ℝ}

/-- **The word of a family at bounded measurable transports and insertions is integrable** for a
finite measure: for almost everywhere strongly measurable `T` and `Y` with `‖T_{c,j}‖ ≤ K_{c,j}`
and `‖Y_a‖ ≤ C_a` almost everywhere ([WL] `eq:pre-grouping`). -/
theorem integrable_familyLoopsWord_apply (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    (hT : AEStronglyMeasurable T μ) (hTK : ∀ᵐ x ∂μ, ∀ c j, ‖T x c j‖ ≤ K c j)
    (hY : AEStronglyMeasurable Y μ) (hYC : ∀ᵐ x ∂μ, ∀ a, ‖Y x a‖ ≤ C a) :
    Integrable (fun x ↦ familyLoopsWord τ (T x) b 𝔐 (Y x)) μ :=
  .of_bound (hT.familyLoopsWord_apply τ hY) _ <| hTK.and hYC |>.mono fun _ hx ↦
    norm_familyLoopsWord_apply_le_of_le τ hx.1 hx.2

/-- **The integral of the word of a family at bounded transports and insertions**:
`‖∫ w_{T x}(Y x) dμ‖ ≤ Π_c ‖τ_c‖ Π_j K_{c,j} · Π_a C_a · μ(X)` if `‖T_{c,j}‖ ≤ K_{c,j}` and
`‖Y_a‖ ≤ C_a` almost everywhere. -/
theorem norm_integral_familyLoopsWord_apply_le [NormedSpace ℝ 𝕜] (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    (hTK : ∀ᵐ x ∂μ, ∀ c j, ‖T x c j‖ ≤ K c j) (hYC : ∀ᵐ x ∂μ, ∀ a, ‖Y x a‖ ≤ C a) :
    ‖∫ x, familyLoopsWord τ (T x) b 𝔐 (Y x) ∂μ‖ ≤
      (∏ c, (‖τ c‖ * ∏ j, K c j)) * (∏ a, C a) * μ.real Set.univ :=
  norm_integral_le_of_norm_le_const <| hTK.and hYC |>.mono fun _ hx ↦
    norm_familyLoopsWord_apply_le_of_le τ hx.1 hx.2

end Integral

/-! ### At the data of [WL]: the transports of a gauge field along paths -/

namespace Ensemble

open scoped Matrix.Norms.L2Operator

variable {N n m : ℕ} {G : GaugeGroup N} (E : Ensemble n G) {k : Fin E.loops.length → ℕ}
  {α : Type*} {b : α → Finset (Σ c, Fin (k c))} {𝔐 : Finset α}
  {μ : Measure (GField G m)} [IsFiniteMeasure μ]
  {Y : GField G m → ∀ a : 𝔐, ⨂[ℂ] p : b a,
    Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ} {C : 𝔐 → ℝ}

/-- **The word with the transports of a gauge field along paths is integrable** for every finite
measure on the fields, for insertions which are almost everywhere strongly measurable and bounded,
`‖Y_a‖ ≤ C_a` almost everywhere ([WL] `eq:pre-grouping`; in [WL] the paths are the arcs of the
loops between the insertions, `CoreLean.WilsonLoop.Ensemble.integrable_familyLoopsWord_arc`). -/
theorem integrable_familyLoopsWord_hol [OpensMeasurableSpace (GField G m)]
    (γ : ∀ c, Fin (k c + 1) → List (Bond m))
    (hY : AEStronglyMeasurable Y μ) (hYC : ∀ᵐ V ∂μ, ∀ a, ‖Y V a‖ ≤ C a) :
    Integrable (fun V ↦ familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom
      (V.hol (γ c j)) : Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 (Y V)) μ :=
  .of_bound (E.aestronglyMeasurable_familyLoopsWord_hol γ hY) _ <| hYC.mono fun V hV ↦
    (E.norm_familyLoopsWord_hol_le V γ (Y V)).trans <|
      prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ hV a

/-- **The integral of the word with the transports of a gauge field along paths** is at most
`Π_a C_a · μ(fields)` for insertions bounded by `C_a` almost everywhere ([WL] `lem:word-norm`
under the integral of `eq:pre-grouping`). -/
theorem norm_integral_familyLoopsWord_hol_le (γ : ∀ c, Fin (k c + 1) → List (Bond m))
    (hYC : ∀ᵐ V ∂μ, ∀ a, ‖Y V a‖ ≤ C a) :
    ‖∫ V, familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom
      (V.hol (γ c j)) : Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 (Y V) ∂μ‖ ≤
      (∏ a, C a) * μ.real Set.univ :=
  norm_integral_le_of_norm_le_const <| hYC.mono fun V hV ↦
    (E.norm_familyLoopsWord_hol_le V γ (Y V)).trans <|
      prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun a _ ↦ hV a

/-- **The integral of the word for a probability measure on the fields**, such as the product
`CoreLean.WilsonLoop.haarField` of the Haar measures: `‖∫ w dμ‖ ≤ Π_a C_a` for insertions bounded
by `C_a` almost everywhere. -/
theorem norm_integral_familyLoopsWord_hol_le_of_isProbabilityMeasure [IsProbabilityMeasure μ]
    (γ : ∀ c, Fin (k c + 1) → List (Bond m)) (hYC : ∀ᵐ V ∂μ, ∀ a, ‖Y V a‖ ≤ C a) :
    ‖∫ V, familyLoopsWord (fun _ ↦ ntrL) (fun c j ↦ (E.loops[c].2.toHom
      (V.hol (γ c j)) : Matrix (Fin E.loops[c].2.dim) (Fin E.loops[c].2.dim) ℂ)) b 𝔐 (Y V) ∂μ‖ ≤
      ∏ a, C a := by
  simpa using E.norm_integral_familyLoopsWord_hol_le γ hYC

/-! #### The arcs of the loops between the intervals -/

variable {r : ℕ} (S : ∀ c, ArcSplitting (refinePath r E.loops[c].1.bonds) (k c))
  {ν : Measure (GField G (r * n))} [IsFiniteMeasure ν]
  {Z : GField G (r * n) → ∀ a : 𝔐, ⨂[ℂ] p : b a,
    Matrix (Fin E.loops[p.1.1].2.dim) (Fin E.loops[p.1.1].2.dim) ℂ}

/-- **The word with the transports along the arcs is integrable** for every finite measure on the
fields, for bounded, almost everywhere strongly measurable insertions ([WL] `eq:pre-grouping`). -/
theorem integrable_familyLoopsWord_arc [OpensMeasurableSpace (GField G (r * n))]
    (hZ : AEStronglyMeasurable Z ν)
    (hZC : ∀ᵐ V ∂ν, ∀ a, ‖Z V a‖ ≤ C a) :
    Integrable (fun V ↦ familyLoopsWord (fun _ ↦ ntrL) (E.arcTransport S V) b 𝔐 (Z V)) ν :=
  E.integrable_familyLoopsWord_hol (fun c j ↦ (S c).arc j) hZ hZC

/-- **The integral of the word with the transports along the arcs** is at most
`Π_a C_a · ν(fields)` for insertions bounded by `C_a` almost everywhere. -/
theorem norm_integral_familyLoopsWord_arc_le (hZC : ∀ᵐ V ∂ν, ∀ a, ‖Z V a‖ ≤ C a) :
    ‖∫ V, familyLoopsWord (fun _ ↦ ntrL) (E.arcTransport S V) b 𝔐 (Z V) ∂ν‖ ≤
      (∏ a, C a) * ν.real Set.univ :=
  E.norm_integral_familyLoopsWord_hol_le (fun c j ↦ (S c).arc j) hZC

end Ensemble

end CoreLean.WilsonLoop
