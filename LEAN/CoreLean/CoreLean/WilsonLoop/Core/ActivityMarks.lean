import CoreLean.WilsonLoop.Core.ActivityTerm

/-!
# Relabelling the marks of the activities — `lem:fluctuation-identity`

The Core's `lem:fluctuation-identity` (`Continuum Limit Drafts/BALABAN_CORE.tex`) compares the
activities of the data with the marked factors of a sub-family `𝔊(C)` of the marks with those of the
data.  The data and the geometry with the marks `f G'`, `G' ∈ 𝔊'`, are `FluctuationData.comapMarks`
and `FluctuationGeometry.comapMarks`.  This file shows that relabelling the marks along a
surjective `f` changes neither the sets `Y₀(𝐃)`, `Z₀(𝐃, P)` nor the integrand `𝖥(Z₀)` and the
functions `f(Z₀; s)`, if the product of the marked factors is unchanged, and that the setting of
`lem:activity-term` passes to every relabelling of the marks.

## Main statements

* `FluctuationGeometry.baseUnion_comapMarks`, `pairUnion_comapMarks`, `outerBonds_comapMarks`,
  `pairsOf_comapMarks`: the sets of the expansion and the pairs of a union do not change under a
  surjective relabelling of the marks.
* `FluctuationData.resummedTerm_comapMarks`, `FluctuationData.paramTerm_comapMarks`: nor do
  `𝖥(Z₀; A)` and `f(Z₀; s)`, for the same product of the marked factors.
* `IsActivitySetting.comapMarks`, `IsActivitySetting.exists_comapMarks`: the setting of
  `lem:activity-term` for the data with the marks `f G'`, with any product of the marked factors.

## References

* Core, `lem:fluctuation-identity` (the data `𝔊(C)`), `def:fluctuation-activities`(ii)–(iv),
  `def:fluctuation-data`(iii), `lem:activity-term`.
-/

open Finset Function

noncomputable section

namespace CoreLean.WilsonLoop

namespace FluctuationGeometry

variable {T ι 𝔊 𝔊' Q : Type*} [Fintype T] [Fintype 𝔊] [Fintype 𝔊'] [DecidableEq Q]
  {K : FluctuationGeometry T ι 𝔊 Q} {f : 𝔊' → 𝔊}

omit [Fintype T] in
/-- **`Y₀(𝐃)` does not change under a surjective relabelling of the marks**: `D^#` is the same. -/
@[simp]
theorem baseUnion_comapMarks (hf : Surjective f) (𝒟 : Finset ι) :
    (K.comapMarks f).baseUnion 𝒟 = K.baseUnion 𝒟 := by
  classical
  rw [baseUnion, baseUnion, markedUnion_comapMarks, image_univ_of_surjective hf]
  rfl

/-- The bonds with an end outside `Y₀(𝐃)` do not change under a surjective relabelling of the
marks. -/
@[simp]
theorem outerBonds_comapMarks (hf : Surjective f) (𝒟 : Finset ι) :
    (K.comapMarks f).outerBonds 𝒟 = K.outerBonds 𝒟 := by
  rw [outerBonds, outerBonds, baseUnion_comapMarks hf]
  rfl

omit [Fintype T] in
/-- **`Z₀(𝐃, P)` does not change under a surjective relabelling of the marks.** -/
@[simp]
theorem pairUnion_comapMarks (hf : Surjective f) (𝒟 : Finset ι) (P : Finset T) :
    (K.comapMarks f).pairUnion 𝒟 P = K.pairUnion 𝒟 P := by
  rw [pairUnion, pairUnion, baseUnion_comapMarks hf]
  rfl

variable [DecidableEq T] [Fintype ι]

/-- **The pairs `(𝐃, P)` of `Z₀` do not change under a surjective relabelling of the marks.** -/
@[simp]
theorem pairsOf_comapMarks (hf : Surjective f) (Z₀ : Finset Q) :
    (K.comapMarks f).pairsOf Z₀ = K.pairsOf Z₀ := by
  ext
  simp [hf]

/-- The sum over the pairs of `Z₀` does not change under a surjective relabelling of the marks. -/
@[simp]
theorem pairSum_comapMarks (hf : Surjective f) {M : Type*} [AddCommMonoid M]
    (F : Finset ι → Finset T → M) (Z₀ : Finset Q) :
    (K.comapMarks f).pairSum F Z₀ = K.pairSum F Z₀ := by
  rw [pairSum_def, pairSum_def, pairsOf_comapMarks hf]

end FluctuationGeometry

namespace FluctuationData

variable {T F P ι 𝔊 𝔊' Q E' : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype 𝔊] [Fintype 𝔊']
  [DecidableEq Q] [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)]
  [NormedAddCommGroup E'] [NormedSpace ℂ E'] {D : FluctuationData T F P ι 𝔊 E}
  {K : FluctuationGeometry T ι 𝔊 Q} {m : ContinuousMultilinearMap ℂ E E'} {f : 𝔊' → 𝔊}
  {m' : ContinuousMultilinearMap ℂ (fun x ↦ E (f x)) E'}

omit [∀ G, NormedAddCommGroup (E G)] [∀ G, NormedSpace ℂ (E G)] in
/-- The factor of the cut-offs of a pair does not change under a surjective relabelling of the
marks. -/
@[simp]
theorem cutoffFactor_comapMarks (hf : Surjective f) (𝒟 : Finset ι) (B : Finset T) (A : T → F) :
    (D.comapMarks f).cutoffFactor (K.comapMarks f) 𝒟 B A = D.cutoffFactor K 𝒟 B A := by
  rw [cutoffFactor, cutoffFactor, FluctuationGeometry.baseUnion_comapMarks hf]
  rfl

/-- The term of a pair does not change under a surjective relabelling of the marks, if the product
`m'` of the marked factors is that of `D`. -/
theorem pairTerm_comapMarks (hf : Surjective f)
    (hm : ∀ l A, (m' fun x ↦ D.marked (f x) l A) = m fun G ↦ D.marked G l A) (l : P)
    (𝒟 : Finset ι) (B : Finset T) (A : T → F) :
    (D.comapMarks f).pairTerm (K.comapMarks f) m' l 𝒟 B A = D.pairTerm K m l 𝒟 B A := by
  rw [pairTerm_def, pairTerm_def, cutoffFactor_comapMarks hf, ← hm]
  rfl

variable [Fintype ι] [DecidableEq T]

/-- **Relabelling the marks**: the data and the geometry with the marks `f G'`, `G' ∈ 𝔊'`, for a
surjective `f`, have the integrand `𝖥(Z₀; A)` of `D` if their product `m'` of the marked factors
is that of `D`. -/
theorem resummedTerm_comapMarks (hf : Surjective f)
    (hm : ∀ l A, (m' fun x ↦ D.marked (f x) l A) = m fun G ↦ D.marked G l A) (l : P)
    (Z₀ : Finset Q) (A : T → F) :
    (D.comapMarks f).resummedTerm (K.comapMarks f) m' l Z₀ A = D.resummedTerm K m l Z₀ A := by
  simp only [resummedTerm, FluctuationGeometry.pairSum_comapMarks hf, pairTerm_comapMarks hf hm]

/-- **Relabelling the marks**: the data and the geometry with the marks `f G'`, `G' ∈ 𝔊'`, for a
surjective `f`, have the functions `f(Z₀; s)` of `D` if their product `m'` of the marked factors
is that of `D`. -/
theorem paramTerm_comapMarks {W Q' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup W]
    [NormedSpace ℂ W] (hf : Surjective f)
    (hm : ∀ l A, (m' fun x ↦ D.marked (f x) l A) = m fun G ↦ D.marked G l A)
    (c : FibrePairing F W) (O : P → Finset Q → (Q' → ℂ) → ConditioningOperators T W) (l : P)
    (μ : (T → F) × (T → F)) :
    (D.comapMarks f).paramTerm (K.comapMarks f) m' c O l μ = D.paramTerm K m c O l μ := by
  funext Z₀ s
  rw [paramTerm_def, paramTerm_def, funext (resummedTerm_comapMarks hf hm l Z₀)]
  rfl

end FluctuationData

namespace IsActivitySetting

variable {T F P ι 𝔊 E' Q : Type*} {E : 𝔊 → Type*} [Fintype T] [Fintype ι] [Fintype 𝔊]
  [DecidableEq Q] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
  [NormedAddCommGroup P] [NormedSpace ℂ P] [∀ G, NormedAddCommGroup (E G)]
  [∀ G, NormedSpace ℂ (E G)] [∀ G, MeasurableSpace (E G)] [NormedAddCommGroup E']
  [NormedSpace ℂ E'] {K : FluctuationGeometry T ι 𝔊 Q} {D : FluctuationData T F P ι 𝔊 E}
  {m : ContinuousMultilinearMap ℂ E E'} {ν : Seminorm ℝ F} {𝓛 : Set P}
  {κ E₀ εV t κ₁ δI M Xsup cA CA : ℝ} {𝔊' E'' : Type*} [Fintype 𝔊'] [NormedAddCommGroup E'']
  [NormedSpace ℂ E'']

/-- **The setting of `lem:activity-term` for the data with the marked factors `𝒳_{f G'}`**: it
holds if it holds for the data and the product `m'` of these marked factors is bounded by `X'_sup`
below the threshold. -/
theorem comapMarks (h : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA) (f : 𝔊' → 𝔊)
    {m' : ContinuousMultilinearMap ℂ (fun x ↦ E (f x)) E''} {Xsup' : ℝ}
    (hm' : ∀ l ∈ 𝓛, ∀ A : T → F, (∀ G, ∀ b ∈ D.markedBonds (f G), ν (A b) < t) →
      ‖m' fun G ↦ D.marked (f G) l A‖ ≤ Xsup') :
    IsActivitySetting (K.comapMarks f) (D.comapMarks f) m' ν 𝓛 κ E₀ εV t κ₁ δI M Xsup' cA CA where
  toIsCoreGeometry := h.toIsCoreGeometry.comapMarks f
  toActivityConditions := h.toActivityConditions
  isData := h.isData.comapMarks f
  isMarkedOn G := h.isMarkedOn (f G)
  isOpen := h.isOpen
  E₀_pos := h.E₀_pos
  εV_pos := h.εV_pos
  t_pos := h.t_pos
  le_norm := h.le_norm
  norm_marked_le := hm'

/-- **The setting of `lem:activity-term` passes to every relabelling of the marks**, with any
product `m'` of the marked factors: the marked factors are bounded below the threshold
(`def:fluctuation-data`(iii)), hence so is their product, by some `X'_sup`. -/
theorem exists_comapMarks (h : IsActivitySetting K D m ν 𝓛 κ E₀ εV t κ₁ δI M Xsup cA CA)
    (f : 𝔊' → 𝔊) (m' : ContinuousMultilinearMap ℂ (fun x ↦ E (f x)) E'') :
    ∃ Xsup', IsActivitySetting (K.comapMarks f) (D.comapMarks f) m' ν 𝓛 κ E₀ εV t κ₁ δI M Xsup'
      cA CA :=
  let ⟨_, hC⟩ := (h.isData.comapMarks f).exists_norm_map_marked_le (m := m')
  ⟨_, h.comapMarks f hC⟩

end IsActivitySetting

end CoreLean.WilsonLoop
