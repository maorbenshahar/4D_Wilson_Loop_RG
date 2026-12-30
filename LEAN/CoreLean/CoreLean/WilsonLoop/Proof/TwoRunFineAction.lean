module

public import CoreLean.WilsonLoop.Core.BackgroundFieldNorm
public import CoreLean.WilsonLoop.Core.LandauLinePairDomain
public import CoreLean.WilsonLoop.Core.ParameterFamilyGradient
public import CoreLean.WilsonLoop.Core.TwoRunStep
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.TwoConstants

/-!
# The fine action of two runs

For a step of two runs (`TwoRunStep`) the operators with parameters, the gradients of the
potentials, the parameter fields and the functions `f_□` of the cubes of the two runs differ by
`ε_n = (a₀/a_n)^{γ_u}`.

## Main definitions

* `TwoRunStep.shiftError`, `TwoRunStep.shiftedArgument`: `e_T(A')` and `A'' = Q₁A' + e_T(A')`.
* `TwoRunStep.HasCloseOperators`, `TwoRunStep.HasCloseGradients`, `TwoRunStep.HasCloseFields`: the
  conclusions of the first three statements below, at one centre and parameters.

## Main statements

* `TwoRunStep.exists_hasCloseOperators`: Supplement `lem:two-run-parameter-operators`.
* `TwoRunStep.exists_hasCloseGradients`: Supplement `prop:two-run-gradients`.
* `TwoRunStep.exists_hasCloseFields`: Supplement `prop:two-run-parameter-fields`.
* `TwoRunStep.exists_norm_cubeAction_sub_le`, `TwoRunStep.exists_norm_cubeAction_sub_le_complex`:
  Supplement `prop:two-run-remainder`(ii), (iii).  Part (i) is `TwoRunStep.average_eq`.

## Implementation notes

* The constants are chosen after the numbers `ν` and before the step, so they do not depend on the
  spacings, the torus, the block size `M`, or the quadruple.
* In `prop:two-run-remainder` the field `A` of the unit lattice enters the functions `f_□` through
  the data `𝔟` only, which are the same in the two runs by (i).  The statements are in `𝔟`.

## References

* Supplement `def:two-run-step`, `lem:two-run-parameter-operators`, `lem:two-run-linearising`,
  `prop:two-run-gradients`, `prop:two-run-parameter-fields`, `lem:artefact-increment`,
  `prop:two-run-remainder`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.TwoRunStep

open Lattices SequenceAverages SequenceIndex MultiscaleAverages WalkLocal WalkFamilies PairConcrete
  LatticePaths RegularAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {ν : TwoRunNumbers}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "lg" => fun W : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)

/-! ### The norms and the sets of the two runs -/

section Defs

variable (T : TwoRunStep hG ν)

/-- The norm `‖·‖_{1,β}` of the `1`-forms of run A. -/
def normA (A : Form1 N (SequenceAverages.N0 T.A)) : ℝ :=
  retainedTripleResponseNorm (S := T.A) T.quadA.U (fun _ ↦ 1) ν.β A

/-- The norm `‖·‖^B_{1,β₀}` of the `1`-forms of run B. -/
def normB (A : Form1 N (SequenceAverages.N0 T.shift.fine)) : ℝ :=
  retainedTripleResponseNorm (S := T.shift.fine) T.quadB.U (fun _ ↦ 1) ν.β₀ A

variable (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
  (s : Tor (ellT T.A.L T.A.mT) → ℂ)

/-- The set `Z(σ)`, formed with the cubes of the walks of run A. -/
abbrev zA : Set (Tor (ellT T.A.L T.A.mT)) := ZSigma T.famA.hD T.m T.n Yc σ

/-- The set `Z(σ)`, formed with the cubes of the walks of run B. -/
abbrev zB : Set (Tor (ellT T.shift.fine.L T.shift.fine.mT)) := ZSigma T.famB.hD T.m (T.n + 1) Yc σ

/-- The triple `(H^A(s), H^A₀(s), G̃^A(s))`. -/
abbrev opsA : RetainedTripleSetOperators (S := T.A) hG (T.zA Yc σ) :=
  T.famA.operators Yc σ s T.quadA

/-- The triple `(H^B(s), H^B₀(s), G̃^B(s))`. -/
abbrev opsB : RetainedTripleSetOperators (S := T.shift.fine) hG (T.zB Yc σ) :=
  T.famB.operators Yc σ s T.quadB

/-- The norm `‖𝔟‖_{∞,(-1)}` of the data at the bonds which begin in `Z(σ)`. -/
def normData (𝔟 : LBond T.shift.fine → Mat) : ℝ :=
  retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1) (rowsOf _ 𝔟)

/-- A function on the bonds of `Γ_n` in `Z(σ)`, read in run A. -/
def rowsA (η : retainedTripleSetRows (S := T.shift.fine) (T.zB Yc σ) → Mat) :
    retainedTripleSetRows (S := T.A) (T.zA Yc σ) → Mat :=
  rowsOf _ (T.shift.rowMap T.E_eq (extRows (S := T.shift.fine) _ η))

/-! ### The conclusions -/

/-- **The operators with parameters of the two runs are close** (Supplement
`eq:two-run-parameter-operators`), with the number `δ` for `C_po ε_n`. -/
structure HasCloseOperators (δ : ℝ) : Prop where
  /-- `‖(Q₁H^B(s) - H^A(s))η‖_{1,β} ≤ δ ‖η‖_{∞,(-1)}`. -/
  lift : ∀ η, T.normA (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).H η).val -
    ((T.opsA Yc σ s).H (T.rowsA Yc σ η)).val) ≤
      δ * retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1) η
  /-- `‖(Q₁H₀^B(s) - H₀^A(s))η‖_{1,β} ≤ δ ‖η‖_{∞,(-1)}`. -/
  lift₀ : ∀ η, T.normA (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).H₀ η).val -
    ((T.opsA Yc σ s).H₀ (T.rowsA Yc σ η)).val) ≤
      δ * retainedTripleSetLayerNorm (S := T.shift.fine) (T.zB Yc σ) (fun _ ↦ 1) η
  /-- `‖Q₁G̃^B(s)f^B_𝔰 - G̃^A(s)f^A_{Π𝔰}‖_{1,β} ≤ δ ‖𝔰‖^B_{β₀,1}`, for the sources of (T3). -/
  green : ∀ 𝔰, RetainedTripleSetLieSource (S := T.shift.fine) (G := G)
      (retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ)) 𝔰 →
    T.normA (T.shift.fieldMap T.quadB.U ((T.opsB Yc σ s).green (retainedTripleCompress
        (S := T.shift.fine) hG _ (retainedTripleSource (S := T.shift.fine) T.quadB.U 𝔰))).val -
      ((T.opsA Yc σ s).green (retainedTripleCompress (S := T.A) hG _
        (retainedTripleSource (S := T.A) T.quadA.U (T.shift.sourceMap T.quadB.U 𝔰)))).val) ≤
      δ * retainedTripleSetSourceNorm (S := T.shift.fine)
        (retainedTripleSetEnlargement (S := T.shift.fine) (T.zB Yc σ)) T.quadB.U (fun _ ↦ 1) ν.β₀ 𝔰

variable (A' : Form1 N (SequenceAverages.N0 T.shift.fine))

/-- The remainder `r₁(A^B)` at `A^B = T^B(A')` (Supplement `eq:moved-average-field`). -/
def firstRemainderB : Form1 N (SequenceAverages.N0 T.A) :=
  firstRemainder (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
    (T.famB.unshift Yc σ s T.quadB A')

/-- **`e_T(A') = -(Q₁H^B(s) - H^A(s))ν^B + (1 - H^A(s)Q^A) r₁(A^B)`**, with `ν^B = 𝖣^B(A')` and
`A^B = T^B(A')` (Supplement `eq:shifted-argument`). -/
def shiftError : Form1 N (SequenceAverages.N0 T.A) :=
  -(T.shift.fieldMap T.quadB.U
        ((T.opsB Yc σ s).H (T.famB.linearise Yc σ s T.quadB A')).val -
      ((T.opsA Yc σ s).H (T.rowsA Yc σ (T.famB.linearise Yc σ s T.quadB A'))).val) +
    (T.firstRemainderB Yc σ s A' - ((T.opsA Yc σ s).H (rowsOf _ (Qseq T.A (fun _ ↦ True) lg
      T.quadA.U (T.firstRemainderB Yc σ s A')))).val)

/-- **The shifted argument** `A'' = Q₁A' + e_T(A')` (Supplement `eq:shifted-argument`). -/
def shiftedArgument : Form1 N (SequenceAverages.N0 T.A) :=
  T.shift.fieldMap T.quadB.U A' + T.shiftError Yc σ s A'

/-- The source `(K^A, 0, p^A)` of the gradient of run A at `A''` (Supplement
`eq:gradient-representation`). -/
def gradientSourceA : Form2 N (SequenceAverages.N0 T.A) × Form0 N (SequenceAverages.N0 T.A) ×
    Form1 N (SequenceAverages.N0 T.A) :=
  (T.famA.gradientCurl Yc σ s T.quadA (T.shiftedArgument Yc σ s A'), 0,
    T.famA.gradientValue Yc σ s T.quadA (T.shiftedArgument Yc σ s A'))

/-- The source `(K^B, 0, p^B)` of the gradient of run B at `A'` (Supplement
`eq:gradient-representation`). -/
def gradientSourceB : Form2 N (SequenceAverages.N0 T.shift.fine) ×
    Form0 N (SequenceAverages.N0 T.shift.fine) × Form1 N (SequenceAverages.N0 T.shift.fine) :=
  (T.famB.gradientCurl Yc σ s T.quadB A', 0, T.famB.gradientValue Yc σ s T.quadB A')

/-- **The gradients are in divergence form** (Supplement `eq:gradient-representation`):
`𝖭^X(A'_X) = D^* K^X + p^X` on `Z(σ)`. -/
structure HasGradientSources : Prop where
  /-- The representation in run A, at `A''`. -/
  runA : T.famA.gradient Yc σ s T.quadA (T.shiftedArgument Yc σ s A') =
    retainedTripleCompress (S := T.A) hG _
      (retainedTripleSource (S := T.A) T.quadA.U (T.gradientSourceA Yc σ s A'))
  /-- The representation in run B, at `A'`. -/
  runB : T.famB.gradient Yc σ s T.quadB A' = retainedTripleCompress (S := T.shift.fine) hG _
    (retainedTripleSource (S := T.shift.fine) T.quadB.U (T.gradientSourceB Yc σ s A'))

/-- **The bounds of the sources of the gradients** (Supplement `eq:two-run-gradients`), with the
number `C` for `C_g (α + γ + r)`. -/
structure HasGradientBounds (C : ℝ) : Prop where
  /-- `‖(K^B, 0, p^B)‖^B_{β₀,1} ≤ C`. -/
  sourceB : retainedTripleSetSourceNorm (S := T.shift.fine)
    (ParameterFamilies.region T.shift.fine T.m (T.n + 1) Yc σ) T.quadB.U (fun _ ↦ 1) ν.β₀
      (T.gradientSourceB Yc σ s A') ≤ C
  /-- `a_n² ‖K^A‖_∞ ≤ C`. -/
  curlA : ∀ μ μ' x, T.spacing ^ 2 * ‖(T.gradientSourceA Yc σ s A').1 μ μ' x‖ ≤ C
  /-- `a_n³ ‖p^A‖_∞ ≤ C`. -/
  valueA : ∀ μ x, T.spacing ^ 3 * ‖(T.gradientSourceA Yc σ s A').2.2 μ x‖ ≤ C

/-- **The gradients of the two runs differ by a small source** (Supplement
`eq:two-run-gradient-triple`), with the number `δ` for `C_g ε_n (α + γ + r)`: a triple `𝔱` in `Y(σ)`
with values in `𝔤ᶜ` whose `1`-form is `f^A_{Π(K^B, 0, p^B)} - f^A_{(K^A, 0, p^A)}` within the
distance `4a₀` of `Z(σ)`. -/
def HasGradientDefect (δ : ℝ) : Prop :=
  ∃ 𝔱, RetainedTripleSetLieSource (S := T.A) (G := G)
      (ParameterFamilies.region T.A T.m T.n Yc σ) 𝔱 ∧
    (∀ μ x, (∃ z ∈ T.zA Yc σ, dist (T.A.ef x) z ≤ 4 * a0 T.A) →
      retainedTripleSource (S := T.A) T.quadA.U 𝔱 μ x =
        retainedTripleSource (S := T.A) T.quadA.U
            (T.shift.sourceMap T.quadB.U (T.gradientSourceB Yc σ s A')) μ x -
          retainedTripleSource (S := T.A) T.quadA.U (T.gradientSourceA Yc σ s A') μ x) ∧
    retainedTripleSetSourceNorm (S := T.A) (ParameterFamilies.region T.A T.m T.n Yc σ) T.quadA.U
      (fun _ ↦ 1) ν.β 𝔱 ≤ δ

/-- **The conclusions of Supplement `prop:two-run-gradients`** at `A'`, with the constant `C`. -/
structure HasCloseGradients (C : ℝ) : Prop where
  /-- `eq:gradient-representation`. -/
  sources : T.HasGradientSources Yc σ s A'
  /-- `eq:two-run-gradients`. -/
  bounds : T.HasGradientBounds Yc σ s A' (C * (T.α + T.γ + T.normB A'))
  /-- `eq:two-run-gradient-triple`. -/
  defect : T.HasGradientDefect Yc σ s A' (C * T.ε * (T.α + T.γ + T.normB A'))

variable (𝔟 : LBond T.shift.fine → Matrix (Fin N) (Fin N) ℂ)

/-- The function `𝓗^A = 𝓗^A_n(s; 𝔟)` of run A. -/
def fieldA : Form1 N (SequenceAverages.N0 T.A) :=
  (T.famA.solution Yc σ s T.quadA (T.shift.rowMap T.E_eq 𝔟)).val

/-- The function `𝓗^B = 𝓗^B_n(s; 𝔟)` of run B. -/
def fieldB : Form1 N (SequenceAverages.N0 T.shift.fine) := (T.famB.solution Yc σ s T.quadB 𝔟).val

/-- **The averaged field** `Y(𝓗^B)` (Supplement `eq:moved-average-field`). -/
def averagedField : Form1 N (SequenceAverages.N0 T.A) :=
  firstMovedField (h := hS T.A) (m := T.A.mT) (k := T.A.k) T.quadB.U (a0 T.shift.fine)
    (T.fieldB Yc σ s 𝔟)

/-- **The conclusions of Supplement `prop:two-run-parameter-fields`** at `𝔟`, with the constant
`C`. -/
structure HasCloseFields (C : ℝ) : Prop where
  /-- `‖𝓗^B‖^B_{1,β₀} ≤ C (‖𝔟‖ + γ)`. -/
  norm_fieldB : T.normB (T.fieldB Yc σ s 𝔟) ≤ C * (T.normData Yc σ 𝔟 + T.γ)
  /-- `M(e^{ia₋₁𝓗^B} U^B) = (e^{ia₀Y(𝓗^B)} Ũ)^{v(𝓗^B)}` at the bonds whose box lies in `Y`, with the
  site factors of `lem:moved-average` (`MovedAverageAt.move`). -/
  average : ∀ (μ : Fin 4) (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)),
    boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
        T.shift.fine.ef ⁻¹' T.Y →
      MovedAverageAt (h := hS T.A) (m := T.A.mT) (k := T.A.k) G T.quadB.U (a0 T.shift.fine)
        T.spacing (T.fieldB Yc σ s 𝔟) μ y C C
  /-- `‖Y(𝓗^B) - 𝓗^A‖_{1,β} ≤ C ε_n (α + γ + ‖𝔟‖)`. -/
  dist_le : T.normA (T.averagedField Yc σ s 𝔟 - T.fieldA Yc σ s 𝔟) ≤
    C * T.ε * (T.α + T.γ + T.normData Yc σ 𝔟)

/-- **Real data** (Supplement `prop:two-run-parameter-fields`): real parameters, and `𝔟` with values
in `𝔤` at the bonds which begin in `Z(σ)`. -/
structure IsRealData : Prop where
  /-- The parameters are those of the step. -/
  isParameter : T.IsParameter Yc σ s
  /-- The parameters are real. -/
  im_eq_zero : ∀ c ∈ σ, (s c).im = 0
  /-- The data have values in `𝔤`. -/
  mem : ∀ c, c.1.2.1 ∈ T.zB Yc σ → 𝔟 c ∈ G.lie

end Defs

/-! ### Elementary bounds -/

theorem _root_.CoreLean.Lattices.SeqDom.sp_zero (S : SeqDom) : sp S.L S.k 0 = a0 S := by
  simp [sp]

omit [NeZero N] in
theorem _root_.CoreLean.MultiscaleAverages.MovedAverageAt.mono {h m k : ℕ}
    {U : Config N (nn h m (k + 1) 0)} {a t C₂ C₃ C₂' C₃' : ℝ} {X : Form1 N (nn h m (k + 1) 0)}
    {μ : Fin 4} {y : Site (nn h m (k + 1) 1)} (H : MovedAverageAt G U a t X μ y C₂ C₃)
    (ha : 0 < a) (ht : 0 < t) (h₂ : C₂ ≤ C₂') (h₃ : C₃ ≤ C₃') :
    MovedAverageAt G U a t X μ y C₂' C₃' where
  move := H.move
  complex := H.complex
  real := H.real
  norm_le := H.norm_le.trans (by gcongr)
  diff := H.diff
  deriv_le Z := (H.deriv_le Z).trans (by gcongr)

section Bounds

variable (T : TwoRunStep hG ν)

theorem ε_le_one : T.ε ≤ 1 := by
  refine Real.rpow_le_one (div_pos (a0_pos T.A) T.spacing_pos).le
    ((div_le_one T.spacing_pos).2 ?_) ν.γu_pos.le
  exact (T.A.sp_zero ▸ T.A.sp_mono (Nat.zero_le T.n) :)

/-- `a₋₁ ≤ a_n`. -/
theorem a0_fine_le_spacing : a0 T.shift.fine ≤ T.spacing := by
  rw [← SeqDom.sp_zero, spacing, ← SeqDom.sp_shift T.A T.n]
  exact T.shift.fine.sp_mono (Nat.zero_le _)

variable (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))

theorem normData_nonneg (𝔟 : LBond T.shift.fine → Mat) : 0 ≤ T.normData Yc σ 𝔟 :=
  retainedTripleSetLayerNorm_nonneg _ _ (fun _ ↦ zero_le_one) _

/-- `a₋₁ ‖A‖_∞ ≤ ‖A‖^B_{1,β₀}`. -/
theorem norm_smul_le_normB (A : Form1 N (SequenceAverages.N0 T.shift.fine)) :
    ‖((a0 T.shift.fine : ℝ) : ℂ) • A‖ ≤ T.normB A := by
  have h (μ : Fin 4) (x : Site (SequenceAverages.N0 T.shift.fine)) :
      a0 T.shift.fine * ‖A μ x‖ ≤ T.normB A :=
    calc a0 T.shift.fine * ‖A μ x‖ ≤ vectorBlockSpacing T.shift.fine x * ‖A μ x‖ :=
          mul_le_mul_of_nonneg_right (a0_le_vectorBlockSpacing _ x) (norm_nonneg _)
      _ ≤ landauFieldNorm (S := T.shift.fine) T.quadB.U (fun _ ↦ 1) A :=
          vectorBlockSpacing_mul_norm_le_landauFieldNorm _ _ _ _
      _ ≤ T.normB A := retainedTripleResponseNorm_field_le _ _ (fun _ ↦ one_pos) _ _
  have h₀ : 0 ≤ T.normB A := (mul_nonneg (a0_pos _).le (norm_nonneg _)).trans (h 0 0)
  refine (pi_norm_le_iff_of_nonneg h₀).2 fun μ ↦ (pi_norm_le_iff_of_nonneg h₀).2 fun x ↦ ?_
  rw [Pi.smul_apply, Pi.smul_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (a0_pos _).le]
  exact h μ x

end Bounds

/-! ### The operators with parameters -/

variable (hG ν) in
/-- **Supplement `lem:two-run-parameter-operators`, the operators with parameters of two runs**:
`Q₁H^B(s) - H^A(s)`, `Q₁H₀^B(s) - H₀^A(s)` and the defect of `G̃` are at most `C_po ε_n`.  The
statement on `Π(0, 0, p')` is `SeqDom.IsLocalShift.sourceMap_one_form`, and (T1)-(T3) are fields of
the step (`TwoRunStep.tripleA`, `TwoRunStep.tripleB`).

The proof sums the defects of the closeness of the families over the walks, with their parameters,
as `WalkTermFamily.IsFamily.hasBlockBound_opParam` does for the terms of one run. -/
theorem exists_hasCloseOperators :
    ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν) (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → T.HasCloseOperators Yc σ s (C * T.ε) := by
  sorry

/-! ### The gradients -/

variable (hG ν) in
/-- **The gradients of the two runs in divergence form**, Supplement `prop:two-run-gradients`, the
representation `eq:gradient-representation`. -/
theorem exists_hasGradientSources (hGc : IsClosed G.mats) :
    ∃ r > 0, ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r → ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT)))
      (σ : Finset (Tor (ellT T.A.L T.A.mT))) (s : Tor (ellT T.A.L T.A.mT) → ℂ),
      T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ),
        (∀ μ x, A'.val μ x ∈ G.lie) → T.normB A'.val ≤ r → T.HasGradientSources Yc σ s A'.val := by
  -- In run B the function `𝖣` is that of the triple, so upstream's gradient formula applies.
  have _ := @ParameterFamilies.linearise_eq_tripleDcan
  sorry

variable (hG ν) in
/-- **The bounds of the gradients of the two runs**, Supplement `prop:two-run-gradients`,
`eq:two-run-gradients`. -/
theorem exists_hasGradientBounds (hGc : IsClosed G.mats) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ),
        (∀ μ x, A'.val μ x ∈ G.lie) → T.normB A'.val ≤ r →
          T.HasGradientBounds Yc σ s A'.val (C * (T.α + T.γ + T.normB A'.val)) := by
  sorry

variable (hG ν) in
/-- **The difference of the gradients of the two runs is a small source**, Supplement
`prop:two-run-gradients`, `eq:two-run-gradient-triple`. -/
theorem exists_hasGradientDefect (hGc : IsClosed G.mats) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ),
        (∀ μ x, A'.val μ x ∈ G.lie) → T.normB A'.val ≤ r →
          T.HasGradientDefect Yc σ s A'.val (C * T.ε * (T.α + T.γ + T.normB A'.val)) := by
  -- The defects of the operators bound `e_T(A')` and the difference of the functions `μ₁`, `μ₂`.
  have _ := @exists_hasCloseOperators
  sorry

theorem HasGradientBounds.mono {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
    {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
    {A' : Form1 N (SequenceAverages.N0 T.shift.fine)} {C C' : ℝ}
    (h : T.HasGradientBounds Yc σ s A' C) (hC : C ≤ C') : T.HasGradientBounds Yc σ s A' C' where
  sourceB := h.sourceB.trans hC
  curlA μ μ' x := (h.curlA μ μ' x).trans hC
  valueA μ x := (h.valueA μ x).trans hC

theorem HasGradientDefect.mono {T : TwoRunStep hG ν} {Yc : Set (Tor (ellT T.A.L T.A.mT))}
    {σ : Finset (Tor (ellT T.A.L T.A.mT))} {s : Tor (ellT T.A.L T.A.mT) → ℂ}
    {A' : Form1 N (SequenceAverages.N0 T.shift.fine)} {δ δ' : ℝ}
    (h : T.HasGradientDefect Yc σ s A' δ) (hδ : δ ≤ δ') : T.HasGradientDefect Yc σ s A' δ' := by
  obtain ⟨𝔱, h𝔱, h_eq, h_le⟩ := h
  exact ⟨𝔱, h𝔱, h_eq, h_le.trans hδ⟩

variable (hG ν) in
/-- **Supplement `prop:two-run-gradients`, the gradients of two runs.**  For `α + γ ≤ r_g` and a
`1`-form `A'` of run B on `Z(σ)` with values in `𝔤` and `r = ‖A'‖^B_{1,β₀} ≤ r_g`, the gradients
`𝖭^B(A')` and `𝖭^A(A'')` are in divergence form with sources of the size `α + γ + r`, and the
sources differ by a source of the size `ε_n (α + γ + r)`.  The form `A'` is supported on `Z(σ)`,
as the arguments of the functions of the triple are. -/
theorem exists_hasCloseGradients (hGc : IsClosed G.mats) :
    ∃ r > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ r →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ), T.IsParameter Yc σ s → (∀ c ∈ σ, (s c).im = 0) →
      ∀ A' : retainedTripleFineSpace (S := T.shift.fine) hG (T.zB Yc σ),
        (∀ μ x, A'.val μ x ∈ G.lie) → T.normB A'.val ≤ r → T.HasCloseGradients Yc σ s A'.val C := by
  obtain ⟨r₁, hr₁, H₁⟩ := exists_hasGradientSources hG ν hGc
  obtain ⟨r₂, hr₂, C₂, hC₂, H₂⟩ := exists_hasGradientBounds hG ν hGc
  obtain ⟨r₃, hr₃, C₃, hC₃, H₃⟩ := exists_hasGradientDefect hG ν hGc
  refine ⟨min r₁ (min r₂ r₃), lt_min hr₁ (lt_min hr₂ hr₃), max C₂ C₃, le_max_of_le_left hC₂, ?_⟩
  intro T hT Yc σ s hs hre A' hA' hr
  obtain ⟨hT₁, hT₂, hT₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨h₁, h₂, h₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hr
  have h₀ : 0 ≤ T.α + T.γ + T.normB A'.val :=
    add_nonneg (add_nonneg T.α_nonneg T.γ_nonneg) ((norm_nonneg _).trans (T.norm_smul_le_normB _))
  have hε := T.ε_pos.le
  refine ⟨H₁ T hT₁ Yc σ s hs hre A' hA' h₁, (H₂ T hT₂ Yc σ s hs hre A' hA' h₂).mono ?_,
    (H₃ T hT₃ Yc σ s hs hre A' hA' h₃).mono ?_⟩
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

/-! ### The parameter fields -/

variable (hG ν) in
/-- **The bound of the field of run B**, Supplement `prop:two-run-parameter-fields`, the first
step of the proof (Core `eq:triple-fixed-bounds` at the exponent `β₀`). -/
theorem exists_normB_fieldB_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
        T.normB (T.fieldB Yc σ s 𝔟) ≤ C * (T.normData Yc σ 𝔟 + T.γ) := by
  sorry

variable (hG ν) in
/-- **The residual**, Supplement `eq:parameter-residual`: the averaged field of run B is the
function of run A with the source term `𝔣^A - R`, and `‖R‖_{1,β} ≤ C ε_n (α + γ + ‖𝔟‖)`. -/
theorem exists_averagedField_eq_solutionAt (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
      ∃ R : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ),
        T.normA R.val ≤ C * T.ε * (T.α + T.γ + T.normData Yc σ 𝔟) ∧
        T.averagedField Yc σ s 𝔟 = (T.famA.solutionAt Yc σ s T.quadA (T.shift.rowMap T.E_eq 𝔟)
          (T.famA.force Yc σ s T.quadA T.quadA.J - R)).val := by
  -- The defects of `H₀` and `G̃` at the data, at `𝔰` and at the source of the gradient of run B.
  have _ := @exists_hasCloseOperators
  have _ := @SeqDom.IsLocalShift.sourceMap_one_form
  -- The source `Π(K^B, 0, p^B) - (K^A, 0, p^A)` at `A' = A'_B`.
  have _ := @exists_hasCloseGradients
  sorry

variable (hG ν) in
/-- **The function of run A depends on its source term with a bounded rate**, Core
`prop:triple-fixed-points`(iv), `eq:triple-solution-decay`, with the weight `1`, integrated along a
segment of source terms. -/
theorem exists_normA_solutionAt_sub_le :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
      ∀ R : retainedTripleFineSpace (S := T.A) hG (T.zA Yc σ), T.normA R.val ≤ c →
        T.normA ((T.famA.solutionAt Yc σ s T.quadA (T.shift.rowMap T.E_eq 𝔟)
          (T.famA.force Yc σ s T.quadA T.quadA.J - R)).val - T.fieldA Yc σ s 𝔟) ≤
            C * T.normA R.val := by
  have _ := @ParameterFamilies.solution_eq_solutionAt
  sorry

variable (hG ν) in
/-- **The average of the moved configuration of run B**, Supplement
`prop:two-run-parameter-fields`: `lem:moved-average` at the field `𝓗^B`. -/
theorem exists_movedAverageAt_fieldB (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c →
      ∀ (μ : Fin 4) (y : Site (nn (hS T.A) T.A.mT (T.A.k + 1) 1)),
        boxR (up (hS T.A) T.A.mT (T.A.k + 1) 0 y) (loD (hS T.A)) (hiD (hS T.A) μ μ) ⊆
            T.shift.fine.ef ⁻¹' T.Y →
          MovedAverageAt (h := hS T.A) (m := T.A.mT) (k := T.A.k) G T.quadB.U (a0 T.shift.fine)
            T.spacing (T.fieldB Yc σ s 𝔟) μ y C C := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_normB_fieldB_le hG ν
  by_cases hν : 1 ≤ (ν.L - 1) / 2
  swap
  · refine ⟨1, one_pos, 0, le_rfl, fun T ↦ absurd ?_ hν⟩
    have := T.famA.hL
    have := T.numA.L_eq
    omega
  obtain ⟨c₂, C₂, C₃, hc₂, hC₂, hC₃, H₂⟩ := exists_movedAverageAt G hGc ((ν.L - 1) / 2) hν
  refine ⟨min c₁ (min c₂ (c₂ / (2 * (C₁ + 1)))), lt_min hc₁ (lt_min hc₂ (by positivity)),
    max C₂ C₃, le_max_of_le_left hC₂, ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hle μ y hy
  obtain ⟨hT₁, hT₂, hT₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨hle₁, -, hle₃⟩ : _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hle
  have ha := a0_pos T.shift.fine
  have ht := T.spacing_pos
  -- The plaquettes of `U^B` and the field `a₋₁𝓗^B` are small.
  have hω : T.α * (a0 T.shift.fine / T.spacing) ^ 2 ≤ c₂ := by
    have h₁ : (a0 T.shift.fine / T.spacing) ^ 2 ≤ 1 :=
      pow_le_one₀ (by positivity) ((div_le_one ht).2 T.a0_fine_le_spacing)
    have := mul_le_of_le_one_right T.α_nonneg h₁
    linarith [T.γ_nonneg]
  have hX : ‖((a0 T.shift.fine : ℝ) : ℂ) • T.fieldB Yc σ s 𝔟‖ < c₂ := by
    refine ((T.norm_smul_le_normB _).trans (H₁ T hT₁ Yc σ s 𝔟 h𝔟 hle₁)).trans_lt ?_
    have h₁ : T.normData Yc σ 𝔟 + T.γ ≤ c₂ / (C₁ + 1) := by
      have : c₂ / (C₁ + 1) = c₂ / (2 * (C₁ + 1)) + c₂ / (2 * (C₁ + 1)) := by field_simp; ring
      linarith [T.α_nonneg]
    refine (mul_le_mul_of_nonneg_left h₁ hC₁).trans_lt ?_
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  have hS : hS T.A = (ν.L - 1) / 2 := by rw [hS, T.numA.L_eq]
  rw [← hS] at H₂
  exact (H₂ (m := T.A.mT) (k := T.A.k) (by have := T.one_le_n; have := T.n_le; omega) T.quadB.U
    T.gauge _ _ T.curvature hω _ _ ha ht _ hX μ y hy).mono ha ht (le_max_left _ _)
      (le_max_right _ _)

variable (hG ν) in
/-- **Supplement `prop:two-run-parameter-fields`, the parameter fields of two runs.**  For
`α + γ ≤ c_pf` and `𝔟` with values in `𝔤` and `‖𝔟‖_{∞,(-1)} ≤ c_pf`, the averaged field
`Y(𝓗^B)` of run B and the field `𝓗^A` of run A differ by at most `C_pf ε_n (α + γ + ‖𝔟‖)` in the
norm `‖·‖_{1,β}`. -/
theorem exists_hasCloseFields (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c → T.HasCloseFields Yc σ s 𝔟 C := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ := exists_normB_fieldB_le hG ν
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ := exists_movedAverageAt_fieldB hG ν hGc
  obtain ⟨c₃, hc₃, C₃, hC₃, H₃⟩ := exists_averagedField_eq_solutionAt hG ν hGc
  obtain ⟨c₄, hc₄, C₄, hC₄, H₄⟩ := exists_normA_solutionAt_sub_le hG ν
  refine ⟨min c₁ (min c₂ (min c₃ (min c₄ (c₄ / (2 * (C₃ + 1)))))), by positivity,
    max C₁ (max C₂ (C₄ * C₃)), le_max_of_le_left hC₁, ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hle
  obtain ⟨hT₁, hT₂, hT₃, hT₄, hT₅⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := by simpa only [le_min_iff] using hT
  obtain ⟨hle₁, hle₂, hle₃, hle₄, hle₅⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := by
    simpa only [le_min_iff] using hle
  have hd := T.normData_nonneg Yc σ 𝔟
  have hγ := T.γ_nonneg
  have hα := T.α_nonneg
  have hε := T.ε_pos.le
  obtain ⟨R, hR, hY⟩ := H₃ T hT₃ Yc σ s 𝔟 h𝔟 hle₃
  -- The residual is in the ball of the source terms.
  have hRc : T.normA R.val ≤ c₄ := by
    have h₁ : T.α + T.γ + T.normData Yc σ 𝔟 ≤ c₄ / (C₃ + 1) := by
      have : c₄ / (C₃ + 1) = c₄ / (2 * (C₃ + 1)) + c₄ / (2 * (C₃ + 1)) := by field_simp; ring
      linarith
    calc T.normA R.val ≤ C₃ * 1 * (c₄ / (C₃ + 1)) :=
          hR.trans (by gcongr; exact T.ε_le_one)
      _ ≤ c₄ := by
          rw [mul_one, mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  refine ⟨(H₁ T hT₁ Yc σ s 𝔟 h𝔟 hle₁).trans ?_, fun μ y hy ↦ ?_, ?_⟩
  · gcongr
    exact le_max_left _ _
  · exact (H₂ T hT₂ Yc σ s 𝔟 h𝔟 hle₂ μ y hy).mono (a0_pos _) T.spacing_pos
      (le_max_of_le_right (le_max_left _ _)) (le_max_of_le_right (le_max_left _ _))
  · rw [hY]
    calc _ ≤ C₄ * T.normA R.val := H₄ T hT₄ Yc σ s 𝔟 h𝔟 hle₄ R hRc
      _ ≤ C₄ * (C₃ * T.ε * (T.α + T.γ + T.normData Yc σ 𝔟)) := by gcongr
      _ = C₄ * C₃ * T.ε * (T.α + T.γ + T.normData Yc σ 𝔟) := by ring
      _ ≤ _ := by
          gcongr
          exact le_max_of_le_right (le_max_right _ _)

/-! ### The functions of the cubes -/

variable (hG ν) in
/-- **The increment of the blocking artefact at the parameter fields**, Supplement
`prop:two-run-remainder`(ii), from `lem:artefact-increment`: the function `f^B_□` is
`Φ^A_□(Y(𝓗^B))` up to `C M⁴ ε_n`, because
`f^B_□ - Φ^A_□(Y(𝓗^B)) = 𝔞_□(U^B) - 𝔞_□(e^{ia₋₁𝓗^B}U^B)`. -/
theorem exists_norm_cubeAction_sub_phiBox_averagedField_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c → ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟 - DirectAction.phiBox
          (fun x ↦ StepCubes.cubeZeta (ellT T.A.L T.A.mT) (piSide (S := T.A) T.m T.n) k (T.A.ef x))
          T.quadA.U (a0 T.A) (T.averagedField Yc σ s 𝔟)‖ ≤ C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.ε := by
  -- The bound of `𝓗^B` and the average of the moved configuration.
  have _ := @exists_hasCloseFields
  sorry

variable (hG ν) in
/-- **The cube function `Φ^A_□` is Lipschitz at the parameter fields**, Supplement
`prop:two-run-remainder`(ii) (the proof of Core `lem:remainder-local`), for the difference of
`Y(𝓗^B)` and `𝓗^A`. -/
theorem exists_norm_phiBox_averagedField_sub_cubeAction_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c → ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖DirectAction.phiBox
          (fun x ↦ StepCubes.cubeZeta (ellT T.A.L T.A.mT) (piSide (S := T.A) T.m T.n) k (T.A.ef x))
          T.quadA.U (a0 T.A) (T.averagedField Yc σ s 𝔟) -
            T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤
          C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.ε := by
  have _ := @exists_hasCloseFields
  have _ := @DirectAction.phiBox_lipschitz
  sorry

variable (hG ν) in
/-- **Supplement `prop:two-run-remainder`(ii), the functions of the cubes of two runs at real
arguments**: `|f^B_□(s; 𝔟) - f^A_□(s; 𝔟)| ≤ C_rr M⁴ ε_n`. -/
theorem exists_norm_cubeAction_sub_le (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsRealData Yc σ s 𝔟 → T.normData Yc σ 𝔟 ≤ c → ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟 -
          T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤
            C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.ε := by
  obtain ⟨c₁, hc₁, C₁, hC₁, H₁⟩ :=
    exists_norm_cubeAction_sub_phiBox_averagedField_le hG ν hGc
  obtain ⟨c₂, hc₂, C₂, hC₂, H₂⟩ :=
    exists_norm_phiBox_averagedField_sub_cubeAction_le hG ν hGc
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, C₁ + C₂, add_nonneg hC₁ hC₂, ?_⟩
  intro T hT Yc σ s 𝔟 h𝔟 hle q k
  obtain ⟨hT₁, hT₂⟩ := le_min_iff.1 hT
  obtain ⟨hle₁, hle₂⟩ := le_min_iff.1 hle
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (H₁ T hT₁ Yc σ s 𝔟 h𝔟 hle₁ k) (H₂ T hT₂ Yc σ s 𝔟 h𝔟 hle₂ k)).trans_eq ?_)
  ring

variable (hG ν) in
/-- **Supplement `prop:two-run-remainder`(iii), the functions of the cubes of two runs at complex
arguments**: for `|s(Δ)| ≤ ¼ e^{κ₁}` and `𝔟` with values in `𝔤ᶜ`, `‖𝔟‖ ≤ ¼ c_rr`, the difference is
at most `C_rr M⁴ ε_n^{θ_c}`, by (ii) and `lem:two-constants-real`. -/
theorem exists_norm_cubeAction_sub_le_complex (hGc : IsClosed G.mats) :
    ∃ c > 0, ∃ C, 0 ≤ C ∧ ∀ (T : TwoRunStep hG ν), T.α + T.γ ≤ c →
      ∀ (Yc : Set (Tor (ellT T.A.L T.A.mT))) (σ : Finset (Tor (ellT T.A.L T.A.mT)))
        (s : Tor (ellT T.A.L T.A.mT) → ℂ) (𝔟 : LBond T.shift.fine → Mat),
      T.IsParameter Yc σ s → (∀ i ∈ σ, ‖s i‖ ≤ Real.exp ν.κ / 4) →
      (∀ i, i.1.2.1 ∈ T.zB Yc σ → 𝔟 i ∈ G.lieC) → T.normData Yc σ 𝔟 ≤ c / 4 →
      ∀ {q : ℕ} (k : Fin 4 → Fin q),
        ‖T.famB.cubeAction Yc σ s T.quadB k 𝔟 -
          T.famA.cubeAction Yc σ s T.quadA k (T.shift.rowMap T.E_eq 𝔟)‖ ≤
            C * ((T.A.L : ℝ) ^ T.m) ^ 4 * T.ε ^ Complex.twoConstantsExponent := by
  have _ := @exists_norm_cubeAction_sub_le
  sorry

end CoreLean.WilsonLoop.TwoRunStep
