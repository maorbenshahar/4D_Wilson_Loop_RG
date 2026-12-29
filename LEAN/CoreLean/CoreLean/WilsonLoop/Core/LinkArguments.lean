module

public import CoreLean.WilsonLoop.Core.BoxFrameField
public import CoreLean.WilsonLoop.Core.ChainLink
public import CoreLean.WilsonLoop.Core.LogMoveField
public import CoreLean.WilsonLoop.Core.ProductForm
public import CoreLean.WilsonLoop.Core.ProductLipschitz

/-!
# The data of a flow and of a link, and the product of the three moves of a link

Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:collar-flow` and `lem:chain-link`: the data
of the two lemmas, and the field `𝒜` of a link with `e^{ia₀𝒜} = e^{ia₀χ𝐇}e^{ia₀𝒜°}e^{ia₀𝔄}` "on
every bond".  The proof takes the logarithm of the product by `lem:product`, that is
`𝒜 = a₀⁻¹Ψ(Ψ(a₀χ𝐇, a₀𝒜°), a₀𝔄)`.  The statements of the lemmas are in `CollarFlow.lean`.

## Main definitions

* `FlowBase`, `FlowArgument`: the data `(W₀, 𝐒₀, g₀)` and `(𝒜, E)` of `lem:collar-flow`.
* `LinkArgument`: the data of a link of a chain.
* `Scales.IsSmallForm`: `a₀‖A‖ ≤ c` at the bonds of a set; `FlowArgument.IsSmallOn`: the data of
  `lem:collar-flow` are small at the bonds of a set.
* `LinkArgument.productField`: the logarithm of the product of the three moves.
* `LinkArgument.IsSmallOn`: the three moves are at most `1/2048` at the bonds of a set.

## Main statements

* `LinkArgument.IsSmallOn.expU_productField`, `productField_mem_lie`, `productField_mem_lieC`,
  `analyticAt_productField`: `lem:product` for the three moves.

## References

* Core `lem:collar-flow`, `lem:chain-link`, `lem:product`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open LatticeKappa SmallFieldBlocks Transports

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The data -/

/-- **A base with its form and its transformation** (Core, `lem:collar-flow`): `W₀ = e^{ia₀𝐒₀}U` and
`g₀`, with `W₀ = U_{Y'}(𝖵_{W₀})^{g₀}`. -/
@[ext]
structure FlowBase (N : ℕ) (S : Scales) where
  /-- The configuration `W₀`. -/
  config : Config N S.size
  /-- The form `𝐒₀`. -/
  form : Form1 N S.size
  /-- The transformation `g₀`. -/
  gauge : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The data of `lem:collar-flow`** (Core): a base, the `1`-form `𝒜` and the function `E` on the
bonds of the layers. -/
@[ext]
structure FlowArgument (N : ℕ) (S : Scales) extends FlowBase N S where
  /-- The form `𝒜`. -/
  move : Form1 N S.size
  /-- The function `E`. -/
  exponent : LayerValues (Matrix (Fin N) (Fin N) ℂ) S

/-- **The data `𝖣₁(c) = e^{iE(c)}M^i(e^{ia₀𝒜}W₀)(c)`** (Core, `lem:collar-flow`). -/
def FlowArgument.data {S : Scales} (I : FlowArgument N S) : ComplexData N S := fun i μ y ↦
  expU (Complex.I • I.exponent i μ y) *
    S.complexAverages (expMul (S.spacing 0 : ℂ) I.move I.config) i μ y

/-- **The data of `lem:chain-link`** (Core): a base, the `1`-forms `𝔄`, `𝒜°` and `𝐇`, and the
function `E°` on the bonds of the layers. -/
@[ext]
structure LinkArgument (N : ℕ) (S : Scales) extends FlowBase N S where
  /-- The form `𝔄`, with `𝐔 = e^{ia₀𝔄}W₀`. -/
  fluctuation : Form1 N S.size
  /-- The form `𝒜°`. -/
  inner : Form1 N S.size
  /-- The form `𝐇`. -/
  outer : Form1 N S.size
  /-- The function `E°`. -/
  exponent : LayerValues (Matrix (Fin N) (Fin N) ℂ) S

/-- The configuration `𝐔 = e^{ia₀𝔄}W₀` before the link (Core, `lem:chain-link`). -/
def LinkArgument.before {S : Scales} (J : LinkArgument N S) : Config N S.size :=
  expMul (S.spacing 0 : ℂ) J.fluctuation J.config

/-! ### Forms which are small on a set of bonds -/

/-- **`a₀‖A(b)‖ ≤ c` at the bonds `b` of `T`** (Core, the hypothesis `eq:product` of `lem:product`,
in the unit `a₀`, in which the exponential `e^{ia₀A}` is formed). -/
def Scales.IsSmallForm (S : Scales) (T : Finset (Fin 4 × Site S.size)) (c : ℝ)
    (A : Form1 N S.size) : Prop :=
  ∀ b ∈ T, S.spacing 0 * ‖A b.1 b.2‖ ≤ c

namespace Scales.IsSmallForm

variable {S : Scales} {T T' : Finset (Fin 4 × Site S.size)} {c c' : ℝ} {A : Form1 N S.size}

theorem mono (h : S.IsSmallForm T' c A) (hT : T ⊆ T') (hc : c ≤ c') : S.IsSmallForm T c' A :=
  fun b hb ↦ (h b (hT hb)).trans hc

theorem zero (hc : 0 ≤ c) : S.IsSmallForm T c (0 : Form1 N S.size) := fun _ _ ↦ by simpa using hc

theorem neg (h : S.IsSmallForm T c A) : S.IsSmallForm T c (-A) := fun b hb ↦ by
  simpa using h b hb

/-- A bound of `N(A; x)` in a unit `a ≥ a₀` bounds the form at the bonds which start at `x`. -/
theorem of_unitNorm_le {U : Config N S.size} {a : Site S.size → ℝ}
    (ha : ∀ b ∈ T, S.spacing 0 ≤ a b.2)
    (h : ∀ b ∈ T, unitNorm U A (a b.2) b.2 ≤ c) : S.IsSmallForm T c A := fun b hb ↦
  ((mul_le_mul_of_nonneg_right (ha b hb) (norm_nonneg _)).trans
    (mul_norm_le_unitNorm ((S.spacing_pos 0).le.trans (ha b hb)) _)).trans (h b hb)

end Scales.IsSmallForm

/-- **The data `𝒜` and `𝐒₀` of `lem:collar-flow` are small at the bonds of `X`** (Core): `𝒜` with
the bound of the product of the three moves of a link
(`LinkArgument.IsSmallOn.norm_productField_le`), `𝐒₀` with the number of `LinkArgument.IsSmallOn`.
-/
structure FlowArgument.IsSmallOn {S : Scales} (X : Finset (Site S.size)) (I : FlowArgument N S) :
    Prop where
  move_le : S.IsSmallForm (bondsIn X) (1 / 200) I.move
  form_le : S.IsSmallForm (bondsIn X) (1 / 2048) I.form

/-! ### The product of the three moves -/

namespace LinkArgument

variable {S : Scales} {G : GaugeGroup N} {χ : Site S.size → ℝ} {J : LinkArgument N S}
  {X X' : Finset (Site S.size)}

/-- **The field `𝒜 = a₀⁻¹Ψ(Ψ(a₀χ𝐇, a₀𝒜°), a₀𝔄)`** of a link (Core, the proof of `lem:chain-link`,
by `lem:product`). -/
def productField (χ : Site S.size → ℝ) (J : LinkArgument N S) : Form1 N S.size :=
  movedForm (S.spacing 0)
    (movedForm (S.spacing 0) (scaleForm (fun z ↦ (χ z : ℂ)) J.outer) J.inner) J.fluctuation

/-- **The three moves `χ𝐇`, `𝒜°` and `𝔄` are small at the bonds of `X`** (Core, `lem:chain-link`),
with the number of `LocalisedSetting.IsLogMove`. -/
structure IsSmallOn (X : Finset (Site S.size)) (χ : Site S.size → ℝ) (J : LinkArgument N S) :
    Prop where
  outer_le : ∀ b ∈ bondsIn X, S.spacing 0 * ‖(χ b.2 : ℂ) • J.outer b.1 b.2‖ ≤ 1 / 2048
  inner_le : ∀ b ∈ bondsIn X, S.spacing 0 * ‖J.inner b.1 b.2‖ ≤ 1 / 2048
  fluctuation_le : ∀ b ∈ bondsIn X, S.spacing 0 * ‖J.fluctuation b.1 b.2‖ ≤ 1 / 2048

theorem IsSmallOn.mono (h : J.IsSmallOn X' χ) (hX : X ⊆ X') : J.IsSmallOn X χ :=
  ⟨fun b hb ↦ h.outer_le b (bondsIn_mono hX hb), fun b hb ↦ h.inner_le b (bondsIn_mono hX hb),
    fun b hb ↦ h.fluctuation_le b (bondsIn_mono hX hb)⟩

/-- Vanishing moves are small. -/
theorem isSmallOn_of_eq_zero (h₁ : J.outer = 0) (h₂ : J.inner = 0) (h₃ : J.fluctuation = 0) :
    J.IsSmallOn X χ := by
  constructor <;> simp [h₁, h₂, h₃]

namespace IsSmallOn

variable {b : Fin 4 × Site S.size}

/-- The product of the first two moves is small. -/
private theorem norm_movedForm_le (h : J.IsSmallOn X χ) (hb : b ∈ bondsIn X) :
    S.spacing 0 * ‖movedForm (S.spacing 0) (scaleForm (fun z ↦ (χ z : ℂ)) J.outer) J.inner
      b.1 b.2‖ ≤ 1 / 512 :=
  (mul_norm_movedForm_le le_rfl (A := scaleForm (fun z ↦ (χ z : ℂ)) J.outer) (h.outer_le b hb)
    (h.inner_le b hb) (by norm_num) (by norm_num)).trans (by norm_num)

/-- The product field is small. -/
theorem norm_productField_le (h : J.IsSmallOn X χ) (hb : b ∈ bondsIn X) :
    S.spacing 0 * ‖J.productField χ b.1 b.2‖ ≤ 1 / 200 :=
  (mul_norm_movedForm_le le_rfl (h.norm_movedForm_le hb) (h.fluctuation_le b hb) (by norm_num)
    (by norm_num)).trans (by norm_num)

/-- `e^{ia₀𝒜} = e^{ia₀χ𝐇}e^{ia₀𝒜°}e^{ia₀𝔄}` (Core, `lem:chain-link`, `eq:product`). -/
theorem expU_productField (h : J.IsSmallOn X χ) (hb : b ∈ bondsIn X) :
    expU ((Complex.I * (S.spacing 0 : ℂ)) • J.productField χ b.1 b.2) =
      expU ((Complex.I * (S.spacing 0 : ℂ)) • (χ b.2 : ℂ) • J.outer b.1 b.2) *
        expU ((Complex.I * (S.spacing 0 : ℂ)) • J.inner b.1 b.2) *
          expU ((Complex.I * (S.spacing 0 : ℂ)) • J.fluctuation b.1 b.2) := by
  rw [productField, expU_movedForm ((h.norm_movedForm_le hb).trans_lt (by norm_num))
    ((h.fluctuation_le b hb).trans_lt (by norm_num)),
    expU_movedForm (A := scaleForm (fun z ↦ (χ z : ℂ)) J.outer)
      ((h.outer_le b hb).trans_lt (by norm_num)) ((h.inner_le b hb).trans_lt (by norm_num))]
  rfl

/-- The product field has its values in `𝔤` where the moves have (Core, `lem:product`). -/
theorem productField_mem_lie (h : J.IsSmallOn X χ) (hG : G.LieInput) (hb : b ∈ bondsIn X)
    (h₁ : J.outer b.1 b.2 ∈ G.lie) (h₂ : J.inner b.1 b.2 ∈ G.lie)
    (h₃ : J.fluctuation b.1 b.2 ∈ G.lie) : J.productField χ b.1 b.2 ∈ G.lie := by
  have k₁ := h.outer_le b hb
  have k₂ := h.inner_le b hb
  have k₃ := h.fluctuation_le b hb
  have k₁₂ := h.norm_movedForm_le hb
  refine movedForm_mem_lie hG (S.spacing_pos 0) (movedForm_mem_lie hG (S.spacing_pos 0)
    (A := scaleForm (fun z ↦ (χ z : ℂ)) J.outer) (G.smul_mem_lie h₁ (χ b.2)) h₂ ?_) h₃
    (by linarith)
  change S.spacing 0 * ‖(χ b.2 : ℂ) • J.outer b.1 b.2‖ + _ < _
  linarith

/-- The product field has its values in `𝔤^c` where the moves have (Core, `lem:product`). -/
theorem productField_mem_lieC (h : J.IsSmallOn X χ) (hG : G.LieInput) (hb : b ∈ bondsIn X)
    (h₁ : J.outer b.1 b.2 ∈ G.lieC) (h₂ : J.inner b.1 b.2 ∈ G.lieC)
    (h₃ : J.fluctuation b.1 b.2 ∈ G.lieC) : J.productField χ b.1 b.2 ∈ G.lieC := by
  have hn {M : Mat} {t : ℝ} (hM : S.spacing 0 * ‖M‖ ≤ t) (ht : t < 1 / 4) :
      ‖(S.spacing 0 : ℂ) • M‖ < 1 / 4 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (S.spacing_pos 0).le]
    exact hM.trans_lt ht
  have smul (c : ℂ) {M : Mat} (hM : M ∈ G.lieC) : c • M ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem c hM
  exact smul _ (psi_mem_lieC hG (smul _ (smul _ (psi_mem_lieC hG (smul _ (smul _ h₁)) (smul _ h₂)
    (hn (h.outer_le b hb) (by norm_num)) (hn (h.inner_le b hb) (by norm_num))))) (smul _ h₃)
      (hn (h.norm_movedForm_le hb) (by norm_num)) (hn (h.fluctuation_le b hb) (by norm_num)))

/-- **The product field is holomorphic in the moves** where they are small (Core,
`lem:product`). -/
theorem analyticAt_productField {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔]
    {J : 𝓔 → LinkArgument N S} {p : 𝓔} (h : (J p).IsSmallOn X χ) (hb : b ∈ bondsIn X)
    (h₁ : AnalyticAt ℂ (fun q ↦ (J q).outer b.1 b.2) p)
    (h₂ : AnalyticAt ℂ (fun q ↦ (J q).inner b.1 b.2) p)
    (h₃ : AnalyticAt ℂ (fun q ↦ (J q).fluctuation b.1 b.2) p) :
    AnalyticAt ℂ (fun q ↦ (J q).productField χ b.1 b.2) p := by
  have k₁ := h.outer_le b hb
  have k₂ := h.inner_le b hb
  have k₃ := h.fluctuation_le b hb
  have k₁₂ := h.norm_movedForm_le hb
  have hl := Real.log_two_gt_d9
  have h₁' : AnalyticAt ℂ (fun q ↦ (χ b.2 : ℂ) • (J q).outer b.1 b.2) p := h₁.fun_const_smul
  refine analyticAt_movedForm (S.spacing_pos 0)
    (A := fun q ↦ movedForm (S.spacing 0) (scaleForm (fun z ↦ (χ z : ℂ)) (J q).outer) (J q).inner)
    (analyticAt_movedForm (S.spacing_pos 0)
      (A := fun q ↦ scaleForm (fun z ↦ (χ z : ℂ)) (J q).outer) h₁' h₂ ?_) h₃
    (by linarith)
  change S.spacing 0 * ‖(χ b.2 : ℂ) • (J p).outer b.1 b.2‖ + _ < _
  linarith

end IsSmallOn

/-- The product field at the bonds of `X`, and a given field `A` off them. -/
def productFieldOn (X : Finset (Site S.size)) (χ : Site S.size → ℝ) (J : LinkArgument N S)
    (A : Form1 N S.size) : Form1 N S.size :=
  fun μ x ↦ if (μ, x) ∈ bondsIn X then J.productField χ μ x else A μ x

theorem productFieldOn_of_mem {A : Form1 N S.size} {b : Fin 4 × Site S.size}
    (hb : b ∈ bondsIn X) : J.productFieldOn X χ A b.1 b.2 = J.productField χ b.1 b.2 :=
  ite_eq_left hb

theorem productFieldOn_of_notMem {A : Form1 N S.size} {b : Fin 4 × Site S.size}
    (hb : b ∉ bondsIn X) : J.productFieldOn X χ A b.1 b.2 = A b.1 b.2 :=
  ite_eq_right hb

end LinkArgument

end CoreLean.WilsonLoop
