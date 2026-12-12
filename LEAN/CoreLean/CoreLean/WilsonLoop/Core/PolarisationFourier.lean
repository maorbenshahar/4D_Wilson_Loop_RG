import CoreLean.WilsonLoop.Core.TorusFourierCorrelation
import CoreLean.WilsonLoop.Core.SymbolForm

/-!
# The polarisation read on the Fourier transforms of the fields

Supplement `S-sec:k-step-total` extends the polarisation `Π` of a function of the unit fields
bilinearly to the complex fields, and reads it on the symbols: for a plane wave `B = b e^{ip·y}`,
`Π(B^*, B) = |T| Σ_{μν} tr(b_μ^* b_ν) Π̂_{μν}(p)` (`S-eq:symbol-plane-wave`), and for the field `V`
of a level with the transform `V̌`, `Π(V^*, V)` is the form `|T|⁻¹ Σ_θ V̌(θ)^* Π̂(θ) V̌(θ)` of
`S-eq:level-form-symbol`.  This file defines that form for one component of the field (in an
orthonormal basis of `𝔤`) through the coefficients `Π(b, b')` of the bonds, and proves the two
readings, for polarisations invariant under the translations of the torus.

## Main definitions

* `CoreLean.WilsonLoop.polarisationForm F V`: `Π(V^*, V) = Σ_{b, b'} \overline{V(b)} Π(b, b') V(b')`
  for a complex field `V` on the bonds (one component in an orthonormal basis of `𝔤`).
* `CoreLean.WilsonLoop.bondTransform V`, `CoreLean.WilsonLoop.bondField W`: the transform
  `V̌_μ(θ) = Σ_y e^{-iθ·y} V(μ, y)` of a field on the positive bonds of the torus `(ℤ/K)^4` and its
  inverse (upstream's `TorusFourier.hat`, `TorusFourier.inv`, in each direction `μ`).
* `CoreLean.WilsonLoop.planeWaveField q c`: the plane wave `(μ, y) ↦ c_μ e^{ip·y}` of the label `q`.
* `CoreLean.WilsonLoop.IsTranslationInvariantCoeff F`: the polarisation of `F` is invariant under
  the translations of the torus, the hypothesis of `S-eq:symbol-plane-wave`.

## Main statements

* `polarisationForm_ofReal`: on a real field `v X` with `‖X‖ = 1`, the form is the polarisation
  `Π(vX, vX)`, for a gauge invariant function and a simple group (Core `def:polarisation`(ii)).
* `polarisationForm_add`: the form is additive on the functions of class `C²`.
* `sum_star_mul_mul_add_eq_sum_bondTransform`: a Toeplitz form `Σ \overline{V} k V` is
  `|T|⁻¹ Σ_θ V̌(θ)^* k̂(θ) V̌(θ)` (`TorusFourier.sum_star_hat_mul_mul_hat`).
* `polarisationForm_eq_sum_bondTransform`: **the form read on the transforms**,
  `Π(V^*, V) = |T|⁻¹ Σ_θ V̌(θ)^* Π̂(θ) V̌(θ)` for a translation invariant polarisation.
* `polarisationForm_planeWaveField`: **`S-eq:symbol-plane-wave`**,
  `Π(B^*, B) = |T| c^* Π̂(p) c` for the plane wave `B = c e^{ip·y}`.  Read on the symbol:
  `star_dotProduct_polarisationSymbol_mulVec_eq_inv_mul`.
* `polarisationForm_bondField_eq_symbolForm`: the form of a field without zero mode is the form
  `symbolForm` of the symbol (`S-eq:level-form-symbol`).

## Implementation notes

* **Components.**  The source's amplitudes lie in `𝔤^c`; the trace form decomposition
  (`polarisation_eq_sum`) reduces `Π(V^*, V)` to the sum over the components `V^a` of `V` in an
  orthonormal basis of `𝔤` of the forms `polarisationForm F V^a`, which `polarisationForm_ofReal`
  identifies with the polarisation on the real fields.
* **Transforms.**  The convention is the source's (`S-lem:level-sums`):
  `V̌(θ) = Σ_y e^{-iθ·y} V(y)`, upstream's `TorusFourier.hat` with the characters
  `TorusFourier.ch`, which are the plane waves (`planeWave_apply_eq_ch`).

## References

* Supplement `S-sec:k-step-total` (`S-eq:symbol-plane-wave`), `S-lem:level-sums`
  (`S-eq:level-form-symbol`).
* Core `def:polarisation`(ii).
-/

open Finset Matrix Filter
open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

/-! ### The complex form of the polarisation -/

section Form

variable {β E : Type*} [Fintype β] [DecidableEq β] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- **The polarisation on a complex field** (Supplement `S-sec:k-step-total`, the bilinear
extension of `Π` to the complex fields): `Π(V^*, V) = Σ_{b, b'} \overline{V(b)} Π(b, b') V(b')`
with the coefficients `Π(b, b')` of the bonds (`polarisationCoeff`), for one component `V` of the
field in an orthonormal basis of `𝔤`.  On a real field `v X` with a unit vector `X ∈ 𝔤` it is the
polarisation `Π(vX, vX)`, for a simple group and a function invariant under the constant gauge
transformations (`polarisationForm_ofReal`). -/
def polarisationForm (F : (β → E) → ℝ) (V : β → ℂ) : ℂ :=
  ∑ b, ∑ b', star (V b) * ((polarisationCoeff F b b' : ℝ) : ℂ) * V b'

/-- The form is additive on the functions of class `C²` at `0`. -/
theorem polarisationForm_add {F G : (β → E) → ℝ} (hF : ContDiffAt ℝ 2 F 0)
    (hG : ContDiffAt ℝ 2 G 0) (V : β → ℂ) :
    polarisationForm (F + G) V = polarisationForm F V + polarisationForm G V := by
  simp only [polarisationForm, polarisationCoeff_add hF hG, Complex.ofReal_add, mul_add, add_mul,
    sum_add_distrib]

/-- A constant does not change the form. -/
@[simp]
theorem polarisationForm_add_const (F : (β → E) → ℝ) (c : ℝ) :
    polarisationForm (fun B ↦ F B + c) = polarisationForm F := by
  funext V
  simp [polarisationForm]

end Form

section Gauge

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput} {β : Type*} [Fintype β] [DecidableEq β]
  {F : (β → LieSpace hG) → ℝ}

/-- **On a real field the form is the polarisation** (Core `def:polarisation`(ii)): for a simple
group and a function invariant near `0` under the constant gauge transformations,
`Π(vX, vX) = Σ_{b, b'} v(b) Π(b, b') v(b')` for a real field `v` and a unit vector `X ∈ 𝔤`. -/
theorem polarisationForm_ofReal (hsimple : G.IsSimple)
    (hF : ∀ w : G.carrier, F ∘ adField hG β w =ᶠ[𝓝 0] F) (v : β → ℝ) {X : LieSpace hG}
    (hX : ‖X‖ = 1) :
    polarisationForm F (fun b ↦ (v b : ℂ)) =
      ((polarisation F (fun b ↦ v b • X) (fun b ↦ v b • X) : ℝ) : ℂ) := by
  rw [polarisation_eq_sum hsimple hF, polarisationForm]
  push_cast
  refine sum_congr rfl fun b _ ↦ sum_congr rfl fun b' _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hX, smul_eq_mul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  push_cast
  ring

end Gauge

/-! ### The transforms of the fields of the torus -/

section Torus

variable {K : ℕ} [NeZero K]

/-- On the torus `(ℤ/K)^4`, the plane waves are upstream's characters `TorusFourier.ch`. -/
theorem planeWave_apply_eq_ch (q x : Fin 4 → ZMod K) :
    planeWave q x = TorusFourier.ch q x := by
  simp [TorusFourier.ch, dotProduct, Fin.sum_univ_four, Fin.prod_univ_four,
    AddChar.map_add_eq_mul]

/-- **The transform of a field on the positive bonds** of the torus `(ℤ/K)^4` (Supplement
`S-lem:level-sums`): `V̌_μ(θ) = Σ_y e^{-iθ·y} V(μ, y)`, upstream's `TorusFourier.hat` in each
direction `μ`. -/
def bondTransform (V : Fin 4 × Site K → ℂ) (θ : Site K) : Fin 4 → ℂ :=
  fun μ ↦ TorusFourier.hat (fun y ↦ V (μ, y)) θ

/-- **The field of a transform**: `V(μ, y) = K⁻⁴ Σ_θ e^{iθ·y} W_μ(θ)`, the inverse of
`bondTransform` (`bondTransform_bondField`, `bondField_bondTransform`). -/
def bondField (W : Site K → Fin 4 → ℂ) : Fin 4 × Site K → ℂ :=
  fun b ↦ TorusFourier.inv (fun θ ↦ W θ b.1) b.2

@[simp]
theorem bondTransform_bondField (W : Site K → Fin 4 → ℂ) : bondTransform (bondField W) = W := by
  funext θ μ
  exact congrFun (TorusFourier.hat_inv fun θ ↦ W θ μ) θ

@[simp]
theorem bondField_bondTransform (V : Fin 4 × Site K → ℂ) : bondField (bondTransform V) = V := by
  funext b
  exact congrFun (TorusFourier.inv_hat fun y ↦ V (b.1, y)) b.2

/-- **The plane wave** `(μ, y) ↦ c_μ e^{ip·y}` of the label `q` with the amplitude `c ∈ ℂ^4`
(Supplement `S-sec:k-step-total`: `B = b e^{ip·y}`, for one component of `b`). -/
def planeWaveField (q : Site K) (c : Fin 4 → ℂ) : Fin 4 × Site K → ℂ :=
  fun b ↦ c b.1 * planeWave q b.2

/-- The transform of a plane wave is `K⁴ c` at its label and `0` elsewhere. -/
theorem bondTransform_planeWaveField (q : Site K) (c : Fin 4 → ℂ) (θ : Site K) :
    bondTransform (planeWaveField q c) θ = if θ = q then ((K : ℂ) ^ 4) • c else 0 := by
  funext μ
  simp only [bondTransform, planeWaveField, TorusFourier.hat, planeWave_apply_eq_ch]
  have e (y : Site K) : TorusFourier.ch (-θ) y * (c μ * TorusFourier.ch q y) =
      c μ * TorusFourier.ch (q - θ) y := by
    rw [sub_eq_add_neg, TorusFourier.ch_add_left]
    ring
  simp only [e, ← mul_sum, TorusFourier.orth, sub_eq_zero, eq_comm (a := q)]
  split_ifs <;> simp [mul_comm]

end Torus

/-! ### Translation invariant coefficients -/

section Invariant

variable {d n : ℕ} [NeZero n] {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The polarisation is invariant under the translations** of the torus `(ℤ/n)^d` (the hypothesis
of Supplement `S-eq:symbol-plane-wave`): `Π(τ_a b, τ_a b') = Π(b, b')` for the coefficients of the
bonds (`polarisationCoeff`) and every translation `τ_a` (`translateBond`).  It holds for a function
invariant near `0` under the translations (`of_comp_translateBond`). -/
def IsTranslationInvariantCoeff (F : (Fin d × (Fin d → ZMod n) → E) → W) : Prop :=
  ∀ (a : Fin d → ZMod n) (b b' : Fin d × (Fin d → ZMod n)),
    polarisationCoeff F (translateBond a b) (translateBond a b') = polarisationCoeff F b b'

namespace IsTranslationInvariantCoeff

variable {F : (Fin d × (Fin d → ZMod n) → E) → W}

/-- A function invariant near `0` under the translations has translation invariant coefficients
(`polarisationCoeff_perm`). -/
theorem of_comp_translateBond (hF : ∀ a, F ∘ permField E (translateBond a) 1 =ᶠ[𝓝 0] F) :
    IsTranslationInvariantCoeff F := by
  intro a b b'
  simpa using polarisationCoeff_perm (hF a) b b'

/-- Translation invariant coefficients are the kernel at the difference of the sites:
`Π(⟨y, μ⟩, ⟨y + x, ν⟩) = Π_{μν}(x)` (`polarisationKernel`). -/
theorem coeff_eq_kernel (hF : IsTranslationInvariantCoeff F) (μ ν : Fin d)
    (y x : Fin d → ZMod n) :
    polarisationCoeff F (μ, y) (ν, y + x) = polarisationKernel F μ ν x := by
  simpa [polarisationKernel] using hF y (μ, 0) (ν, x)

end IsTranslationInvariantCoeff

end Invariant

/-! ### The form read on the transforms -/

section Symbol

variable {K : ℕ} [NeZero K]

/-- **A translation invariant form read on the transforms** (the Toeplitz form of a kernel
`k_{μν}(x)`): `Σ_{μ,ν,y,x} \overline{V(μ, y)} k_{μν}(x) V(ν, y + x) = K⁻⁴ Σ_θ V̌(θ)^* k̂(θ) V̌(θ)`
with the symbol `k̂_{μν}(θ) = Σ_x k_{μν}(x) e^{iθ·x}` (`TorusFourier.sum_star_hat_mul_mul_hat` in
each pair of directions). -/
theorem sum_star_mul_mul_add_eq_sum_bondTransform (k : Fin 4 → Fin 4 → Site K → ℂ)
    (V : Fin 4 × Site K → ℂ) :
    ∑ μ, ∑ ν, ∑ y, ∑ x, star (V (μ, y)) * k μ ν x * V (ν, y + x) =
      ((K : ℂ) ^ 4)⁻¹ * ∑ θ, star (bondTransform V θ) ⬝ᵥ
        (Matrix.of (fun μ ν ↦ ∑ x, k μ ν x * planeWave θ x) *ᵥ bondTransform V θ) := by
  have hθ (θ : Site K) : star (bondTransform V θ) ⬝ᵥ
      (Matrix.of (fun μ ν ↦ ∑ x, k μ ν x * planeWave θ x) *ᵥ bondTransform V θ) = ∑ μ, ∑ ν,
        star (bondTransform V θ μ) * (∑ x, k μ ν x * TorusFourier.ch θ x) *
          bondTransform V θ ν := by
    simp only [dotProduct, mulVec, of_apply, planeWave_apply_eq_ch, Pi.star_apply, mul_sum,
      sum_mul]
    exact sum_congr rfl fun μ _ ↦ sum_congr rfl fun ν _ ↦ sum_congr rfl fun x _ ↦ by ring
  have hμν (μ ν : Fin 4) : ∑ y, ∑ x, star (V (μ, y)) * k μ ν x * V (ν, y + x) =
      ((K : ℂ) ^ 4)⁻¹ * ∑ θ, star (bondTransform V θ μ) *
        (∑ x, k μ ν x * TorusFourier.ch θ x) * bondTransform V θ ν := by
    simp only [bondTransform]
    rw [TorusFourier.sum_star_hat_mul_mul_hat, ← mul_assoc, inv_mul_cancel₀ TorusFourier.N4_ne,
      one_mul]
  simp only [hθ, hμν, ← mul_sum]
  exact congrArg _ (sum_comm.trans (sum_congr rfl fun μ _ ↦ sum_comm)).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {F : (Fin 4 × Site K → E) → ℝ}

/-- **The form read on the transforms** (Supplement `S-sec:k-step-total`): for a function whose
polarisation is invariant under the translations of the torus `(ℤ/K)^4`,
`Π(V^*, V) = K⁻⁴ Σ_θ V̌(θ)^* Π̂(θ) V̌(θ)` with the symbol `Π̂(θ)` of the polarisation at the plane
wave of `θ` (`polarisationSymbol`). -/
theorem polarisationForm_eq_sum_bondTransform (hF : IsTranslationInvariantCoeff F)
    (V : Fin 4 × Site K → ℂ) :
    polarisationForm F V = ((K : ℂ) ^ 4)⁻¹ * ∑ θ, star (bondTransform V θ) ⬝ᵥ
      (polarisationSymbol F (planeWave θ) *ᵥ bondTransform V θ) := by
  have hsymb (θ : Site K) : polarisationSymbol F (planeWave θ) =
      Matrix.of fun μ ν ↦ ∑ x, ((polarisationKernel F μ ν x : ℝ) : ℂ) * planeWave θ x :=
    rfl
  simp only [hsymb]
  rw [← sum_star_mul_mul_add_eq_sum_bondTransform]
  simp only [polarisationForm, Fintype.sum_prod_type]
  refine sum_congr rfl fun μ _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun ν _ ↦ sum_congr rfl fun y _ ↦ ?_
  rw [← Equiv.sum_comp (Equiv.addLeft y)]
  simp only [Equiv.coe_addLeft, hF.coeff_eq_kernel]

/-- **`S-eq:symbol-plane-wave`**: for a function whose polarisation is invariant under the
translations of the torus `(ℤ/K)^4`, the form of the plane wave `B = c e^{ip·y}` of the label `q`
is `Π(B^*, B) = K⁴ c^* Π̂(p) c`. -/
theorem polarisationForm_planeWaveField (hF : IsTranslationInvariantCoeff F) (q : Site K)
    (c : Fin 4 → ℂ) :
    polarisationForm F (planeWaveField q c) =
      (K : ℂ) ^ 4 * (star c ⬝ᵥ (polarisationSymbol F (planeWave q) *ᵥ c)) := by
  rw [polarisationForm_eq_sum_bondTransform hF, Finset.sum_eq_single q]
  · simp only [bondTransform_planeWaveField, ite_true, star_smul, mulVec_smul, dotProduct_smul,
      smul_dotProduct, smul_eq_mul]
    have : star ((K : ℂ) ^ 4) = (K : ℂ) ^ 4 := by simp
    rw [this]
    field_simp
  · intro θ _ hθ
    simp [bondTransform_planeWaveField, hθ]
  · simp

/-- **`S-eq:symbol-plane-wave`, read on the symbol**: `c^* Π̂(p) c = K⁻⁴ Π(B^*, B)` for the plane
wave `B = c e^{ip·y}` (`polarisationForm_planeWaveField`). -/
theorem star_dotProduct_polarisationSymbol_mulVec_eq_inv_mul (hF : IsTranslationInvariantCoeff F)
    (q : Site K) (c : Fin 4 → ℂ) :
    star c ⬝ᵥ (polarisationSymbol F (planeWave q) *ᵥ c) =
      ((K : ℂ) ^ 4)⁻¹ * polarisationForm F (planeWaveField q c) := by
  rw [polarisationForm_planeWaveField hF, inv_mul_cancel_left₀ TorusFourier.N4_ne]

/-- **The form of a field without zero mode is the form of the symbol**
(`S-eq:level-form-symbol`): for a function whose polarisation is invariant under the translations
of the torus `(ℤ/K)^4` and a transform `W` with `W(0) = 0`, `Π(V^*, V)` for the field `V` of `W` is
`symbolForm Π̂ W = K⁻⁴ Σ_{θ ≠ 0} W(θ)^* Π̂(θ) W(θ)`. -/
theorem polarisationForm_bondField_eq_symbolForm (hF : IsTranslationInvariantCoeff F)
    {W : Site K → Fin 4 → ℂ} (hW : W 0 = 0) :
    polarisationForm F (bondField W) =
      symbolForm (fun θ ↦ polarisationSymbol F (planeWave θ)) W := by
  rw [polarisationForm_eq_sum_bondTransform hF, bondTransform_bondField, symbolForm]
  congr 1
  refine (sum_filter_of_ne fun θ _ h ↦ ?_).symm
  rintro rfl
  simp [hW] at h

end Symbol

end WilsonLoop

end CoreLean
