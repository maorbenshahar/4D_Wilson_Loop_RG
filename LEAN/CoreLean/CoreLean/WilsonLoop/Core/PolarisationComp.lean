import CoreLean.WilsonLoop.Core.Polarisation

/-!
# The polarisation of a composite

Supplement `S-lem:level-lift`(iv) reads the polarisation of a function `F(U_k(e^{iB}))` of the
fields of the level `k` on the level `j`: `F(U_k(e^{iB})) = 𝔣_j(B_j(B))` with `B_j(0) = 0`, the
derivative of `𝔣_j` vanishes at `0`, and the chain rule gives `Π_F(B₁, B₂) = Π_j(B_j' B₁, B_j' B₂)`;
the gradients in `B_j' = a_j Q_j H_k - dΛ_j` drop out because `Π_j` vanishes on them.  This file
proves the two steps for functions between normed spaces.

## Main statements

* `polarisation_comp`: **the chain rule of the second order**, `Π_{f ∘ g}(B₁, B₂) =
  Π_f(Dg B₁, Dg B₂) + Df(Π_g(B₁, B₂))` for `g(0) = 0`, with `f` and `g` of class `C²` at `0`
  (the case at `0` of `fderiv_fderiv_comp_apply`).
* `polarisation_comp_of_fderiv_eq_zero`: `Π_{f ∘ g}(B₁, B₂) = Π_f(Dg B₁, Dg B₂)` if moreover
  `Df(0) = 0` (Supplement `S-lem:level-lift`(iv), the chain rule).
* `polarisation_add_left_of_eq_zero`, `polarisation_add_right_of_eq_zero`: a symmetric
  polarisation does not see a summand on which it vanishes, in either argument (Supplement
  `S-lem:level-lift`(iv): the gradients `dΛ_j B` drop out).

The last three are staged for the split of `polarisationForm_gaussianTotal_planeWaveField` into
the parts of `S-lem:level-lift`.

## References

* Supplement `S-lem:level-lift`(iv).
-/

namespace CoreLean.WilsonLoop

variable {V V' W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
  [NormedSpace ℝ V'] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- **The chain rule of the second order** at `0`: for `g(0) = 0` and `f`, `g` of class `C²` at
`0`, `Π_{f ∘ g}(B₁, B₂) = Π_f(Dg(0) B₁, Dg(0) B₂) + Df(0)(Π_g(B₁, B₂))` (`fderiv_fderiv_comp_apply`
at `0`). -/
theorem polarisation_comp {f : V' → W} {g : V → V'} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (hg0 : g 0 = 0) (B₁ B₂ : V) :
    polarisation (f ∘ g) B₁ B₂ =
      polarisation f (fderiv ℝ g 0 B₁) (fderiv ℝ g 0 B₂) +
        fderiv ℝ f 0 (polarisation g B₁ B₂) := by
  simpa [polarisation_apply, hg0] using fderiv_fderiv_comp_apply (hg0 ▸ hf) hg B₁ B₂

/-- **`S-lem:level-lift`(iv), the chain rule**: for `g(0) = 0`, `f` and `g` of class `C²` at `0`,
and `Df(0) = 0`, `Π_{f ∘ g}(B₁, B₂) = Π_f(Dg(0) B₁, Dg(0) B₂)`. -/
theorem polarisation_comp_of_fderiv_eq_zero {f : V' → W} {g : V → V'} (hf : ContDiffAt ℝ 2 f 0)
    (hg : ContDiffAt ℝ 2 g 0) (hg0 : g 0 = 0) (hf0 : fderiv ℝ f 0 = 0) (B₁ B₂ : V) :
    polarisation (f ∘ g) B₁ B₂ = polarisation f (fderiv ℝ g 0 B₁) (fderiv ℝ g 0 B₂) := by
  rw [polarisation_comp hf hg hg0, hf0, zero_apply, add_zero]

/-- **A summand on which the polarisation vanishes drops out of the first argument**:
if `Π_f(X, ·) = 0`, then `Π_f(B₁ + X, B₂) = Π_f(B₁, B₂)` (Supplement `S-lem:level-lift`(iv): the
gradients `dΛ_j B` of `B_j'` drop out). -/
theorem polarisation_add_left_of_eq_zero {f : V' → W} {X : V'} (hX : polarisation f X = 0)
    (B₁ B₂ : V') : polarisation f (B₁ + X) B₂ = polarisation f B₁ B₂ := by
  rw [map_add, hX, add_zero]

/-- **A summand on which the polarisation vanishes drops out of the second argument**, for `f` of
class `C²` at `0` (the symmetry `polarisation_comm`): if `Π_f(X, ·) = 0`, then
`Π_f(B₁, B₂ + X) = Π_f(B₁, B₂)`. -/
theorem polarisation_add_right_of_eq_zero {f : V' → W} (hf : ContDiffAt ℝ 2 f 0) {X : V'}
    (hX : polarisation f X = 0) (B₁ B₂ : V') :
    polarisation f B₁ (B₂ + X) = polarisation f B₁ B₂ := by
  rw [map_add, polarisation_comm hf B₁ X, hX, zero_apply, add_zero]

end CoreLean.WilsonLoop
