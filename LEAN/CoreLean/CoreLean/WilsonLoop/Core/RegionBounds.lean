import CoreLean.BlockHolonomiesII
import CoreLean.LevelsBridge
import CoreLean.RelativeAverageKernelsCount

/-!
# Bounds of a field and of a form on the region of a bond

The local estimates of the averages of the order `n` at a bond `c` of `T^{(n)}`
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:regular-averages`,
`prop:relative-average-order`) have two hypotheses on the fine lattice: the plaquettes with their
corners in the blocks `B^n(c)`, and a form on the bonds `𝖡^n_c` with both ends in `B^n(c)`, are
small.  Upstream reads them in integer coordinates, on the points `x ∈ ℤ⁴` of the region
`RelativeAverage.Rg h n μ 0`, mapped to the fine lattice of the sequence `nn h m k` by
`img h (baseOf h m k c n 0) 0`.  This file names the two hypotheses.

## Main definitions

* `CoreLean.MultiscaleAverages.PlaqLeOnRegion h m k c n μ U b`: the plaquettes of `U` on the
  region of the bond `(μ, c)` of the level `n` are at most `b`.
* `CoreLean.MultiscaleAverages.NormLeOnRegion h m k c n μ A b`: the form `A` is at most `b` on the
  bonds of the region.

## Main statements

* `BlockHolonomies.PlaqBoundHS.plaqLeOnRegion` transfers a plaquette bound to any region
  whose fine sites lie in the set on which the bound holds.

## References

* Core, `def:bonds`, `prop:regular-averages`, `prop:relative-average-order`.
-/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace MultiscaleAverages

open LevelsBridge AxialStraightLattice RegularAverages RelativeAverage

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The plaquettes of a configuration on the region of a bond are at most `b`** (Core,
`prop:regular-averages`, the plaquettes with their corners in `B^n(c)`), in upstream's coordinates:
the bond has the direction `μ` and the first end `c ∈ ℤ⁴` of the level `n` of the sequence
`nn h m k`, and the condition is on the plaquettes of the fine lattice at the points of the region
`Rg h n μ 0`. -/
def PlaqLeOnRegion (h m k : ℕ) (c : Fin 4 → ℤ) (n : ℕ) (μ : Fin 4) (U : Config N (nn h m k 0))
    (b : ℝ) : Prop :=
  ∀ ν κ x, Rg h n μ 0 x → Rg h n μ 0 (x + Pi.single ν 1) → Rg h n μ 0 (x + Pi.single κ 1) →
    Rg h n μ 0 (x + Pi.single ν 1 + Pi.single κ 1) →
      hs (((plaq U ν κ (img h (baseOf h m k c n 0) 0 x) : GLN) : Mat) - 1) ≤ b

/-- **A form is at most `b` on the bonds of the region of a bond** (Core,
`prop:relative-average-order`, the norm `‖·‖_{∞,𝖡^n_c}`), in upstream's coordinates: the condition
of `PlaqLeOnRegion` for the bonds of the fine lattice with both ends in the region. -/
def NormLeOnRegion (h m k : ℕ) (c : Fin 4 → ℤ) (n : ℕ) (μ : Fin 4) (A : Form1 N (nn h m k 0))
    (b : ℝ) : Prop :=
  ∀ ρ x, Rg h n μ 0 x → Rg h n μ 0 (x + Pi.single ρ 1) →
    ‖A ρ (img h (baseOf h m k c n 0) 0 x)‖ ≤ b

variable {h m k n : ℕ} {c : Fin 4 → ℤ} {μ : Fin 4}

/-- A plaquette bound on a set containing the fine sites of a bond region holds on the region
(Core, `prop:regular-averages`, `prop:relative-average-order`). This uses just the inclusion
of the image of `Rg`, both for blocks in a torus and for cells of a grid. -/
theorem _root_.CoreLean.BlockHolonomies.PlaqBoundHS.plaqLeOnRegion
    {U : Config N (nn h m k 0)} {Q : Set (Site (nn h m k 0))} {b : ℝ}
    (hU : BlockHolonomies.PlaqBoundHS U Q b)
    (hQ : ∀ {x}, Rg h n μ 0 x → img h (baseOf h m k c n 0) 0 x ∈ Q) :
    PlaqLeOnRegion h m k c n μ U b := by
  intro ν κ x h₀ h₁ h₂ h₃
  have hu (z : Fin 4 → ℤ) (ρ : Fin 4) :=
    img_unit (baseOf h m k c n 0) (h := h) (k := 0) (x := z) (fun _ ↦ by simp) ρ
  simp only [pow_zero, one_smul] at hu
  apply hU
  simpa only [LatticePaths.PlaqIn, hu] using And.intro (hQ h₀) ⟨hQ h₁, hQ h₂, hQ h₃⟩

/-- A bound of the plaquettes on the region gives every larger one. -/
theorem PlaqLeOnRegion.mono {U : Config N (nn h m k 0)} {b b' : ℝ}
    (hU : PlaqLeOnRegion h m k c n μ U b) (hb : b ≤ b') : PlaqLeOnRegion h m k c n μ U b' :=
  fun ν κ x h₀ h₁ h₂ h₃ ↦ (hU ν κ x h₀ h₁ h₂ h₃).trans hb

/-- A bound of a form on the region gives every larger one. -/
theorem NormLeOnRegion.mono {A : Form1 N (nn h m k 0)} {b b' : ℝ}
    (hA : NormLeOnRegion h m k c n μ A b) (hb : b ≤ b') : NormLeOnRegion h m k c n μ A b' :=
  fun ρ x h₀ h₁ ↦ (hA ρ x h₀ h₁).trans hb

/-- The form `0` is at most `b ≥ 0`. -/
theorem NormLeOnRegion.zero {b : ℝ} (hb : 0 ≤ b) :
    NormLeOnRegion h m k c n μ (0 : Form1 N (nn h m k 0)) b :=
  fun _ _ _ _ ↦ by simpa using hb

/-- The bound of a form on the region, for upstream's predicate `RB` of the bonds of the region
of the level `0`. -/
theorem NormLeOnRegion.le_of_rb {A : Form1 N (nn h m k 0)} {b : ℝ}
    (hA : NormLeOnRegion h m k c n μ A b) {ρ : Fin 4} {x : Fin 4 → ℤ} (hx : RB h n μ 0 x ρ) :
    ‖A ρ (img h (baseOf h m k c n 0) 0 x)‖ ≤ b :=
  hA ρ x hx.2.1 (by simpa using hx.2.2)

end MultiscaleAverages

end CoreLean
