import CoreLean.WilsonLoop.Core.TowerChart

/-!
# The charts of the tower are affine over the charts of the levels

Supplement `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i).  On the torus `𝕋_m` of the chain
for the step `n + 1`, the fundamental chart of the level `j ≤ n + 1` of upstream's tower
(`ZeroCouplingSetting.towerChart`), `(a, t) ↦ ψ_j a + t - (L^{n+1-j} - 1)/2`, is affine in integer
coordinates (`ZeroCouplingSetting.towerChart_isAffineIntChart`).  It is therefore affine over the
chart of the lattice `T^{(j)}` acting on itself, and the chart of its bonds
(`ZeroCouplingSetting.towerBondChart`) over the chart of the bonds of `T^{(j)}`
(`AddAction.FundamentalChart.IsAffineIntOver`): the form in which the symbols of the decimated
bond-local maps are read off on the tower
(`hasBlochSymbol₂Along_complexFDeriv₂_of_isDecimatedBondLocalMap`).

## Main definitions

* `ZeroCouplingSetting.towerSiteOffset`, `ZeroCouplingSetting.towerBondOffset`,
  `ZeroCouplingSetting.towerBondComp`: the offsets of the sites and of the bonds of a cell of the
  top lattice on the lattice of the level `j`, and the directions of the bonds.

## Main statements

* `ZeroCouplingSetting.towerChart_isAffineIntOver`: the chart of the level `j` is affine over the
  chart of `T^{(j)}` acting on itself, with the scale `L^{n+1-j}` and the offsets of the cell.
* `ZeroCouplingSetting.towerBondChart_isAffineIntOver`: the chart of the bonds of the level `j` is
  affine over the chart of the bonds of `T^{(j)}`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-lem:top-taylor` (i).
-/

open AddAction

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

/-- **The offsets of the sites of a cell** of the top lattice `T^{(n+1)}` on the lattice of the
level `j`: `o(t) = t - (s - 1)/2` (`blockOffset`), `s = L^{n+1-j}`. -/
def towerSiteOffset (L n j : ℕ) (t : Fin 4 → Fin (L ^ (n + 1 - j))) (μ : Fin 4) : ℤ :=
  blockOffset (L ^ (n + 1 - j)) (t μ)

/-- **The offsets of the bonds of a cell** of the top lattice `T^{(n+1)}` on the lattice of the
level `j`: the bond `(μ, t)` is at the offset `o(t)` of its site (`towerSiteOffset`). -/
def towerBondOffset (L n j : ℕ) (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) (μ : Fin 4) : ℤ :=
  towerSiteOffset L n j b.2 μ

/-- **The directions of the bonds of a cell** of the top lattice on the lattice of the level `j`,
as the components `(μ, ())` of the fields on the bonds of `T^{(j)}`. -/
def towerBondComp (L n j : ℕ) (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) : Fin 4 × Unit :=
  (b.1, ())

@[simp]
theorem towerSiteOffset_apply (L n j : ℕ) (t : Fin 4 → Fin (L ^ (n + 1 - j))) (μ : Fin 4) :
    towerSiteOffset L n j t μ = blockOffset (L ^ (n + 1 - j)) (t μ) :=
  rfl

@[simp]
theorem towerBondOffset_apply (L n j : ℕ) (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))
    (μ : Fin 4) : towerBondOffset L n j b μ = blockOffset (L ^ (n + 1 - j)) (b.2 μ) :=
  rfl

@[simp]
theorem towerBondComp_apply (L n j : ℕ) (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) :
    towerBondComp L n j b = (b.1, ()) :=
  rfl

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- **The chart of the level `j` is affine over the chart of `T^{(j)}` acting on itself**:
`(a, t) ↦ L^{n+1-j} ã + o(t)` (`towerChart_isAffineIntChart`), with the offsets
`o(t) = t - (L^{n+1-j} - 1)/2` of the points of a cell (`towerSiteOffset`). -/
theorem towerChart_isAffineIntOver (n m j : ℕ) (hj : j ≤ n + 1) :
    letI := P.towerSiteAction n m j
    (P.towerChart n m j hj).IsAffineIntOver (FundamentalChart.self (Site (P.levelSize n m j)))
      (L ^ (n + 1 - j)) (towerSiteOffset L n j) fun _ ↦ () :=
  letI := P.towerSiteAction n m j
  (P.towerChart_isAffineIntChart n m j hj).isAffineIntOver_self

attribute [local instance] AddAction.prodSnd in
/-- **The chart of the bonds of the level `j` is affine over the chart of the bonds of `T^{(j)}`**
(`FundamentalChart.IsAffineIntChart.prodSnd_isAffineIntOver`): the bond `(μ, t)` of the cell of
`a` is the bond `(μ, L^{n+1-j} ã + o(t))` of `T^{(j)}` (`towerBondOffset`, `towerBondComp`). -/
theorem towerBondChart_isAffineIntOver (n m j : ℕ) (hj : j ≤ n + 1) :
    letI := P.towerBondAction n m j
    (P.towerBondChart n m j hj).IsAffineIntOver
      ((FundamentalChart.self (Site (P.levelSize n m j))).prodSnd (Fin 4)) (L ^ (n + 1 - j))
      (towerBondOffset L n j) (towerBondComp L n j) :=
  letI := P.towerSiteAction n m j
  (P.towerChart_isAffineIntChart n m j hj).prodSnd_isAffineIntOver (Fin 4)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
