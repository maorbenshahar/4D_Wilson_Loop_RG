module

public import CoreLean.WilsonLoop.Core.CellWard
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.SecondDerivComp

/-!
# Pulling back a regular term at the trivial pair

Supplement `prop:theorem-two-pullback` (i), the derivatives at the origin.
The two slots of the Hessian can be compared separately. In each slot the derivative
of the map to the coarse pair chart only has to agree with the desired direction up to
a gradient. The Ward identity for the free pair chart comes from Core `lem:cell-smooth`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.RegularFamily

open RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  [ConnectedSpace G.carrier] {L : ℕ} {P₀ : DerivedConstants G.lieInput_of_compactSpace L}
  {α₀ α₁ : ℝ} {C : CubeSystem} {j : ℕ} {P : PairSpaceParams N C G} {hj : j ≤ C.k}
  {E : RegularFamily N (C.pi j hj) (C.cells j hj)} {E₀ κ : ℝ}
  {X : Finset (C.pi j hj).Idx} {z : (C.cells j hj).Idx}

local notation "PairSpace" => CellPairIdx C.size → G.lieCSubmodule P.setting.hG

/-- The polarised derivative of the difference with a pulled-back regular term
(Supplement `prop:theorem-two-pullback` (i)). One can discard a different gradient
in each slot of the coarse Hessian by `IsRegular.pairTerm_ward`. -/
theorem IsRegular.iteratedFDeriv_two_sub_pairTerm_comp
    (hE : E.IsRegular G (fun X ↦ pairSpace P j ((C.pi j hj).unionSites X) α₀ α₁ α₀) E₀ κ)
    (hsimple : G.IsSimple) (hL : 28 ≤ L) (hP₀ : P₀.Good) (e : C.L = L)
    (hP : P.setting.consts.SameNumbers P₀) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hX : X ∈ Cubes.domains (C.pi j hj).num)
    (hz : z ∈ (C.cells j hj).pointsIn ((C.pi j hj).unionSites X))
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : V → ℂ} {Y : V → PairSpace}
    (hf : ContDiffAt ℂ 2 f 0) (hY : ContDiffAt ℂ 2 Y 0) (hY₀ : Y 0 = 0)
    {u v : V} {u' v' : PairSpace} {l r : Site C.size → G.lieCSubmodule P.setting.hG}
    (hu : fderiv ℂ Y 0 u = u' + pairGradient l) (hv : fderiv ℂ Y 0 v = v' + pairGradient r) :
    iteratedFDeriv ℂ 2 (fun p ↦ f p - E.pairTerm P.setting.hG X z (Y p)) 0 ![u, v] =
      iteratedFDeriv ℂ 2 f 0 ![u, v] -
        iteratedFDeriv ℂ 2 (E.pairTerm P.setting.hG X z) 0 ![u', v'] := by
  obtain ⟨hg, hg₀, hw⟩ := hE.pairTerm_ward hsimple hL hP₀ e hP hα₀ hα₁ hX hz
  have hc : ContDiffAt ℂ 2 (E.pairTerm P.setting.hG X z) (Y 0) := by
    rw [hY₀]
    exact hg.contDiffAt
  have hd := iteratedFDeriv_two_sub_comp_of_fderiv_eq_zero hf hc hY
    (by rwa [hY₀]) u v
  rw [hY₀, hu, hv, iteratedFDeriv_two_add_of_eq_zero hg.contDiffAt
    (v := pairGradient l) (w := pairGradient r)
    (fun b ↦ (iteratedFDeriv_two_apply _ _ _).trans (hw l b))
    (fun b ↦ (iteratedFDeriv_two_apply _ _ _).trans (hw r b))] at hd
  exact hd

end CoreLean.WilsonLoop.RegularFamily
