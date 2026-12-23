import CoreLean.WilsonLoop.Core.BlockOffsetDecomposition
import CoreLean.WilsonLoop.Core.ExpFieldChart
import CoreLean.WilsonLoop.Core.FieldComplexification
import CoreLean.WilsonLoop.Core.LevelCoordinateCharts
import CoreLean.WilsonLoop.Core.ReferenceBondStencil
import CoreLean.WilsonLoop.Core.StencilBlochVertices
import CoreLean.WilsonLoop.Core.TowerFibres

/-!
# Stencils of the chain from one reference torus

An operator of the step `n + 1` on the torus `𝕋_m` of the chain which depends on the fine field `z`
through `e^{iz}` and reads a bounded box about each cell of `T^{(n+1)}` is a decimated bond-local
stencil in `z`, with the coefficients of the same operator on one reference torus `𝕋_{m'}` whose
sides exceed twice the box (`isDecimatedBondLocalStencil_of_reference`).  The comparison of the two
tori has two inputs which do not depend on the operator:

* the fields: the field on the reference torus is read at the signed representatives about the
  centre of a cell of `𝕋_m`, so the two configurations agree on the box;
* the argument: its values on the two tori are related in the charts of the cells, so they agree at
  all the points of the box, by the decomposition of an offset into a cell and an offset in the cell
  (`exists_piValMinAbs_mul_add_blockOffset`).

The vertices of such an operator at the Bloch waves then have symbols along the chain.

## Main statements

* `ZeroCouplingSetting.agreeOn_expField_reference`: the agreement of the configurations.
* `ZeroCouplingSetting.towerChart_reference_agree`,
  `ZeroCouplingSetting.towerBondChart_reference_agree`: the agreement of the arguments, on the
  sites and on the bonds of a level.
* `ZeroCouplingSetting.hasStencilBlochVertexSymbolsAlong_of_reference`: the symbols of the
  vertices.

## References

Supplement `S-sec:symbols` ("Cosets", "Symbols"), `S-eq:vertex-symbols`.
-/

open Filter
open scoped Matrix.Norms.L2Operator LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup GridMaps LatticePaths
open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m m' j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- The lattice of a level has at least as many sites per side as the top lattice. -/
theorem cellNum_le_levelSize (hj : j ≤ n + 1) :
    (P.chainScales n m).cellNum (n + 1) ≤ P.levelSize n m j := by
  rw [← P.pow_mul_cellNum_eq_levelSize n m j hj]
  exact Nat.le_mul_of_pos_left _ (pow_pos P.odd_L.pos _)

/-- **The configurations of a field and of its reading on a reference torus agree on a box**
(Supplement `S-sec:symbols`, "Symbols"): the field on `𝕋_{m'}` has at `x` the value of `b` at the
signed representative of `x` from the centre of the cell `a` of `𝕋_m`.  Only the reference torus
has to contain the box without overlap. -/
theorem agreeOn_expField_reference {R : ℕ} (hR : 2 * R < P.levelSize n m' 0)
    (b : Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤)
    (a : Site ((P.chainScales n m).cellNum (n + 1))) :
    AgreeOn (expField h𝔤 1 b).toConfig
      (expField h𝔤 1 fun x : Fin 4 × Site (P.levelSize n m' 0) ↦
        b (x.1, ofs (P.towerTranslationHom n m 0 a) (ZMod.piValMinAbs x.2))).toConfig
      (P.towerTranslationHom n m 0 a) (P.towerTranslationHom n m' 0 0) R := by
  intro v hv μ
  have he : ZMod.piValMinAbs (fun i ↦ (v i : ZMod (P.levelSize n m' 0))) = v :=
    ZMod.piValMinAbs_intCast_of_two_mul_abs_lt fun i ↦ by have := hv i; omega
  simp [ofs, he, expField_apply, GField.toConfig_apply]

/-- The cell at the integer displacement `p` from `a` reads the offset `s p + o(t)` from its
centre, `s = L^{n+1-j}` (Supplement `S-sec:symbols`, "Cosets"). -/
theorem towerChart_equiv_ofs (hj : j ≤ n + 1) (a : Site ((P.chainScales n m).cellNum (n + 1)))
    (p : Fin 4 → ℤ) (t : Fin 4 → Fin (L ^ (n + 1 - j))) :
    (P.towerChart n m j hj).equiv (ofs a p, t) =
      ofs (P.towerTranslationHom n m j a)
        fun i ↦ ((L ^ (n + 1 - j) : ℕ) : ℤ) * p i + blockOffset _ (t i) := by
  simp only [towerChart_equiv_apply, Site.cast_intCast, ofs, map_add,
    P.towerTranslationHom_intCast hj, add_assoc]
  refine congrArg (_ + ·) (funext fun i ↦ ?_)
  simp only [Pi.add_apply, Int.cast_add, Nat.cast_pow]

/-- **Functions on the sites of a level related in the charts of the cells agree on a box**
(Supplement `S-sec:symbols`, "Cosets", "Symbols"): if `g` on the reference torus `𝕋_{m'}` has on
the cell `p` the values of `f` on the cell of `𝕋_m` at the signed representative of `p` from `a`,
then `g` about `0` and `f` about `a` have the same values at the offsets bounded by `R`. -/
theorem towerChart_reference_agree (hj : j ≤ n + 1) {R : ℕ}
    (hR : 2 * (R + L ^ (n + 1 - j)) < (P.chainScales n m').cellNum (n + 1)) {E : Type*}
    {a : Site ((P.chainScales n m).cellNum (n + 1))} {f : Site (P.levelSize n m j) → E}
    {g : Site (P.levelSize n m' j) → E}
    (hg : ∀ p t, g ((P.towerChart n m' j hj).equiv (p, t)) =
      f ((P.towerChart n m j hj).equiv (ofs a (ZMod.piValMinAbs p), t)))
    {v : Fin 4 → ℤ} (hv : ∀ i, |v i| ≤ (R : ℤ)) :
    g (ofs (P.towerTranslationHom n m' j 0) v) = f (ofs (P.towerTranslationHom n m j a) v) := by
  obtain ⟨p, t, hp, hp'⟩ :=
    exists_piValMinAbs_mul_add_blockOffset (pow_pos P.odd_L.pos _) hR v hv
  have h := hg (ofs 0 p) t
  rwa [show ZMod.piValMinAbs (ofs (0 : Site ((P.chainScales n m').cellNum (n + 1))) p) = p by
      simpa only [ofs, zero_add] using hp', towerChart_equiv_ofs, towerChart_equiv_ofs,
    ← funext hp] at h

/-- **Functions on the bonds of a level related in the charts of the cells agree on a box**: the
form of `towerChart_reference_agree` for the `1`-forms, component by component. -/
theorem towerBondChart_reference_agree (hj : j ≤ n + 1) {R : ℕ}
    (hR : 2 * (R + L ^ (n + 1 - j)) < (P.chainScales n m').cellNum (n + 1)) {E : Type*}
    {a : Site ((P.chainScales n m).cellNum (n + 1))} {f : Fin 4 × Site (P.levelSize n m j) → E}
    {g : Fin 4 × Site (P.levelSize n m' j) → E}
    (hg : ∀ p d, g ((P.towerBondChart n m' j hj).equiv (p, d)) =
      f ((P.towerBondChart n m j hj).equiv (ofs a (ZMod.piValMinAbs p), d)))
    {v : Fin 4 → ℤ} (hv : ∀ i, |v i| ≤ (R : ℤ)) (μ : Fin 4) :
    g (μ, ofs (P.towerTranslationHom n m' j 0) v) = f (μ, ofs (P.towerTranslationHom n m j a) v) :=
  P.towerChart_reference_agree hj hR (f := fun x ↦ f (μ, x)) (g := fun x ↦ g (μ, x))
    (fun p t ↦ hg p (μ, t)) hv

section Symbols

variable {D D' V₀ W₀ V' W' : Type*} [Fintype D] [Finite D'] [DecidableEq D]
  [NormedAddCommGroup V₀] [NormedSpace ℝ V₀] [FiniteDimensional ℝ V₀]
  [NormedAddCommGroup W₀] [NormedSpace ℝ W₀]
  [AddCommGroup V'] [Module ℂ V'] [FiniteDimensional ℂ V']
  [AddCommGroup W'] [Module ℂ W'] [FiniteDimensional ℂ W'] {Y Y' : ℕ → Type*}
  [∀ m, Fintype (Y m)] [∀ m, DecidableEq (Y m)] [∀ m, Fintype (Y' m)]
  [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y m)]
  [∀ m, AddAction (Site ((P.chainScales n m).cellNum (n + 1))) (Y' m)]
  {c : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D (Y m)}
  {c' : ∀ m, AddAction.FundamentalChart (Site ((P.chainScales n m).cellNum (n + 1))) D' (Y' m)}

/-- **The vertices of a family with one reference stencil have symbols along the chain**
(Supplement `S-sec:symbols`, "Symbols", `S-eq:vertex-symbols`).  Let the operators `A_m(z)` of the
fine field `z` on the tori `𝕋_m`, read in charts `c_m`, `c'_m` of the translations of `T^{(n+1)}`,
be for all large `m` decimated bond-local stencils in `z` with the coefficients of `A_{m'}` on one
reference torus, at which `A_{m'}` is `C²` at `0`.  Then the vertices of `A` at the Bloch waves of
the fine field have the symbols of this stencil: a shift is a translation of `T^{(n+1)}`, so the
charts are their own fine charts, and the slots are the bonds of the reference torus at their signed
representatives, read at the scale `L^{n+1}`. -/
theorem hasStencilBlochVertexSymbolsAlong_of_reference
    (A : ∀ m, (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) →
      PiLp 2 (fun _ : Y m ↦ V₀) →L[ℝ] PiLp 2 (fun _ : Y' m ↦ W₀))
    (hS : ∀ᶠ m in atTop, IsDecimatedBondLocalStencil (c m) (c' m) id (P.towerTranslationHom n m 0)
      ZMod.piValMinAbs Prod.fst (fun x ↦ ZMod.piValMinAbs x.2)
      (referenceStencilCoeff (c m') (c' m') (A m')) (A m))
    (hA : ContDiffAt ℝ 2 (A m') 0)
    (e₀ : RealForm V₀ V') (e₀' : RealForm W₀ W') :
    HasStencilBlochVertexSymbolsAlong atTop c c' (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ RealForm.piLp (fun _ : Y m ↦ e₀) 2) (fun m ↦ RealForm.piLp (fun _ : Y' m ↦ e₀') 2)
      (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
      (fun m _ ↦ A m) (LieSpace.realForm h𝔤) e₀ e₀' id
      (referenceStencilCoeff (c m') (c' m') (A m'))
      (stencilReading 1 (fun _ _ ↦ 0) id (fun _ _ ↦ 0) ZMod.piValMinAbs)
      (stencilSlots (L ^ (n + 1)) (fun b i ↦ blockOffset (L ^ (n + 1 - 0)) (b.2 i))
        (fun b ↦ (b.1, ())) (fun _ _ ↦ 0) Prod.fst fun x ↦ ZMod.piValMinAbs x.2) := by
  exact hasStencilBlochVertexSymbolsAlong_of_isDecimatedBondLocalStencil
    (s := 1) (s' := 1) (L₀ := 1) (L := L ^ (n + 1))
    (ι₀ := fun _ ↦ id) (ι := fun m ↦ P.towerTranslationHom n m 0)
    (P.tendsto_chainScales_cellNum n (n + 1)) (fun _ ↦ one_mul _)
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m 0 (Nat.zero_le _))
    (fun m ↦ AddAction.FundamentalChart.isAffineIntOver_refl (c m))
    (fun m ↦ AddAction.FundamentalChart.isAffineIntOver_refl (c' m))
    (fun m ↦ (P.towerChart_isAffineIntChart n m 0 (Nat.zero_le _)).prodSnd_isAffineIntOver _)
    (.of_forall fun _ z ↦ by simp)
    (.of_forall fun _ z ↦ P.towerTranslationHom_intCast (Nat.zero_le _) z)
    (contDiffAt_referenceStencilCoeff (c m') (c' m') hA) (hS.mono fun _ hm _ ↦ hm)
    (LieSpace.realForm h𝔤) e₀ e₀'

end Symbols

end CoreLean.WilsonLoop.ZeroCouplingSetting
