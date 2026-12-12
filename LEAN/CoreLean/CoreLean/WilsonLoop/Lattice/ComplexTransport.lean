import CoreLean.AverageHolo
import CoreLean.WilsonLoop.GaugeGroup.ComplexRepresentation
import CoreLean.WilsonLoop.Lattice.GFieldConfig

/-!
# Transports of a representation at the moved configurations `e^{iB} V`

The tensors of the large-field step of [WL] (`lem:tensor-size`, `lem:tensor-members`) are built
from the transports `π(𝐔(γ))` at the complexified configurations `𝐔 = e^{iηH(s,t)}e^{iηa'}U`, which
are holomorphic in the parameters and bounded by `e^{c'_π‖a'‖_∞|γ|}`.  For a gauge field `V` with
values in `G` and a `1`-form `B` with matrix values, upstream's moved configuration
`𝐔_B = e^{iB}V` (`CoreLean.AverageHolo.moveC`) has the bond values `e^{iY_t}V(t)`
(`AverageHolo.val_moveC`), and its transport in the representation `π` is read as
`π_c(𝐔_B(γ)) = Π_t e^{iπ_*(Y_t)} π(V(t))` (`Irrep.transportC`), with the complexified exponential
`Irrep.complexExp` of `GaugeGroup/ComplexRepresentation.lean`.

## Main definitions

* `CoreLean.WilsonLoop.Irrep.bondTransportC`, `Irrep.transportC`: the transports of `π` along a
  bond and along a path at `𝐔_B`.
* `CoreLean.WilsonLoop.GField.move V B hB`: the gauge field `e^{iB}V` for `B` with values in `𝔤`.

## Main statements

* `CoreLean.WilsonLoop.Irrep.transportC_zero`: at `B = 0`, `π(V(γ))`.
* `CoreLean.WilsonLoop.Irrep.transportC_of_forall_mem_lie`: for `B` with values in `𝔤`, the
  transport `π((e^{iB}V)(γ))` of the moved gauge field: `transportC` extends the transports of `π`.
* `CoreLean.WilsonLoop.Irrep.analyticAt_transportC`: it is entire in `B`, so that it is
  holomorphic in the parameters of a holomorphic family `z ↦ B(z)` (by `AnalyticAt.comp`).
* `CoreLean.WilsonLoop.Irrep.norm_transportC_le`: for `B` with values in `𝔤^c`,
  `‖π_c(𝐔_B(γ))‖ ≤ e^{2c_π‖B‖|γ|}`.
* `CoreLean.AverageHolo.Yb_mem_lie`, `CoreLean.AverageHolo.analyticAt_Yb`: the exponents of the
  bonds of `𝐔_B` lie in `𝔤` for `B` with values in `𝔤`, and are analytic in `B`; additions to
  upstream's API of `moveC`.

## Implementation notes

The transport is a function of the representative `(V, B)` of the configuration `e^{iB}V`, not of
the matrices `𝐔_B(t)` alone: see the implementation notes of
`GaugeGroup/ComplexRepresentation.lean`.  The configuration `e^{iηH}e^{iηa'}U` of [WL] is
`𝐔_B` for the `1`-form `B` with `e^{iB(b)} = e^{iηH(b)}e^{iηa'(b)}`, which exists near `B = 0` by
the logarithm of the Core (`lem:product`); for `H = 0` it is `B = ηa'`.
-/

open Complex

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The exponents of the moved configuration lie in `𝔤`** for `B` with values in `𝔤`: on a
negative bond `Y_t = -Ad_{U(t⁻¹)⁻¹} B(t⁻¹)`, and `Ad` by an element of `G` preserves `𝔤`; the real
case of upstream's `CoreLean.AverageHolo.Yb_lieC`. -/
theorem AverageHolo.Yb_mem_lie {U : Config N n} (hU : LatticeKappa.IsGField G U)
    {B : Fin 4 → Site n → Mat} (hB : ∀ μ x, B μ x ∈ G.lie) (t : Bond n) :
    AverageHolo.Yb U B t ∈ G.lie := by
  unfold AverageHolo.Yb
  split_ifs
  · exact hB _ _
  · exact G.neg_mem_lie (GaugeGroup.Ad_mem_lie (G.carrier.inv_mem (hU _ _)) (hB _ _))

/-- **The exponents of the moved configuration are linear in `B`, hence analytic**. -/
theorem AverageHolo.analyticAt_Yb [NeZero n] (U : Config N n) (t : Bond n)
    (B₀ : Fin 4 → Site n → Mat) :
    AnalyticAt ℂ (fun B ↦ AverageHolo.Yb U B t) B₀ := by
  have hev (μ : Fin 4) (x : Site n) : AnalyticAt ℂ (fun B : Fin 4 → Site n → Mat ↦ B μ x) B₀ :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Site n ↦ Mat) x).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 ↦ Site n → Mat) μ)).analyticAt B₀
  by_cases ht : t.pos
  · simpa only [AverageHolo.Yb, ht, ite_true] using hev t.dir t.site
  · simp only [AverageHolo.Yb, ht, Bool.false_eq_true, ite_false, Ad]
    exact ((analyticAt_const.mul (hev _ _)).mul analyticAt_const).neg

namespace WilsonLoop

/-- **The moved gauge field `e^{iB} V`** for `B` with values in `𝔤`: a gauge field with values in
`G`, whose configuration is upstream's `CoreLean.AverageHolo.moveC` (`GField.toConfig_move`). -/
def GField.move (V : GField G n) (B : Fin 4 → Site n → Mat) (hB : ∀ μ x, B μ x ∈ G.lie) :
    GField G n :=
  fun μ x ↦ ⟨expU (I • B μ x) * V μ x,
    G.carrier.mul_mem (GaugeGroup.expU_I_smul_mem (hB μ x)) (V μ x).2⟩

theorem GField.toConfig_move (V : GField G n) (B : Fin 4 → Site n → Mat)
    (hB : ∀ μ x, B μ x ∈ G.lie) : (V.move B hB).toConfig = AverageHolo.moveC V.toConfig B :=
  rfl

namespace Irrep

variable (π : Irrep G) (hG : G.LieInput)

/-- **The transport of `π` along a bond at the moved configuration `𝐔_B = e^{iB} V`**: with
`𝐔_B(t) = e^{iY_t} V(t)` (`AverageHolo.val_moveC`, `Y_t = B(t)` on a positive bond and
`Y_t = -Ad_{V(t)} B(t⁻¹)` on a negative one), its value is `π_c(e^{iY_t}) π(V(t))`, with the
complexified exponential `π_c(e^{iY}) = e^{iπ_*(Y)}` (`Irrep.complexExp`). -/
def bondTransportC (V : GField G n) (B : Fin 4 → Site n → Mat) (t : Bond n) :
    Matrix (Fin π.dim) (Fin π.dim) ℂ :=
  π.complexExp hG (AverageHolo.Yb V.toConfig B t) * π.toHom ⟨V.toConfig.val t, V.val_mem t⟩

/-- **The transport of `π` along a path at the moved configuration `𝐔_B = e^{iB} V`** ([WL]
`lem:tensor-size`: the transports `π(𝐔(γ))` at the configurations `e^{iηH}e^{iηa'}U`): the
ordered product of the transports along its bonds (`Irrep.bondTransportC`). -/
def transportC (V : GField G n) (B : Fin 4 → Site n → Mat) (γ : List (Bond n)) :
    Matrix (Fin π.dim) (Fin π.dim) ℂ :=
  (γ.map (π.bondTransportC hG V B)).prod

@[simp]
theorem transportC_nil (V : GField G n) (B : Fin 4 → Site n → Mat) :
    π.transportC hG V B [] = 1 :=
  rfl

theorem transportC_cons (V : GField G n) (B : Fin 4 → Site n → Mat) (t : Bond n)
    (γ : List (Bond n)) :
    π.transportC hG V B (t :: γ) = π.bondTransportC hG V B t * π.transportC hG V B γ := by
  simp [transportC]

/-- **At `B = 0` the transport is `π(V(γ))`**. -/
theorem transportC_zero (V : GField G n) (γ : List (Bond n)) :
    π.transportC hG V 0 γ = π.toHom (V.hol γ) := by
  induction γ with
  | nil => exact (congrArg Subtype.val (map_one π.toHom)).symm
  | cons t γ ih =>
    have hY : AverageHolo.Yb V.toConfig 0 t = 0 := by
      unfold AverageHolo.Yb
      split_ifs <;> simp [Ad]
    have e : V.hol (t :: γ) = ⟨V.toConfig.val t, V.val_mem t⟩ * V.hol γ :=
      Subtype.ext (by simp [GField.hol, Config.hol])
    rw [transportC_cons, ih, e, map_mul, Submonoid.coe_mul, bondTransportC, hY, complexExp_zero,
      one_mul]

/-- **The transport at a real moved field is the transport of the representation**: for `B`
with values in `𝔤`, `π_c(𝐔_B(γ)) = π((e^{iB}V)(γ))`, so that `Irrep.transportC` extends the
transports of `π` from the gauge fields with values in `G` to the moved configurations. -/
theorem transportC_of_forall_mem_lie [NeZero n] (V : GField G n) {B : Fin 4 → Site n → Mat}
    (hB : ∀ μ x, B μ x ∈ G.lie) (γ : List (Bond n)) :
    π.transportC hG V B γ = π.toHom ((V.move B hB).hol γ) := by
  induction γ with
  | nil => exact (congrArg Subtype.val (map_one π.toHom)).symm
  | cons t γ ih =>
    have hY := AverageHolo.Yb_mem_lie V.isGField_toConfig hB t
    have e : (V.move B hB).hol (t :: γ) =
        ⟨expU (I • AverageHolo.Yb V.toConfig B t), GaugeGroup.expU_I_smul_mem hY⟩ *
          ⟨V.toConfig.val t, V.val_mem t⟩ * (V.move B hB).hol γ :=
      Subtype.ext (by
        simp only [GField.hol, Config.hol, List.map_cons, List.prod_cons, Subgroup.coe_mul,
          GField.toConfig_move, AverageHolo.val_moveC])
    rw [transportC_cons, ih, e, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
      bondTransportC, π.complexExp_of_mem_lie hG hY]

/-- **The transport is analytic in the moving field `B`**: a product of the entire functions
`B ↦ π_c(e^{iY_t})` (`Irrep.analyticAt_complexExp`, `AverageHolo.analyticAt_Yb`) and of constant
matrices. -/
theorem analyticAt_transportC [NeZero n] (V : GField G n) (γ : List (Bond n))
    (B₀ : Fin 4 → Site n → Mat) :
    AnalyticAt ℂ (fun B ↦ π.transportC hG V B γ) B₀ := by
  induction γ with
  | nil => simpa using analyticAt_const
  | cons t γ ih =>
    simp only [transportC_cons, bondTransportC]
    exact (((π.analyticAt_complexExp hG _).comp (AverageHolo.analyticAt_Yb _ t B₀)).mul
      analyticAt_const).mul ih

/-- **The size of the transports at the moved configurations** ([WL], the proof of
`lem:tensor-size`: the transports at `e^{iηa'}U` have norms at most `e^{c'_π‖a'‖_∞ |γ|}`): for `B`
with values in `𝔤^c`, `‖π_c(𝐔_B(γ))‖ ≤ e^{2c_π‖B‖ |γ|}`, `‖B‖` the supremum of the operator norms
and `|γ|` the number of bonds, from `‖π_c(e^{iY})‖ ≤ e^{2c_π‖Y‖}` (`Irrep.norm_complexExp_le`),
`‖Y_t‖ ≤ ‖B‖` (`AverageHolo.norm_Yb_le`) and `‖π(g)‖ = 1`. -/
theorem norm_transportC_le [NeZero n] (V : GField G n) {B : Fin 4 → Site n → Mat}
    (hB : ∀ μ x, B μ x ∈ G.lieC) (γ : List (Bond n)) :
    ‖π.transportC hG V B γ‖ ≤ Real.exp (2 * π.repConst * ‖B‖ * γ.length) := by
  induction γ with
  | nil => simpa using norm_one_mat_le
  | cons t γ ih =>
    have hbond : ‖π.bondTransportC hG V B t‖ ≤ Real.exp (2 * π.repConst * ‖B‖) := by
      refine (norm_mul_le _ _).trans ?_
      rw [π.norm_toHom, mul_one]
      refine (π.norm_complexExp_le hG (AverageHolo.Yb_lieC V.isGField_toConfig hB t)).trans ?_
      gcongr
      · exact mul_nonneg zero_le_two π.repConst_nonneg
      · exact AverageHolo.norm_Yb_le V.isGField_toConfig B t
    calc ‖π.transportC hG V B (t :: γ)‖
        ≤ ‖π.bondTransportC hG V B t‖ * ‖π.transportC hG V B γ‖ := by
          rw [transportC_cons]
          exact norm_mul_le _ _
      _ ≤ Real.exp (2 * π.repConst * ‖B‖) * Real.exp (2 * π.repConst * ‖B‖ * γ.length) :=
          mul_le_mul hbond ih (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (2 * π.repConst * ‖B‖ * (t :: γ).length) := by
          rw [← Real.exp_add, List.length_cons, Nat.cast_succ]
          ring_nf

end Irrep

end WilsonLoop

end CoreLean
