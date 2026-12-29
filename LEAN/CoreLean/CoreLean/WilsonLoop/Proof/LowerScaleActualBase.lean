module

public import CoreLean.WilsonLoop.Core.ConstructionClassRoots
public import CoreLean.WilsonLoop.Core.PairMoveFamilies
public import CoreLean.WilsonLoop.Core.PairSpaceInterior
public import CoreLean.WilsonLoop.Proof.LowerScaleReading
public import CoreLean.WilsonLoop.Proof.RegularCellGauge

/-!
# The real bases of the lower readings

## Main statements

* `IsConstructionPair.eqOnInterior_basePair_of_isRoot` identifies the second entry
  for both kinds of roots, including restriction and simultaneous gauge changes.
* `IsConstructionPair.hs_plaq_base_le` gives (E1) on the reading set.
* `IsConstructionPair.baseRead_of_currentGauge` supplies the real case of
  `prop:lower-scale-chain` from the estimates of the cell gauge.

## Implementation notes

At a real root use the configuration itself, continued by one, as the real field.
The field of the move and the forms of the difference of currents vanish.
The estimate of the gauge in `lem:layer-gauges` and `thm:minimiser`(iv) is
separate from (E1). In particular (E3) alone gives no Hölder estimate of the gradient.

## References

Core `def:evaluation-pairs`, `lem:base-current`, `lem:base-smooth`,
`prop:third-pair` and `prop:lower-scale-chain`, cases (a) and (b).
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open LatticePaths Blocks

variable {N n j i m : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem}
  {P : PairSpaceParams N C G} {𝓚 : ConstructionClasses C G} {R : EvaluationRadii}
  {D : ℕ → Set (Finset (Site C.size))} {Ω : ℕ → Finset (Site C.size)}
  {X : Finset (Site C.size)} {q : PairOn N X} {U : SupportField G X}
  {o : ℕ∞} {κ : ConstructionKind} {B : Form1 N C.size}

namespace IsConstructionPair

/-- The roots in Core `lem:base-current`(ii) carry the current on interior bonds.
No conditions on the growth of the radii enter this part of the induction. -/
theorem eqOnInterior_basePair_of_isRoot (h : IsConstructionPair P D R 𝓚 o κ Ω m X q U B)
    (hc : 𝓚.HasRootCurrents P) (hk : κ.IsRoot) :
    q.EqOnInterior (q.basePair (C.spacing 0) P.setting.hG B) := by
  induction h with
  | @trivial Ω m X _ _ =>
    have he := PairOn.eqOnInterior_basePair_ofCurrent (Z := X) (C.spacing 0) P.setting.hG 1
    rwa [PairOn.ofCurrent_one] at he
  | minimiser _ _ hr _ => exact hc.minimiser hr
  | chain _ _ _ hr hXY _ _ => exact (hc.chain hr).restrict_basePair hXY
  | step _ _ _ _ hs => cases hs <;> simp [ConstructionKind.IsRoot] at hk
  | gauge _ u ih =>
    exact ((ih hk).gauge _).trans (PairOn.eqOnInterior_basePair_gauge _ _ _ _ u).symm

/-- Core `prop:lower-scale-chain`, (E1) in the unit aᵢ. Only the base corner x
has to be in Ωᵢ. The plaquette may cross a layer boundary. The bound r controls
the radii of layers i through m. -/
theorem hs_plaq_base_le (h : IsConstructionPair P D R 𝓚 o κ Ω m X q U B)
    (hk : κ.IsRoot) {r : ℝ} (hi : i ≤ m) (hr : ∀ l, i ≤ l → l ≤ m → R.ρ₀ l ≤ r)
    {x : Site C.size} {μ ν : Fin 4} (hx : x ∈ Ω i) (hne : μ ≠ ν)
    (hp : plaqCorners x μ ν ⊆ X) :
    hs ((plaq (q.base (C.spacing 0) B) μ ν x).val - 1) ≤
      r * (C.spacing 0 / C.spacing i) ^ 2 := by
  obtain ⟨l, hil, hl, hx'⟩ := exists_mem_layerOf hi (hp (mem_plaqCorners_self _ _ _)) hx
  obtain ⟨_, _, _, he⟩ := constructionPairs_subset_layerPairSpace
    (show q ∈ constructionPairs P D R 𝓚 Ω m X from ⟨o, κ, U, B, h⟩)
  rw [h.moveField_eq_zero hk, PairOn.base_zero]
  refine (he.plaq_pair_le l hl x μ ν hne hp hx').trans ?_
  have hpos := R.ρ₀_pos l
  have hle := hr l hil hl
  have ha := C.spacing_pos 0
  have hsp := C.spacing_pos l
  have hi' := C.spacing_pos i
  have hr' := hpos.trans_le hle
  rw [LayerBounds.ofRadii_plaq]
  refine mul_le_mul ((mul_le_of_le_one_left hpos.le (layerFactor_le_one P.β_pos.le m l)).trans
    hle) ?_ (sq_nonneg _) hr'.le
  gcongr
  exact C.spacing_monotone hil

end IsConstructionPair

variable {hG : G.LieInput} {ℓ : Label C n} {hj : j ≤ C.k} {b : (C.pi j hj).Idx}
  {W : Config N C.size} {s t β' : ℝ}

omit [NeZero N] in
/-- Remove the gauge in the current estimate of `thm:minimiser`(iv) on Q_*.
The spacing aᵢ is used even when the gauge is taken at i+1. -/
theorem Label.HasCurrentGauge.norm_current_le (h : ℓ.HasCurrentGauge hj b hG W s β')
    (hji : j ≤ ℓ.cellLayer hj b) (hs : 0 ≤ s)
    (e : Fin 4 × Site C.size) (he : e ∈ innerBondsIn (ℓ.lowerCellCube hj b)) :
    ‖current (C.spacing 0) hG W e.1 e.2‖ ≤ s / C.spacing (ℓ.cellLayer hj b) ^ 3 := by
  obtain ⟨i, hi, u, _, -, -, -, -, -, hJ⟩ := h
  have hi' : ℓ.cellLayer hj b ≤ i := by
    rcases hi with rfl | h
    · exact le_rfl
    · exact (Nat.le_succ _).trans_eq (Set.mem_singleton_iff.1 h).symm
  have hc := hJ e he
  rw [current_gauge_of_mem_carrier _ hG W (fun x ↦ (u x).2), AdF1,
    G.opNorm_Ad (u e.2).2, ← C.spacing_div_spacing_eq_inv_pow (hji.trans hi'), div_pow,
    div_mul_eq_mul_div, mul_div_assoc] at hc
  have hj' := C.spacing_pos j
  have hi₀ := C.spacing_pos (ℓ.cellLayer hj b)
  refine (le_of_mul_le_mul_left hc (by positivity)).trans ?_
  gcongr
  exact C.spacing_monotone hi'

omit [NeZero N] in
private theorem zero_component (W : Config N C.size) (p : Site C.size → Prop)
    (i : ℕ) (β : ℝ) (hs : 0 ≤ s) : BaseComponent W p (C.spacing i) β s 0 := by
  have ha := C.spacing_pos i
  have ha₀ := C.spacing_pos 0
  constructor
  · intro x _
    simpa using by positivity
  · intro x y _ _ _ _ γ _
    simpa [Ad] using by positivity

variable {Pe : Type*} {A : TermArgument N C.size Pe}

/-- Core `prop:lower-scale-chain`(a) at the pair `(U, J(U))` of a gauge field U on X: use U as the
base field in `lem:base-smooth`. A zero move still needs the current bound. The argument and the
pair are compared at the bonds of X, and their second entries at its interior bonds, as in
`def:local-divergence-form`. -/
theorem TermArgument.baseRead_of_eqOnInterior {U : Config N C.size}
    (hU : ∀ b ∈ bondsIn X, U b.1 b.2 ∈ G.carrier)
    (he : (A.pairOn X).EqOnInterior (PairOn.ofCurrent (C.spacing 0) hG X U))
    (hpath : IsGeodesicallyConvexAt X (C.spacing i)) {β : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 32)) (ht : (base_smooth hG).choose * (s + s + s) ≤ t)
    (hsm : IsSmoothPair G j β (C.spacing j / C.spacing i) s β'
      (PairOn.ofCurrent (C.spacing 0) hG X U))
    (hJ : ∀ e ∈ innerBondsIn X,
      ‖current (C.spacing 0) hG U e.1 e.2‖ ≤ s / C.spacing i ^ 3) :
    Nonempty (A.BaseRead (C := C) hG X j i β t β') := by
  have ha := C.spacing_pos i
  have hs' : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs.1, by linarith [hs.2]⟩
  have hW : EqOnBondsIn X U A.config := fun b hb ↦ (congrFun he.1 ⟨b, hb⟩).symm
  have hc := he.trans (hW.eqOnInterior_ofCurrent (C.spacing 0) hG)
  have hpos := hs.1
  refine ⟨{ Y := X
            contains := Finset.Subset.refl _
            paths := hpath
            s := s
            τ := s
            d := s
            hs := hs'
            hτ := hs'
            hd := hs'
            small := by linarith [hs.2]
            bound := ht
            U := U
            B := 0
            F := 0
            real_base := hU
            smooth := hsm
            move := ?_
            entry := ?_
            size := ⟨fun _ _ ↦ zero_component _ _ _ _ hs.1.le,
              zero_component _ _ _ _ hs.1.le, fun _ _ ↦ by simpa using by positivity⟩ }⟩
  · refine ⟨by rw [expMul_zero_left]; exact hW.symm,
      fun _ _ ↦ G.lie_subset_lieC G.zero_mem_lie, fun _ _ ↦ by simpa using by positivity,
      ?_, fun e he ↦ ?_⟩
    · intro μ ν
      have hz : Dfw (C.spacing 0 : ℂ) U μ ((0 : Form1 N C.size) ν) = 0 := by
        funext x
        simp [Dfw, Ad]
      rw [hz]
      exact zero_component _ _ _ _ hs.1.le
    · rw [← current_congr_of_eqOnBondsIn _ hG hW he]
      exact hJ e he
  · refine (SecondEntryForms.isFormOf_zero _ _ _ _).congr_interior fun e he ↦ ?_
    exact (sub_eq_zero.mpr (hc.2 e he)).symm

/-- At a real read use its configuration as the base field in `lem:base-smooth`
(`TermArgument.baseRead_of_eqOnInterior`). -/
theorem TermArgument.baseRead_of_current (hr : (A.pairOn X).IsReal G)
    (he : (A.pairOn X).EqOnInterior ((A.pairOn X).basePair (C.spacing 0) hG 0))
    (hpath : IsGeodesicallyConvexAt X (C.spacing i)) {β : ℝ}
    (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 32)) (ht : (base_smooth hG).choose * (s + s + s) ≤ t)
    (hsm : IsSmoothPair G j β (C.spacing j / C.spacing i) s β'
      (PairOn.ofCurrent (C.spacing 0) hG X (A.pairOn X).toConfig))
    (hJ : ∀ e ∈ innerBondsIn X,
      ‖current (C.spacing 0) hG (A.pairOn X).toConfig e.1 e.2‖ ≤ s / C.spacing i ^ 3) :
    Nonempty (A.BaseRead (C := C) hG X j i β t β') := by
  rw [PairOn.basePair, PairOn.base_zero] at he
  exact TermArgument.baseRead_of_eqOnInterior (fun e _ ↦ hr.isGField_toConfig e.1 e.2) he hpath
    hs ht hsm hJ

/-- The radius of Q_* in Core `def:lower-cells`, in the unit of the
preceding layer. This unit suffices even across a change of layers. -/
theorem Label.cellReach_mul_side_le (hi : j + 2 ≤ ℓ.cellLayer hj b) :
    (ℓ.cellReach hj b + 2) * (C.pi j hj).side ≤
      3 * C.M * C.L ^ (ℓ.cellLayer hj b - 1) := by
  have h := Nat.one_le_pow (ℓ.cellLayer hj b - j - 1) C.L C.L_pos
  rw [Label.cellReach, ite_eq_left hi, CubeSystem.pi_side]
  refine (Nat.mul_le_mul_right _ (show C.L ^ (ℓ.cellLayer hj b - j - 1) / 8 + 2 ≤
    3 * C.L ^ (ℓ.cellLayer hj b - j - 1) by omega)).trans_eq ?_
  rw [show ℓ.cellLayer hj b - 1 = (ℓ.cellLayer hj b - j - 1) + j by omega, pow_add]
  ring

/-- The reference-length hypothesis in Core `prop:lower-scale-chain` gives
the short-path condition of `lem:base-smooth` on every deep cell. -/
theorem Label.lowerCellCube_small (hi : j + 2 ≤ ℓ.cellLayer hj b)
    (hT : 32 * C.M * C.L ^ C.k ≤ C.size) :
    4 * ((ℓ.cellReach hj b + 2) * (C.pi j hj).side) < C.size := by
  have hle : ℓ.cellLayer hj b - 1 ≤ C.k :=
    (Nat.sub_le _ _).trans ((ℓ.topLayer_le _).trans ℓ.ord_le)
  have h := (cellReach_mul_side_le hi).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right C.L_pos hle))
  have hp : 0 < C.M * C.L ^ C.k := Nat.mul_pos (Nat.pow_pos C.L_pos) (Nat.pow_pos C.L_pos)
  rw [mul_assoc] at h hT
  omega

/-- (E1) throughout Q_* for a root read at order m in Core `prop:lower-scale-chain`.
The root label may be larger than the cell label at the preceding layer.
The centre has layer i, but Q_* is only guaranteed to lie in Ω_{i−1}, hence L². -/
theorem IsConstructionPair.hs_plaq_base_cell_le
    {V : SupportField G (ℓ.lowerCellCube hj b)} {r : ℝ}
    (h : IsConstructionPair P D R 𝓚 o κ Ω m (ℓ.lowerCellCube hj b) (A.pairOn _) V B)
    (hk : κ.IsRoot) (hi : j + 2 ≤ ℓ.cellLayer hj b) (hm : ℓ.cellLayer hj b - 1 ≤ m)
    (hΩ : ℓ.Ω (ℓ.cellLayer hj b - 1) ⊆ Ω (ℓ.cellLayer hj b - 1))
    (hr : ∀ l, ℓ.cellLayer hj b - 1 ≤ l → l ≤ m → R.ρ₀ l ≤ r)
    {x : Site C.size} {μ ν : Fin 4} (hne : μ ≠ ν) (hp : plaqCorners x μ ν ⊆ ℓ.lowerCellCube hj b) :
    hs ((plaq ((A.pairOn (ℓ.lowerCellCube hj b)).base (C.spacing 0) B) μ ν x).val - 1) ≤
      (r * (C.L : ℝ) ^ 2) * (C.spacing 0 / C.spacing (ℓ.cellLayer hj b)) ^ 2 := by
  have hin : ℓ.cellLayer hj b ≤ n := ℓ.topLayer_le _
  have he : ℓ.cellLayer hj b - 1 + 1 = ℓ.cellLayer hj b := by omega
  have hc := Label.centre_mem_Ω_cellLayer (ℓ := ℓ) (hj := hj) (Q := b)
  have hx : x ∈ ℓ.Ω (ℓ.cellLayer hj b - 1) := by
    refine (ℓ.sep _ (by omega) (by omega)).mem_of_dinf_le (Nat.succ_pos _)
      (by rw [he]; exact hc) ?_
    have hb := (mem_siteBox.1 (hp (mem_plaqCorners_self _ _ _))).trans
      (Label.cellReach_mul_side_le hi)
    exact hb.trans ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : 3 ≤ 27))).trans
      (Nat.le_succ _))
  refine (h.hs_plaq_base_le hk hm hr (hΩ hx) hne hp).trans_eq ?_
  rw [← C.spacing_zero_div_succ_sq_mul, he]
  ring

/-- Core `prop:lower-scale-chain` (a),(b) for the real roots of
`def:evaluation-pairs`, on the whole reading set of the cell. The only analytic
input beyond root membership and reality is the gauge of the cell. -/
theorem IsConstructionPair.baseRead_of_currentGauge [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] {V : SupportField G (ℓ.lowerCellCube hj b)}
    (h : IsConstructionPair P D R 𝓚 o κ Ω m (ℓ.lowerCellCube hj b) (A.pairOn _) V B)
    (hc : 𝓚.HasRootCurrents P) (hk : κ.IsRoot) (hr : (A.pairOn (ℓ.lowerCellCube hj b)).IsReal G)
    (hi : j + 2 ≤ ℓ.cellLayer hj b) (hT : 32 * C.M * C.L ^ C.k ≤ C.size)
    (hs : s ∈ Set.Ioc (0 : ℝ) (1 / 32))
    (ht : (base_smooth P.setting.hG).choose * (s + s + s) ≤ t)
    (hβ : β' ∈ Set.Ioc 0 P.βd)
    (hg : ℓ.HasCurrentGauge hj b P.setting.hG (A.pairOn (ℓ.lowerCellCube hj b)).toConfig s β') :
    Nonempty (A.BaseRead (C := C) P.setting.hG (ℓ.lowerCellCube hj b) j
      (ℓ.cellLayer hj b) P.βd t β') := by
  have hji : j ≤ ℓ.cellLayer hj b := by omega
  have hbox := Label.lowerCellCube_small hi hT
  have he := h.eqOnInterior_basePair_of_isRoot hc hk
  rw [h.moveField_eq_zero hk] at he
  refine TermArgument.baseRead_of_current hr he
    (isGeodesicallyConvexAt_siteBox _ hbox _) hs ht ?_ (hg.norm_current_le hji hs.1.le)
  rw [C.spacing_div_spacing_eq_inv_pow hji]
  exact hg.isSmoothPair hr.isGField_toConfig hs.1.le hβ

end CoreLean.WilsonLoop

end
