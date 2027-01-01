module

public import CoreLean.WilsonLoop.Proof.ComparisonBoxGauge
public import CoreLean.WilsonLoop.Proof.GaugeInsertionDeviation
public import CoreLean.WilsonLoop.Proof.RunCauchyRadius
import CoreLean.WilsonLoop.Core.ComponentSupport
import CoreLean.WilsonLoop.Core.MinimiserSmallness
import CoreLean.WilsonLoop.Proof.GaugePairSpacing
import CoreLean.WilsonLoop.Proof.HistoryBackgroundUniform

/-!
# The per-insertion bound at a critical background of the top order

## Main statements

* `InsertionGroup.norm_ofCurrent_le_of_critical` bounds a covariant insertion vanishing at the
  trivial pair by the deviation at any traversal of an embedded group. The insertion may read
  any subset of the dependence set.
* `StepGroup.norm_ofCurrent_le_of_critical` gives the bound with coefficient
  `C_g / (c_an ᾱ)` on the dependence set of a new group on a term without large fields.
* `PreCouplingConstants.eventually_norm_ofCurrent_le_mul_insertionDeviation` applies the
  estimate to the supported fields of the top density for small coupling.

## Implementation notes

The comparison box is chosen before testing the local field size `x = H b E`. Its alignment
is the one for the minimiser, of fine width `L^m s`. The local maximum on the enlarged box
enters only in the proof. The conclusion uses the whole comparison region, with the factor
`s²` already in `insertionDeviation`.

The step must be the top order of the scales of the critical field. This gives both the unit
spacing there and, for a label without large fields, the whole torus as top domain. The
analytic assumptions concern a single flat-subtracted insertion on a common domain of pairs,
with any outer variables fixed throughout.

## References

* [WL] `eq:insertion-deviation`, `eq:space-of-step`, `lem:background-gauge`, `eq:cauchy-constants`,
  `prop:new-deviation`, `eq:new-per-insertion`, `eq:local-field-size`.
-/

public section

open Finset PiTensorProduct CoreLean.RetainedVariational
open scoped Matrix.Norms.L2Operator TensorProduct

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The per-insertion estimate at a critical background** ([WL] `eq:new-per-insertion`).
Let the comparison region of the traversal lie in the top domain of the sequence. Suppose
`Y` is covariant on a domain containing the background pair and `𝒮_k(1)|_X`, is holomorphic
on the latter, and vanishes at the trivial pair. A bound `B` there and at the background
pair gives the deviation estimate with Schwarz radius `R₀` and `H ≥ B₃`. The cap on `R₀` is
the smallness needed for the gauge in the case `H b E < R₀` (`eq:local-field-size`). -/
theorem InsertionGroup.norm_ofCurrent_le_of_critical {S : Scales} {e R m R₂ M s l : ℕ}
    [NeZero R] [NeZero l] {he : e ≤ S.mT} (D : DomainSeq S e he R) (W : Finset (Site S.size))
    (V : Data G S) (U : GField G S.size) {r a₀ a₁ B₃ : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) {g : CubeGrid S.size} {κ : Type*} [DecidableEq κ] [Finite κ]
    {γ : κ → List (Bond S.size)} {h : s * l = S.size} {ℓ : κ → Loop l} {Λ : ℝ} {a : ℕ}
    (A : InsertionGroup g γ) (p : κ × ℕ) (ρ : ℕ)
    {d : κ → ℕ} (π : ∀ i, UnitaryRep G (d i)) (H β cF t R₀ B : ℝ)
    (X : Finset (Site S.size)) (D₀ : Set (PairOn N X))
    (Y : PairOn N X → ⨂[ℂ] i : A.intervals, Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ)
    (hK : RetainedSupportOrbitAtCutoffs hG S.L m R₂ a₀ a₁ B₃)
    (hc : a₀ ≤ regAvgSmallConst G r S.L) (ha₁ : a₁ ≤ a₀) (hB₃ : 0 ≤ B₃)
    (hL : 11 ≤ S.L) (hk : 1 ≤ S.k) (hm : 2 ≤ m) (hR₂ : 1 ≤ R₂) (hRM : S.L * R₂ * S.L ^ m ≤ M)
    (hW : D.HasCollar W) (hcrit : IsCritical hr D W hG a₀ V (SupportField.restrict W U))
    (hM : M = S.L ^ e) (hs : s = S.L ^ S.k) (hside : g.side = M * s)
    (hρ : 2 * (s + ρ) ≤ M * s) (hγ : IsStepLoops γ s l h ℓ Λ a)
    (hA : A.Embeds M (boxConstant * M) l) (hp : p ∈ A.traversals M)
    (hΩ : A.comparisonRegion M (boxConstant * M) p ⊆ D.Ω S.k)
    (hconn : Cubes.IsTouchConn A.domain) (hX : X ⊆ A.dependenceSet ρ)
    (hH : 0 < H) (hBH : B₃ ≤ H) (hR : 0 < R₀) (hRt : R₀ ≤ t) (hsmall : R₀ ≤ 1 / 512)
    (hcurv : 10 * R₀ ≤ cF * t) (hcap : R₀ ≤ H * a₁ * R₂ * (S.L ^ m : ℕ))
    (hUD : PairOn.ofCurrent (S.spacing 0) hG X U.toConfig ∈ D₀)
    (hD : stepNbhd G S β cF S.k t 1 X ⊆ D₀)
    (hhol : PairOn.HolomorphicOn G (stepNbhd G S β cF S.k t 1 X) Y)
    (hcov : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toGL) A.intervals D₀ Y)
    (hzero : Y PairOn.trivial = 0) (hB : ∀ q ∈ stepNbhd G S β cF S.k t 1 X, ‖Y q‖ ≤ B)
    (hUB : ‖Y (PairOn.ofCurrent (S.spacing 0) hG X U.toConfig)‖ ≤ B) :
    ‖Y (PairOn.ofCurrent (S.spacing 0) hG X U.toConfig)‖ ≤
      H * (4 * (boxConstant : ℝ) + 3) * M / R₀ * B *
        A.insertionDeviation M (boxConstant * M) p U := by
  -- Choose the enlarged comparison box once for both sides of the Schwarz threshold.
  obtain ⟨Q, b, hQ, hb, hgauge⟩ := A.exists_gauge_data_of_mul_lt D W V U hr hG p ρ hK hc ha₁
    hB₃ hL hk hm hR₂ hRM hW hcrit hM hs hside hρ hγ hA hp hΩ
  let E := (s : ℝ) ^ 2 * maxPlaqDev U (plaquettesMeeting Q)
  refine A.norm_ofCurrent_le_mul_insertionDeviation hG p π U Q b H β cF t R₀ E B X D₀ Y
    hside hconn hp hQ hb rfl hH.le hR hRt hsmall hcurv hUD hD hhol hcov hzero hB hUB
    fun hlt ↦ ?_
  have hcap' : R₀ ≤ H * (a₁ * R₂ * (S.L ^ m : ℕ)) := by
    rwa [← mul_assoc, ← mul_assoc]
  obtain ⟨u, F, hF, hbonds, hgrad⟩ := hgauge H R₀ (H * b * E) hBH hH hcap' rfl hlt
  -- At the top scale ξ = S.spacing 0. Restrict all three estimates to X.
  refine ⟨u, PairOn.exists_scaled_gauge_data hG S S.k U X (A.dependenceSet ρ) u F
    (S.spacing 0) (H * b * E) hX (by simp [Scales.spacing]) (fun e _ ↦ hF e.1 e.2) hbonds ?_⟩
  exact fun y μ ν hy ↦ hgrad y (hy (mem_plaqCorners_self y μ ν)) (μ, ν)

/-- **The per-insertion bound for a new group at the top step** ([WL] `prop:new-deviation`,
`eq:new-per-insertion`). Use the critical field on `W⁺` of a label without large fields, at
the minimiser constants of the density. The insertion reads the full `8M`-neighbourhood.
The coefficient is written as `(C_g / c_an) / min α₀ α₁` for `eq:new-tail`. As in
`ten_mul_cauchyRadius_le`, take `c_G ≥ 5` in `eq:cauchy-constants`. -/
theorem StepGroup.norm_ofCurrent_le_of_critical {C : CubeSystem} {κ : Type*}
    [DecidableEq κ] [Fintype κ] {γ : κ → List (Bond C.size)} {k : ℕ} {hk : k + 1 ≤ C.k}
    {t : CoreTerm C G k} {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}
    {P : Finset (Finset (C.pi (k + 1) hk).Idx)} {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)}
    {c : DressedLoopConstants Λ} {bd : DressedLoopBounds} {a : ℂ}
    {l : ℕ} [NeZero l] {h : C.L ^ (k + 1) * l = C.size} {ℓ : κ → Loop l} {q : ℕ}
    (c₀ : DensityConstants C G) (Z : Label C (k + 1)) (V : Data G C.toScales)
    (U : GField G C.size) (hF : F.IsDressed π c bd a c₀.hG) (hP : ∀ X ∈ P, Cubes.IsConn X)
    (hγ : IsStepLoops γ (C.L ^ (k + 1)) l h ℓ Λ q) (A : StepGroup hk F P) (p : κ × ℕ)
    (ch β cf cF cG α₀ α₁ B : ℝ)
    (D : Set (PairOn N (A.toInsertionGroup.dependenceSet (8 * C.M))))
    (Y : PairOn N (A.toInsertionGroup.dependenceSet (8 * C.M)) →
      ⨂[ℂ] i : A.toInsertionGroup.intervals, Matrix (Fin (d i.1.1)) (Fin (d i.1.1)) ℂ)
    (hK : RetainedSupportOrbitAtCutoffs c₀.hG C.L c₀.minimiser.eM₁ c₀.minimiser.R₂
      c₀.a₀v c₀.a₁v c₀.minimiser.B₃)
    (hL : 11 ≤ C.L) (htop : k + 1 = C.k) (hZ : Z.NoLargeFields)
    (hcrit : IsCritical c₀.hr Z.toDomainSeq Z.supportPlus c₀.hG c₀.a₀v V
      (SupportField.restrict Z.supportPlus U))
    (hρ : 2 * (C.L ^ (k + 1) + 8 * C.M) ≤ C.M * C.L ^ (k + 1))
    (hA : A.toInsertionGroup.Embeds C.M (boxConstant * C.M) l)
    (hp : p ∈ A.toInsertionGroup.traversals C.M)
    (hch : 1 ≤ ch) (hcf : 0 < cf) (hcF : 0 < cF) (hcG : 5 ≤ cG) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁)
    (hsmall : cf / 2 * min (3 / 4) (cF / (2 * cG)) * min α₀ α₁ ≤ 1 / 512)
    (hcap : cf / 2 * min (3 / 4) (cF / (2 * cG)) * min α₀ α₁ ≤
      ch * c₀.minimiser.B₃ * c₀.a₁v * c₀.minimiser.R₂ * c₀.minimiser.M₁)
    (hUD : PairOn.ofCurrent (C.spacing 0) c₀.hG _ U.toConfig ∈ D)
    (hD : stepNbhd G C.toScales β cF (k + 1) (stepRadius cf α₀ α₁) 1 _ ⊆ D)
    (hhol : PairOn.HolomorphicOn G
      (stepNbhd G C.toScales β cF (k + 1) (stepRadius cf α₀ α₁) 1 _) Y)
    (hcov : IsCovariantInsertion ℂ γ (fun i ↦ (π i).toGL) A.toInsertionGroup.intervals D Y)
    (hzero : Y PairOn.trivial = 0)
    (hB : ∀ z ∈ stepNbhd G C.toScales β cF (k + 1) (stepRadius cf α₀ α₁) 1 _, ‖Y z‖ ≤ B)
    (hUB : ‖Y (PairOn.ofCurrent (C.spacing 0) c₀.hG _ U.toConfig)‖ ≤ B) :
    ‖Y (PairOn.ofCurrent (C.spacing 0) c₀.hG _ U.toConfig)‖ ≤
      ch * c₀.minimiser.B₃ * (4 * (boxConstant : ℝ) + 3) * C.M /
          (cf / 2 * min (3 / 4) (cF / (2 * cG))) / min α₀ α₁ * B *
        A.toInsertionGroup.insertionDeviation C.M (boxConstant * C.M) p U := by
  have hRM : C.L * c₀.minimiser.R₂ * c₀.minimiser.M₁ ≤ C.M :=
    c₀.L_mul_R₂_mul_M₁_le.trans (Nat.pow_le_pow_right C.L_pos
      (Nat.le_of_add_right_le c₀.eMc_add_two_le))
  have ha₁ : c₀.a₁v ≤ c₀.a₀v :=
    (le_mul_of_one_le_left c₀.minimiser.a₁v_pos.le (by norm_num : (1 : ℝ) ≤ 2)).trans
      c₀.minimiser.two_mul_a₁v_le_a₀v
  have hBH := le_mul_of_one_le_left c₀.minimiser.B₃_nonneg hch
  have hΩ : Z.toDomainSeq.Ω C.k = univ := hZ.Ω_eq_univ htop.ge
  have ht := stepRadius_pos hcf hα₀ hα₁
  have hradius := cauchyFactor_mul_stepRadius cf cF cG α₀ α₁
  have hstep := congrArg (fun j ↦ stepNbhd G C.toScales β cF j (stepRadius cf α₀ α₁) 1
    (A.toInsertionGroup.dependenceSet (8 * C.M))) htop
  rw [hstep] at hD hhol hB
  rw [div_div]
  refine A.toInsertionGroup.norm_ofCurrent_le_of_critical Z.toDomainSeq Z.supportPlus V U
    c₀.hr c₀.hG p (8 * C.M) π (ch * c₀.minimiser.B₃) β cF (stepRadius cf α₀ α₁) _ B _ D Y hK
    c₀.minimiser.a₀v_le_regAvgSmallConst ha₁ c₀.minimiser.B₃_nonneg hL (by omega)
    c₀.minimiser.two_le_eM₁ c₀.minimiser.R₂_pos hRM Z.hasCollar_supportPlus hcrit rfl
    (congrArg (C.L ^ ·) htop) (C.pi_side hk) hρ hγ hA hp ?_ (A.isTouchConn_domain hF hP hγ)
    (Subset.refl _) (c₀.minimiser.B₃_pos.trans_le hBH) hBH
    (hradius ▸ cauchyRadius_pos hcF (by linarith) ht) (hradius ▸ cauchyRadius_le ht.le)
    hsmall (hradius ▸ ten_mul_cauchyRadius_le hcF hcG ht) hcap hUD hD hhol hcov hzero hB hUB
  rw [hΩ]
  exact subset_univ _

open Filter
open scoped Topology

/-- **The per-insertion estimate on the support of the top density** ([WL]
`eq:new-per-insertion`, `eq:space-of-step`). Fix the retained orbit at the minimiser constants
of the construction before taking the coupling small. On the term without large fields, it
suffices to bound the same insertion on the neighbourhoods of the trivial field and of the
background. Criticality, the radius caps and membership of the background pair in its
neighbourhood hold uniformly along the runs. -/
theorem PreCouplingConstants.eventually_norm_ofCurrent_le_mul_insertionDeviation
    {L : ℕ} [NeZero L] (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (ch β cf cF cG : ℝ)
    (hK : RetainedSupportOrbitAtCutoffs G.lieInput_of_compactSpace L P.K.eM₁ P.K.R₂
      P.K.a₀v P.K.a₁v P.K.B₃)
    (hC : C.toConstructionExponents.IsStageZero) (hch : 1 ≤ ch)
    (hcf : 0 < cf) (hcF : 0 < cF) (hcG : 5 ≤ cG) :
    ∀ᶠ g in 𝓝[>] (0 : ℝ), ∀ (hg : C.IsSmallCoupling g)
      (Z : (C.toParameterConstants g hg).ChainRunSetting G P eMc O Hc)
      (k : ℕ) (hk : k + 1 ≤ Z.k), k + 1 = Z.k →
      ∀ (i : (Z.density (k + 1) hk).Index) (x : ((Z.density (k + 1) hk).term i).Field),
      ((Z.density (k + 1) hk).term i).integrand x ≠ 0 →
      ((Z.density (k + 1) hk).term i).label.NoLargeFields →
      ∀ (U : GField G Z.scales.size), U = ((Z.density (k + 1) hk).term i).backgroundField x →
      ∀ {κ : Type*} [DecidableEq κ] [Fintype κ] {γ : κ → List (Bond Z.scales.size)}
      {t : CoreTerm Z.setting.cubeSystem G k} {d : κ → ℕ} {F : DressedLoopForm t γ (d := d)}
      {J : Finset (Finset (Z.setting.cubeSystem.pi (k + 1) hk).Idx)}
      {Λ : ℝ} {π : ∀ i, UnitaryRep G (d i)} {c : DressedLoopConstants Λ}
      {bd : DressedLoopBounds} {a : ℂ} {l : ℕ} [NeZero l]
      {h : L ^ (k + 1) * l = Z.scales.size} {ℓ : κ → Loop l} {q : ℕ},
      F.IsDressed π c bd a Z.runData.c.hG → (∀ X ∈ J, Cubes.IsConn X) →
      IsStepLoops γ (L ^ (k + 1)) l h ℓ Λ q →
      ∀ (A : StepGroup hk F J) (p : κ × ℕ) (M : ℕ), M = Z.setting.cubeSystem.M →
      A.toInsertionGroup.Embeds M (boxConstant * M) l → p ∈ A.toInsertionGroup.traversals M →
      ∀ (α₀ α₁ B : ℝ), α₀ = (Z.setting.parameterSystem Z.run.x).α₀ (k + 1) →
      α₁ = (Z.setting.parameterSystem Z.run.x).α₁ (k + 1) →
      ∀ (D : Set (PairOn N (A.toInsertionGroup.dependenceSet (8 * M))))
        (Y : PairOn N (A.toInsertionGroup.dependenceSet (8 * M)) →
          ⨂[ℂ] j : A.toInsertionGroup.intervals, Matrix (Fin (d j.1.1)) (Fin (d j.1.1)) ℂ),
      stepNbhd G Z.scales β cF (k + 1) (stepRadius cf α₀ α₁) 1 _ ⊆ D →
      stepNbhd G Z.scales β cF (k + 1) (stepRadius cf α₀ α₁) U.toConfig _ ⊆ D →
      PairOn.HolomorphicOn G
        (stepNbhd G Z.scales β cF (k + 1) (stepRadius cf α₀ α₁) 1 _) Y →
      IsCovariantInsertion ℂ γ (fun j ↦ (π j).toGL) A.toInsertionGroup.intervals D Y →
      Y PairOn.trivial = 0 →
      (∀ z ∈ stepNbhd G Z.scales β cF (k + 1) (stepRadius cf α₀ α₁) 1 _ ∪
        stepNbhd G Z.scales β cF (k + 1) (stepRadius cf α₀ α₁) U.toConfig _, ‖Y z‖ ≤ B) →
      ‖Y (PairOn.ofCurrent (Z.scales.spacing 0) Z.runData.c.hG _ U.toConfig)‖ ≤
        ch * P.K.B₃ * (4 * (boxConstant : ℝ) + 3) * M /
            (cf / 2 * min (3 / 4) (cF / (2 * cG))) / min α₀ α₁ * B *
          A.toInsertionGroup.insertionDeviation M (boxConstant * M) p U := by
  let δ := ch * P.K.B₃ * P.K.a₁v * P.K.R₂ * P.K.M₁
  have hδ : 0 < δ := by
    have := P.K.M₁_pos
    have := P.K.R₂_pos
    have := P.K.B₃_pos
    have := P.K.a₁v_pos
    unfold δ
    positivity
  filter_upwards [C.exists_layerPlaquettesLE_and_isCritical_background P eMc O Hc one_pos,
    C.eventually_cauchyRadius_and_mem_stepNbhd P eMc O Hc cf cF cG β δ hC hcf hcF hcG hδ]
    with g hcrit hrad hg Z k hk htop i x hx hz U hU κ _ _ γ t d F J Λ π c bd a l _ h ℓ q
      hF hJ hγ A p M hM hA hp α₀ α₁ B h₀ h₁ D Y hD hDU hhol hcov hzero hB
  let z : Z.TermField := ⟨k + 1, hk, Nat.succ_pos _, i, x, hx⟩
  have hc := ((hcrit hg).2 Z z).2.2
  obtain ⟨-, -, hsmall, -, hcap, hmem⟩ := hrad hg Z z (stepRadius cf α₀ α₁) _
    (by rw [h₀, h₁]) (cauchyFactor_mul_stepRadius cf cF cG α₀ α₁).symm
  -- The orbit and the cap use the same constants before and after choosing the run.
  have hK' := Z.hasPreCouplingNumbers.transport (hr := P.isLogRadius)
    (p := fun _ _ K _ _ ↦ RetainedSupportOrbitAtCutoffs Z.runData.c.hG L K.eM₁ K.R₂
      K.a₀v K.a₁v K.B₃) hK
  have hα₀ : 0 < α₀ := h₀ ▸ (Z.setting.parameterSystem Z.run.x).α₀_pos (k + 1) hk
  have hα₁ : 0 < α₁ := h₁ ▸ (Z.setting.parameterSystem Z.run.x).α₁_pos (k + 1) hk
  have hL := P.fortyNine_le_L
  have hρ : 2 * (L ^ (k + 1) + 8 * M) ≤ M * L ^ (k + 1) := by
    have hm : 4 ≤ M := by
      rw [hM]
      exact (show 4 ≤ L by omega).trans (Nat.le_self_pow
        (by have := Z.setting.cubeSystem.eM₂_add_two_le; omega) _)
    have hs : 32 ≤ L ^ (k + 1) := (show 32 ≤ L by omega).trans (Nat.le_self_pow (by omega) _)
    have := Nat.mul_le_mul_right (L ^ (k + 1)) hm
    have := Nat.mul_le_mul_left M hs
    omega
  subst M U
  have hpair := hmem hz Z.runData.c.hG (A.toInsertionGroup.dependenceSet
    (8 * Z.setting.cubeSystem.M))
  rw [← Z.hasPreCouplingNumbers.B₃_eq]
  refine A.norm_ofCurrent_le_of_critical Z.runData.c z.term.label (z.term.data z.y)
    (z.term.backgroundField z.y) hF hJ hγ p ch β cf cF cG α₀ α₁ B D Y hK'
    (le_trans (by decide : 11 ≤ 49) hL) htop hz hc hρ hA hp hch hcf hcF hcG hα₀ hα₁ hsmall
    ?_ (hDU hpair) hD hhol hcov hzero (fun y hy ↦ hB y (.inl hy)) (hB _ (.inr hpair))
  exact Z.hasPreCouplingNumbers.transport (hr := P.isLogRadius)
    (p := fun _ _ K _ _ ↦ cf / 2 * min (3 / 4) (cF / (2 * cG)) * min α₀ α₁ ≤
      ch * K.B₃ * K.a₁v * K.R₂ * K.M₁) hcap

end CoreLean.WilsonLoop
